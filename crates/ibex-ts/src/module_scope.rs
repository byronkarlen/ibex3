//! ESM-scoped AST identifier isolation, reserved-prefix enforcement (`IBX1025`),
//! free-identifier import validation (`IBX1024`), and FNV-1a-32 module prefixing (`LLP 0020.010 §4.1`).

use oxc_ast::ast::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::diag::DiagBag;

/// Compute deterministic FNV-1a 32-bit hash of a canonical module specifier.
pub(crate) fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut h: u32 = 2_166_136_261;
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(16_777_619);
    }
    h
}

/// Assign deterministic, C++17-safe, collision-disambiguated `ibxm_{h8}_` prefixes
/// for every imported module (`entry_key` always receives `""`).
pub(crate) fn assign_module_prefixes(
    entry_key: &str,
    all_keys: &[String],
) -> HashMap<String, String> {
    let mut buckets: HashMap<u32, Vec<String>> = HashMap::default();
    let mut out = HashMap::default();
    for k in all_keys {
        if k == entry_key {
            out.insert(k.clone(), String::new());
            continue;
        }
        let h = fnv1a_32(k.as_bytes());
        buckets.entry(h).or_default().push(k.clone());
    }
    for (h, mut ks) in buckets {
        if ks.len() == 1 {
            out.insert(ks.pop().unwrap(), format!("ibxm_{h:08x}_"));
        } else {
            ks.sort();
            for (i, k) in ks.into_iter().enumerate() {
                out.insert(k, format!("ibxm_{h:08x}_{}_", i + 1));
            }
        }
    }
    out
}

/// Strip a linker-generated `ibxm_{h8}_` (or `ibxm_{h8}_{n}_`) prefix to recover the source name.
pub(crate) fn strip_ibxm_prefix(name: &str) -> &str {
    let Some(rest) = name.strip_prefix("ibxm_") else {
        return name;
    };
    if rest.len() > 9
        && rest.as_bytes()[..8].iter().all(|b| b.is_ascii_hexdigit())
        && rest.as_bytes()[8] == b'_'
    {
        let after_hash = &rest[9..];
        // Optional collision disambiguator `<digits>_`
        if let Some(us) = after_hash.find('_')
            && us > 0
            && after_hash.as_bytes()[..us].iter().all(|b| b.is_ascii_digit())
        {
            return &after_hash[us + 1..];
        }
        return after_hash;
    }
    name
}

/// Strip every `ibxm_{h8}_` (and optional `_{n}_`) linker prefix occurring at identifier starts in `text`.
pub(crate) fn unmangle_ibxm_in_text(text: &str) -> String {
    if !text.contains("ibxm_") {
        return text.to_owned();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut i = 0usize;
    while i < bytes.len() {
        let at_ident_start =
            i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_' || bytes[i - 1] == b'$');
        if at_ident_start && text[i..].starts_with("ibxm_") {
            let tail = &text[i..];
            let stripped = strip_ibxm_prefix(tail);
            if stripped.len() < tail.len() {
                i += tail.len() - stripped.len();
                continue;
            }
        }
        let ch = text[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Compute stable `--spec-lock` function key (`LLP 0020.010 §4.1`):
/// uses the unmangled source name when unique across the module's live locked functions,
/// or falls back to the deterministic specifier-hashed `name` only on cross-module collisions.
pub(crate) fn lock_fn_name(name: &str, unmangled_counts: &HashMap<&str, usize>) -> String {
    let base = strip_ibxm_prefix(name);
    if unmangled_counts.get(base).copied().unwrap_or(0) <= 1 {
        base.to_owned()
    } else {
        name.to_owned()
    }
}

/// Collect top-level value and type declarations of a parsed module.
pub(crate) fn collect_top_level_decls(
    program: &Program<'_>,
) -> (HashSet<String>, HashSet<String>) {
    let mut vals = HashSet::default();
    let mut tys = HashSet::default();
    for stmt in &program.body {
        match stmt {
            Statement::FunctionDeclaration(f) => {
                if let Some(id) = &f.id {
                    vals.insert(id.name.as_str().to_owned());
                }
            }
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(id) = d.id.get_binding_identifier() {
                        vals.insert(id.name.as_str().to_owned());
                    }
                }
            }
            Statement::TSTypeAliasDeclaration(t) => {
                tys.insert(t.id.name.as_str().to_owned());
            }
            Statement::TSInterfaceDeclaration(iface) => {
                tys.insert(iface.id.name.as_str().to_owned());
            }
            Statement::ExportDeclaration(exp) => match &exp.declaration {
                Declaration::FunctionDeclaration(f) => {
                    if let Some(id) = &f.id {
                        vals.insert(id.name.as_str().to_owned());
                    }
                }
                Declaration::VariableDeclaration(v) => {
                    for d in &v.declarations {
                        if let Some(id) = d.id.get_binding_identifier() {
                            vals.insert(id.name.as_str().to_owned());
                        }
                    }
                }
                Declaration::TSTypeAliasDeclaration(t) => {
                    tys.insert(t.id.name.as_str().to_owned());
                }
                Declaration::TSInterfaceDeclaration(iface) => {
                    tys.insert(iface.id.name.as_str().to_owned());
                }
                _ => {}
            },
            _ => {}
        }
    }
    (vals, tys)
}

/// Rewrite top-level declarations and lexical references for one module in the link graph,
/// enforcing `IBX1025` (reserved `ibxm_` prefix) and `IBX1024` (unimported cross-module reference).
#[allow(clippy::too_many_arguments)]
pub(crate) fn rewrite_module_scope(
    program: &Program<'_>,
    module_prefix: &str,
    own_top_values: &HashSet<String>,
    own_top_types: &HashSet<String>,
    imported_values: &HashMap<String, String>,
    imported_types: &HashMap<String, String>,
    other_module_values: &HashSet<String>,
    other_module_types: &HashSet<String>,
    edits: &mut Vec<(usize, usize, String)>,
    bag: &mut DiagBag,
) {
    let mut rw = ScopeRewriter {
        prefix: module_prefix,
        own_top_values,
        own_top_types,
        imported_values,
        imported_types,
        other_module_values,
        other_module_types,
        val_scopes: Vec::new(),
        ty_scopes: Vec::new(),
        edits,
        bag,
    };
    for stmt in &program.body {
        rw.visit_top_stmt(stmt);
    }
}

struct ScopeRewriter<'a> {
    prefix: &'a str,
    own_top_values: &'a HashSet<String>,
    own_top_types: &'a HashSet<String>,
    imported_values: &'a HashMap<String, String>,
    imported_types: &'a HashMap<String, String>,
    other_module_values: &'a HashSet<String>,
    other_module_types: &'a HashSet<String>,
    val_scopes: Vec<HashSet<String>>,
    ty_scopes: Vec<HashSet<String>>,
    edits: &'a mut Vec<(usize, usize, String)>,
    bag: &'a mut DiagBag,
}

impl<'a> ScopeRewriter<'a> {
    fn check_reserved(&mut self, name: &str, span: u32) {
        if name.starts_with("ibxm_") {
            self.bag.error(
                "IBX1025",
                span,
                format!("Identifier `{name}` uses compiler-reserved module prefix `ibxm_`"),
                "The `ibxm_` prefix is reserved for ESM-scoped module isolation (`LLP 0020.010 §4.1`).",
                format!("Rename `{name}` so it does not start with `ibxm_`."),
            );
        }
    }

    fn is_local_val(&self, name: &str) -> bool {
        self.val_scopes.iter().rev().any(|s| s.contains(name))
    }

    fn is_local_ty(&self, name: &str) -> bool {
        self.ty_scopes.iter().rev().any(|s| s.contains(name))
    }

    fn resolve_val_rewrite(&mut self, name: &str, span: u32) -> Option<String> {
        self.check_reserved(name, span);
        if self.is_local_val(name) {
            return None;
        }
        if let Some(mangled) = self.imported_values.get(name) {
            return (mangled != name).then(|| mangled.clone());
        }
        if self.own_top_values.contains(name) {
            if !self.prefix.is_empty() {
                return Some(format!("{}{name}", self.prefix));
            }
            return None;
        }
        if self.other_module_values.contains(name) {
            self.bag.error(
                "IBX1024",
                span,
                format!("Identifier `{name}` is defined in another module and was not imported"),
                "Ibex TS enforces strict ESM module scoping (`LLP 0020.010 §4.1`); symbols from other modules must be explicitly imported.",
                format!("Add `import {{ {name} }} from \"...\";` at the top of this file."),
            );
        }
        None
    }

    fn resolve_ty_rewrite(&mut self, name: &str, span: u32) -> Option<String> {
        self.check_reserved(name, span);
        if self.is_local_ty(name) {
            return None;
        }
        if let Some(mangled) = self.imported_types.get(name) {
            return (mangled != name).then(|| mangled.clone());
        }
        if self.own_top_types.contains(name) {
            if !self.prefix.is_empty() {
                return Some(format!("{}{name}", self.prefix));
            }
            return None;
        }
        if self.other_module_types.contains(name) {
            self.bag.error(
                "IBX1024",
                span,
                format!("Type `{name}` is defined in another module and was not imported"),
                "Ibex TS enforces strict ESM module scoping (`LLP 0020.010 §4.1`); types from other modules must be explicitly imported.",
                format!("Add `import type {{ {name} }} from \"...\";` at the top of this file."),
            );
        }
        None
    }

    fn push_binding_pattern(&mut self, pat: &BindingPattern<'_>, record_scope: bool) {
        if let Some(id) = pat.get_binding_identifier() {
            let name = id.name.as_str();
            self.check_reserved(name, id.span.start);
            if record_scope
                && let Some(top) = self.val_scopes.last_mut()
            {
                top.insert(name.to_owned());
            }
        }
    }

    fn push_type_params(&mut self, tp: Option<&oxc_allocator::Box<'_, TSTypeParameterDeclaration<'_>>>) {
        let mut set = HashSet::default();
        if let Some(tp) = tp {
            for p in &tp.params {
                let name = p.name.name.as_str();
                self.check_reserved(name, p.span.start);
                set.insert(name.to_owned());
            }
        }
        self.ty_scopes.push(set);
        if let Some(tp) = tp {
            for p in &tp.params {
                if let Some(c) = &p.constraint {
                    self.visit_ts_type(c);
                }
                if let Some(d) = &p.default {
                    self.visit_ts_type(d);
                }
            }
        }
    }

    fn visit_top_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::ImportDeclaration(_) => {}
            Statement::ExportDeclaration(exp) => self.visit_top_decl(&exp.declaration),
            Statement::FunctionDeclaration(f) => self.visit_top_fn(f),
            Statement::VariableDeclaration(v) => self.visit_top_var(v),
            Statement::TSTypeAliasDeclaration(t) => self.visit_top_type_alias(t),
            Statement::TSInterfaceDeclaration(i) => self.visit_top_interface(i),
            other => self.visit_stmt(other),
        }
    }

    fn visit_top_decl(&mut self, decl: &Declaration<'_>) {
        match decl {
            Declaration::FunctionDeclaration(f) => self.visit_top_fn(f),
            Declaration::VariableDeclaration(v) => self.visit_top_var(v),
            Declaration::TSTypeAliasDeclaration(t) => self.visit_top_type_alias(t),
            Declaration::TSInterfaceDeclaration(i) => self.visit_top_interface(i),
            _ => {}
        }
    }

    fn visit_top_interface(&mut self, iface: &TSInterfaceDeclaration<'_>) {
        let name = iface.id.name.as_str();
        self.check_reserved(name, iface.id.span.start);
        if !self.prefix.is_empty() {
            self.edits.push((
                iface.id.span.start as usize,
                iface.id.span.end as usize,
                format!("{}{name}", self.prefix),
            ));
        }
        self.push_type_params(iface.type_parameters.as_ref());
        for m in &iface.body.body {
            if let TSSignature::TSPropertySignature(p) = m
                && let Some(ann) = &p.type_annotation
            {
                self.visit_ts_type(&ann.type_annotation);
            }
        }
        self.ty_scopes.pop();
    }

    fn visit_top_fn(&mut self, f: &Function<'_>) {
        if let Some(id) = &f.id {
            let name = id.name.as_str();
            self.check_reserved(name, id.span.start);
            if !self.prefix.is_empty() {
                self.edits.push((
                    id.span.start as usize,
                    id.span.end as usize,
                    format!("{}{name}", self.prefix),
                ));
            }
        }
        self.visit_fn_sig_and_body(f);
    }

    fn visit_top_var(&mut self, v: &VariableDeclaration<'_>) {
        for d in &v.declarations {
            if let Some(id) = d.id.get_binding_identifier() {
                let name = id.name.as_str();
                self.check_reserved(name, id.span.start);
                if !self.prefix.is_empty() {
                    self.edits.push((
                        id.span.start as usize,
                        id.span.end as usize,
                        format!("{}{name}", self.prefix),
                    ));
                }
            }
            if let Some(ann) = &d.type_annotation {
                self.visit_ts_type(&ann.type_annotation);
            }
            if let Some(init) = &d.init {
                self.visit_expr(init);
            }
        }
    }

    fn visit_top_type_alias(&mut self, t: &TSTypeAliasDeclaration<'_>) {
        let name = t.id.name.as_str();
        self.check_reserved(name, t.id.span.start);
        if !self.prefix.is_empty() {
            self.edits.push((
                t.id.span.start as usize,
                t.id.span.end as usize,
                format!("{}{name}", self.prefix),
            ));
        }
        self.push_type_params(t.type_parameters.as_ref());
        self.visit_ts_type(&t.type_annotation);
        self.ty_scopes.pop();
    }

    fn visit_fn_sig_and_body(&mut self, f: &Function<'_>) {
        self.push_type_params(f.type_parameters.as_ref());
        self.val_scopes.push(HashSet::default());
        for p in &f.params.items {
            self.push_binding_pattern(&p.pattern, true);
            if let Some(ann) = &p.type_annotation {
                self.visit_ts_type(&ann.type_annotation);
            }
        }
        if let Some(rt) = &f.return_type {
            self.visit_ts_type(&rt.type_annotation);
        }
        if let Some(body) = &f.body {
            self.visit_block_stmts(&body.statements);
        }
        self.val_scopes.pop();
        self.ty_scopes.pop();
    }

    fn visit_block_stmts(&mut self, stmts: &[Statement<'_>]) {
        self.val_scopes.push(HashSet::default());
        // Pre-hoist local function declarations inside blocks.
        for s in stmts {
            if let Statement::FunctionDeclaration(f) = s
                && let Some(id) = &f.id
            {
                let name = id.name.as_str();
                self.check_reserved(name, id.span.start);
                if let Some(top) = self.val_scopes.last_mut() {
                    top.insert(name.to_owned());
                }
            }
        }
        for s in stmts {
            self.visit_stmt(s);
        }
        self.val_scopes.pop();
    }

    fn visit_stmt(&mut self, stmt: &Statement<'_>) {
        match stmt {
            Statement::BlockStatement(b) => self.visit_block_stmts(&b.body),
            Statement::VariableDeclaration(v) => {
                for d in &v.declarations {
                    if let Some(ann) = &d.type_annotation {
                        self.visit_ts_type(&ann.type_annotation);
                    }
                    if let Some(init) = &d.init {
                        self.visit_expr(init);
                    }
                    self.push_binding_pattern(&d.id, true);
                }
            }
            Statement::FunctionDeclaration(f) => self.visit_fn_sig_and_body(f),
            Statement::ExpressionStatement(e) => self.visit_expr(&e.expression),
            Statement::ReturnStatement(r) => {
                if let Some(a) = &r.argument {
                    self.visit_expr(a);
                }
            }
            Statement::IfStatement(i) => {
                self.visit_expr(&i.test);
                self.visit_stmt(&i.consequent);
                if let Some(alt) = &i.alternate {
                    self.visit_stmt(alt);
                }
            }
            Statement::WhileStatement(w) => {
                self.visit_expr(&w.test);
                self.visit_stmt(&w.body);
            }
            Statement::DoWhileStatement(w) => {
                self.visit_stmt(&w.body);
                self.visit_expr(&w.test);
            }
            Statement::ForStatement(f) => {
                self.val_scopes.push(HashSet::default());
                if let Some(init) = &f.init {
                    match init {
                        ForStatementInit::VariableDeclaration(v) => {
                            for d in &v.declarations {
                                if let Some(ann) = &d.type_annotation {
                                    self.visit_ts_type(&ann.type_annotation);
                                }
                                if let Some(ei) = &d.init {
                                    self.visit_expr(ei);
                                }
                                self.push_binding_pattern(&d.id, true);
                            }
                        }
                        other => {
                            if let Some(e) = other.as_expression() {
                                self.visit_expr(e);
                            }
                        }
                    }
                }
                if let Some(t) = &f.test {
                    self.visit_expr(t);
                }
                if let Some(u) = &f.update {
                    self.visit_expr(u);
                }
                self.visit_stmt(&f.body);
                self.val_scopes.pop();
            }
            Statement::SwitchStatement(sw) => {
                self.visit_expr(&sw.discriminant);
                self.val_scopes.push(HashSet::default());
                for c in &sw.cases {
                    if let Some(t) = &c.test {
                        self.visit_expr(t);
                    }
                    for cs in &c.consequent {
                        self.visit_stmt(cs);
                    }
                }
                self.val_scopes.pop();
            }
            Statement::ThrowStatement(t) => self.visit_expr(&t.argument),
            Statement::LabeledStatement(l) => self.visit_stmt(&l.body),
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &Expression<'_>) {
        match expr {
            Expression::Identifier(id) => {
                if let Some(repl) = self.resolve_val_rewrite(id.name.as_str(), id.span.start) {
                    self.edits.push((id.span.start as usize, id.span.end as usize, repl));
                }
            }
            Expression::CallExpression(c) => {
                // Handle `forall(qvar, lo, hi, body)` / `exists(qvar, lo, hi, body)` bound variables
                // and `ensures(result ...)` implicit `result` binding cleanly.
                if let Expression::Identifier(callee_id) = &c.callee {
                    let cname = callee_id.name.as_str();
                    if matches!(cname, "forall" | "exists")
                        && c.arguments.len() == 4
                        && let Some(Expression::Identifier(qvar)) = c.arguments[0].as_expression()
                    {
                        let qname = qvar.name.as_str();
                        self.check_reserved(qname, qvar.span.start);
                        if let Some(lo) = c.arguments[1].as_expression() {
                            self.visit_expr(lo);
                        }
                        if let Some(hi) = c.arguments[2].as_expression() {
                            self.visit_expr(hi);
                        }
                        let mut qset = HashSet::default();
                        qset.insert(qname.to_owned());
                        self.val_scopes.push(qset);
                        if let Some(body) = c.arguments[3].as_expression() {
                            self.visit_expr(body);
                        }
                        self.val_scopes.pop();
                        return;
                    }
                    if cname == "ensures" {
                        let mut eset = HashSet::default();
                        eset.insert("result".to_owned());
                        self.val_scopes.push(eset);
                        for a in &c.arguments {
                            if let Some(ae) = a.as_expression() {
                                self.visit_expr(ae);
                            }
                        }
                        self.val_scopes.pop();
                        return;
                    }
                }
                self.visit_expr(&c.callee);
                if let Some(ta) = &c.type_arguments {
                    for p in &ta.params {
                        self.visit_ts_type(p);
                    }
                }
                for a in &c.arguments {
                    if let Some(ae) = a.as_expression() {
                        self.visit_expr(ae);
                    }
                }
            }
            Expression::NewExpression(n) => {
                self.visit_expr(&n.callee);
                if let Some(ta) = &n.type_arguments {
                    for p in &ta.params {
                        self.visit_ts_type(p);
                    }
                }
                for a in &n.arguments {
                    if let Some(ae) = a.as_expression() {
                        self.visit_expr(ae);
                    }
                }
            }
            Expression::StaticMemberExpression(m) => self.visit_expr(&m.object),
            Expression::ComputedMemberExpression(m) => {
                self.visit_expr(&m.object);
                self.visit_expr(&m.expression);
            }
            Expression::BinaryExpression(b) => {
                self.visit_expr(&b.left);
                self.visit_expr(&b.right);
            }
            Expression::LogicalExpression(l) => {
                self.visit_expr(&l.left);
                self.visit_expr(&l.right);
            }
            Expression::UnaryExpression(u) => self.visit_expr(&u.argument),
            Expression::UpdateExpression(u) => self.visit_simple_target(&u.argument),
            Expression::AssignmentExpression(a) => {
                self.visit_assign_target(&a.left);
                self.visit_expr(&a.right);
            }
            Expression::ConditionalExpression(c) => {
                self.visit_expr(&c.test);
                self.visit_expr(&c.consequent);
                self.visit_expr(&c.alternate);
            }
            Expression::ParenthesizedExpression(p) => self.visit_expr(&p.expression),
            Expression::SequenceExpression(s) => {
                for e in &s.expressions {
                    self.visit_expr(e);
                }
            }
            Expression::ArrayExpression(arr) => {
                for el in &arr.elements {
                    if let Some(e) = el.as_expression() {
                        self.visit_expr(e);
                    }
                }
            }
            Expression::ObjectExpression(obj) => {
                for p in &obj.properties {
                    if let ObjectPropertyKind::ObjectProperty(prop) = p {
                        if prop.computed
                            && let Some(ke) = prop.key.as_expression()
                        {
                            self.visit_expr(ke);
                        }
                        if prop.shorthand
                            && let Expression::Identifier(id) = &prop.value
                        {
                            let orig = id.name.as_str();
                            if let Some(repl) = self.resolve_val_rewrite(orig, id.span.start) {
                                self.edits.push((
                                    prop.span.start as usize,
                                    prop.span.end as usize,
                                    format!("{orig}: {repl}"),
                                ));
                            }
                        } else {
                            self.visit_expr(&prop.value);
                        }
                    }
                }
            }
            Expression::ArrowFunctionExpression(arr) => {
                self.push_type_params(arr.type_parameters.as_ref());
                self.val_scopes.push(HashSet::default());
                for p in &arr.params.items {
                    self.push_binding_pattern(&p.pattern, true);
                    if let Some(ann) = &p.type_annotation {
                        self.visit_ts_type(&ann.type_annotation);
                    }
                }
                if let Some(rt) = &arr.return_type {
                    self.visit_ts_type(&rt.type_annotation);
                }
                match &arr.body {
                    ArrowFunctionBody::FunctionBody(fb) => {
                        for st in &fb.statements {
                            self.visit_stmt(st);
                        }
                    }
                    expr_body => self.visit_expr(expr_body.to_expression()),
                }
                self.val_scopes.pop();
                self.ty_scopes.pop();
            }
            Expression::FunctionExpression(f) => self.visit_fn_sig_and_body(f),
            Expression::YieldExpression(y) => {
                if let Some(arg) = &y.argument {
                    self.visit_expr(arg);
                }
            }
            Expression::TSAsExpression(e) => {
                self.visit_expr(&e.expression);
                self.visit_ts_type(&e.type_annotation);
            }
            Expression::TSSatisfiesExpression(e) => {
                self.visit_expr(&e.expression);
                self.visit_ts_type(&e.type_annotation);
            }
            Expression::TSTypeAssertion(e) => {
                self.visit_ts_type(&e.type_annotation);
                self.visit_expr(&e.expression);
            }
            Expression::TSNonNullExpression(e) => self.visit_expr(&e.expression),
            Expression::TSInstantiationExpression(e) => {
                self.visit_expr(&e.expression);
                for p in &e.type_arguments.params {
                    self.visit_ts_type(p);
                }
            }
            _ => {}
        }
    }

    fn visit_simple_target(&mut self, t: &SimpleAssignmentTarget<'_>) {
        match t {
            SimpleAssignmentTarget::AssignmentTargetIdentifier(id) => {
                if let Some(repl) = self.resolve_val_rewrite(id.name.as_str(), id.span.start) {
                    self.edits.push((id.span.start as usize, id.span.end as usize, repl));
                }
            }
            SimpleAssignmentTarget::StaticMemberExpression(m) => self.visit_expr(&m.object),
            SimpleAssignmentTarget::ComputedMemberExpression(m) => {
                self.visit_expr(&m.object);
                self.visit_expr(&m.expression);
            }
            SimpleAssignmentTarget::TSAsExpression(e) => self.visit_expr(&e.expression),
            SimpleAssignmentTarget::TSSatisfiesExpression(e) => self.visit_expr(&e.expression),
            SimpleAssignmentTarget::TSNonNullExpression(e) => self.visit_expr(&e.expression),
            _ => {}
        }
    }

    fn visit_assign_target(&mut self, t: &AssignmentTarget<'_>) {
        if let Some(st) = t.as_simple_assignment_target() {
            self.visit_simple_target(st);
        }
    }

    fn visit_ts_type(&mut self, ty: &TSType<'_>) {
        match ty {
            TSType::TSTypeReference(r) => {
                if let TSTypeName::IdentifierReference(id) = &r.type_name
                    && let Some(repl) = self.resolve_ty_rewrite(id.name.as_str(), id.span.start)
                {
                    self.edits.push((id.span.start as usize, id.span.end as usize, repl));
                }
                if let Some(ta) = &r.type_arguments {
                    for p in &ta.params {
                        self.visit_ts_type(p);
                    }
                }
            }
            TSType::TSTypeQuery(q) => {
                if let TSTypeQueryExprName::IdentifierReference(id) = &q.expr_name
                    && let Some(repl) = self.resolve_val_rewrite(id.name.as_str(), id.span.start)
                {
                    self.edits.push((id.span.start as usize, id.span.end as usize, repl));
                } else if let TSTypeQueryExprName::QualifiedName(qn) = &q.expr_name {
                    let mut root = &qn.left;
                    while let TSTypeName::QualifiedName(inner) = root {
                        root = &inner.left;
                    }
                    if let TSTypeName::IdentifierReference(id) = root
                        && let Some(repl) = self.resolve_val_rewrite(id.name.as_str(), id.span.start)
                    {
                        self.edits.push((id.span.start as usize, id.span.end as usize, repl));
                    }
                }
            }
            TSType::TSUnionType(u) => {
                for t in &u.types {
                    self.visit_ts_type(t);
                }
            }
            TSType::TSIntersectionType(i) => {
                for t in &i.types {
                    self.visit_ts_type(t);
                }
            }
            TSType::TSParenthesizedType(p) => self.visit_ts_type(&p.type_annotation),
            TSType::TSArrayType(a) => self.visit_ts_type(&a.element_type),
            TSType::TSTupleType(t) => {
                for el in &t.element_types {
                    if let Some(ty) = el.as_ts_type() {
                        self.visit_ts_type(ty);
                    }
                }
            }
            TSType::TSTypeOperatorType(op) => self.visit_ts_type(&op.type_annotation),
            TSType::TSIndexedAccessType(ia) => {
                self.visit_ts_type(&ia.object_type);
                self.visit_ts_type(&ia.index_type);
            }
            TSType::TSFunctionType(ft) => {
                self.push_type_params(ft.type_parameters.as_ref());
                for p in &ft.params.items {
                    if let Some(ann) = &p.type_annotation {
                        self.visit_ts_type(&ann.type_annotation);
                    }
                }
                self.visit_ts_type(&ft.return_type.type_annotation);
                self.ty_scopes.pop();
            }
            TSType::TSTypeLiteral(lit) => {
                for m in &lit.members {
                    if let TSSignature::TSPropertySignature(p) = m
                        && let Some(ann) = &p.type_annotation
                    {
                        self.visit_ts_type(&ann.type_annotation);
                    }
                }
            }
            _ => {}
        }
    }
}
