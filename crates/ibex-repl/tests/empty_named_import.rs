//! Regression tests for `20261206-repl-empty-named-import`:
//! - `import {} from "./setup.mjs"` preserves side-effect module execution
//! - `import "./setup.mjs"` preserves side-effect module execution
//! - `import { type Foo } from "./types.ts"` is still erased as type-only

use ibex_repl::{EvalOutcome, Repl, ReplConfig, SyntaxMode, TransformedInput, transform_repl_input};
use std::fs;

#[test]
fn empty_named_import_executes_side_effects_while_type_only_is_erased() {
    let TransformedInput::Program {
        source: empty_src,
        is_async: empty_async,
        ..
    } = transform_repl_input(r#"import {} from "./setup.mjs";"#, SyntaxMode::JavaScript).unwrap()
    else {
        panic!("expected Program for empty named import");
    };
    assert!(
        empty_async && empty_src.contains("__ibex_repl_import"),
        "empty named import must retain runtime import: {empty_src}"
    );

    let TransformedInput::Program {
        source: side_src,
        is_async: side_async,
        ..
    } = transform_repl_input(r#"import "./setup.mjs";"#, SyntaxMode::JavaScript).unwrap()
    else {
        panic!("expected Program for side-effect import");
    };
    assert!(
        side_async && side_src.contains("__ibex_repl_import"),
        "side-effect import must retain runtime import: {side_src}"
    );

    let type_only_ts =
        transform_repl_input(r#"import { type Foo } from "./types.ts";"#, SyntaxMode::TypeScript)
            .unwrap();
    match type_only_ts {
        TransformedInput::Empty => {}
        TransformedInput::Program { source, .. } => {
            assert!(
                !source.contains("__ibex_repl_import"),
                "type-only named import must still be erased: {source}"
            );
        }
    }

    let tmp = std::env::temp_dir().join(format!("ibex-repl-empty-imp-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    fs::create_dir_all(&tmp).unwrap();
    fs::write(tmp.join("setup1.mjs"), "globalThis.emptyNamedRan = 7;\n").unwrap();
    fs::write(tmp.join("setup2.mjs"), "globalThis.sideEffectRan = 9;\n").unwrap();

    let mut repl = Repl::new(ReplConfig {
        mode: SyntaxMode::JavaScript,
        cwd: tmp.clone(),
        color: false,
        ..ReplConfig::default()
    })
    .unwrap();
    match repl.eval(r#"import {} from "./setup1.mjs"; import "./setup2.mjs";"#) {
        EvalOutcome::Value { .. } => {}
        other => panic!("unexpected eval outcome: {other:?}"),
    }
    match repl.eval("`${globalThis.emptyNamedRan},${globalThis.sideEffectRan}`") {
        EvalOutcome::Value { formatted, .. } => assert_eq!(formatted, "'7,9'"),
        other => panic!("unexpected check outcome: {other:?}"),
    }

    let _ = fs::remove_dir_all(&tmp);
}
