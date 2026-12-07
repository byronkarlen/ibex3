//! Zero-dependency pure-Rust Difference-Bound Matrix (DBM / Zone) abstract domain (`LLP 0020.005` Milestone 2).
//!
//! Represents conjunctions of difference constraints `x_i - x_j <= c` and interval bounds
//! `lo <= x_i <= hi` (encoded via zero anchor `V0 = 0`: `x_i - V0 <= hi`, `V0 - x_i <= -lo`)
//! using `i128` weights so `i32`, `u32`, and `i53` (`±(2^53 - 1)`) arithmetic never overflows the solver.

pub const I32_MIN_128: i128 = i32::MIN as i128;
pub const I32_MAX_128: i128 = i32::MAX as i128;
pub const U32_MAX_128: i128 = u32::MAX as i128;
pub const I53_MIN_128: i128 = -9_007_199_254_740_991;
pub const I53_MAX_128: i128 = 9_007_199_254_740_991;
pub const I64_MIN_128: i128 = i64::MIN as i128;
pub const I64_MAX_128: i128 = i64::MAX as i128;
pub const U64_MAX_128: i128 = u64::MAX as i128;

/// Maximum tracked integer + buffer-length variables per function (including zero anchor `0`).
pub const MAX_DBM_VARS: usize = 128;

/// Sentinel for `+∞` (unconstrained). Chosen with huge headroom below `i128::MAX / 4`.
pub(crate) const INF: i128 = 1i128 << 100;
/// Unbounded join sentinel for interprocedural summaries (`LLP 0020.016`); threshold gates use `±(SUMMARY_UNBOUNDED / 2)`.
pub(crate) const SUMMARY_UNBOUNDED: i128 = INF / 2;

/// Closed Difference-Bound Matrix over `n` variables (`0` is the constant zero anchor `V0`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dbm {
    n: usize,
    bottom: bool,
    /// Row-major `n * n` matrix where `m[i * n + j] = c` means `x_i - x_j <= c` (`>= INF` means `+∞`).
    m: Vec<i128>,
}

impl Dbm {
    pub fn top(n: usize) -> Self {
        let mut m = vec![INF; n * n];
        for i in 0..n {
            m[i * n + i] = 0;
        }
        Self {
            n,
            bottom: false,
            m,
        }
    }

    pub fn bottom(n: usize) -> Self {
        Self {
            n,
            bottom: true,
            m: Vec::new(),
        }
    }

    pub fn is_bottom(&self) -> bool {
        self.bottom
    }

    pub fn len(&self) -> usize {
        self.n
    }

    pub fn is_empty(&self) -> bool {
        self.n == 0
    }

    #[inline]
    pub fn get(&self, i: usize, j: usize) -> Option<i128> {
        if self.bottom {
            return None;
        }
        let v = self.m[i * self.n + j];
        (v < INF / 2).then_some(v)
    }

    #[inline]
    fn get_raw(&self, i: usize, j: usize) -> i128 {
        self.m[i * self.n + j]
    }

    #[inline]
    fn set_raw(&mut self, i: usize, j: usize, v: i128) {
        self.m[i * self.n + j] = v;
    }

    /// Lower and upper bounds `(lo, hi)` for variable `v` (`V0 = 0` gives `(Some(0), Some(0))`).
    pub fn bounds(&self, v: usize) -> (Option<i128>, Option<i128>) {
        if self.bottom {
            return (None, None);
        }
        let hi = self.get(v, 0);
        let lo = self.get(0, v).map(|c| -c);
        (lo, hi)
    }

    /// Upper bound on `x_a - x_b` (`Some(c)` means `x_a - x_b <= c`).
    pub fn diff_upper(&self, a: usize, b: usize) -> Option<i128> {
        if self.bottom {
            return None;
        }
        self.get(a, b)
    }

    /// Conjoin constraint `x_i - x_j <= c` and incrementally close via shortest paths.
    pub fn add_diff(&mut self, i: usize, j: usize, c: i128) {
        if self.bottom {
            return;
        }
        if i == j {
            if c < 0 {
                self.bottom = true;
                self.m.clear();
            }
            return;
        }
        let c = c.clamp(-(INF / 4), INF / 4);
        if c >= self.get_raw(i, j) {
            return;
        }
        // Check immediate negative cycle `x_j - x_i <= d` with `c + d < 0`.
        let rev = self.get_raw(j, i);
        if rev < INF / 2 && c + rev < 0 {
            self.bottom = true;
            self.m.clear();
            return;
        }
        self.set_raw(i, j, c);
        // Incremental closure for single-edge tightening (O(n^2)).
        let n = self.n;
        for a in 0..n {
            let dai = self.m[a * n + i];
            if dai >= INF / 2 {
                continue;
            }
            let dai_c = dai + c;
            for b in 0..n {
                let djb = self.m[j * n + b];
                if djb >= INF / 2 {
                    continue;
                }
                let cand = dai_c + djb;
                let idx = a * n + b;
                if cand < self.m[idx] {
                    self.m[idx] = cand;
                    if a == b && cand < 0 {
                        self.bottom = true;
                        self.m.clear();
                        return;
                    }
                }
            }
        }
    }

    /// Conjoin `x_v <= hi`.
    pub fn add_upper(&mut self, v: usize, hi: i128) {
        self.add_diff(v, 0, hi);
    }

    /// Conjoin `x_v >= lo` (i.e. `V0 - x_v <= -lo`).
    pub fn add_lower(&mut self, v: usize, lo: i128) {
        self.add_diff(0, v, -lo);
    }

    /// Conjoin `lo <= x_v <= hi`.
    pub fn add_range(&mut self, v: usize, lo: i128, hi: i128) {
        self.add_lower(v, lo);
        self.add_upper(v, hi);
    }

    /// Conjoin `x_a == x_b + c`.
    pub fn add_eq_offset(&mut self, a: usize, b: usize, c: i128) {
        self.add_diff(a, b, c);
        self.add_diff(b, a, -c);
    }

    /// Full Floyd–Warshall closure (used after bulk matrix transformations).
    pub fn close(&mut self) {
        if self.bottom {
            return;
        }
        let n = self.n;
        for k in 0..n {
            for i in 0..n {
                let dik = self.m[i * n + k];
                if dik >= INF / 2 {
                    continue;
                }
                for j in 0..n {
                    let dkj = self.m[k * n + j];
                    if dkj >= INF / 2 {
                        continue;
                    }
                    let cand = dik + dkj;
                    let idx = i * n + j;
                    if cand < self.m[idx] {
                        self.m[idx] = cand;
                    }
                }
                if self.m[i * n + i] < 0 {
                    self.bottom = true;
                    self.m.clear();
                    return;
                }
            }
        }
    }

    /// Forget all constraints involving variable `v` (projection / havoc), preserving all other relations
    /// because the DBM is kept closed!
    pub fn forget(&mut self, v: usize) {
        if self.bottom || v == 0 {
            return;
        }
        let n = self.n;
        for i in 0..n {
            if i != v {
                self.m[v * n + i] = INF;
                self.m[i * n + v] = INF;
            }
        }
        self.m[v * n + v] = 0;
    }

    /// Assign `x_dst = c` (constant).
    pub fn assign_const(&mut self, dst: usize, c: i128) {
        if self.bottom || dst == 0 {
            return;
        }
        self.forget(dst);
        self.add_range(dst, c, c);
    }

    /// Assign `x_dst = x_src + c` (handles `dst == src` cleanly in-place!).
    pub fn assign_var_plus_const(&mut self, dst: usize, src: usize, c: i128) {
        if self.bottom || dst == 0 {
            return;
        }
        if dst == src {
            if c == 0 {
                return;
            }
            let n = self.n;
            for i in 0..n {
                if i == dst {
                    continue;
                }
                let d_out = self.m[dst * n + i];
                if d_out < INF / 2 {
                    self.m[dst * n + i] = (d_out + c).clamp(-(INF / 4), INF / 4);
                }
                let d_in = self.m[i * n + dst];
                if d_in < INF / 2 {
                    self.m[i * n + dst] = (d_in - c).clamp(-(INF / 4), INF / 4);
                }
            }
            return;
        }
        self.forget(dst);
        self.add_eq_offset(dst, src, c);
    }

    /// Assign `x_dst` to an unknown value within optional `[lo, hi]`.
    pub fn assign_interval(&mut self, dst: usize, lo: Option<i128>, hi: Option<i128>) {
        if self.bottom || dst == 0 {
            return;
        }
        self.forget(dst);
        if let Some(l) = lo {
            self.add_lower(dst, l);
        }
        if let Some(h) = hi {
            self.add_upper(dst, h);
        }
    }

    /// Check partial-order inclusion `self ⊑ other` (every state allowed by `self` is allowed by `other`).
    /// For closed DBMs: `self ⊑ other` iff `self` is bottom OR `∀i,j: self[i,j] <= other[i,j]`.
    pub fn le(&self, other: &Self) -> bool {
        if self.bottom {
            return true;
        }
        if other.bottom {
            return false;
        }
        debug_assert_eq!(self.n, other.n);
        for k in 0..(self.n * self.n) {
            let o = other.m[k];
            if o >= INF / 2 {
                continue;
            }
            let s = self.m[k];
            if s >= INF / 2 || s > o {
                return false;
            }
        }
        true
    }

    /// Least upper bound (`self ⊔ other`), exact pointwise `max` on closed DBMs.
    pub fn join(&self, other: &Self) -> Self {
        if self.bottom {
            return other.clone();
        }
        if other.bottom {
            return self.clone();
        }
        debug_assert_eq!(self.n, other.n);
        let len = self.n * self.n;
        let mut m = Vec::with_capacity(len);
        for k in 0..len {
            let a = self.m[k];
            let b = other.m[k];
            m.push(if a >= INF / 2 || b >= INF / 2 {
                INF
            } else {
                a.max(b)
            });
        }
        Self {
            n: self.n,
            bottom: false,
            m,
        }
    }

    /// Meet (`self ⊓ other`), exact pointwise `min` followed by closure.
    pub fn meet(&self, other: &Self) -> Self {
        if self.bottom || other.bottom {
            return Self::bottom(self.n);
        }
        debug_assert_eq!(self.n, other.n);
        let len = self.n * self.n;
        let mut m = Vec::with_capacity(len);
        for k in 0..len {
            m.push(self.m[k].min(other.m[k]));
        }
        let mut res = Self {
            n: self.n,
            bottom: false,
            m,
        };
        res.close();
        res
    }

    /// Threshold widening `self ∇ next` ensuring rapid termination while preserving useful bounds
    /// like `0`, `1`, `INT32_MAX`, and small relational offsets (`-1`, `0`, `1`).
    pub fn widen(&self, next: &Self, thresholds: &[i128]) -> Self {
        if self.bottom {
            return next.clone();
        }
        if next.bottom {
            return self.clone();
        }
        debug_assert_eq!(self.n, next.n);
        let len = self.n * self.n;
        let mut m = Vec::with_capacity(len);
        for k in 0..len {
            let a = self.m[k];
            let b = next.m[k];
            if b >= INF / 2 {
                m.push(INF);
            } else if b <= a {
                m.push(a);
            } else {
                // Constraint relaxed (`b > a`): jump to smallest threshold `>= b`, else `+∞`.
                let lifted = thresholds.iter().copied().find(|&t| t >= b).unwrap_or(INF);
                m.push(lifted);
            }
        }
        // Miné (2006): do NOT re-close after widening so ascending chains always terminate!
        // Call `closed()` when querying/stepping, and `close_canonical()` once widening finishes.
        Self {
            n: self.n,
            bottom: false,
            m,
        }
    }

    /// Close this DBM in place into canonical shortest-path form.
    pub fn close_canonical(&mut self) {
        self.close();
    }

    /// Return a canonically closed copy of this DBM (without mutating the unclosed widening state).
    pub fn closed(&self) -> Self {
        let mut c = self.clone();
        c.close();
        c
    }

    /// Extract a concrete integer solution vector `v[0..n]` (`v[0] == 0`) from a consistent DBM
    /// via sequential canonical tightening (O(n^3), zero SMT!). Returns `None` if bottom.
    pub fn extract_vertex(&self) -> Option<Vec<i128>> {
        if self.bottom {
            return None;
        }
        let mut cur = self.clone();
        cur.close();
        if cur.bottom {
            return None;
        }
        let mut vals = vec![0i128; self.n];
        for (k, slot) in vals.iter_mut().enumerate().skip(1) {
            let (lo, hi) = cur.bounds(k);
            let pick = match (lo, hi) {
                (Some(l), Some(h)) => {
                    if l <= 0 && 0 <= h {
                        0
                    } else if l > 0 {
                        l
                    } else {
                        h
                    }
                }
                (Some(l), None) => l.max(0),
                (None, Some(h)) => h.min(0),
                (None, None) => 0,
            };
            cur.add_range(k, pick, pick);
            if cur.bottom {
                return None;
            }
            *slot = pick;
        }
        Some(vals)
    }

    /// Format non-trivial DBM invariants for `.cert.json` v2 witness ledger.
    pub fn format_invariants(&self, names: &[String]) -> Vec<String> {
        if self.bottom {
            return vec!["false (unreachable)".to_owned()];
        }
        let mut out = Vec::new();
        for (i, name) in names.iter().enumerate().take(self.n).skip(1) {
            let (lo, hi) = self.bounds(i);
            match (lo, hi) {
                (Some(l), Some(h)) if l == h => out.push(format!("{name} == {l}")),
                (Some(l), Some(h)) if l > I32_MIN_128 || h < I32_MAX_128 => {
                    out.push(format!("{l} <= {name} <= {h}"));
                }
                (Some(l), None) if l > I32_MIN_128 => out.push(format!("{name} >= {l}")),
                (None, Some(h)) if h < I32_MAX_128 => out.push(format!("{name} <= {h}")),
                _ => {}
            }
        }
        for i in 1..self.n {
            for j in 1..self.n {
                if i == j {
                    continue;
                }
                if let Some(c) = self.get(i, j)
                    && c.abs() <= 64
                {
                    // Skip difference constraint already implied solely by unary bounds.
                    let implied = match (self.get(i, 0), self.get(0, j)) {
                        (Some(hi_i), Some(neg_lo_j)) => hi_i + neg_lo_j <= c,
                        _ => false,
                    };
                    if !implied {
                        let ni = &names[i];
                        let nj = &names[j];
                        if c == 0 {
                            out.push(format!("{ni} <= {nj}"));
                        } else if c == -1 {
                            out.push(format!("{ni} < {nj}"));
                        } else if c > 0 {
                            out.push(format!("{ni} - {nj} <= {c}"));
                        } else {
                            out.push(format!("{ni} + {} <= {nj}", -c));
                        }
                    }
                }
            }
        }
        out.sort();
        out.dedup();
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dbm_closure_join_widen_and_negative_cycle() {
        // V0 = 0, found = 1, cap = 2, len = 3
        let mut d = Dbm::top(4);
        d.add_range(3, 0, I32_MAX_128); // 0 <= len <= INT_MAX
        d.add_lower(2, 1); // cap >= 1
        d.add_diff(2, 3, 0); // cap <= len
        d.add_range(1, 0, 0); // found == 0
        assert!(!d.is_bottom());
        // Transitivity: found <= cap - 1 and found <= len - 1
        assert_eq!(d.diff_upper(1, 2), Some(-1));
        assert_eq!(d.diff_upper(1, 3), Some(-1));

        // Contradiction detection (vacuity):
        let mut bad = d.clone();
        bad.add_upper(2, 0); // cap <= 0 contradicts cap >= 1
        assert!(bad.is_bottom());

        // Join preserves cap <= len and 0 <= found <= cap:
        let mut d2 = d.clone();
        d2.assign_var_plus_const(1, 1, 1); // found = 1
        let j = d.join(&d2);
        assert_eq!(j.bounds(1).0, Some(0));
        assert_eq!(j.diff_upper(1, 2), Some(0)); // found <= cap
        assert!(d.le(&j) && d2.le(&j));
    }
}
