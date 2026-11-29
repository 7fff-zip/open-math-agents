import Mathlib

/-!
# OEIS A209272: greedy continued fraction with squarefree convergents

Source: https://oeis.org/A209272
Credit: Sudharsan Rajendiran

A209272 (offset 1): `a(1) = 1` and, for `n ≥ 2`, `a(n)` is the least positive integer such that
both the numerator `p(n)` and the denominator `q(n)` of the `n`-th convergent `p(n)/q(n)` of the
continued fraction `[a(1), a(2), ..., a(n)]` are squarefree. Benoit Cloitre conjectured (Jan 2013):
Conjecture 1, the sequence is unbounded; Conjecture 2, `(a(1) a(2) ... a(n))^(1/n)` converges, to
`1.(7)...`, a limit different from Khintchine's constant. Since the digits given for the limit are
ambiguous, we state Conjecture 2 as: the geometric mean converges to some real `L` that is not
Khintchine's constant. Both conjectures are stated as a conjunction.

Conventions: convergents use the fundamental recurrences `p(k+1) = a(k+1) p(k) + p(k-1)`,
`q(k+1) = a(k+1) q(k) + q(k-1)` with `p(0) = 1, q(0) = 0` and `p(1) = a(1) = 1, q(1) = 1`.
`st m = (p(m+1), p(m), q(m+1), q(m))` is the state after `a(m+1)`; the next term is the least
`k ≥ 1` making `k p(m+1) + p(m)` and `k q(m+1) + q(m)` squarefree (as `sInf`). `a 0 = 0` is unused.
Khintchine's constant is `∏_{r ≥ 1} (1 + 1/(r(r+2)))^(log_2 r)`, written as the exponential of a
`tsum`.
-/

namespace OMA.S_oeis_a209272

/-- The least `k ≥ 1` such that `k P + P'` and `k Q + Q'` are both squarefree, for the state
`s = (P, P', Q, Q')`. -/
noncomputable def choice (s : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ Squarefree (k * s.1 + s.2.1) ∧ Squarefree (k * s.2.2.1 + s.2.2.2)}

/-- `st m = (p(m+1), p(m), q(m+1), q(m))`, the convergent data after the term `a(m+1)`. -/
noncomputable def st : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 1, 1, 0)
  | m + 1 =>
    let s := st m
    let k := choice s
    (k * s.1 + s.2.1, s.1, k * s.2.2.1 + s.2.2.2, s.2.2.1)

/-- A209272(n) for `n ≥ 1`: `a 1 = 1` and `a (m + 2)` is the greedy choice after `a(m+1)`. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => choice (st m)

/-- Khintchine's constant `∏_{r ≥ 1} (1 + 1/(r(r+2)))^(log_2 r)`. -/
noncomputable def khinchin : ℝ :=
  Real.exp (∑' k : ℕ, Real.logb 2 ((k : ℝ) + 1) * Real.log (1 + 1 / (((k : ℝ) + 1) * ((k : ℝ) + 3))))

theorem main :
    (∀ B : ℕ, ∃ n : ℕ, 1 ≤ n ∧ B < a n) ∧
      ∃ L : ℝ, L ≠ khinchin ∧
        Filter.Tendsto (fun n : ℕ => (∏ i ∈ Finset.Icc 1 n, (a i : ℝ)) ^ (1 / (n : ℝ)))
          Filter.atTop (nhds L) := by
  sorry

end OMA.S_oeis_a209272
