import Mathlib

/-!
# OEIS A201267: least term making the continued fraction of the harmonic-type sum have n elements

Source: https://oeis.org/A201267
Credit: Sudharsan Rajendiran

A201267: `a(1) = 1` and `a(n)` is the least integer such that the continued fraction for
`1/a(1) + 1/a(2) + ... + 1/a(n)` contains exactly `n` elements. The entry conjectures that
`limsup a(n) = infinity`, and more precisely that `log(a(n))/log(n)` is bounded and does not
converge to zero. We state these three claims as a conjunction (the open questions at the end of
the comment are not stated).

Conventions: the continued fraction of a positive rational `p/q` in lowest terms is the list of
Euclidean-algorithm quotients (the canonical expansion, as in Mathematica ContinuedFraction).
`st n` holds `(a(n+1), 1/a(1) + ... + 1/a(n+1))`; the least integer is taken over `k ≥ 1` (`k = 1`
never works for `n ≥ 2`, since adding an integer does not change the length). Offset 1, so `a 0` is
a placeholder. The definitions reproduce the first 30 listed terms (checked numerically). Bounded
means there is a constant `C` with `log a(n) ≤ C log n` for all `n ≥ 2`.
-/

namespace OMA.S_oeis_a201267

/-- The simple continued fraction of `a / b`: the Euclidean-algorithm quotients. -/
def cf (a : ℕ) : ℕ → List ℕ
  | 0 => []
  | b + 1 => (a / (b + 1)) :: cf (b + 1) (a % (b + 1))
termination_by b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos b)

/-- The continued fraction of a nonnegative rational `q` (in lowest terms). -/
def cfQ (q : ℚ) : List ℕ := cf q.num.natAbs q.den

/-- `st n = (a(n+1), 1/a(1) + ... + 1/a(n+1))`. -/
noncomputable def st : ℕ → ℕ × ℚ
  | 0 => (1, 1)
  | n + 1 =>
    let k := sInf {k : ℕ | 1 ≤ k ∧ (cfQ ((st n).2 + 1 / (k : ℚ))).length = n + 2}
    (k, (st n).2 + 1 / (k : ℚ))

/-- A201267(n) for `n ≥ 1` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (st (n - 1)).1

open Filter Topology in
theorem main :
    (∀ M : ℕ, ∃ n : ℕ, 1 ≤ n ∧ M < a n) ∧
    (∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → Real.log (a n : ℝ) ≤ C * Real.log (n : ℝ)) ∧
    ¬ Tendsto (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a201267
