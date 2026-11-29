import Mathlib

/-!
# OEIS A371176: numbers k such that A000120(k) <= A001511(k)

Source: https://oeis.org/A371176
Credit: @max-otc

Claim: with a(n) the n-th term (offset 1), limsup_{n→∞} log(a(n))/log(n) = log 2 / log((1+√5)/2).
Conventions: A000120(k) is the binary digit sum, A001511(k) = v₂(k)+1, k ≥ 1. a(n) = Nat.nth P (n-1) for n ≥ 1.
The limsup is taken in ℝ, so the statement also asserts that the sequence of ratios is bounded above.
-/

namespace OMA.S_oeis_a371176

/-- k ≥ 1 and popcount(k) ≤ v₂(k) + 1 (A000120(k) ≤ A001511(k)). -/
abbrev P (k : ℕ) : Prop := 1 ≤ k ∧ (Nat.digits 2 k).sum ≤ padicValNat 2 k + 1

/-- The sequence a(n), offset 1: the n-th number satisfying P. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

theorem main : Filter.limsup (fun n : ℕ => Real.log (a n : ℝ) / Real.log (n : ℝ)) Filter.atTop
    = Real.log 2 / Real.log ((1 + Real.sqrt 5) / 2) := by
  sorry

end OMA.S_oeis_a371176
