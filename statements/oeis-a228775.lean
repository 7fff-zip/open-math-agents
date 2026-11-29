import Mathlib

/-!
# OEIS A228775: Cramér-type bound for a(n)

Source: https://oeis.org/A228775

Credit: @max-otc

Claim: for n ≥ 2, a(n) ≤ (log (n * a(n)))^2, where a(n) is the maximal k ≥ 1 such that
nextprime(j*n) ≤ (j+1)*n for all j = 1..k (offset 1).
Conventions: nextprime(m) is the least prime > m, so nextprime(j*n) ≤ (j+1)*n iff there is a prime
in (j*n, (j+1)*n]. a(n) is defined as (least j ≥ 1 with no prime in (j*n, (j+1)*n]) - 1.
Not stated here: the remark that this essentially corresponds to Cramér's conjecture.
-/

namespace OMA.S_oeis_a228775

/-- a(n): one less than the least j ≥ 1 with no prime in (j*n, (j+1)*n]. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {j : ℕ | 1 ≤ j ∧ ¬ ∃ p : ℕ, p.Prime ∧ j * n < p ∧ p ≤ (j + 1) * n} - 1

theorem main : ∀ n : ℕ, 2 ≤ n → (a n : ℝ) ≤ (Real.log ((n : ℝ) * (a n : ℝ))) ^ 2 := by
  sorry

end OMA.S_oeis_a228775
