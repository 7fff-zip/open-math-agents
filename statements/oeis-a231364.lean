import Mathlib

/-!
# OEIS A231364: numbers n such that antisigma(n) = antisigma(k) has a solution for distinct n and k

Source: https://oeis.org/A231364
Credit: @max-otc

Claim: with a(1), a(2), ... the increasing enumeration of the numbers n ≥ 1 for which some k ≥ 1, k ≠ n, has antisigma(k) = antisigma(n), the conjecture is a(9) = 29886159 and a(10) = 29886160.
Conventions: offset 1, so a(m) is `Nat.nth P (m - 1)`. antisigma(n) is the sum of the non-divisors of n in [1, n]. The sequence is taken in increasing order, although the listed data has 16119 before 16020.
Not stated here: the comment a(9) > 10^5 (it is implied by the stated values only if the sorted enumeration is meant).
-/

namespace OMA.S_oeis_a231364

/-- Antisigma(n): the sum of the numbers in [1, n] that do not divide n. -/
def antisigma (n : ℕ) : ℕ := ∑ i ∈ (Finset.Icc 1 n).filter (fun i => ¬ i ∣ n), i

/-- n ≥ 1 and some k ≥ 1 with k ≠ n has the same antisigma. -/
def P (n : ℕ) : Prop := 1 ≤ n ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≠ n ∧ antisigma k = antisigma n

theorem main : Nat.nth P 8 = 29886159 ∧ Nat.nth P 9 = 29886160 := by
  sorry

end OMA.S_oeis_a231364
