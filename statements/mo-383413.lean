import Mathlib

/-!
# Transcendence of the sums of reciprocals of prime partial sums and partial products

Source: https://mathoverflow.net/questions/383413

Credit: @max-otc

Claim: with p_n the n-th prime (p_1 = 2), both c1 = sum over n ≥ 1 of 1/(p_1+...+p_n) and c2 = sum over n ≥ 1 of 1/(p_1*...*p_n) are transcendental over the rationals. The asker expects the answer to be yes.
Conventions: Nat.nth Nat.Prime i is the (i+1)-th prime, so the index n ≥ 1 of the source is shifted to n+1 with n ≥ 0 in the sums.
Not stated here: the fallback question about proving only that c1 and c2 are irrational, and the numerical estimate c1 ≈ 1.023476.
-/

namespace OMA.S_mo_383413

/-- The sum of the first `n` primes, p_1 + ... + p_n. -/
noncomputable def primeSum (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- The product of the first `n` primes, p_1 * ... * p_n. -/
noncomputable def primeProd (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- c1 = sum over n ≥ 1 of 1 / (p_1 + ... + p_n). -/
noncomputable def cOne : ℝ := ∑' n : ℕ, ((primeSum (n + 1) : ℕ) : ℝ)⁻¹

/-- c2 = sum over n ≥ 1 of 1 / (p_1 * ... * p_n). -/
noncomputable def cTwo : ℝ := ∑' n : ℕ, ((primeProd (n + 1) : ℕ) : ℝ)⁻¹

theorem main : Transcendental ℚ cOne ∧ Transcendental ℚ cTwo := by
  sorry

end OMA.S_mo_383413
