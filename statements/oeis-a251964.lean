import Mathlib

/-!
# OEIS A251964: existence of k_1(p)

Source: https://oeis.org/A251964

Credit: @max-otc

Conjecture: for every prime p, k_1(p) exists, i.e. there is some k ≥ 1 such that the odd part of the decimal digit sum of p^k is divisible by 5.
Conventions: k ranges over k ≥ 1 (k = 0 gives 1, which is not divisible by 5, so this does not matter). The odd part of n is n / 2^(v_2 n).
Not stated here: the remark that if p is not in the sequence then s(p,k_1) ≥ 25 (a comment, not the conjecture).
-/

namespace OMA.S_oeis_a251964

/-- Odd part of a natural number: n divided by the largest power of 2 dividing it. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ (n.factorization 2)

/-- s(p,k): the odd part of the decimal digit sum of p^k. -/
def s (p k : ℕ) : ℕ := oddPart ((Nat.digits 10 (p ^ k)).sum)

theorem main : ∀ p : ℕ, p.Prime → ∃ k : ℕ, 1 ≤ k ∧ 5 ∣ s p k := by
  sorry

end OMA.S_oeis_a251964
