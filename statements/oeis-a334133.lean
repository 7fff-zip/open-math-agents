import Mathlib

/-!
# A334133: odd terms and the order-of-2 condition

Source: https://oeis.org/A334133

Credit: @max-otc

Conjecture (Amiram Eldar): the odd k > 2 with gpf(2^m - 1) = gpf(m + 1), where m = A002326((k-1)/2), are exactly 3, 5, 9, 13, 15, 21, 35, 39, 45, 63, 65, 91, 105, 117, 195, 273, 315, 455, 585, 819, 1365, 4095.
Conventions: A002326((k-1)/2) is the multiplicative order of 2 mod k (not mod 2k+1 as the comment's wording says). The list and the A002326 index both fit mod k, e.g. k = 3 gives m = 2.
k > 2 is required, since k = 1 would satisfy the equation trivially.
The statement is the set equality: for odd k > 2 the condition holds iff k is in the list.
gpf n is the largest prime factor, via Finset.sup over primeFactors.
-/

namespace OMA.S_oeis_a334133

/-- Greatest prime factor (0 for n = 1). -/
def gpf (n : ℕ) : ℕ := n.primeFactors.sup id

/-- Multiplicative order of 2 modulo k. -/
noncomputable def m (k : ℕ) : ℕ := orderOf (2 : ZMod k)

theorem main : ∀ k : ℕ, (Odd k ∧ 2 < k ∧ gpf (2 ^ m k - 1) = gpf (m k + 1)) ↔
    k ∈ ({3, 5, 9, 13, 15, 21, 35, 39, 45, 63, 65, 91, 105, 117, 195, 273, 315, 455, 585, 819, 1365, 4095} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a334133
