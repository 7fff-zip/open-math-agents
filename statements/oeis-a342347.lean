import Mathlib

/-!
# OEIS A342347: palindromic multiples containing all previous digits

Source: https://oeis.org/A342347
Credit: @max-otc

a(1) = 7, and a(n) is the smallest palindromic nontrivial multiple of a(n-1) (a multiple strictly larger than a(n-1)) whose decimal digits include all decimal digits of a(n-1).
Conjecture (Max Alekseyev): for all n ≥ 6, a(n) = 196930692 * R_{2^(n-3)}, where R_k = (10^k - 1)/9 is the k-th repunit (A002275).
Conventions: offset 1; a 0 is a dummy value 0 and is never used by the recursion or the claim.
-/

namespace OMA.S_oeis_a342347

/-- Smallest palindromic multiple `m > p` of `p` whose digits include all digits of `p`. -/
noncomputable def next (p : ℕ) : ℕ :=
  sInf {m : ℕ | p ∣ m ∧ p < m ∧ (Nat.digits 10 m).reverse = Nat.digits 10 m ∧
    (Nat.digits 10 p).toFinset ⊆ (Nat.digits 10 m).toFinset}

/-- The sequence A342347 with offset 1 (`a 0 = 0` is a placeholder). -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 7
  | (n + 2) => next (a (n + 1))

theorem main : ∀ n : ℕ, 6 ≤ n → a n = 196930692 * ((10 ^ (2 ^ (n - 3)) - 1) / 9) := by
  sorry

end OMA.S_oeis_a342347
