import Mathlib

/-!
# OEIS A342346: palindromic multiples containing the previous digits

Source: https://oeis.org/A342346
Credit: @max-otc

Claim (Max Alekseyev's conjecture): for all n ≥ 5, a(n) = 7568 * R_(2^(n-3)),
where R_k = (10^k - 1)/9 is the k-th repunit (A002275).
Conventions: offset 1, a(1) = 4. 'Nontrivial multiple' is read as a multiple different from
a(n-1) itself. 'Containing all decimal digits' means that the set of digits of a(n-1) is a
subset of the set of digits of a(n).
Not stated here: the remark a(9) ≤ 7568 * R_64 (a consequence of the conjecture) and the remark
about A370052 and A370053.
-/

namespace OMA.S_oeis_a342346

/-- Decimal palindrome test. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- Next term: smallest positive palindromic multiple of x other than x, containing all digits of x. -/
noncomputable def step (x : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ≠ x ∧ x ∣ m ∧ IsPal m ∧
    (Nat.digits 10 x).toFinset ⊆ (Nat.digits 10 m).toFinset}

/-- A342346 with offset 1: a 1 = 4. -/
noncomputable def a (n : ℕ) : ℕ := step^[n - 1] 4

theorem main : ∀ n : ℕ, 5 ≤ n → a n = 7568 * ((10 ^ (2 ^ (n - 3)) - 1) / 9) := by
  sorry

end OMA.S_oeis_a342346
