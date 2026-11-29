import Mathlib

/-!
# OEIS A258076: a Thue-Morse analogue of the EKG sequence

Source: https://oeis.org/A258076
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(0) = 1`, `a(1) = 2`; for `n ≥ 2`, `a(n)` is the smallest number not already used which shares
a factor with `a(n-1)` if `T(n-1) = T(n)`, and otherwise is relatively prime to `a(n-1)`, where
`T` is the Thue-Morse sequence A010060 (`1, 2, 4, 3, 5, 6, 8, 7, 14, 9, 12, …`).
The entry states two conjectures: the sequence is a permutation of the positive integers, and
the primes appear in the natural order. Both are stated here.

Conventions:
* `T(n)` (A010060) is the parity of the number of `1`s in the binary expansion of `n`, i.e.
  `(Nat.digits 2 n).sum % 2`.
* "Number" means positive integer; "shares a factor with `x`" means `¬ Nat.Coprime m x`, and
  "relatively prime" means `Nat.Coprime m x`.
* The sequence is `a : ℕ → ℕ` with offset 0, specified relationally; it is determined by
  recursion on `n`, granted that a candidate exists at every step, which the source takes for
  granted.
* "The primes appear in the natural order": if `a i` and `a j` are primes with `i < j`, then
  `a i < a j`.
-/

namespace OMA.S_oeis_a258076

/-- The Thue-Morse sequence A010060. -/
def thueMorse (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum % 2

/-- `a` satisfies the defining rule of A258076. -/
def IsA258076 (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsLeast {m : ℕ | 0 < m ∧ (∀ j < n, a j ≠ m) ∧
          (thueMorse (n - 1) = thueMorse n → ¬ Nat.Coprime m (a (n - 1))) ∧
          (thueMorse (n - 1) ≠ thueMorse n → Nat.Coprime m (a (n - 1)))} (a n)

/-- A258076 is a permutation of the positive integers, and its primes appear in increasing
order. -/
theorem main : ∀ a : ℕ → ℕ, IsA258076 a →
    (Function.Injective a ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ∧
      ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a258076
