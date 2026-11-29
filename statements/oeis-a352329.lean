import Mathlib

/-!
# Squares with permutation-of-digits decimal expansions

Source: https://oeis.org/A352329
Credit: @stoyanov-x

OEIS A030299 lists the numbers whose decimal digits form a permutation of
`1, 2, ..., k` for some `k`. OEIS A352329 lists the squares in that sequence
and conjectures that there are infinitely many.
-/

namespace OMA.S_oeis_a352329

/-- Decimal digits from most significant to least significant. -/
def decimalDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- The decimal expansion is a permutation of the digits `1, 2, ..., k`. -/
def IsPermutationNumber (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    (decimalDigits n).Perm (List.ofFn fun i : Fin k => i.val + 1)

/-- **OEIS A352329 conjecture.** Infinitely many permutation-of-digits numbers
are perfect squares. -/
theorem main :
    Set.Infinite {n : ℕ | IsPermutationNumber n ∧ IsSquare n} := by
  sorry

end OMA.S_oeis_a352329
