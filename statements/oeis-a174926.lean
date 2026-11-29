import Mathlib

/-!
# Embedding squares among decimal square digits

Source: https://oeis.org/A174926
Credit: @stoyanov-x

For each `n`, the source asks for the smallest prime whose decimal expansion
contains the digits of `n^2` contiguously and whose remaining digits are all in
`{0, 1, 4, 9}`. It conjectures that such a prime exists for every `n`.
-/

namespace OMA.S_oeis_a174926

/-- The decimal digits of `n`, from most significant to least significant. -/
def decimalDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- A digit is a decimal square digit: one of `0`, `1`, `4`, or `9`. -/
def isSquareDigit (d : ℕ) : Prop :=
  d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 9

/-- `p` has the decimal expansion of `n^2` as a contiguous block, with every
digit outside that block a square digit. -/
def hasSquareEmbedding (p n : ℕ) : Prop :=
  ∃ pre suf : List ℕ,
    decimalDigits p = pre ++ decimalDigits (n ^ 2) ++ suf ∧
      (∀ d ∈ pre, isSquareDigit d) ∧
      (∀ d ∈ suf, isSquareDigit d)

/-- **OEIS A174926 conjecture.** For every nonnegative `n`, some prime has a
square embedding of `n`. -/
theorem main :
    ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧ hasSquareEmbedding p n := by
  sorry

end OMA.S_oeis_a174926
