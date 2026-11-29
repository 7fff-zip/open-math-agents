import Mathlib

/-!
# Numbers that remain prime after inserting a three anywhere

Source: https://oeis.org/A158594
Credit: @stoyanov-x

OEIS A158594 lists the positive integers for which inserting the digit `3` at
the beginning, at the end, or between any two digits always produces a prime.
The source conjectures that there are infinitely many such integers and that
infinitely many of them are prime.
-/

namespace OMA.S_oeis_a158594

/-- Decimal digits from most significant to least significant. -/
def decimalDigits (n : ℕ) : List ℕ :=
  (Nat.digits 10 n).reverse

/-- Interpret a most-significant-first decimal digit list as a natural number. -/
def ofDecimalDigits (ds : List ℕ) : ℕ :=
  Nat.ofDigits 10 ds.reverse

/-- Insert `3` at position `k` in a digit list. -/
def insertThreeAt (ds : List ℕ) (k : ℕ) : List ℕ :=
  ds.take k ++ [3] ++ ds.drop k

/-- `n` yields a prime after insertion of `3` at every possible position. -/
def isTerm (n : ℕ) : Prop :=
  0 < n ∧
    ∀ k : ℕ, k ≤ (decimalDigits n).length →
      (ofDecimalDigits (insertThreeAt (decimalDigits n) k)).Prime

/-- **OEIS A158594 conjectures.** The sequence is infinite, and infinitely
many of its terms are prime. -/
theorem main :
    Set.Infinite {n : ℕ | isTerm n} ∧
      Set.Infinite {n : ℕ | isTerm n ∧ n.Prime} := by
  sorry

end OMA.S_oeis_a158594
