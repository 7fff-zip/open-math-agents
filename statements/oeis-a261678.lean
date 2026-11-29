import Mathlib

/-!
# A261678: Even numbers that are not sums of two binary palindromes

Source: https://oeis.org/A261678
Credit: @Aryan-Poonacha

A006995 includes zero and allows repeated summands. The conjecture
in A261680 says that every nonnegative integer is a sum of four
binary palindromes.
-/

namespace OMA.S_oeis_a261678

def pal (n : ℕ) : Prop := (Nat.digits 2 n).Palindrome

def two (n : ℕ) : Prop := ∃ a b, pal a ∧ pal b ∧ n = a + b

def three (n : ℕ) : Prop := ∃ a b c, pal a ∧ pal b ∧ pal c ∧ n = a + b + c

def four (n : ℕ) : Prop := ∃ a b c d, pal a ∧ pal b ∧ pal c ∧ pal d ∧ n = a + b + c + d

theorem main :
    {n : ℕ | Even n ∧ ¬ two n} ⊆ {n | ¬ three n} ∧
    ((∀ n, Odd n → three n) → {n : ℕ | Even n ∧ ¬ two n} = {n | ¬ three n}) ∧
    ((∀ n, Odd n → three n) ↔ ∀ n, four n) := by
  sorry

end OMA.S_oeis_a261678
