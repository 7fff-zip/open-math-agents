import Mathlib

/-!
# Termination of the least-unused-prime digit walk

Source: https://oeis.org/A389926. Read each prime in base `b`, insert
or remove one digit, and choose the least prime that has never occurred.
The final index is zero-based, with the initial prime at index zero.
-/

namespace OMA.S_oeis_a389926

def DigitEdit (b x y : ℕ) : Prop :=
  ∃ (left right : List ℕ) (d : ℕ), d < b ∧
    ((Nat.digits b x = left ++ right ∧ y = Nat.ofDigits b (left ++ d :: right)) ∨
      (Nat.digits b x = left ++ d :: right ∧ y = Nat.ofDigits b (left ++ right)))

def available (b : ℕ) (a : ℕ → ℕ) (i : ℕ) : Set ℕ :=
  {y | y.Prime ∧ DigitEdit b (a i) y ∧ ∀ j ≤ i, y ≠ a j}

theorem main :
    ∀ b : ℕ, 2 ≤ b → ∃ (a : ℕ → ℕ) (last : ℕ), a 0 = 2 ∧
      (∀ i < last, IsLeast (available b a i) (a (i + 1))) ∧ available b a last = ∅ := by
  sorry

end OMA.S_oeis_a389926
