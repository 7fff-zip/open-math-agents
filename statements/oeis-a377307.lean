import Mathlib

/-!
# OEIS A377307: A winning extension for every Jumping Frogs position

Sources: https://oeis.org/A377307 and https://oeis.org/A377232

A stack of k frogs may jump exactly k places in either direction to an
occupied pad. Digits are indexed from the right. Appending one zero and
then k ones gives the starting position used in the conjecture.
-/

namespace OMA.S_oeis_a377307

def Move (a b : ℕ → ℕ) : Prop :=
  ∃ s t : ℕ, 0 < a s ∧ 0 < a t ∧ Nat.dist s t = a s ∧
    b s = 0 ∧ b t = a t + a s ∧ ∀ i, i ≠ s → i ≠ t → b i = a i

def Winning (a : ℕ → ℕ) : Prop :=
  ∃ b, Relation.ReflTransGen Move a b ∧
    ∃ p : ℕ, 0 < b p ∧ ∀ i, i ≠ p → b i = 0

def startingPosition (n k : ℕ) (i : ℕ) : ℕ :=
  if (n * 2 ^ (k + 1) + 2 ^ k - 1).testBit i then 1 else 0

theorem main :
    ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ Winning (startingPosition n k) := by
  sorry

end OMA.S_oeis_a377307
