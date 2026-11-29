import Mathlib

/-!
# Misere play of the contiguous-removal Nim variant

Source: https://mathoverflow.net/questions/222059 (Misere nim variant).

There are finitely many lists of objects. A move chooses a list and removes any positive number
of consecutive elements from it; removing from the middle splits the list into two lists. In the
misere version the player who removes the last element loses. The question asks for a name and a
strategy. The answer identifies the game as the octal game 0.777... and says that misere play is
exactly as in misere Nim: play normal-play Nim (nim-sum of the list lengths) until the move would
leave only lists of size at most one, and then leave the opponent an odd number of singletons.

We formalize that strategy as the exact description of the misere losing positions. A position is
the list of the lengths of the lists (a length 0 is an empty list and plays no role). A move
replaces a length a by two lengths b and c with b + c < a (the parts left and right of the removed
nonempty block). The player to move loses under optimal misere play exactly when either all lists
have length at most one and the number of singletons is odd, or some list has length at least two
and the nim-sum (bitwise xor) of all lengths is zero.
-/

namespace OMA.S_mo_222059

/-- One move: a list of length `a` loses a nonempty block of consecutive elements, leaving
pieces of lengths `b` and `c` with `b + c < a`. -/
def Move (p q : List ℕ) : Prop :=
  ∃ l₁ l₂ : List ℕ, ∃ a b c : ℕ, b + c < a ∧ p = l₁ ++ a :: l₂ ∧ q = l₁ ++ b :: c :: l₂

mutual
/-- Misere play: the player to move wins. Either there is no move (the opponent removed the
last element and so lost), or some move leads to a position lost for the opponent. -/
inductive MisereWin : List ℕ → Prop
  | terminal (p : List ℕ) : (∀ q, ¬ Move p q) → MisereWin p
  | move (p q : List ℕ) : Move p q → MisereLoss q → MisereWin p

/-- Misere play: the player to move loses. There is a move, and every move leads to a
position won for the opponent. -/
inductive MisereLoss : List ℕ → Prop
  | intro (p : List ℕ) : (∃ q, Move p q) → (∀ q, Move p q → MisereWin q) → MisereLoss p
end

/-- The misere losing positions are exactly those of misere Nim. -/
theorem main : ∀ p : List ℕ, MisereLoss p ↔
    (((∀ h ∈ p, h ≤ 1) ∧ Odd (p.count 1)) ∨
      ((∃ h ∈ p, 2 ≤ h) ∧ p.foldr (· ^^^ ·) 0 = 0)) := by sorry

end OMA.S_mo_222059
