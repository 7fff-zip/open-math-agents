import Mathlib

/-!
# A game based on the subtractive Euclidean algorithm

Source: https://mathoverflow.net/questions/401753
Credit: Sudharsan Rajendiran

Positions are finite nonempty multisets of positive integers. A move picks two elements `a >= b`
of the multiset (two distinct occurrences) and replaces `a` by `a - b` if `a > b`, or removes one of
the two equal elements if `a = b`. The player who cannot move (the multiset is a singleton) loses.
The question asks: is there an infinite set `S` of positive integers such that the second player
has a winning strategy on every nonempty finite subset of `S`? (The asker found that all nonempty
subsets of `{1, 2, 4, 8, 16, 32}` are second-player wins, but `{1, 2, 8, 16, 64}` is a first-player
win.) We state the affirmative answer.

Conventions: positions are `Multiset ℕ`; a move requires `b > 0`, so every move strictly decreases
the sum of the multiset and the game is finite. Second-player wins (P-positions) are described by
a set `L` of positions with `p ∈ L ↔ ∀ q, Move p q → q ∉ L`; since the move relation is well-founded,
exactly one such set exists, and it is the set of positions from which the player to move loses.
A finite subset `T` of `S` is the position `T.val`.
-/

namespace OMA.S_mo_401753

/-- One move: pick two occurrences `a >= b > 0` in `p`; replace `a` by `a - b` if `a > b`, or delete
one copy of `a` if `a = b`. -/
def Move (p q : Multiset ℕ) : Prop :=
  ∃ a b : ℕ, a ::ₘ b ::ₘ 0 ≤ p ∧ 0 < b ∧ b ≤ a ∧
    q = (if a = b then p.erase a else (a - b) ::ₘ p.erase a)

/-- `L` is the set of P-positions: a position is in `L` iff no move leads into `L`. -/
def IsPSet (L : Set (Multiset ℕ)) : Prop :=
  ∀ p : Multiset ℕ, p ∈ L ↔ ∀ q : Multiset ℕ, Move p q → q ∉ L

theorem main :
    ∃ S : Set ℕ, S.Infinite ∧ (∀ x ∈ S, 0 < x) ∧
      ∀ L : Set (Multiset ℕ), IsPSet L →
        ∀ T : Finset ℕ, T.Nonempty → (T : Set ℕ) ⊆ S → T.val ∈ L := by
  sorry

end OMA.S_mo_401753
