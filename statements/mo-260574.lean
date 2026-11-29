import Mathlib

/-!
# MathOverflow 260574: a game building a graph of maximum degree 2

Source: https://mathoverflow.net/questions/260574
Credit: Sudharsan Rajendiran

Two players start from `n` vertices and no edges; on each turn a player joins two not yet joined
vertices by an edge, and it is forbidden to create a vertex of degree greater than `d`. The player
who has no legal move loses. For `d = 2` the asker hopes to prove that the second player wins for
`n = 4m + 1` vertices and the first player wins for `n = 4m + 2` vertices. We state this claim.

Conventions: a position is the finite set `E` of edges drawn so far, as a `Finset (Sym2 (Fin n))`.
A move adds a non-diagonal `e ∉ E` such that every vertex lies on at most `2` edges of
`insert e E`. `wins k E` means the player to move from `E` wins, computed with `k` moves of lookahead;
since every move adds an edge, a game from the empty position lasts fewer than `n * n` moves, so
`wins (n * n) ∅` is exactly the statement that the first player has a winning strategy.
-/

namespace OMA.S_mo_260574

/-- Every vertex lies on at most `2` edges of `E`. -/
def DegOK {n : ℕ} (E : Finset (Sym2 (Fin n))) : Prop :=
  ∀ v : Fin n, (E.filter fun e => v ∈ e).card ≤ 2

/-- The player to move from position `E` can force a win within `k` moves of lookahead. -/
def wins {n : ℕ} : ℕ → Finset (Sym2 (Fin n)) → Prop
  | 0, _ => False
  | k + 1, E => ∃ e : Sym2 (Fin n), ¬ e.IsDiag ∧ e ∉ E ∧ DegOK (insert e E) ∧ ¬ wins k (insert e E)

/-- The first player wins the game on `n` vertices with maximum degree `2`. -/
def FirstWins (n : ℕ) : Prop := wins (n * n) (∅ : Finset (Sym2 (Fin n)))

theorem main : ∀ m : ℕ, ¬ FirstWins (4 * m + 1) ∧ FirstWins (4 * m + 2) := by
  sorry

end OMA.S_mo_260574
