import Mathlib

/-!
# OEIS A099155

A099155: Maximum length of a simple path with no chords in the n-dimensional hypercube,
also known as snake-in-the-box problem.

Source: https://oeis.org/A099155 (offset 0; data 0, 1, 2, 4, 7, 13, 26, 50, 98)

Comment: a(8) is conjectured to be 97 by Rajan and Shende.

Formalization:
* The n-dimensional hypercube `Q n` has vertex set `Fin n → Bool`; two vertices are adjacent
  when they differ in exactly one coordinate.
* A snake of length `l` in `Q n` is a path `p 0, p 1, ..., p l` of `l + 1` distinct vertices
  with no chords: two path vertices `p i`, `p j` are adjacent exactly when `i` and `j` are
  consecutive. Its length is its number of edges `l`.
* `a n` is the maximum length of a snake in `Q n` (the supremum of the set of lengths, which
  is nonempty and bounded since the vertices of a snake are distinct). The statement `main`
  is the conjecture of Rajan and Shende that `a 8 = 97`.
-/

namespace OMA.S_oeis_a099155

/-- Adjacency in the `n`-dimensional hypercube: the two vertices differ in exactly one
coordinate. -/
def QAdj (n : ℕ) (x y : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => x i ≠ y i).card = 1

/-- `p` is a snake (chordless path) of length `l` in the `n`-cube. -/
def IsSnake (n l : ℕ) (p : Fin (l + 1) → Fin n → Bool) : Prop :=
  Function.Injective p ∧
    ∀ i j : Fin (l + 1), QAdj n (p i) (p j) ↔ (i.val + 1 = j.val ∨ j.val + 1 = i.val)

/-- `a n`: the maximum length of a snake in the `n`-dimensional hypercube. -/
noncomputable def a (n : ℕ) : ℕ := sSup {l : ℕ | ∃ p : Fin (l + 1) → Fin n → Bool, IsSnake n l p}

/-- Rajan and Shende's conjecture: `a 8 = 97`. -/
theorem main : a 8 = 97 := by
  sorry

end OMA.S_oeis_a099155
