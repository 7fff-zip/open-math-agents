import Mathlib

/-!
# Make n numbers equal using pairwise averages

Source: https://mathoverflow.net/questions/421671

We are given `n` rational numbers. In one move we pick two of them, `a` and `b` (at two
different positions), and replace both by `(a + b) / 2`. The question asks when it is possible
to make all `n` numbers equal in finitely many moves.

The comments on the question settle for which `n` this is possible for every starting tuple:
exactly when `n` is a power of `2`. For `n = 2^k` a divide and conquer scheme works, and when
`n` has an odd factor greater than `1`, the tuple `(0, ..., 0, 1)` cannot be equalized, since
all entries stay dyadic while the common value would have to be `1 / n`.

This is the statement formalized here: for `n > 0`, every `n`-tuple of rationals can be made
constant by such moves if and only if `n` is a power of `2`. Tuples are functions
`Fin n → ℚ`, and a move averages the entries at two different positions `i ≠ j`.
-/

namespace OMA.S_mo_421671

/-- One move: replace the entries at two different positions `i` and `j` by their average. -/
def Move {n : ℕ} (f g : Fin n → ℚ) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧
    g = Function.update (Function.update f i ((f i + f j) / 2)) j ((f i + f j) / 2)

/-- The tuple `f` can be made constant by finitely many moves. -/
def Solvable {n : ℕ} (f : Fin n → ℚ) : Prop :=
  ∃ g : Fin n → ℚ, Relation.ReflTransGen Move f g ∧ ∀ i j, g i = g j

theorem main : ∀ n : ℕ, 0 < n → ((∀ f : Fin n → ℚ, Solvable f) ↔ ∃ k : ℕ, n = 2 ^ k) := by
  sorry

end OMA.S_mo_421671
