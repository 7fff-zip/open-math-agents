import Mathlib

/-!
# Monochromatic cycles in edge colorings of complete graphs

Source: https://mathoverflow.net/questions/278401 (Finding a monochromatic cycle in clique).

Question 2 of the post: what is the minimum n such that in every r-coloring of the edges of
K_n there is a monochromatic cycle? The answer is n = 2r + 1: a color class without cycles is a
forest and so has at most n - 1 edges, while K_n has n(n - 1)/2 edges, and K_(2r) splits into r
Hamiltonian paths.

We formalize question 2 for every number of colors r >= 1. Question 1 (the two-color Ramsey
numbers of a fixed cycle C_m) is answered in the post by quoting the theorem of Faudree and
Schelp and is not formalized here. An r-coloring of the edges of K_n is a function on unordered
pairs of vertices (its values on the diagonal pairs play no role, since `fromEdgeSet` discards
loops); a monochromatic cycle is a cycle in the simple graph formed by the edges of one color.
-/

namespace OMA.S_mo_278401

/-- Every `r`-coloring of the edges of `K_n` has a monochromatic cycle. -/
def ForcesMonoCycle (r n : ℕ) : Prop :=
  ∀ col : Sym2 (Fin n) → Fin r, ∃ c : Fin r,
    ¬ (SimpleGraph.fromEdgeSet {e | col e = c}).IsAcyclic

/-- The least such `n` is `2 r + 1`. -/
theorem main : ∀ r : ℕ, 1 ≤ r → IsLeast {n : ℕ | ForcesMonoCycle r n} (2 * r + 1) := by sorry

end OMA.S_mo_278401
