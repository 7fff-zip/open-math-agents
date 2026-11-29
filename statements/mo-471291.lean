import Mathlib

/-!
# Approximate 5-colorings of the Kneser graph K(4k, k)

Source: https://mathoverflow.net/questions/471291
Credit: Sudharsan Rajendiran

`K(4k, k)` is the Kneser graph on the `k`-element subsets of a `4k`-element set, two subsets being
adjacent iff they are disjoint. The question asks: for every fixed `ε > 0`, if `k` is large
enough, can the vertices of `K(4k, k)` be colored with `5` colors so that at least a `1 - ε`
fraction of the edges join vertices of different colors? We state the affirmative answer.

Conventions:
- The ground set is `Fin (4 * k)` and the vertices are `{s : Finset (Fin (4 * k)) // s.card = k}`.
- Edges are counted as ordered pairs `(u, v)` of disjoint vertices; each edge is counted twice,
  so the fraction of monochromatic edges is unchanged. At least a `1 - ε` fraction of edges
  being bichromatic is the same as at most an `ε` fraction being monochromatic.
- The quantifier order is: for every `ε > 0` there is `K` such that for all `k ≥ K` a good
  coloring exists (`ε` is fixed before `k` is taken large).
-/

namespace OMA.S_mo_471291

/-- The vertices of `K(4k, k)`. -/
abbrev Vert (k : ℕ) := {s : Finset (Fin (4 * k)) // s.card = k}

/-- The edges of `K(4k, k)`, as ordered pairs of disjoint vertices. -/
def edges (k : ℕ) : Finset (Vert k × Vert k) :=
  Finset.univ.filter fun p => Disjoint p.1.1 p.2.1

/-- The edges of `K(4k, k)` whose endpoints get the same color under `c`. -/
def monoEdges (k : ℕ) (c : Vert k → Fin 5) : Finset (Vert k × Vert k) :=
  (edges k).filter fun p => c p.1 = c p.2

/-- For every `ε > 0` and all large `k`, some `5`-coloring of `K(4k, k)` leaves at most an
`ε` fraction of the edges monochromatic. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, ∃ c : Vert k → Fin 5,
    ((monoEdges k c).card : ℝ) ≤ ε * (edges k).card := by
  sorry

end OMA.S_mo_471291
