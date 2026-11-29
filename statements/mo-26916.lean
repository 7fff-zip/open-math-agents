import Mathlib

/-!
# Connectedness of the graph of four-square decompositions of a prime 7 mod 8

Source: https://mathoverflow.net/questions/26916
Credit: Sudharsan Rajendiran

A prime `p ≡ 7 (mod 8)` can be written in exactly `(p + 1)/2` ways as `p = a^2 + b^2 + c^2 + d^2`
with `(a, b, c, d)` an (ordered) quadruple of positive integers. Consider the graph whose vertices
are these decompositions, with an edge between two decompositions `(a, b, c, d)` and
`(a', b', c', d')` when the sets `{a, b, c, d}` and `{a', b', c', d'}` intersect. The question asks
whether this graph is always connected.

Conventions: a decomposition is `v : Fin 4 → ℕ` with all entries positive and `∑ i, v i ^ 2 = p`
(ordered quadruples, matching the count `(p + 1)/2`); two distinct decompositions `u, v` are
adjacent when `u i = v j` for some `i, j` (built with `SimpleGraph.fromRel`; the relation is
already symmetric). Connectedness is `SimpleGraph.Connected` (which also
requires the vertex type to be nonempty).
-/

namespace OMA.S_mo_26916

/-- The decompositions of `p` as an ordered sum of four squares of positive integers. -/
def Decomp (p : ℕ) : Type :=
  {v : Fin 4 → ℕ // (∀ i, 0 < v i) ∧ ∑ i, v i ^ 2 = p}

/-- Two distinct decompositions are adjacent when they share a value. -/
def graph (p : ℕ) : SimpleGraph (Decomp p) :=
  SimpleGraph.fromRel fun u v => ∃ i j : Fin 4, u.1 i = v.1 j

theorem main :
    ∀ p : ℕ, p.Prime → p % 8 = 7 → (graph p).Connected := by
  sorry

end OMA.S_mo_26916
