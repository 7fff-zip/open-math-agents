import Mathlib

/-!
# A perfect-matching obstruction for edge-transitive hypergraphs

Source: https://mathoverflow.net/questions/141142
Credit: @marcusbuffett

The question asks for results on perfect matchings in edge-transitive
uniform hypergraphs. For every k ≥ 3, this gives a connected,
vertex-transitive and edge-transitive k-uniform hypergraph on 2k
vertices without a perfect matching.

The vertices are the residues modulo 2k, and the edges are the
translates of {0, 1, ..., k−2, k}. Translations act transitively on
both vertices and edges. Every two vertices lie in a common edge
and every two edges meet. Thus even divisibility of the number of
vertices by k, together with both transitivity properties, is
insufficient for a perfect matching.
-/

namespace OMA.S_mo_141142

def pattern (k : ℕ) : Finset (ZMod (2 * k)) :=
  insert (k : ZMod (2 * k)) ((Finset.range (k - 1)).image fun i : ℕ => (i : ZMod (2 * k)))

def edge (k : ℕ) (a : ZMod (2 * k)) : Finset (ZMod (2 * k)) :=
  (pattern k).image fun x => a + x

theorem main : ∀ k : ℕ, 3 ≤ k →
    (∀ a : ZMod (2 * k), (edge k a).card = k) ∧
    (∀ a b : ZMod (2 * k), edge k (a + b) = (edge k a).image (fun x => b + x)) ∧
    (∀ u v : ZMod (2 * k), ∃ a, u ∈ edge k a ∧ v ∈ edge k a) ∧
    (∀ a b : ZMod (2 * k), ∃ v, v ∈ edge k a ∧ v ∈ edge k b) ∧
    ¬ ∃ M : Finset (ZMod (2 * k)),
      (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint (edge k a) (edge k b)) ∧
      (∀ v : ZMod (2 * k), ∃ a ∈ M, v ∈ edge k a) := by
  sorry

end OMA.S_mo_141142
