import Mathlib

/-!
# Matchings avoided by an involutive automorphism of a regular bipartite graph

Source: https://mathoverflow.net/questions/97618
Credit: @t1c1

Let `G = (X, Y, E)` be an `r`-regular bipartite graph with `|X| = |Y|`, and let `φ` be an
automorphism of `G` with `φ(X) = Y` and `φ ∘ φ = id`; `ψ` is the map induced by `φ` on edges. The
question asks whether `G` has a matching `M` with `ψ(M) ∩ M = ∅`. In the comments the asker adds
that `r ≥ 3` and that `M` is a perfect matching. This file states that such an `M` always exists.
The follow-up (how many such matchings cover the edges) is not stated here.

Conventions: the bipartition is given by finite sets `X`, `Y` that are disjoint and cover the
vertices, with every edge joining `X` to `Y`; `ψ(e)` is `Sym2.map φ e`.
-/

namespace OMA.S_mo_97618

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) (r : ℕ), 3 ≤ r → G.IsRegularOfDegree r →
    Disjoint X Y → X ∪ Y = Finset.univ → (∀ u v, G.Adj u v → (u ∈ X ↔ v ∈ Y)) →
    X.card = Y.card → ∀ φ : G ≃g G, X.image φ = Y → (∀ v, φ (φ v) = v) →
      ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ M.edgeSet, Sym2.map φ e ∉ M.edgeSet := by
  sorry

end OMA.S_mo_97618
