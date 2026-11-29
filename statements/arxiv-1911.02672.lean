import Mathlib

/-!
# Local list-coloring version of Reed's conjecture

Source: https://arxiv.org/abs/1911.02672
Credit: @max-otc

Claim: if G is a finite graph with list assignment L such that every vertex v has
|L(v)| ≥ ⌈(d(v) + 1 + ω(v)) / 2⌉, then G is L-colorable.
Here d(v) is the degree of v and ω(v) is the size of the largest clique containing v.
Conventions: finite simple graphs; colors are natural numbers; lists are finsets of ℕ.
Not stated here: the epsilon version and the other results of the paper.
-/

namespace OMA.S_arxiv_1911_02672

/-- Size of the largest clique containing the vertex `v`. -/
noncomputable def localOmega {V : Type} (G : SimpleGraph V) (v : V) : ℕ :=
  sSup {n | ∃ s : Finset V, v ∈ s ∧ G.IsClique (s : Set V) ∧ s.card = n}

theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : V → Finset ℕ),
    (∀ v, ⌈(((G.degree v + 1 + localOmega G v : ℕ) : ℚ) / 2)⌉₊ ≤ (L v).card) →
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  sorry

end OMA.S_arxiv_1911_02672
