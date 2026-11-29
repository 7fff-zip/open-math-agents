import Mathlib

/-!
# MO 369510: arbitrarily large dimension-critical bipartite graphs of dimension 4

Source: https://mathoverflow.net/questions/369510
Credit: Sudharsan Rajendiran

For a finite simple graph `G`, `dim(G)` is the least `n` such that `G` can be drawn as a
unit-distance graph in `ℝ^n`. `G` is dimension-critical if `dim(G') < dim(G)` for every proper
subgraph `G'` of `G`. Every bipartite graph has `dim ≤ 4`. The question asks whether there exist
arbitrarily large bipartite graphs that are dimension-critical with `dim(G) = 4`; we state that
there do.

Conventions: a drawing of `G` in `ℝ^n` is an injective map `f : V → EuclideanSpace ℝ (Fin n)` with
`dist (f u) (f v) = 1` whenever `u, v` are adjacent (non-adjacent vertices may also be at
distance 1). `dim G` is the infimum of such `n`. A proper subgraph is a `G.Subgraph` different from
`⊤` (it may drop vertices and/or edges), viewed as a graph on its vertex set. Bipartite means
`G.Colorable 2`. Arbitrarily large means: for every `N` there is such a graph on `Fin n` with
`N ≤ n`.
-/

namespace OMA.S_mo_369510

/-- `G` can be drawn as a unit-distance graph in `ℝ^n`. -/
def Drawable {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ f : V → EuclideanSpace ℝ (Fin n), Function.Injective f ∧
    ∀ u v, G.Adj u v → dist (f u) (f v) = 1

/-- The unit-distance dimension of `G`. -/
noncomputable def udim {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | Drawable G n}

/-- `G` is dimension-critical: every proper subgraph has smaller dimension. -/
def DimCritical {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ H : G.Subgraph, H ≠ ⊤ → udim H.coe < udim G

theorem main :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      G.Colorable 2 ∧ DimCritical G ∧ udim G = 4 := by
  sorry

end OMA.S_mo_369510
