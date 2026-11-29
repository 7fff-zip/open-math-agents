import Mathlib

/-!
# Tree-chromatic number versus Hadwiger number

Source: https://mathoverflow.net/questions/232009
Credit: Sudharsan Rajendiran

For a finite simple graph `G`, a tree-decomposition is a tree `T` with bags `W(t) ⊆ V(G)` covering
all vertices and all edges, such that `W(t_1) ∩ W(t_2) ⊆ W(t)` whenever `t` lies on the path from
`t_1` to `t_2`. Its chromatic number is the maximum of `χ(G[W(t)])`, and the tree-chromatic number
`Υ(G)` is the least chromatic number of a tree-decomposition. The Hadwiger number `η(G)` is the
largest `t` such that `K_t` is a minor of `G`. The question asks whether `Υ(G) ≤ η(G)` for all finite
graphs `G`; we state the affirmative answer.

Conventions: `K_t` is a minor of `G` iff there are `t` pairwise disjoint vertex sets (branch sets),
each inducing a connected subgraph, with an edge between any two of them. `Υ(G) ≤ η(G)` is stated
as: for every `t` such that `K_(t+1)` is not a minor of `G` (in particular `t = η(G)`), `G` has a
tree-decomposition all of whose bags induce subgraphs of chromatic number at most `t`. The tree is a
`SimpleGraph` on a finite type `ι : Type` satisfying `IsTree`; the path condition uses the unique
path `p : T.Path t1 t2`.
-/

namespace OMA.S_mo_232009

/-- `K_t` is a minor of `G`. -/
def HasCliqueMinor {V : Type} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V, (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v

/-- `W` is a tree-decomposition of `G` over the tree `T`. -/
def IsTreeDecomp {V ι : Type} (G : SimpleGraph V) (T : SimpleGraph ι) (W : ι → Set V) : Prop :=
  T.IsTree ∧ (∀ v, ∃ i, v ∈ W i) ∧ (∀ u v, G.Adj u v → ∃ i, u ∈ W i ∧ v ∈ W i) ∧
    ∀ (t1 t2 t : ι) (p : T.Path t1 t2), t ∈ p.1.support → W t1 ∩ W t2 ⊆ W t

theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ), ¬ HasCliqueMinor G (t + 1) →
      ∃ (ι : Type) (_ : Fintype ι) (T : SimpleGraph ι) (W : ι → Set V),
        IsTreeDecomp G T W ∧ ∀ i, (G.induce (W i)).chromaticNumber ≤ t := by
  sorry

end OMA.S_mo_232009
