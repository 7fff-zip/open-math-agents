import Mathlib

/-!
# Realizing ultrametric spaces as weighted trees

Source: https://mathoverflow.net/questions/512043
Credit: @xor2k

Text source: the question text was taken from the catalogue copy of the post (the cached full page
was not available); the answers on the page were not available and were not checked.

The question (MathOverflow 512043) reads:
  Let $(X,\rho)$ be a compact ultrametric space. Does there exist a vertex set
  $$X^{\uparrow}:=\{\{x\}:\,x\in X\}\subseteq V\subseteq 2^X,$$ and a weighted tree
  $\mathcal{T}=(V,E,W)$ whose leaves are the singletons $X^{\uparrow}$ such that the shortest path
  metric $d_{\mathcal{T}}$ on $V$ is bi-Lipschitz equivalent to $\rho$; by which I mean: there exist
  some $0<L_-\le L_+<\infty$ such that for every $x,y\in X$ we have
  L_- rho(x,y) <= d_T({x},{y}) <= L_+ rho(x,y).
  (The post continues with a backup plan using maximal 1/n-nets X_n, where the statement
  becomes true, and a coarse version with an additive defect; that is not part of the target.)

What is stated: the positive claim as asked, for every compact ultrametric space.

Reading choices:
* A compact ultrametric space is a `MetricSpace` with `IsUltrametricDist` and `CompactSpace`;
  X ranges over `Type`. Finite X are included (for them the claim holds via the dendrogram); the
  backup plan with finite nets shows the asker has infinite compact spaces in mind.
* V is any set of subsets of X containing every singleton; the tree is a graph-theoretic tree
  (`SimpleGraph.IsTree`, connected and acyclic, possibly infinite) on V, as the notation
  T = (V,E,W) with V a set of subsets of X indicates (not an R-tree).
* Weights are positive reals on the edges (needed for the shortest path distance to be a metric
  on V, as the post says). The shortest path distance is the infimum, over all walks, of the sum
  of the edge weights along the walk.
* Leaf means a vertex with exactly one neighbour. Weakest reading: it is only required that
  every singleton is a leaf; the post also asks that there are no other leaves, which is left out
  (this only weakens the claim).
* Bi-Lipschitz exactly as in (1): constants 0 < L_- <= L_+, both inequalities for all x, y.

Disclosure: the answers on the page were not available.
-/

namespace OMA.S_mo_512043

/-- The total weight of a walk: the sum of the weights of the edges it traverses. -/
def walkWeight {V : Type*} {G : SimpleGraph V} (W : Sym2 V → ℝ) {u v : V} (p : G.Walk u v) : ℝ :=
  (p.darts.map fun d => W d.edge).sum

/-- The shortest path distance of a weighted graph. -/
noncomputable def pathDist {V : Type*} (G : SimpleGraph V) (W : Sym2 V → ℝ) (u v : V) : ℝ :=
  ⨅ p : G.Walk u v, walkWeight W p

/-- Every compact ultrametric space is bi-Lipschitz to the singleton leaves of a weighted tree
on a family of its subsets. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [IsUltrametricDist X] [CompactSpace X],
      ∃ (V : Set (Set X)) (hV : ∀ x : X, {x} ∈ V) (G : SimpleGraph V) (W : Sym2 V → ℝ),
        G.IsTree ∧ (∀ e ∈ G.edgeSet, 0 < W e) ∧
        (∀ x : X, ∃! w : V, G.Adj ⟨{x}, hV x⟩ w) ∧
        ∃ Lm Lp : ℝ, 0 < Lm ∧ Lm ≤ Lp ∧ ∀ x y : X,
          Lm * dist x y ≤ pathDist G W ⟨{x}, hV x⟩ ⟨{y}, hV y⟩ ∧
            pathDist G W ⟨{x}, hV x⟩ ⟨{y}, hV y⟩ ≤ Lp * dist x y := by
  sorry

end OMA.S_mo_512043
