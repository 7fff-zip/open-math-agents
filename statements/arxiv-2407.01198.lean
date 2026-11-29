import Mathlib

/-!
# Cycles of weight divisible by k (undirected, minimum degree k+1 conjecture)

Source: https://arxiv.org/abs/2407.01198
Credit: @max-otc

Conjecture: if A is a finite abelian group of order k and G is a finite undirected graph
with minimum degree at least k+1, with weights in A on vertices and edges, then G has a
cycle whose total weight (vertices plus edges) is the identity of A.
Conventions: the finite simple graph has vertex weights `V → A` and edge weights `Sym2 V → A`.
The cycle weight sums vertex weights over `support.tail` (each cycle vertex once) and edge
weights over `edges`. The statement is for all k ≥ 2, with A of order k.
Not stated here: the proved results (f(k) bounds, minimum degree 2k-1).
-/

namespace OMA.S_arxiv_2407_01198

/-- Weight of a walk: vertex weights over `support.tail` plus edge weights over `edges`. -/
def cycleWeight {V A : Type} [AddCommGroup A] (G : SimpleGraph V)
    (wv : V → A) (we : Sym2 V → A) {u : V} (c : G.Walk u u) : A :=
  (c.support.tail.map wv).sum + (c.edges.map we).sum

theorem main : ∀ (A : Type) [AddCommGroup A] [Fintype A] (V : Type) [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wv : V → A) (we : Sym2 V → A),
    2 ≤ Fintype.card A →
    Fintype.card A + 1 ≤ G.minDegree →
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ cycleWeight G wv we c = 0 := by
  sorry

end OMA.S_arxiv_2407_01198
