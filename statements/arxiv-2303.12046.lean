import Mathlib

/-!
# Saturation number of G(n,p) for graphs with an edge outside every triangle

Source: https://arxiv.org/abs/2303.12046
Credit: @max-otc

Conjecture: for every graph F with at least one edge that lies in no triangle, and every constant p in (0,1), whp sat(G(n,p),F) = O(n).
Conventions: G(n,p) is on vertex set Fin n, with each graph G having probability p^e (1-p)^(C(n,2)-e) where e is its edge count. F is a graph on Fin k. F-free means F is not contained (as a not-necessarily-induced subgraph) in H. 'Whp O(n)' is formalized as: there is a constant C (which may depend on F and p) such that P(sat ≤ C n) tends to 1.
-/

namespace OMA.S_arxiv_2303_12046

open Classical in
/-- The saturation number of F in G: the minimum number of edges of an inclusion-maximal F-free subgraph of G. -/
noncomputable def sat {n k : ℕ} (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {m | ∃ H : SimpleGraph (Fin n), H ≤ G ∧ ¬ SimpleGraph.IsContained F H ∧
    (∀ H' : SimpleGraph (Fin n), H' ≤ G → H ≤ H' → ¬ SimpleGraph.IsContained F H' → H' = H) ∧
    H.edgeSet.ncard = m}

open Classical in
/-- Probability of an event S of graphs under the binomial random graph G(n,p). -/
noncomputable def prob (n : ℕ) (p : ℝ) (S : Set (SimpleGraph (Fin n))) : ℝ :=
  ∑ G : SimpleGraph (Fin n) with G ∈ S,
    p ^ G.edgeSet.ncard * (1 - p) ^ (n.choose 2 - G.edgeSet.ncard)

/-- Conjecture: if F has an edge in no triangle, then whp sat(G(n,p),F) = O(n) for constant p. -/
theorem main : ∀ (k : ℕ) (F : SimpleGraph (Fin k)),
    (∃ u v, F.Adj u v ∧ ∀ w, ¬ (F.Adj u w ∧ F.Adj v w)) →
    ∀ p : ℝ, 0 < p → p < 1 →
    ∃ C : ℕ, Filter.Tendsto
      (fun n : ℕ => prob n p {G | sat F G ≤ C * n}) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2303_12046
