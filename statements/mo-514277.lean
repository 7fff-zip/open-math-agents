import Mathlib

/-!
# A vertex-critical graph whose Hadwiger number rises on adding any edge

Source: https://mathoverflow.net/questions/514277/vertex-and-minor-critical-graph.
The Hadwiger number is the greatest order of a clique minor. Such a minor
is represented by pairwise disjoint, nonempty connected branch sets,
with an edge between every two distinct branch sets.
-/

namespace OMA.S_mo_514277

def cliqueMinorOrders {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  {k | ∃ branch : Fin k → Finset (Fin n),
    (∀ i, (G.induce (branch i : Set (Fin n))).Connected) ∧
    ∀ i j, i ≠ j → Disjoint (branch i) (branch j) ∧
      ∃ x ∈ branch i, ∃ y ∈ branch j, G.Adj x y}

theorem main :
    ∃ (n h : ℕ) (G : SimpleGraph (Fin n)),
      (∃ u v, u ≠ v ∧ ¬ G.Adj u v) ∧
      (∀ v : Fin n,
        (G.induce {u : Fin n | u ≠ v}).chromaticNumber < G.chromaticNumber) ∧
      IsGreatest (cliqueMinorOrders G) h ∧
      ∀ u v, u ≠ v → ¬ G.Adj u v →
        ∃ h' ∈ cliqueMinorOrders (G ⊔ SimpleGraph.edge u v), h < h' := by
  sorry

end OMA.S_mo_514277
