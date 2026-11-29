import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_2509_17502

noncomputable def inducedCycles {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {S : Finset (Fin n) //
    Nonempty ((G.induce (S : Set (Fin n))) ≃g SimpleGraph.cycleGraph k)}

noncomputable def maximumCycleCount (k m : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ G : SimpleGraph (Fin (2 * m)),
    G.edgeSet.ncard = m ∧ c = inducedCycles G k}

/-- Conjecture 1.8, the asymptotic maximum of induced cycles at a fixed edge count. -/
theorem main :
    ∀ k : ℕ, 5 ≤ k →
      Tendsto (fun m : ℕ =>
        (maximumCycleCount k m : ℝ) / (((m : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2)))
        atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2509_17502
