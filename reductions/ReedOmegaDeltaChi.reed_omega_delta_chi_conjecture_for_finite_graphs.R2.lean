import FormalConjectures.Paper.ReedOmegaDeltaChi

/-!
# Reed's ω, Δ, χ conjecture (finite graphs): split off the graphs with χ ≤ ω

Every graph has ω ≤ Δ + 1 (a vertex of a maximum clique is adjacent to the other ω - 1 clique
vertices). So if χ ≤ ω, then 2χ ≤ 2ω ≤ ω + Δ + 1, which is Reed's bound. This covers in
particular all perfect graphs. H1 records this case; H2 is the open part, the graphs with
χ > ω.
-/

-- Credit: @dogaozden

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2

/-- Graphs whose chromatic number is at most their clique number. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.chromaticNumber ≤ G.cliqueNum →
    2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

/-- Graphs whose chromatic number exceeds their clique number. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.cliqueNum : ℕ∞) < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2

theorem main : H1 → H2 → type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture_for_finite_graphs := by
  intro h1 h2 V _ _ G _
  show 2 * G.chromaticNumber ≤ G.cliqueNum + G.maxDegree + 2
  rcases le_or_gt G.chromaticNumber G.cliqueNum with h | h
  · exact h1 G h
  · exact h2 G h

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_for_finite_graphs_R2
