import FormalConjectures.Paper.ReedOmegaDeltaChi

/-!
# ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture: split on whether χ ≤ ω

H1 is the case χ(G) ≤ ω(G) (e.g. perfect graphs), which follows from ω ≤ Δ + 1.
H2 is the open case ω(G) < χ(G).
-/

-- Credit: @dogaozden

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2

/-- The case χ ≤ ω. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.chromaticNumber ≤ G.ecliqueNum →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

/-- The open case ω < χ. -/
def H2 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), G.ecliqueNum < G.chromaticNumber →
    2 * G.chromaticNumber ≤ G.ecliqueNum + G.emaxDegree + 2

theorem main : H1 → H2 → type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture := by
  intro h1 h2 V G
  rcases le_or_gt G.chromaticNumber G.ecliqueNum with h | h
  · exact h1 G h
  · exact h2 G h

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2
