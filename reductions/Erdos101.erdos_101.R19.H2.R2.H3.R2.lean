import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

namespace OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2

open EuclideanGeometry
open scoped Classical

/- Choose a projective line at infinity through p avoiding the other points of S.
Send p to the vertical point at infinity. Each rich spoke then leaves a column
of three points, while every selected transversal becomes a graph y = ax + b.
Its four points have distinct first coordinates. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²), p ∈ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ E : Finset (ℝ² × ℝ²), E ⊆ S ×ˢ S →
      (∀ e ∈ E, ¬ Collinear ℝ ({p, e.1, e.2} : Set ℝ²) ∧
        line[ℝ, p, e.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, e.1, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ T L : Finset (ℝ × ℝ), T.card + 1 = S.card ∧
        L.card = (E.image (fun e => line[ℝ, e.1, e.2])).card ∧
        (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) ∧
        (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4) ∧
        ∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
          2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
            (T.filter (fun r => r.1 = q.1)).card = 3)).card

/- In coordinates the incidence estimate concerns affine functions attaining
four prescribed set-valued samples, at least two in columns of size three. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ T L : Finset (ℝ × ℝ), M ≤ T.card →
    (∀ x : ℝ, (T.filter (fun q => q.1 = x)).card ≤ 3) →
    (∀ a b : ℝ, (T.filter (fun q => q.2 = a * q.1 + b)).card ≤ 4) →
    (∀ l ∈ L, (T.filter (fun q => q.2 = l.1 * q.1 + l.2)).card = 4 ∧
      2 ≤ (T.filter (fun q => q.2 = l.1 * q.1 + l.2 ∧
        (T.filter (fun r => r.1 = q.1)).card = 3)).card) →
    (L.card : ℝ) < δ * (T.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R2.H3 := by
  intro normalize sparse η hη
  obtain ⟨M, hM⟩ := sparse (η / 12) (by positivity)
  refine ⟨M + 1, ?_⟩
  intro S hS h5 V2 V3 h2 h3 p hp _ _ _ E hE good _ many
  have sub : E ⊆ S ×ˢ S := by
    intro e he
    obtain ⟨hy, hz⟩ := Finset.mem_product.mp (hE he)
    exact Finset.mem_product.mpr ⟨h2 hy, h3 hz⟩
  obtain ⟨T, L, size, count, cols, cap, hits⟩ := normalize S p hp h5 E sub good
  have few := hM T L (by omega) cols cap hits
  rw [← count] at many
  have smaller : (T.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast (show T.card ≤ S.card by omega)
  have bound : η / 12 * (T.card : ℝ) ^ 2 ≤ η / 12 * (S.card : ℝ) ^ 2 := by
    gcongr
  exact (few.not_ge (bound.trans many)).elim

end OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R2
