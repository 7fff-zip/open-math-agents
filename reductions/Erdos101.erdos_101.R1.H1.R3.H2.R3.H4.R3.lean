import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3
import Mathlib

/-!
# Axis-Parallel Star Pruning for Regularized Four-Web Curve Capture (`R3`)

Through any point `p ∈ ℝ²` there is at most one vertical line and at most one horizontal line.
Consequently, removing all vertical and horizontal lines from a star `A` of four-point lines
passing through `p` removes at most `2` lines, reducing the star condition in
`OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H4` to stars of strictly oblique four-point lines.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Any finite star `A` of four-point lines through `p` contains a subfamily `A' ⊆ A` of
strictly oblique (neither vertical nor horizontal) lines with `A.card ≤ A'.card + 2`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (p : ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ A' ⊆ A, A.card ≤ A'.card + 2 ∧
      ∀ L ∈ A', ∀ a ∈ S, ∀ b ∈ S, a ∈ L → b ∈ L → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1

/-- Bounded-degree algebraic curve capture on a regularized four-web `(q1, q2, q3, q4)` equipped
with strictly oblique four-point line stars of size `≥ η * |S| - 2`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W4 : Finset ℝ², N ≤ S.card → W4 ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W4.card →
      ∀ q1 q2 q3 q4 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → q4 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        q4 ≠ q1 → q4 ≠ q2 → q4 ≠ q3 → q4 ∉ W4 →
        (∀ p ∈ W4, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q4, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W4, ∃ A' : Finset (AffineSubspace ℝ ℝ²), η * S.card - 2 ≤ A'.card ∧
          ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ a ∈ S, ∀ b ∈ S, a ∈ L → b ∈ L → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3.H4 := by
  intro hstar hcore η hη
  obtain ⟨d, c, hc, N, hN⟩ := hcore η hη
  refine ⟨d, c, hc, N, fun S W4 hN' hWS hcap hW q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 h4W hweb hstars => ?_⟩
  dsimp only
  intro hray hlo hhi
  refine hN S W4 hN' hWS hcap hW q1 q2 q3 q4 hq1 hq2 hq3 hq4 hnc h41 h42 h43 h4W hweb ?_ hray hlo hhi
  intro p hp
  obtain ⟨A, hAcard, hAprop⟩ := hstars p hp
  obtain ⟨A', hA'sub, hA'card, hobl⟩ := hstar S p A hAprop
  have hA'cardR : (A.card : ℝ) ≤ (A'.card : ℝ) + 2 := by exact_mod_cast hA'card
  refine ⟨A', by linarith, fun L hL => ?_⟩
  obtain ⟨hpL, h4L⟩ := hAprop L (hA'sub hL)
  exact ⟨hpL, h4L, hobl L hL⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R3
