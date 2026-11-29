import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2
import Mathlib

/-!
# Axis-Parallel Line Elimination for Focal-Triangle Three-Web Non-Focal Lines (`R3`)

In any finite planar set `S` and family `A0` of four-point lines in `S`, distinct vertical lines
are pairwise disjoint on `S` and distinct horizontal lines are pairwise disjoint on `S`, so at
most `|S| / 4` lines in `A0` are vertical and at most `|S| / 4` are horizontal. Deleting both
axis-parallel classes produces a subfamily `A' ⊆ A0` of strictly oblique four-point lines with
`4 * |A0| ≤ 4 * |A'| + 2 * |S|`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Deleting all vertical and horizontal lines from a family `A0` of four-point lines of `S`
removes at most `|S| / 2` lines (`4 * |A0| ≤ 4 * |A'| + 2 * |S|`). -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A0 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A0, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ A' ⊆ A0, 4 * A0.card ≤ 4 * A'.card + 2 * S.card ∧
      ∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1

/-- Bounded-degree algebraic curve capture on a focal-triangle three-web equipped with a dense
family `A'` of strictly oblique non-focal four-point lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
        W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
        ∀ A' : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A', q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          (η * (S.card : ℝ) - 3) * (W.card : ℝ) - 2 * (S.card : ℝ) ≤ 4 * (A'.card : ℝ) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2.H4 := by
  intro haxis hcore η hη
  obtain ⟨d, c, hc, N, hN⟩ := hcore η hη
  refine ⟨d, c, hc, N, fun S W hN' hWS hcap hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars => ?_⟩
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A0 hA0 hA0card t ht
  obtain ⟨A', hA'sub, hA'card, hobl⟩ := haxis S A0 (fun L hL => (hA0 L hL).2.2.2)
  have hA'cardR : 4 * (A0.card : ℝ) ≤ 4 * (A'.card : ℝ) + 2 * (S.card : ℝ) := by
    exact_mod_cast hA'card
  refine hN S W hN' hWS hcap hW q1 q2 q3 hq1 hq2 hq3 hnc hweb hstars
    hd12 hd23 hd31 hP1 hP2 hP3 hu1 hu2 hu3 hp12 hp23 hp31 A' ?_ (by linarith) t ht
  intro L hL
  obtain ⟨hq1L, hq2L, hq3L, h4L⟩ := hA0 L (hA'sub hL)
  exact ⟨hq1L, hq2L, hq3L, h4L, hobl L hL⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R3
