import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Fibres of the line map (`R1.H1.R3.H2.R1.H2.R1.H3.R2`)

`H1` is a pigeonhole lemma: if every fibre of a map `f` on a finite set `W` has at most three
points, then `W.card ≤ 3 * (W.image f).card`.

`H2` is the step `R1.H1.R3.H2.R1.H2.R1.H3` with the pigeonhole bound `W'.card ≤ 3 * P1.card` for the pencil `P1` of lines through `q1` as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- A map whose fibres have at most three points has at least a third as many values. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (f : ℝ² → AffineSubspace ℝ ℝ²),
    (∀ L ∈ W.image f, (W.filter (fun p => f p = L)).card ≤ 3) →
    W.card ≤ 3 * (W.image f).card

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W'.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W', (p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) ∧
          (p 1 ≠ q1 1 ∧ p 1 ≠ q2 1 ∧ p 1 ≠ q3 1) ∧
          (p 0 - p 1 ≠ q1 0 - q1 1 ∧ p 0 - p 1 ≠ q2 0 - q2 1 ∧ p 0 - p 1 ≠ q3 0 - q3 1)) →
        (∀ p ∈ W', p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W'.image (fun p => line[ℝ, q1, p])
        let P2 := W'.image (fun p => line[ℝ, q2, p])
        let P3 := W'.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W'.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        W'.card ≤ 3 * P1.card →
        (∀ L ∈ P2, (W'.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W'.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W'.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1.H3
  intro η hη
  obtain ⟨d, c, hc, N, hN⟩ := h2 η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W' hNS hW hNC hden q1 q2 q3 hq1 hq2 hq3 hnc hco hli hpe P1 P2 P3 hd12 hd23 hd31 hc1 hc2 hc3 hf1
  exact hN S W' hNS hW hNC hden q1 q2 q3 hq1 hq2 hq3 hnc hco hli hpe hd12 hd23 hd31 hc1 hc2 hc3 hf1
    (h1 W' (fun p => line[ℝ, q1, p]) hf1)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2
