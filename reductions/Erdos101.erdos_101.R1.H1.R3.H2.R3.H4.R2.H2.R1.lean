import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H1.R3.H2.R3.H4.R2.H2.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H1.R3.H2.R3.H4.R2.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Pair counting: a family of four-point lines has at most `S.card * (S.card - 1) / 12` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1)

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * D.card ≤ S.card * (S.card - 1)) →
  ∀ η : ℝ, 0 < η → η < 1 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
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
        (∀ p ∈ W4, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P4 := W4.image (fun p => line[ℝ, q4, p])
        (∀ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card ≤ 3) →
        W4.card ≤ 3 * P4.card → 3 * P4.card ≤ S.card - 1 →
        2 * P4.card < W4.card →
        (∃ L ∈ P4, (W4.filter (fun p => line[ℝ, q4, p] = L)).card = 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W4.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R3_H4_R2_H2_R1
