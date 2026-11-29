import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1
import Mathlib

/-!
# Size of a union of three disjoint classes (`R1.H1.R2.H2.R3.H4.R1.H2.R2`)

`H1` is the counting identity for three pairwise disjoint finite point sets:
`(W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card`.

`H2` is the step `R1.H1.R2.H2.R3.H4.R1.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Three pairwise disjoint point sets: the union has the sum of the sizes. -/
def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        (∀ L ∈ B, ∀ x ∈ S, x ∈ L → x ∈ W0 ∪ W1 ∪ W2 ∪ W3) →
        (∃ r₀ ∈ W3,
          η * S.card ≤ (B.filter (fun L => r₀ ∈ L)).card ∧
          (W0.filter (fun p => ∃ L ∈ B, r₀ ∈ L ∧ p ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card ∧
          (W1.filter (fun q => ∃ L ∈ B, r₀ ∈ L ∧ q ∈ L)).card =
            (B.filter (fun L => r₀ ∈ L)).card) →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((B.filter (fun L => p ∈ L)).card : ℝ) ^ 2 →
        η ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ q ∈ W2, ((B.filter (fun L => q ∈ L)).card : ℝ) ^ 2 →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R1_H2_R2
