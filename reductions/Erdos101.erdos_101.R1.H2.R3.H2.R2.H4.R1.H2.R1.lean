import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1
import Mathlib

/-!
# Size of a union of three disjoint classes (`R1.H2.R3.H2.R2.H4.R1.H2.R1`)

`H1` is the counting identity for three pairwise disjoint finite point sets:
`(W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card`.

`H2` is the step `R1.H2.R3.H2.R2.H4.R1.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Three pairwise disjoint point sets: the union has the sum of the sizes. -/
def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S U0 U1 U2 U3 : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      U0 ⊆ S → U1 ⊆ S → U2 ⊆ S → U3 ⊆ S →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      ∀ G0 G1 G2 G3 : MvPolynomial (Fin 2) ℝ,
        Irreducible G0 → Irreducible G1 → Irreducible G2 → Irreducible G3 →
        G0.totalDegree ≤ d → G1.totalDegree ≤ d → G2.totalDegree ≤ d → G3.totalDegree ≤ d →
        (∀ p ∈ U0, eval (fun i => p i) G0 = 0) →
        (∀ p ∈ U1, eval (fun i => p i) G1 = 0) →
        (∀ p ∈ U2, eval (fun i => p i) G2 = 0) →
        (∀ p ∈ U3, eval (fun i => p i) G3 = 0) →
        (∀ p ∈ U0, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G0 = 0) →
        (∀ p ∈ U1, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G1 = 0) →
        (∀ p ∈ U2, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G2 = 0) →
        (∀ p ∈ U3, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) G3 = 0) →
        ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (n : ℝ) ^ 2 ≤ (B.card : ℝ) →
          (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (U0.filter (fun p => p ∈ L)).card = 1 ∧
            (U1.filter (fun p => p ∈ L)).card = 1 ∧
            (U2.filter (fun p => p ∈ L)).card = 1 ∧
            (U3.filter (fun p => p ∈ L)).card = 1) →
          (∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3, η * (n : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ)) →
          False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R2_H4_R1_H2_R1
