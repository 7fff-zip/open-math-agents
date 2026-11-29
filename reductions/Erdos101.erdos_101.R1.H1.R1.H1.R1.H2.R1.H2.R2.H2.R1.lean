import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R2
import Mathlib

/-!
# Size of a union of three disjoint classes (`R1.H1.R1.H1.R1.H2.R1.H2.R2.H2.R1`)

`H1` is the counting identity for three pairwise disjoint finite point sets:
`(W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card`.

`H2` is the step `R1.H1.R1.H1.R1.H2.R1.H2.R2.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Three pairwise disjoint point sets: the union has the sum of the sizes. -/
def H1 : Prop :=
  ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card) →
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (W1 ∪ W2 ∪ W3 : Finset ℝ²).card → (linesWithPointsFor 4 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard) →
      ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card →
        (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
          e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
        (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R2.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R2_H2_R1
