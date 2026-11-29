import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H2.R1.H2.R3.H2.R1.H2.R2.H2.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H2.R1.H2.R3.H2.R1.H2.R2.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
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
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (U ∪ V ∪ W : Finset ℝ²).card → (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 0 ≠ q.2.1 0 ∧ q.1.2 0 ≠ q.2.2 0 ∧
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R1_H2_R2_H2_R1
