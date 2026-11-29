import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H2.R1.H1.R3.H2.R1.H2.R1.H2.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H2.R1.H1.R3.H2.R1.H2.R1.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1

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
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
          ε * (n : ℝ) ^ 2 < (A.card : ℝ) →
          ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
            {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
