import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H2.R3.H2.R1.H2.R1.H3.R2`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H2.R3.H2.R1.H2.R1.H3` with the pair-counting bound for its line family `A` as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Pair counting: a family of four-point lines has at most `S.card * (S.card - 1) / 12` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1)

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
              12 * A.card ≤ S.card * (S.card - 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1.H3
  intro d ε hε
  obtain ⟨N, hN⟩ := h2 d ε hε
  exact ⟨N, fun n hn S hSn h5 F hF0 hF4 hFd hFS hnl A hA =>
    hN n hn S hSn h5 F hF0 hF4 hFd hFS hnl A hA (h1 S A (fun L hL => (hA L hL).1))⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2
