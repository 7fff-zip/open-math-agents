import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H1.R2.H2.R1.H2.R4.H2.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H1.R2.H2.R1.H2.R4.H2` with the pair-counting bound for its line family `D` as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Pair counting: a family of four-point lines has at most `S.card * (S.card - 1) / 12` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1)

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S A : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²))
      (pt : AffineSubspace ℝ ℝ² → Fin 4 → ℝ²), N ≤ S.card → A ⊆ S →
      NonCollinearFor 5 (S : Set ℝ²) → δ * (S.card : ℝ)^2 ≤ D.card →
      (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * D.card ≤ S.card * (S.card - 1) →
      (∀ L ∈ D, ∀ i, pt L i ∈ S ∧ pt L i ∈ L) → (∀ L ∈ D, pt L 0 ∈ A) →
      (∀ i j, i ≠ j → (∀ L ∈ D, ∀ M ∈ D, pt L i 0 < pt M j 0) ∨
        (∀ L ∈ D, ∀ M ∈ D, pt L j 0 < pt M i 0)) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * S.card ≤ (A.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4.H2
  intro δ hδ
  obtain ⟨d, c, hc, N, hN⟩ := h2 δ hδ
  exact ⟨d, c, hc, N, fun S A D pt hNS hA h5 hden hD =>
    hN S A D pt hNS hA h5 hden hD (h1 S D hD)⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R4_H2_R1
