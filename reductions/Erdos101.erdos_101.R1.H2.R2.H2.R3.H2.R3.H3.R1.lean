import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Pair counting for four-point lines (`R1.H2.R2.H2.R3.H2.R3.H3.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R1.H2.R2.H2.R3.H2.R3.H3` with the pair-counting bound for its family `A` of good lines as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial OMA.R_Erdos101_erdos_101_R1
open scoped Classical Finset Polynomial
open scoped BigOperators

/-- Pair counting: a family of four-point lines has at most `S.card * (S.card - 1) / 12` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1)

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
  (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  let Regular := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  eval (fun i => p i) (pderiv 0 F) ≠ 0 ∨ eval (fun i => p i) (pderiv 1 F) ≠ 0
  let tangent := fun (F : MvPolynomial (Fin 2) ℝ) (p : ℝ²) =>
  let dx : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
  let dy : ℝ² →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 1
  AffineSubspace.mk' p ((eval (fun i => p i) (pderiv 0 F) • dx +
  eval (fun i => p i) (pderiv 1 F) • dy).ker)
  let Good := fun (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (L : AffineSubspace ℝ ℝ²) =>
  L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
  ∀ p ∈ S, Regular F p → L ≠ tangent F p
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
  ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 5 ≤ F.totalDegree → F.totalDegree ≤ d →
  (∀ p ∈ S, eval (fun i => p i) F = 0) →
  ∀ A : Finset (AffineSubspace ℝ ℝ²),
  (∀ L ∈ A, Good S F L ∧ ∃ p ∈ S, p ∈ L ∧ ¬ Regular F p) →
  12 * A.card ≤ S.card * (S.card - 1) →
  (A.card : ℝ) ≤ ε * (n : ℝ)^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3.H3
  intro hq0 hq1 Regular tangent Good d ε hε
  obtain ⟨N, hN⟩ := h2 hq0 hq1 d ε hε
  exact ⟨N, fun n hn S hSn h5 F hF0 hF5 hFd hFS A hA =>
    hN n hn S hSn h5 F hF0 hF5 hFd hFS A hA (h1 S A (fun L hL => (hA L hL).1.1))⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H2_R3_H3_R1
