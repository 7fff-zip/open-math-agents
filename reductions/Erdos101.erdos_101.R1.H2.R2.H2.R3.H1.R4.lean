import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R3
import Mathlib

/-!
# Minimum-degree incidence core extraction for smooth-locus four-secants (`Erdos101.R1.H2.R2.H2.R3.H1.R4`)

`OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3.H1` asks to bound the number of good non-tangent
four-secants `A` on a smooth marked locus `S ⊆ {F = 0}` (`|S| ≤ n`, `4 ≤ deg F ≤ d`) by `ε * n ^ 2`.

We peel off low-degree vertices via linear potential maximization (`Φ(B) = |B| - δ * n * |active(B)|`):
1. `H1`: Any finite point-line incidence family `(S, A)` admits a core `A' ⊆ A` satisfying
   `|A| ≤ |A'| + δ * n * |S|` such that every active point `p ∈ S` lying on some line of `A'`
   is incident with at least `δ * n` lines of `A'`.
2. `H2`: The smooth-locus four-secant bound restricted to line families `A` whose active marked
   points all have minimum `A`-degree at least `ε * n`.

Applying `H1` with `δ = ε / 2` and `H2` at `ε / 2` gives `|A| ≤ (ε / 2) * n ^ 2 + (ε / 2) * n ^ 2 = ε * n ^ 2`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Linear-potential minimum-degree core extraction for any finite point-line family `(S, A)`:
there exists `A' ⊆ A` with `|A| ≤ |A'| + δ * n * |S|` such that every point `p ∈ S` incident with
at least one line of `A'` lies on at least `δ * n` lines of `A'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    ∃ A' ⊆ A,
      (A.card : ℝ) ≤ (A'.card : ℝ) + δ * (n : ℝ) * (S.card : ℝ) ∧
      ∀ p ∈ S, (∃ L ∈ A', p ∈ L) → δ * (n : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)

/-- Smooth-locus four-secant bound restricted to high-minimum-degree line families `A` where
every active marked point `p ∈ S` lies on at least `ε * n` lines of `A`. -/
def H2 : Prop :=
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
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0 ∧ Regular F p) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²), (∀ L ∈ A, Good S F L) →
          (∀ p ∈ S, (∃ L ∈ A, p ∈ L) → ε * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3.H1 := by
  intro h1 h2 d ε hε
  obtain ⟨N, hN⟩ := h2 d (ε / 2) (by linarith)
  refine ⟨N, fun n hn S hS hnc F hF h4 hd hreg A hA => ?_⟩
  obtain ⟨A', hsub, hloss, hdeg⟩ := h1 (ε / 2) (by linarith) n S A
  have hA' : (A'.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 :=
    hN n hn S hS hnc F hF h4 hd hreg A' (fun L hL => hA L (hsub hL)) hdeg
  have hSn : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hS
  have hmul : (ε / 2) * (n : ℝ) * (S.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    have hnn : 0 ≤ (ε / 2) * (n : ℝ) := by positivity
    calc (ε / 2) * (n : ℝ) * (S.card : ℝ)
        ≤ (ε / 2) * (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left hSn hnn
      _ = (ε / 2) * (n : ℝ) ^ 2 := by ring
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R3_H1_R4
