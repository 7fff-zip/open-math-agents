import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-!
# Minimum-Degree Core Reduction (`R2`) for `Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3`

Reduces the algebraic-curve quadruple-line bound `H3` to:
- `H1`: an elementary hypergraph minimum-degree core extraction lemma, removing points of
  incidence degree below `τ` iteratively at a total cost of at most `τ * S.card` lines;
- `H2`: the residual algebraic-curve quadruple-line bound restricted to configurations in
  which every surviving point on `Z(F)` has incidence degree at least `(ε / 2) * n`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Minimum-degree core extraction for 4-point line families. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ),
    0 < τ →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ S' ⊆ S, ∃ A' ⊆ A,
      (A.card : ℝ) ≤ (A'.card : ℝ) + τ * (S.card : ℝ) ∧
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
      (∀ p ∈ S', τ ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ))

/-- Residual algebraic-curve quadruple-line bound on a minimum-degree core where every point
    has incidence degree at least `(ε / 2) * n`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
          (∀ p ∈ S, (ε / 2) * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ)) →
          (A.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2.H3 := by
  intro h1 h2 _ _ d ε hε
  obtain ⟨N₂, hN₂⟩ := h2 d ε hε
  refine ⟨max N₂ 1, ?_⟩
  intro n hn S hScard hNC F hFne hF4 hFd hFS A hA
  have hn1 : 1 ≤ n := le_trans (le_max_right N₂ 1) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_left N₂ 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn1
  have hτ : 0 < (ε / 2) * (n : ℝ) := mul_pos (half_pos hε) hn_pos
  obtain ⟨S', hS'sub, A', hA'sub, hcard, hL4', hdeg'⟩ :=
    h1 S A ((ε / 2) * (n : ℝ)) hτ (fun L hL => (hA L hL).1)
  have hS'card : S'.card ≤ n := (Finset.card_le_card hS'sub).trans hScard
  have hS'NC : NonCollinearFor 5 (S' : Set ℝ²) :=
    fun B hB => hNC B (hB.trans (Finset.coe_subset.mpr hS'sub))
  have hFS' : ∀ p ∈ S', eval (fun i => p i) F = 0 :=
    fun p hp => hFS p (hS'sub hp)
  have hA' : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
      (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
      ∀ p ∈ S', ∀ q ∈ S', p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 := by
    intro L hL
    exact ⟨hL4' L hL, (hA L (hA'sub hL)).2.1,
      fun p hp q hq hpL hqL hpq => (hA L (hA'sub hL)).2.2 p (hS'sub hp) q (hS'sub hq) hpL hqL hpq⟩
  have hbound : (A'.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 :=
    hN₂ n hn2 S' hS'card hS'NC F hFne hF4 hFd hFS' A' hA' hdeg'
  have hScardR : (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hScard
  have hmul : (ε / 2) * (n : ℝ) * (S.card : ℝ) ≤ (ε / 2) * (n : ℝ) * (n : ℝ) :=
    mul_le_mul_of_nonneg_left hScardR hτ.le
  nlinarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2
