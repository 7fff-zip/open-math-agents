import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3
import Mathlib

/-!
# Pair counting for four-point lines (`R3.H2.R1.H2.R1.H2.R3.H3.R1`)

`H1` is the pair-counting bound: each four-point line of `S` contains six pairs of points of `S`
and distinct lines share no pair, so a family `D` of four-point lines satisfies
`12 * D.card ≤ S.card * (S.card - 1)`.

`H2` is the step `R3.H2.R1.H2.R1.H2.R3.H3` with the pair-counting bound for its line family `G` in `V` as an additional premise.
`main` discharges the premise from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1

open EuclideanGeometry
open scoped Classical
open Erdos101
open Finset
open MvPolynomial
open scoped BigOperators

/-- Pair counting: a family of four-point lines has at most `S.card * (S.card - 1) / 12` members. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (D : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ D, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * D.card ≤ S.card * (S.card - 1)

/-- The step with the counting bound as a premise. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  (
    ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
       ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
       NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card^2 ≤ K*V.card →
       ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
       (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
       (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
         (∀ j, w j ∈ B ∧ χ (w j) = (i,j)) ∧
         line[ℝ,w 0,w 1] ≠ line[ℝ,w 2,w 3] ∧ p ∈ line[ℝ,w 0,w 1] ∧ p ∈ line[ℝ,w 2,w 3]) →
       ∀ G : Finset (AffineSubspace ℝ ℝ²),
       (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
       12 * G.card ≤ V.card * (V.card - 1) →
       (G.card : ℝ) < ε * (V.card : ℝ)^2
  )

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3
  intro hq0 hq1 K ε hε
  obtain ⟨N, hN⟩ := h2 hq0 hq1 K ε hε
  exact ⟨N, fun V B hNV hVB h5 hBK χ U hU hUd hw G hG =>
    hN V B hNV hVB h5 hBK χ U hU hUd hw G hG (h1 V G (fun L hL => (hG L hL).1))⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R1
