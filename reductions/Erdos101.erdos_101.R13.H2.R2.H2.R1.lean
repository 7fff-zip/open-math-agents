import OMAReductions.R_Erdos101_erdos_101_R13_H2_R2

/-!
# Cubic concentration and off-cubic fourth-point sparsity for `Erdos101.R13.H2.R2.H2`

The target says that dense regularized rainbow unit dot-product 4-webs `(P0, P1, P2, P3, Q)`
cannot exist for large `|U|`. We split it along the Elekes-Szabo philosophy:

* `H1` (cubic concentration): a dense rainbow 4-web contains a dense sub-web `Q'` whose
  `P0`-, `P1`- and `P2`-incidences all lie on one nonzero plane curve `F = 0` of degree at
  most `3` (the algebraic structure forced by quadratically many rainbow collinear triples).
* `H2` (off-cubic fourth point sparsity): in any five-free rainbow 4-web whose first three
  incidences lie on a fixed cubic curve, while at most three webs lines have all their
  incidences on that curve, the number of lines is `o(|U|^2)`. Equivalently, points off a
  cubic cannot each lie on linearly many lines meeting the cubic in three configuration points.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical Finset BigOperators

/-- Cubic concentration for dense regularized rainbow 4-webs. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ P0 P1 P2 P3 Q : Finset ℝ²,
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q : ℝ², (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      12 * Q.card ≤ U.card * (U.card - 1) →
      ρ * (U.card : ℝ) ≤ P0.card → ρ * (U.card : ℝ) ≤ P1.card →
      ρ * (U.card : ℝ) ≤ P2.card → ρ * (U.card : ℝ) ≤ P3.card →
      (∀ q ∈ Q,
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      (∀ p ∈ U, ρ * (U.card : ℝ) ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      ρ * (U.card : ℝ) ^ 2 ≤ Q.card →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
        ∃ Q' : Finset ℝ², Q' ⊆ Q ∧ δ * (U.card : ℝ) ^ 2 ≤ Q'.card ∧
          ∀ q ∈ Q', ∀ p ∈ P0 ∪ P1 ∪ P2, p 0 * q 0 + p 1 * q 1 = 1 →
            MvPolynomial.eval (fun i => p i) F = 0

/-- Sparsity of five-free rainbow 4-webs whose first three incidences lie on a fixed cubic. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 Q : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q : ℝ², (U.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      (∀ q ∈ Q,
        (P0.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P1.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P2.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1 ∧
        (P3.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) →
      F ≠ 0 → F.totalDegree ≤ 3 →
      (Q.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
          MvPolynomial.eval (fun i => p i) F = 0)).card ≤ 3 →
      (∀ q ∈ Q, ∀ p ∈ P0 ∪ P1 ∪ P2, p 0 * q 0 + p 1 * q 1 = 1 →
          MvPolynomial.eval (fun i => p i) F = 0) →
      (Q.card : ℝ) < δ * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R2.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨δ, hδ, N1, hH1⟩ := h1 ρ hρ
  obtain ⟨N2, hH2⟩ := h2 δ hδ
  refine ⟨max N1 N2, ?_⟩
  intro P0 P1 P2 P3 Q U hN d01 d02 d03 d12 d13 d23 hno5 hpack hc0 hc1 hc2 hc3 hrb hdeg hcub
  by_contra hlt
  push Not at hlt
  obtain ⟨F, hF0, hFd, Q', hQ'Q, hQ'big, hQ'F⟩ :=
    hH1 P0 P1 P2 P3 Q (le_trans (le_max_left _ _) hN) d01 d02 d03 d12 d13 d23 hno5 hpack
      hc0 hc1 hc2 hc3 hrb hdeg hlt
  have hcub' := hcub F hF0 hFd
  have hsub : Q'.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
      MvPolynomial.eval (fun i => p i) F = 0) ⊆
      Q.filter (fun q => ∀ p ∈ U, p 0 * q 0 + p 1 * q 1 = 1 →
      MvPolynomial.eval (fun i => p i) F = 0) := Finset.filter_subset_filter _ hQ'Q
  have hsmall := hH2 P0 P1 P2 P3 Q' F (le_trans (le_max_right _ _) hN) d01 d02 d03 d12 d13 d23
    hno5 (fun q hq => hrb q (hQ'Q hq)) hF0 hFd ((Finset.card_le_card hsub).trans hcub') hQ'F
  linarith

end OMA.R_Erdos101_erdos_101_R13_H2_R2_H2_R1
