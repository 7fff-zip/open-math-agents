import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3
import Mathlib

/-!
# Reduction to singular evaluation matrices

The incidence step is to produce many singular samples of a fixed size. A finite-dimensional
counting step then gives a single coefficient vector whose polynomial vanishes at many points.
-/

-- Credit: @proxical

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- If a positive fraction of all ordered square samples are injective and singular, some
hyperplane contains a positive fraction of the evaluation vectors. The factor of the dimension
allows a union bound over the first row in the span of its predecessors. -/
def H1 : Prop :=
  ∀ (ι : Type) [DecidableEq ι] [Fintype ι] [Nonempty ι] (W : Finset ℝ²) (v : ℝ² → ι → ℝ)
    (δ : ℝ), 0 < δ →
    δ * (W.card : ℝ) ^ Fintype.card ι ≤
      ((Finset.univ.filter (fun x : ι → ↥W =>
        Function.Injective x ∧ (Matrix.of (fun i j => v (x i) j)).det = 0)).card : ℝ) →
    ∃ a : ι → ℝ, a ≠ 0 ∧
      (δ / Fintype.card ι) * W.card ≤
        (W.filter (fun p => ∑ j, a j * v p j = 0)).card

/-- In the four-colour incidence configuration, a positive fraction of ordered samples from
the first colour consist of distinct points and have singular matrices of bivariate monomial
evaluations. The samples can have different vanishing polynomials. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        4 * η ≤ 1 →
        (∃ p₀ ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ p₀ ∈ P.1 ∧ p₀ ∈ P.2)).card : ℝ)) →
        δ * (W0.card : ℝ) ^ Fintype.card (Fin (d + 1) × Fin (d + 1)) ≤
          ((Finset.univ.filter (fun x : (Fin (d + 1) × Fin (d + 1)) → ↥W0 =>
            Function.Injective x ∧ (Matrix.of (fun i j =>
              (x i).val 0 ^ (j.1 : ℕ) * (x i).val 1 ^ (j.2 : ℕ))).det = 0)).card : ℝ)

/-- Convert a nonzero coefficient vector in the rectangular monomial basis into a polynomial.
The separate degree bounds each contribute at most `d` to its total degree. -/
lemma polynomial_of_coefficients {d : ℕ} (a : Fin (d + 1) × Fin (d + 1) → ℝ)
    (ha : a ≠ 0) :
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 2 * d ∧
      ∀ p : ℝ², eval (fun i => p i) F =
        ∑ j, a j * (p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)) := by
  let e (j : Fin (d + 1) × Fin (d + 1)) : Fin 2 →₀ ℕ :=
    Finsupp.single 0 (j.1 : ℕ) + Finsupp.single 1 (j.2 : ℕ)
  have he : Function.Injective e := by
    intro i j hij
    apply Prod.ext
    · apply Fin.ext
      simpa [e, Finsupp.add_apply, Finsupp.single_apply] using
        congrArg (fun f : Fin 2 →₀ ℕ => f 0) hij
    · apply Fin.ext
      simpa [e, Finsupp.add_apply, Finsupp.single_apply] using
        congrArg (fun f : Fin 2 →₀ ℕ => f 1) hij
  let F : MvPolynomial (Fin 2) ℝ := ∑ j, monomial (e j) (a j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro hF
    apply ha
    ext j
    have hj := congrArg (coeff (e j)) hF
    simpa [F, coeff_sum, coeff_monomial, he.eq_iff, Finset.sum_ite_eq'] using hj
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    refine (totalDegree_monomial_le _ _).trans ?_
    change (e j).sum (fun _ n => n) ≤ 2 * d
    dsimp only [e]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp only [Finsupp.sum_single_index]
    have hj₀ := j.1.isLt
    have hj₁ := j.2.isLt
    omega
  · intro p
    simp only [F, map_sum, eval_monomial, e]
    congr 1
    ext j
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
    simp [Finsupp.prod_single_index]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3.H3 := by
  intro hRank hInc η hη
  obtain ⟨d, δ, hδ, N, hN⟩ := hInc η hη
  let ι := Fin (d + 1) × Fin (d + 1)
  let v (p : ℝ²) (j : ι) := p 0 ^ (j.1 : ℕ) * p 1 ^ (j.2 : ℕ)
  have hι : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hratio : 0 < δ / (Fintype.card ι : ℝ) := div_pos hδ hι
  refine ⟨2 * d, (δ / Fintype.card ι) * η, mul_pos hratio hη, N, ?_⟩
  intro S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0 h4η hp₀
  have hsamples := hN S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0 h4η hp₀
  obtain ⟨a, ha, hmass⟩ := hRank ι W0 v δ hδ hsamples
  obtain ⟨F, hF, hdegree, heval⟩ := polynomial_of_coefficients a ha
  refine ⟨F, hF, hdegree, ?_⟩
  have hfilter : (W0.filter (fun p => eval (fun i => p i) F = 0)) =
      W0.filter (fun p => ∑ j, a j * v p j = 0) := by
    ext p
    simp only [Finset.mem_filter, heval, v]
    rfl
  rw [hfilter, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hW0c hratio.le).trans hmass

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3_H3_R2
