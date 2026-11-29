import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R4
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R4.H1`

For any `t : ℝ`, the algebra endomorphism
`φ = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then X 0 + C t * X 1 else X 1)`
has two-sided inverse
`ψ = MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then X 0 - C t * X 1 else X 1)`.
Thus `φ` is injective (preserving nonzeroness), satisfies `(φ F').totalDegree ≤ F'.totalDegree`
since every image of a generator has total degree at most `1`, and obeys
`eval p (φ F') = eval (σ_t p) F'` by universality of `aeval`.
-/

open EuclideanGeometry MvPolynomial
open scoped Classical

private noncomputable def shearAlgHom (t : ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then X 0 + C t * X 1 else X 1)

private lemma shearAlgHom_left_inv (t : ℝ) (F' : MvPolynomial (Fin 2) ℝ) :
    shearAlgHom (-t) (shearAlgHom t F') = F' := by
  have hcomp : (shearAlgHom (-t)).comp (shearAlgHom t) = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp [shearAlgHom, map_add, map_mul, C_neg]
    · simp [shearAlgHom]
  exact AlgHom.congr_fun hcomp F'

private lemma totalDegree_shearGen_le_one (t : ℝ) (i : Fin 2) :
    (if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1).totalDegree ≤ 1 := by
  fin_cases i
  · simp only [Fin.isValue]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    · calc (C t * (X 1 : MvPolynomial (Fin 2) ℝ)).totalDegree
          ≤ (C t : MvPolynomial (Fin 2) ℝ).totalDegree + (X 1 : MvPolynomial (Fin 2) ℝ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
        _ ≤ 0 + 1 := add_le_add (by simp) (MvPolynomial.totalDegree_X (1 : Fin 2)).le
        _ = 1 := by norm_num
  · simp only [Fin.isValue, one_ne_zero]
    exact (MvPolynomial.totalDegree_X (1 : Fin 2)).le

private lemma totalDegree_shearAlgHom_le (t : ℝ) (F' : MvPolynomial (Fin 2) ℝ) :
    (shearAlgHom t F').totalDegree ≤ F'.totalDegree := by
  conv_lhs => rw [F'.as_sum, map_sum]
  refine le_trans (MvPolynomial.totalDegree_finset_sum _ _) ?_
  rw [Finset.sup_le_iff]
  intro m hm
  dsimp only [shearAlgHom]
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      (∏ i ∈ m.support, (if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1) ^ m i).totalDegree
        ≤ m.sum fun _ k => k := by
    refine le_trans (MvPolynomial.totalDegree_finset_prod _ _) ?_
    rw [Finsupp.sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc ((if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1) ^ m i).totalDegree
        ≤ m i * (if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1).totalDegree :=
          MvPolynomial.totalDegree_pow _ _
      _ ≤ m i * 1 := Nat.mul_le_mul_left _ (totalDegree_shearGen_le_one t i)
      _ = m i := mul_one _
  calc (C (F'.coeff m) *
          ∏ i ∈ m.support, (if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1) ^ m i).totalDegree
      ≤ (C (F'.coeff m) : MvPolynomial (Fin 2) ℝ).totalDegree +
          (∏ i ∈ m.support, (if i = 0 then (X 0 : MvPolynomial (Fin 2) ℝ) + C t * X 1 else X 1) ^ m i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (m.sum fun _ k => k) := add_le_add (by simp) hprod
    _ = m.sum fun _ k => k := zero_add _
    _ ≤ F'.totalDegree := MvPolynomial.le_totalDegree hm

private lemma eval_shearAlgHom (t : ℝ) (F' : MvPolynomial (Fin 2) ℝ) (p : ℝ²) :
    eval (fun i => p i) (shearAlgHom t F') =
      eval (fun i => if i = 0 then p 0 + t * p 1 else p 1) F' := by
  have hcomp :
      (MvPolynomial.aeval (fun i : Fin 2 => p i)).comp (shearAlgHom t) =
        MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then p 0 + t * p 1 else p 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [shearAlgHom]
  exact AlgHom.congr_fun hcomp F'

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R4.H1 := by
  intro t F'
  refine ⟨shearAlgHom t F', ?_, totalDegree_shearAlgHom_le t F', eval_shearAlgHom t F'⟩
  intro hF' h0
  apply hF'
  have hinv := shearAlgHom_left_inv t F'
  rw [h0, map_zero] at hinv
  exact hinv.symm
