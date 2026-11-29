import OMAStatements.S_mo_325933
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Matrix OMA.S_mo_325933

private theorem singular_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) :
    S A d ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ i, d i * v i = (A *ᵥ v) i := by
  let M := diagonal d - A
  have hker (v : Fin n → ℂ) : M *ᵥ v = 0 ↔ ∀ i, d i * v i = (A *ᵥ v) i := by
    simp only [M, sub_mulVec, sub_eq_zero, funext_iff, mulVec_diagonal]
  change M.det = 0 ↔ _
  have hunit : Function.Injective M.mulVec ↔ M.det ≠ 0 :=
    mulVec_injective_iff_isUnit.trans ((isUnit_iff_isUnit_det M).trans isUnit_iff_ne_zero)
  constructor
  · intro h
    have hn : ¬ Function.Injective M.mulVec := fun hi => hunit.mp hi h
    obtain ⟨v, w, heq, hne⟩ := Function.not_injective_iff.mp hn
    exact ⟨v - w, sub_ne_zero.mpr hne, (hker _).mp (by rw [mulVec_sub, heq, sub_self])⟩
  · rintro ⟨v, hv, hm⟩
    by_contra hd
    exact hv (hunit.mpr hd (by rw [(hker v).mpr hm, mulVec_zero]))

private theorem parametrization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) :
    S A d ↔ ∃ v : Fin n → ℂ, v ≠ 0 ∧
      ∀ i, if v i = 0 then (A *ᵥ v) i = 0 else d i = (A *ᵥ v) i / v i := by
  rw [singular_iff]
  refine exists_congr fun v => and_congr_right fun _ => forall_congr' fun i => ?_
  by_cases h : v i = 0
  · simp [h, eq_comm]
  · simp only [if_neg h, eq_div_iff h]

private def sample (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + t, -t; t, 1 - t]

private theorem sample_det (t : ℂ) : (sample t).det = 1 := by
  simp [sample, det_fin_two]
  ring

private theorem sample_poly (t : ℂ) :
    (sample t).charpoly = Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + 1 := by
  have htrace : (sample t).trace = 2 := by
    simp [sample, trace, Fin.sum_univ_two]
    ring
  rw [charpoly_fin_two, sample_det, htrace, map_one, sub_eq_add_neg]

private theorem sample_eigen (t eigenvalue : ℂ) (v : Fin 2 → ℂ) (ht : t ≠ 0) :
    sample t *ᵥ v = eigenvalue • v ↔ v = 0 ∨ (eigenvalue = 1 ∧ v 0 = v 1) := by
  have h₀ : (sample t *ᵥ v) 0 = (1 + t) * v 0 - t * v 1 := by
    simp [sample, mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  have h₁ : (sample t *ᵥ v) 1 = t * v 0 + (1 - t) * v 1 := by
    simp [sample, mulVec, dotProduct, Fin.sum_univ_two]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [h₀, h₁, Pi.smul_apply, smul_eq_mul] at h0 h1
    have hdiff : (eigenvalue - 1) * (v 0 - v 1) = 0 := by linear_combination h1 - h0
    by_cases heigenvalue : eigenvalue = 1
    · right
      refine ⟨heigenvalue, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left ht)⟩
      rw [heigenvalue] at h0
      linear_combination h0
    · left
      have hv : v 0 = v 1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr heigenvalue))
      have hr : (eigenvalue - 1) * v 1 = 0 := by rw [hv] at h0; linear_combination -h0
      have hz := (mul_eq_zero.mp hr).resolve_left (sub_ne_zero.mpr heigenvalue)
      funext i
      have hall : ∀ j, v j = 0 := Fin.forall_fin_two.mpr ⟨hv.trans hz, hz⟩
      exact hall i
  · rintro (rfl | ⟨rfl, hv⟩)
    · simp
    · rw [funext_iff, Fin.forall_fin_two]
      simp only [h₀, h₁, Pi.smul_apply, smul_eq_mul, one_mul, hv]
      constructor <;> ring

private theorem unitary_parameters {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℂ) :
    (S A d ∧ ∀ i, ‖d i‖ = 1) ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧ (∀ i, ‖(A *ᵥ v) i‖ = ‖v i‖) ∧
        ∀ i, if v i = 0 then ‖d i‖ = 1 else d i = (A *ᵥ v) i / v i := by
  constructor
  · rintro ⟨hs, hd⟩
    obtain ⟨v, hv, h⟩ := (singular_iff A d).mp hs
    refine ⟨v, hv, fun i => ?_, fun i => ?_⟩
    · rw [← h i, norm_mul, hd i, one_mul]
    · by_cases hi : v i = 0
      · simp [hi, hd i]
      · exact if_neg hi ▸ (eq_div_iff hi).mpr (h i)
  · rintro ⟨v, hv, hn, hd⟩
    refine ⟨(singular_iff A d).mpr ⟨v, hv, fun i => ?_⟩, fun i => ?_⟩
    · by_cases hi : v i = 0
      · have hzero := hn i
        simp only [hi, norm_zero, norm_eq_zero] at hzero
        simp [hi, hzero]
      · exact (eq_div_iff hi).mp (by simpa only [if_neg hi] using hd i)
    · by_cases hi : v i = 0
      · simpa only [if_pos hi] using hd i
      · have he : d i = (A *ᵥ v) i / v i := by simpa only [if_neg hi] using hd i
        rw [he, norm_div, hn i, div_self (norm_ne_zero_iff.mpr hi)]

theorem OMA.solution : type_of% @OMA.S_mo_325933.main := by
  refine ⟨fun A d _ => parametrization A d, ?_, fun U d => unitary_parameters U d⟩
  refine ⟨sample 1, sample 2, ![3, -1], by simp [sample_det], by simp [sample_det], ?_,
    ?_, ?_, ?_⟩
  · rw [sample_poly, sample_poly]
  · intro eigenvalue v
    rw [sample_eigen 1 eigenvalue v (by norm_num), sample_eigen 2 eigenvalue v (by norm_num)]
  · norm_num [S, sample, det_fin_two, diagonal_apply]
  · norm_num [S, sample, det_fin_two, diagonal_apply]
