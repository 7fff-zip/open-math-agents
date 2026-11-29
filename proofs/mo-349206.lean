import OMAStatements.S_mo_349206
import Mathlib

open OMA.S_mo_349206

open Matrix
open scoped NNReal

private noncomputable def lyap {n : ℕ} (A : Sq n) : (Fin n → ℝ) →ₗ[ℝ] Sq n where
  toFun p := A.transpose * Matrix.diagonal p * A - Matrix.diagonal p
  map_add' p q := by
    change _ * Matrix.diagonal (fun i => p i + q i) * _ - Matrix.diagonal (fun i => p i + q i) = _
    rw [← Matrix.diagonal_add, mul_add, add_mul]
    abel
  map_smul' c p := by simp [smul_sub]

private lemma expand {n : ℕ} (A : Sq n) (b p : Fin n → ℝ) :
    ∑ i, p i • generator A b (some i) = lyap A p := by
  have h : (∑ i, p i • Pi.single i (1:ℝ)) = p := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  change (∑ i, p i • lyap A (Pi.single i 1)) = _
  conv_rhs => rw [← h, map_sum]
  simp

private lemma balance {n : ℕ} (A : Sq n) (b : Fin n → ℝ) (w : Option (Fin n) → ℝ) :
    (∑ i, w i • generator A b i) =
      lyap A (fun i => w (some i)) - w none • Matrix.vecMulVec b b := by
  rw [Fintype.sum_option, expand]
  simp [generator, sub_eq_add_neg,add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_349206.main := by
  classical
  intro n A b
  let V := generator A b
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨p,hp,h⟩
    let w : Option (Fin n) → ℝ := fun i => i.elim 1 p
    have hw (i) : 0 < w i := by cases i <;> simp [w,hp]
    obtain ⟨j,hj⟩ := Finite.exists_min w
    have hz : ∑ i, w i • V i = 0 := by
      rw [show V = generator A b from rfl,balance]
      change lyap A p - (1:ℝ) • Matrix.vecMulVec b b = 0
      simpa [lyap] using sub_eq_zero.mpr h
    let c (i) : ℝ≥0 := ⟨w i / w j - 1, sub_nonneg.mpr ((one_le_div (hw j)).mpr (hj i))⟩
    refine ⟨c,?_⟩
    change (∑ i, (w i / w j - 1) • V i) = -∑ i, V i
    simp_rw [div_eq_inv_mul, sub_smul, mul_smul, one_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hz,smul_zero,zero_sub]
  · rintro ⟨c,hc⟩
    let w (i) : ℝ := (c i : ℝ)+1
    have hw (i) : 0 < w i := by dsimp [w]; positivity
    have hzero : ∑ i, w i • V i = 0 := by
      change (∑ i, ((c i : ℝ)+1) • V i) = 0
      simp_rw [add_smul,one_smul]
      rw [Finset.sum_add_distrib]
      change (∑ i, c i • generator A b i) + _ = 0
      rw [hc]; exact neg_add_cancel _
    rw [show V = generator A b from rfl,balance,sub_eq_zero] at hzero
    let p := (w none)⁻¹ • (fun i => w (some i))
    refine ⟨p, fun i => mul_pos (inv_pos.mpr (hw none)) (hw (some i)), ?_⟩
    change lyap A p = _
    rw [show p = (w none)⁻¹ • (fun i => w (some i)) from rfl, map_smul, hzero, smul_smul,
      inv_mul_cancel₀ (hw none).ne', one_smul]
