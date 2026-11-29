import OMAStatements.S_mo_71298
import Mathlib

open scoped ENNReal

namespace OMA.P_mo_71298

open OMA.S_mo_71298

private def K : Kernel := fun i j k l ↦
  if i = 0 ∧ k = j ∧ l = j ∧ (j = 0 ∨ j = 1) then 1 else 0

private theorem tsum_le_one (f : ℤ × ℤ → ℝ≥0∞) (z : ℤ × ℤ)
    (h : ∀ u, u ≠ z → f u = 0) (hz : f z ≤ 1) : (∑' u, f u) ≤ 1 := by
  rwa [tsum_eq_single z h]

private theorem bounds : sumBounds K 1 := by
  refine ⟨fun i j ↦ tsum_le_one _ (j, j) ?_ ?_,
    fun i j ↦ tsum_le_one _ (0, i) ?_ ?_,
    fun i j ↦ tsum_le_one _ (0, j) ?_ ?_,
    fun i j ↦ tsum_le_one _ (j, j) ?_ ?_⟩
  all_goals
    first
    | rintro ⟨u, v⟩ h
      dsimp [K]
      split_ifs with he
      · exfalso
        apply h
        simp_all
      · simp
    | dsimp [K]
      split_ifs <;> simp

private theorem output (f : Array₂) (i j : ℤ) :
    matrixApply K f i j = if i = 0 ∧ (j = 0 ∨ j = 1) then f j j else 0 := by
  rw [matrixApply, tsum_eq_single (j, j)]
  · simp [K]
  · rintro ⟨k, l⟩ h
    dsimp [K]
    split_ifs with he
    · exfalso
      exact h (Prod.ext he.2.1 he.2.2.1)
    · simp

private theorem tsum_two (u : ℤ → ℝ≥0∞) (hu : ∀ t, t ≠ 0 → t ≠ 1 → u t = 0) :
    (∑' t, u t) = u 0 + u 1 := by
  rw [tsum_eq_sum (s := {0, 1}) (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    exact hu t ht.1 ht.2)]
  simp

private theorem norm12 (f : Array₂) :
    mixedNorm 1 2 f = (∑' i : ℤ, (∑' j : ℤ, ‖f i j‖ₑ) ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹ := by
  simp [mixedNorm, ENNReal.rpow_ofNat, one_div]

private theorem output_norm (f : Array₂) :
    mixedNorm 1 2 (matrixApply K f) = ‖f 0 0‖ₑ + ‖f 1 1‖ₑ := by
  have hr (i : ℤ) : (∑' j : ℤ, ‖matrixApply K f i j‖ₑ) =
      if i = 0 then ‖f 0 0‖ₑ + ‖f 1 1‖ₑ else 0 := by
    rw [tsum_two]
    · by_cases hi : i = 0 <;> simp [output, hi]
    · intro j h0 h1
      simp [output, h0, h1]
  rw [norm12]
  simp_rw [hr]
  rw [tsum_eq_single 0]
  · simpa using ENNReal.pow_rpow_inv_natCast (n := 2) (by decide)
      (‖f 0 0‖ₑ + ‖f 1 1‖ₑ)
  · intro i hi
    simp [hi]

private def input : Array₂ := fun i j ↦
  if j = i ∧ (i = 0 ∨ i = 1) then 1 else 0

private theorem input_norm : mixedNorm 1 2 input = (2 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ := by
  have hr (i : ℤ) : (∑' j : ℤ, ‖input i j‖ₑ) = if i = 0 ∨ i = 1 then 1 else 0 := by
    rw [tsum_eq_single i]
    · by_cases hi : i = 0 ∨ i = 1 <;> simp [input, hi]
    · intro j hj
      simp [input, hj]
  rw [norm12]
  simp_rw [hr]
  rw [tsum_two]
  · norm_num
  · intro i h0 h1
    simp [h0, h1]

private theorem main : ¬ ∀ (p q : ℝ), 1 ≤ p → 1 ≤ q →
    ∀ (A : Kernel) (C : ℝ≥0∞), sumBounds A C →
      (∀ f, mixedNorm p q f < ⊤ → mixedNorm p q (matrixApply A f) < ⊤) →
      ∀ f, mixedNorm p q f < ⊤ →
        mixedNorm p q (matrixApply A f) ≤ C * mixedNorm p q f := by
  intro h
  have hlt : mixedNorm 1 2 input < 2 := by
    rw [input_norm]
    calc
      (2 : ℝ≥0∞) ^ (2 : ℝ)⁻¹ < ((2 : ℝ≥0∞) ^ (2 : ℕ)) ^ (2 : ℝ)⁻¹ :=
        ENNReal.rpow_lt_rpow (by norm_num) (by norm_num)
      _ = 2 := ENNReal.pow_rpow_inv_natCast (n := 2) (by decide) _
  have hi : mixedNorm 1 2 input < ⊤ := hlt.trans (by norm_num)
  have hOut (f : Array₂) : mixedNorm 1 2 (matrixApply K f) < ⊤ := by
    rw [output_norm]
    exact ENNReal.add_lt_top.mpr ⟨enorm_lt_top, enorm_lt_top⟩
  have hle := h 1 2 le_rfl (by norm_num) K 1 bounds (fun f _ ↦ hOut f) input hi
  rw [output_norm, one_mul] at hle
  have hv : ‖input 0 0‖ₑ + ‖input 1 1‖ₑ = 2 := by norm_num [input]
  exact hlt.not_ge (hv ▸ hle)

end OMA.P_mo_71298

theorem OMA.solution : type_of% @OMA.S_mo_71298.main := OMA.P_mo_71298.main
