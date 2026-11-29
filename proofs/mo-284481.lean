import OMAStatements.S_mo_284481
import Mathlib

namespace OMA.P_mo_284481

lemma normF (N : ℕ) : ‖((N.factorial : ℂ))⁻¹‖ = ((N.factorial : ℝ))⁻¹ := by
  simp

lemma partI : Filter.Tendsto (fun N : ℕ => ‖((N.factorial : ℂ))⁻¹‖ ^ ((1 : ℝ) / N))
    Filter.atTop (nhds 0) := by
  simp only [normF]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h := FloorSemiring.tendsto_pow_div_factorial_atTop (1 / ε)
  rw [Metric.tendsto_atTop] at h
  obtain ⟨M, hM⟩ := h 1 one_pos
  refine ⟨M + 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNpos : (0 : ℝ) < N := by linarith
  have hfpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have key := hM N (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at key
  have h2 : ((N.factorial : ℝ))⁻¹ < ε ^ N := by
    rw [div_pow, one_pow, div_div, div_lt_one (by positivity)] at key
    rw [inv_lt_comm₀ hfpos (by positivity)]
    have hp := pow_pos hε N
    rw [inv_lt_iff_one_lt_mul₀ hp]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  calc ((N.factorial : ℝ))⁻¹ ^ ((1 : ℝ) / N) < (ε ^ N) ^ ((1 : ℝ) / N) := by
        apply Real.rpow_lt_rpow (by positivity) h2 (by positivity)
    _ = ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
        field_simp
        simp

lemma partII : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in Filter.atTop,
    ‖((N : ℂ))‖ ^ ((1 : ℝ) / N) ≤ 1 + ε := by
  intro ε hε
  have h := (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop)
  have h2 := (h.eventually (gt_mem_nhds (by linarith : (1:ℝ) < 1 + ε)))
  filter_upwards [h2] with N hN
  simp only [Function.comp] at hN
  rw [Complex.norm_natCast]
  exact hN.le

lemma summ (N : ℕ) : Summable (fun k : ℕ => ‖(((N + 1 + k).factorial : ℂ))⁻¹‖) := by
  simp only [normF]
  have h := Real.summable_pow_div_factorial 1
  simp only [one_pow, one_div] at h
  have := (summable_nat_add_iff (N + 1)).2 h
  refine this.congr (fun k => ?_)
  simp [add_comm]

lemma partIII (N : ℕ) (hN : 1 ≤ N) : ‖((N.factorial : ℂ))⁻¹‖ ≤
    2 * ‖((N : ℂ))‖ * ∑' k : ℕ, ‖(((N + 1 + k).factorial : ℂ))⁻¹‖ := by
  have h1 : ‖(((N + 1 + 0).factorial : ℂ))⁻¹‖ ≤ ∑' k : ℕ, ‖(((N + 1 + k).factorial : ℂ))⁻¹‖ :=
    (summ N).le_tsum 0 (fun j _ => norm_nonneg _)
  have h2 : ‖((N.factorial : ℂ))⁻¹‖ ≤ 2 * ‖((N : ℂ))‖ * ‖(((N + 1 + 0).factorial : ℂ))⁻¹‖ := by
    rw [normF, normF, Complex.norm_natCast, add_zero, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hf : (0:ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
    have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [← mul_assoc]
    have : (1:ℝ) ≤ 2 * N * ((N:ℝ) + 1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    calc ((N.factorial : ℝ))⁻¹ = 1 * ((N.factorial : ℝ))⁻¹ := (one_mul _).symm
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_right this (by positivity)
  calc _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end OMA.P_mo_284481

open OMA.P_mo_284481 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284481.main) := by
  intro h
  obtain ⟨N₁, hN₁⟩ := h (fun N => ((N.factorial : ℂ))⁻¹) (fun N => (N : ℂ)) partI partII
    ⟨1, 2, two_pos, fun N hN => partIII N hN⟩
  have := hN₁ N₁ le_rfl
  simp only [inv_eq_zero, Nat.cast_eq_zero] at this
  exact N₁.factorial_ne_zero this

