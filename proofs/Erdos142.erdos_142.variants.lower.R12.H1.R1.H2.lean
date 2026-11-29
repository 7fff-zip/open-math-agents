import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R12.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R12.H1.R1
-- Credit: @futurum-dev

/-! Write L = log N and x = 2^j. The hypothesis gives L < 2 x log 2 <= 2 x, so x >= L / 2 and
x^(1+2 eps) >= L^(1+eps) L^eps / 2^(1+2 eps). Once L^eps >= 2 C 2^(1+2 eps) the claim follows. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.H2 := by
  intro C ε hC hε
  have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ ε) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hε).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (2 * C * (2 : ℝ) ^ (1 + 2 * ε)), hlog.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with N h6 hL1 hN1 j hj
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hx0 : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have hcast : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hx : Real.log (N : ℝ) / 2 ≤ ((2 ^ j : ℕ) : ℝ) := by
    rw [hcast] at hj
    have : 2 * ((2 ^ j : ℕ) : ℝ) * Real.log 2 ≤ 2 * ((2 ^ j : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    linarith
  have hA : 0 < Real.log (N : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hL0 _
  have hB : 0 < Real.log (N : ℝ) ^ ε := Real.rpow_pos_of_pos hL0 _
  have hK : 0 < (2 : ℝ) ^ (1 + 2 * ε) := Real.rpow_pos_of_pos (by norm_num) _
  have hsplit : Real.log (N : ℝ) ^ (1 + 2 * ε) = Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε := by
    rw [← Real.rpow_add hL0]; congr 1; ring
  have hhalf : (Real.log (N : ℝ) / 2) ^ (1 + 2 * ε)
      = Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε) := by
    rw [Real.div_rpow hL0.le (by norm_num), hsplit]
  have hD : 0 < Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε) :=
    div_pos (mul_pos hA hB) hK
  have hden : Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε)
      ≤ ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε) := by
    rw [← hhalf]
    exact Real.rpow_le_rpow (by positivity) hx (by linarith)
  have h1 : 2 * C * (N : ℝ) / ((2 ^ j : ℕ) : ℝ) ^ (1 + 2 * ε)
      ≤ 2 * C * (N : ℝ) / (Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε)) :=
    div_le_div_of_nonneg_left (by positivity) hD hden
  refine h1.trans ?_
  rw [div_le_div_iff₀ hD hA]
  have h7 : (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε) * (2 * C * (2 : ℝ) ^ (1 + 2 * ε))
      ≤ (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε :=
    mul_le_mul_of_nonneg_left h6 (mul_pos hNpos hA).le
  have h8 : (N : ℝ) * (Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε))
      = (N : ℝ) * Real.log (N : ℝ) ^ (1 + ε) * Real.log (N : ℝ) ^ ε / (2 : ℝ) ^ (1 + 2 * ε) := by ring
  rw [h8, le_div_iff₀ hK]
  linarith
