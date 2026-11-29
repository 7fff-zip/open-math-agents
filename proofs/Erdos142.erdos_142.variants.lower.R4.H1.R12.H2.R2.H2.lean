import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2
import Mathlib

/-!
# A polynomial in log log N is eventually below log N

Step H2 of reduction R4.H1.R12.H2.R2 of Erdős 142 (reduction by @bennybuoy): for every real C
and natural D, eventually C (1 + log ((log N)^2))^D < log N. Elementary calculus.

Proof. Put x = log N, which tends to infinity. For x ≥ e we have 1 ≤ log x, so
1 + log x^2 = 1 + 2 log x ≤ 3 log x and the left side is at most (|C| + 1) 3^D (log x)^D.
Since (log x)^D = o(x), eventually 2 (|C| + 1) 3^D (log x)^D ≤ x, and x > 0.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2.H2 := by
  intro C D
  have hK : (0 : ℝ) < 2 * (|C| + 1) * 3 ^ D := by positivity
  have hc : (0 : ℝ) < 1 / (2 * (|C| + 1) * 3 ^ D) := one_div_pos.mpr hK
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := D)).bound hc
  have hx : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hx.eventually hlo,
    hx.eventually (Filter.eventually_ge_atTop (Real.exp 1))] with N h1 h2
  obtain ⟨x, hxe⟩ : ∃ x, x = Real.log (N : ℝ) := ⟨_, rfl⟩
  rw [← hxe] at h1 h2 ⊢
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hx1 : 1 ≤ Real.log x := by
    have h3 := Real.log_le_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at h3
  have e1 : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]; norm_num
  have hb : (1 + Real.log (x ^ 2)) ^ D ≤ 3 ^ D * Real.log x ^ D := by
    rw [e1, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) D
  have hY0 : 0 ≤ (1 + Real.log (x ^ 2)) ^ D := by
    rw [e1]; exact pow_nonneg (by linarith) D
  have hL0 : 0 ≤ Real.log x ^ D := pow_nonneg (by linarith) D
  simp only [id_eq, Real.norm_eq_abs] at h1
  rw [abs_of_nonneg hL0, abs_of_pos hxpos] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 hK.le
  have h4 : 2 * (|C| + 1) * 3 ^ D * (1 / (2 * (|C| + 1) * 3 ^ D) * x) = x := by
    field_simp
  rw [h4] at h3
  have h5 : C * (1 + Real.log (x ^ 2)) ^ D ≤ (|C| + 1) * (3 ^ D * Real.log x ^ D) := by
    calc C * (1 + Real.log (x ^ 2)) ^ D
        ≤ |C| * (1 + Real.log (x ^ 2)) ^ D := mul_le_mul_of_nonneg_right (le_abs_self C) hY0
      _ ≤ (|C| + 1) * (1 + Real.log (x ^ 2)) ^ D :=
          mul_le_mul_of_nonneg_right (by linarith) hY0
      _ ≤ (|C| + 1) * (3 ^ D * Real.log x ^ D) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
  linarith
