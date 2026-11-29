import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R12.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R12.H1.R1
-- Credit: @futurum-dev

/-! Take m = Nat.log 2 N and j = Nat.log 2 (m + 1). Then 2^(m+1) = 2 * 2^m <= 2N, and
log N < (m + 1) log 2 < 2^(j+1) log 2. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1.H1 := by
  intro N hN
  have h0 := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : Nat.log 2 N + 1 < 2 ^ (Nat.log 2 (Nat.log 2 N + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨Nat.log 2 N, Nat.log 2 (Nat.log 2 N + 1), h0, h1,
    Nat.pow_log_le_self 2 (by omega), h2, ?_, ?_⟩
  · have h3 : 2 ^ (Nat.log 2 N + 1) ≤ 2 * N := by rw [pow_succ]; omega
    exact_mod_cast h3
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h3 : Real.log N < Real.log ((2 : ℝ) ^ (Nat.log 2 N + 1)) :=
      Real.log_lt_log hN0 (by exact_mod_cast h1)
    rw [Real.log_pow] at h3
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h4 : ((Nat.log 2 N + 1 : ℕ) : ℝ) < ((2 ^ (Nat.log 2 (Nat.log 2 N + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    exact h3.trans (mul_lt_mul_of_pos_right h4 hl2)
