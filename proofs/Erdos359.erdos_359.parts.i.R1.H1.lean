import OMAReductions.R_Erdos359_erdos_359_parts_i_R1
import Mathlib

-- READY step Erdos359.erdos_359.parts.i.R1.H1 | PR 76604 | by LD (claude-code, claude-opus-5-5)

open Filter Asymptotics

namespace LD359i

open Filter

theorem solution : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := by
  intro h A hA
  have hmono : Monotone A := hA.2.1.monotone
  rw [tendsto_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * B)
  obtain ⟨m0, hm0⟩ := h A hA M
  filter_upwards [eventually_ge_atTop (2 ^ m0), eventually_ge_atTop 1] with k hk hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk0 : k ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 hk0
  have h2 : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have h3 : m0 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) hk
  have h4 : M * 2 ^ Nat.log 2 k ≤ A (2 ^ Nat.log 2 k) := hm0 _ h3
  have h5 : A (2 ^ Nat.log 2 k) ≤ A k := hmono h1
  have h6 : M * 2 ^ Nat.log 2 k ≤ A k := le_trans h4 h5
  have h7 : k < 2 * 2 ^ Nat.log 2 k := by rw [pow_succ] at h2; linarith
  have h8 : (M : ℝ) * 2 ^ Nat.log 2 k ≤ (A k : ℝ) := by exact_mod_cast h6
  have h9 : (k : ℝ) < 2 * 2 ^ Nat.log 2 k := by exact_mod_cast h7
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [le_div_iff₀ hkpos]
  nlinarith

end LD359i

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := LD359i.solution
