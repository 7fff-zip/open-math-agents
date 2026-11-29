import OMAReductions.R_Erdos687_erdos_687_parts_iii_R5
import Mathlib

-- READY step Erdos687.erdos_687.parts.iii.R5.H1 | PR 76403 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos687_erdos_687_parts_iii_R5.H1 := by
  intro hyp ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk1 : 1 ≤ k := by
    have : 0 < k := by exact_mod_cast hk0
    omega
  have hkε : 1 / (k : ℝ) ≤ ε := by
    rw [div_le_iff₀ hk0]
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨X, hX⟩ := hyp k hk1
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [Filter.eventually_ge_atTop (max X 1)] with x hx
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hbound : ∀ y ∈ {y : ℕ | Green46.IsCoveredByResidues x y}, y ^ k ≤ x ^ (k + 1) :=
    fun y hy => hX x hxX y hy
  have hbdd : BddAbove {y : ℕ | Green46.IsCoveredByResidues x y} := by
    refine ⟨x ^ (k + 1), fun y hy => ?_⟩
    have h1 := hbound y hy
    rcases Nat.eq_zero_or_pos y with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · exact le_trans (Nat.le_self_pow (by omega) y) h1
  have hne : ({y : ℕ | Green46.IsCoveredByResidues x y}).Nonempty :=
    ⟨0, ⟨fun _ => 0, fun m hm => by simp at hm⟩⟩
  have hmem := Nat.sSup_mem hne hbdd
  have hY : (Erdos687.Y x) ^ k ≤ x ^ (k + 1) := hbound _ hmem
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hYR : ((Erdos687.Y x : ℝ)) ^ k ≤ (x : ℝ) ^ (k + 1) := by exact_mod_cast hY
  have hY0 : (0 : ℝ) ≤ Erdos687.Y x := Nat.cast_nonneg _
  have hkne : (k : ℝ) ≠ 0 := hk0.ne'
  have step1 : (Erdos687.Y x : ℝ) ≤ (x : ℝ) ^ (((k : ℝ) + 1) / k) := by
    have e1 : (Erdos687.Y x : ℝ) = (((Erdos687.Y x : ℝ)) ^ k) ^ ((k : ℝ)⁻¹) := by
      rw [Real.pow_rpow_inv_natCast hY0 (by omega)]
    have e2 : (x : ℝ) ^ (((k : ℝ) + 1) / k) = ((x : ℝ) ^ (k + 1)) ^ ((k : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [e1, e2]
    exact Real.rpow_le_rpow (by positivity) hYR (by positivity)
  have step2 : (x : ℝ) ^ (((k : ℝ) + 1) / k) ≤ (x : ℝ) ^ (1 + ε) := by
    apply Real.rpow_le_rpow_of_exponent_le hxR
    have : ((k : ℝ) + 1) / k = 1 + 1 / k := by field_simp
    rw [this]
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hY0,
    abs_of_nonneg (by positivity), one_mul]
  exact le_trans step1 step2
