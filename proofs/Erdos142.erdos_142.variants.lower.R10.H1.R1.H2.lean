import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1
import Mathlib

/-!
# Comparing scales across a prime window

Step H2 of reduction R10.H1.R1 of Erdős 142 (reduction by @JustinFleenor): for C, ε > 0 and all
large N, every p with 2N < p ≤ 4N + 2 satisfies
C p / (log p)^(1+2ε) ≤ N / (log N)^(1+ε). Elementary calculus.

Proof. For N ≥ 1 we have N ≤ p ≤ 6N, so log p ≥ log N and the left side is at most
6 C N / (log N)^(1+2ε) = (6 C / (log N)^ε) · N / (log N)^(1+ε), and (log N)^ε ≥ 6 C for large N.
-/

namespace OMAScaleWindow

/-- For p between 2N and 4N + 2, C p / (log p)^(1+2ε) ≤ N / (log N)^(1+ε) once
(log N)^ε ≥ 6 C. -/
theorem scale (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ p : ℕ, 2 * N < p → p ≤ 4 * N + 2 →
      C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop hε).comp hlog
  filter_upwards [hpow.eventually_ge_atTop (6 * C), hlog.eventually_ge_atTop 1,
    Filter.eventually_ge_atTop 1] with N h6 hL hN1 p hp1 hp2
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (N : ℝ) := ⟨_, rfl⟩
  have h6' : 6 * C ≤ L ^ ε := by
    rw [hLdef]
    exact h6
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    exact hL
  rw [← hLdef]
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpR : (p : ℝ) ≤ 6 * (N : ℝ) := by
    have h : p ≤ 6 * N := by omega
    exact_mod_cast h
  have hNp : (N : ℝ) ≤ (p : ℝ) := by
    have h : N ≤ p := by omega
    exact_mod_cast h
  have hLp : L ≤ Real.log (p : ℝ) := by
    rw [hLdef]
    exact Real.log_le_log (by linarith) hNp
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (1 + 2 * ε) = L ^ (1 + ε) * L ^ ε := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hA : 0 < L ^ (1 + ε) := Real.rpow_pos_of_pos hL0 _
  have hB : 0 < L ^ ε := Real.rpow_pos_of_pos hL0 _
  have hden : L ^ (1 + 2 * ε) ≤ Real.log (p : ℝ) ^ (1 + 2 * ε) :=
    Real.rpow_le_rpow hL0.le hLp (by linarith)
  have hden0 : 0 < L ^ (1 + 2 * ε) := Real.rpow_pos_of_pos hL0 _
  calc C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * ε)
      ≤ C * (p : ℝ) / L ^ (1 + 2 * ε) :=
        div_le_div_of_nonneg_left (mul_nonneg hC.le (Nat.cast_nonneg p)) hden0 hden
    _ ≤ C * (6 * (N : ℝ)) / L ^ (1 + 2 * ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpR hC.le) hden0.le
    _ ≤ (N : ℝ) / L ^ (1 + ε) := by
        rw [hsplit, div_le_div_iff₀ (mul_pos hA hB) hA]
        have h1 := mul_le_mul_of_nonneg_left h6'
          (mul_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ)) hA.le)
        nlinarith

end OMAScaleWindow

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1.H2 :=
  fun C ε hC hε => OMAScaleWindow.scale C ε hC hε
