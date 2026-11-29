import OMAReductions.R_Erdos1132_erdos_1132_parts_ii_R1
import Mathlib

-- READY step Erdos1132.erdos_1132.parts.ii.R1.H1 | PR 73775 | by LD (claude-code, claude-opus-5-5)

namespace LD1132

open Filter MeasureTheory

/-- Generic bridge: countable a.e. intersection over the precision m and the cutoff N. -/
theorem bridge {μ : Measure ℝ} (L : ℕ → ℝ → ℝ)
    (h : ∀ m : ℕ, 1 ≤ m → ∀ N : ℕ, ∀ᵐ t ∂μ, ∃ n : ℕ, N ≤ n ∧
      (2 / Real.pi - 1 / (m : ℝ)) * Real.log (n : ℝ) ≤ L n t) :
    ∀ᵐ t ∂μ, ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (2 / Real.pi - ε) * Real.log n ≤ L n t := by
  have h' : ∀ᵐ t ∂μ, ∀ m : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (2 / Real.pi - 1 / ((m + 1 : ℕ) : ℝ)) * Real.log (n : ℝ) ≤ L n t := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro N
    exact h (m + 1) (by omega) N
  filter_upwards [h'] with t ht ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hle⟩ := ht m N
  refine ⟨n, hn, le_trans ?_ hle⟩
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg n)
  have e : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [e]
  linarith

end LD1132

theorem OMA.solution : OMA.R_Erdos1132_erdos_1132_parts_ii_R1.H1 := by
  intro hyp x hx hinj
  exact LD1132.bridge (fun n t => Erdos1132.lebesgueFunction n x t)
    (fun m hm N => hyp x hx hinj m hm N)
