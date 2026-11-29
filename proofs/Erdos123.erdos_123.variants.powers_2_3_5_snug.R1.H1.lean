import OMAReductions.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1
import Mathlib

-- READY step Erdos123.erdos_123.variants.powers_2_3_5_snug.R1.H1 | PR 77386 | by LD (claude-code, claude-opus-5-5)

open Filter
open Submonoid
open scoped Pointwise

namespace LD123

open Submonoid
open scoped Pointwise

theorem solution : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1 := by
  intro hyp ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hyp (m + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨A, hA5, hAk, hAsum⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hAsum
    have := le_trans (le_max_right _ _) hn
    omega
  refine ⟨A, ?_, ⟨hne, ?_⟩, hAsum⟩
  · intro x hx
    obtain ⟨a, b, c, rfl⟩ := hA5 x (Finset.mem_coe.mp hx)
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩) ⟨c, rfl⟩
  · intro a ha
    have hmin := Finset.min'_mem A hne
    have h1 := hAk (A.min' hne) hmin a ha
    obtain ⟨p, q, r, hpqr⟩ := hA5 _ hmin
    have hpos : 0 < A.min' hne := by
      rw [hpqr]; positivity
    have hposR : (0 : ℝ) < (A.min' hne : ℝ) := by exact_mod_cast hpos
    have h1R : ((m + 1 : ℕ) : ℝ) * (a : ℝ) < ((m + 1 + 1 : ℕ) : ℝ) * (A.min' hne : ℝ) := by
      exact_mod_cast h1
    push_cast at h1R
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (1 : ℝ) / ((m : ℝ) + 1) * (A.min' hne : ℝ) ≤ ε * (A.min' hne : ℝ) :=
      mul_le_mul_of_nonneg_right hm.le hposR.le
    have key : (a : ℝ) < (1 + 1 / ((m : ℝ) + 1)) * (A.min' hne : ℝ) := by
      have e : (1 + 1 / ((m : ℝ) + 1)) * (A.min' hne : ℝ) =
          ((m : ℝ) + 1 + 1) * (A.min' hne : ℝ) / ((m : ℝ) + 1) := by
        field_simp
      rw [e, lt_div_iff₀ hm1]
      nlinarith
    calc (a : ℝ) < (1 + 1 / ((m : ℝ) + 1)) * (A.min' hne : ℝ) := key
      _ ≤ (1 + ε) * (A.min' hne : ℝ) := by nlinarith

end LD123

theorem OMA.solution : OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1.H1 := LD123.solution
