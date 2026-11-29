import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1
import Mathlib

-- READY step Erdos1206.erdos_1206.parts.i.R1.H1 | PR 74573 | by LB3 (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1.H1 := by
  rintro ⟨K, hK, h⟩
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (K : ℝ), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  obtain ⟨A, hA, hS, hcard⟩ := h N hN
  refine ⟨A.image (fun n => n ^ 3), Finset.image_subset_image hA, ?_, ?_⟩
  · intro x hx y hy z hz w hw hxz
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy hz hw
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    obtain ⟨c, hc, rfl⟩ := hz
    obtain ⟨d, hd, rfl⟩ := hw
    rcases hS a ha c hc b hb d hd hxz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
    · right; exact ⟨by rw [h1], by rw [h2]⟩
  · rw [Finset.card_image_of_injective _ (Nat.pow_left_injective (by norm_num : (3 : ℕ) ≠ 0))]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKR]
    have : (N : ℝ) ≤ K * A.card := by exact_mod_cast hcard
    linarith
