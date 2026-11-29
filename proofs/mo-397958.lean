import OMAStatements.S_mo_397958
import Mathlib

-- Problem: mo-397958, is every finite symmetric arithmetic set a union of arithmetic
-- progressions containing both -1 and 1?
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- No. A = {-1, -1/2, -1/4, 0, 1/4, 1/2, 1} is an arithmetic set: -1/2 = (-1 + 0)/2,
-- -1/4 = (-1/2 + 0)/2, 0 = (-1 + 1)/2, 1/4 = (0 + 1/2)/2, 1/2 = (0 + 1)/2. A progression
-- -1 + 2 i / n containing 1/4 has 8 i = 5 n, so n ≥ 8; its second point -1 + 2/n then lies
-- strictly between -1 and -1/2, hence not in A.

open OMA.S_mo_397958 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397958.main) := by
  intro h
  obtain ⟨n, hn, hm, hs⟩ := h ({-1, -1 / 2, -1 / 4, 0, 1 / 4, 1 / 2, 1} : Finset ℝ)
    ⟨by norm_num, by simp, by simp, fun a => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (h | h | h | h | h | h | h) <;> norm_num [h] <;> simp [neg_eq_iff_eq_neg.mp h] <;> norm_num,
     by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num⟩ (1 / 4) (by simp)
  have h2 := hs (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega : 1 < n + 1)))
  simp [endpointAP] at hm h2
  obtain ⟨i, -, hi⟩ := hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h8 : (8 * i : ℝ) = 5 * n := by field_simp at hi; linarith
  have h8n : 8 * i = 5 * n := by exact_mod_cast h8
  have : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have : 2 / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn']; linarith
  have : 0 < 2 / (n : ℝ) := by positivity
  rcases h2 with h | h | h | h | h | h | h <;> linarith
