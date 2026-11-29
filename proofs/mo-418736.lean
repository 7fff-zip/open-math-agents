import OMAStatements.S_mo_418736
import Mathlib

-- Disproof: for any unital algebra norms, x = (3/2) • 1 lies in both balls around 1
-- (N (x - 1) = N ((1/2) • 1) = 1/2), but x = α • 1 forces α = 3/2, so |α| > 1.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418736.main) := by
  rintro ⟨A, _, _, N₁, N₂, -, h1, h2, h⟩
  have hx : ((3 / 2 : ℂ) • (1 : A)) - 1 = (1 / 2 : ℂ) • (1 : A) := by
    rw [show (1 / 2 : ℂ) = 3 / 2 - 1 by norm_num, sub_smul, one_smul]
  have e1 : N₁ (((3 / 2 : ℂ) • (1 : A)) - 1) < 1 := by
    rw [hx, map_smul_eq_mul, h1]; norm_num
  have e2 : N₂ (((3 / 2 : ℂ) • (1 : A)) - 1) < 1 := by
    rw [hx, map_smul_eq_mul, h2]; norm_num
  obtain ⟨α, -, hα, heq⟩ := h _ e1 e2
  have h0 : N₁ (((3 / 2 : ℂ) - α) • (1 : A)) = 0 := by
    rw [sub_smul, heq, sub_self, map_zero]
  rw [map_smul_eq_mul, h1, mul_one, norm_eq_zero, sub_eq_zero] at h0
  rw [← h0] at hα
  norm_num at hα
