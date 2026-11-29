import OMAReductions.R_arxiv_2604_14639_R1_H3_R3
import Mathlib

/-! At m=3 the cross-product difference between the first two interior terms is
(2^l-1) A + (1+3^l(2^l-2)) A^2, with A=a^l. Both summands are positive. -/
open OMA.S_arxiv_2604_14639

theorem OMA.solution : OMA.R_arxiv_2604_14639_R1_H3_R3.H1 := by
  intro l a m hl ha hm hm' s hs hne
  have ha' : 0 < (a:ℝ)^l := by positivity
  have h₂ : (2:ℝ) ≤ 2^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ l by omega))
  have h₃ : (3:ℝ) ≤ 3^l := by simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (show 1 ≤ l by omega))
  have hgt : 1 < x m l a 1 := by
    have hh : (a:ℝ)^l < ((m:ℝ)*a)^l := by
      apply pow_lt_pow_left₀ _ (by positivity) (by omega); nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm,show (0:ℝ) < a by exact_mod_cast ha]
    simp [x,Finset.sum_range_succ]; apply (one_lt_div (by positivity)).2; linarith
  by_cases hh : s=0
  · simpa [hh,x] using hgt
  by_cases hsm : s=m
  · have he : x m l a m = 1 := by
      unfold x; apply div_self; apply ne_of_gt
      apply Finset.sum_pos'; · intros; positivity
      · exact ⟨0,by simp,by simp⟩
    simpa [hsm,he] using hgt
  have hm3 : m=3 := by omega
  have hs2 : s=2 := by omega
  subst m; subst s
  have hc : 1 + (3:ℝ)^l*((2:ℝ)^l-2) > 0 := by nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 3^l) (sub_nonneg.mpr h₂)]
  have eqpow : ((a:ℝ)^2)^l = ((a:ℝ)^l)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  norm_num [x,Finset.sum_range_succ,mul_pow,eqpow,Nat.choose] 
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_pos (show 0 < (2:ℝ)^l-1 by linarith) ha', mul_pos hc (sq_pos_of_pos ha')]
