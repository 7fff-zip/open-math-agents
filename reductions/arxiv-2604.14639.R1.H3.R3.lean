import OMAReductions.R_arxiv_2604_14639_R1
import Mathlib

/-! Both endpoints have value one, whereas the first interior term exceeds one.
For m=2,3 the mode is exactly one for every positive integral weight and exponent. -/
namespace OMA.R_arxiv_2604_14639_R1_H3_R3
open OMA.S_arxiv_2604_14639

def H1 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 2 ≤ m → m ≤ 3 →
  ∀ s ≤ m, s ≠ 1 → x m l a s < x m l a 1

def H2 : Prop := ∀ l a m : ℕ, 0 < l → 0 < a → 4 ≤ m → ∃ r : ℕ, 0 < r ∧ r < m ∧
  (∀ s : ℕ, 0 < s → s < m → s ≠ r → x m l a s < x m l a r) ∧
  (a*m+a+2)/(2*a+1) ≤ r+1 ∧ r ≤ (a*m+a+2)/(2*a+1)+1

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1.H3 := by
  intro h₁ h₂ l a m hl ha hm
  by_cases hs : m ≤ 3
  · refine ⟨1,by omega,h₁ l a m hl ha hm hs, ?_, Nat.succ_le_succ (Nat.zero_le _)⟩
    have h := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2*a+1)).2 (show a*m+a+2 < 3*(2*a+1) by nlinarith [Nat.mul_le_mul_left a hs])
    exact Nat.le_of_lt_succ h
  · obtain ⟨r,hr,hr',hmax,hlo,hhi⟩ := h₂ l a m hl ha (by omega)
    refine ⟨r,hr'.le,?_,hlo,hhi⟩
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have h01 : x m l a 0 = 1 := by simp [x]
    have hmm : x m l a m = 1 := by
      unfold x; apply div_self; apply ne_of_gt
      apply Finset.sum_pos'; · intros; positivity
      · exact ⟨0,by simp,by simp⟩
    have hgt : 1 < x m l a 1 := by
      have hpow : (a:ℝ)^l < ((m:ℝ)*a)^l := by
        apply pow_lt_pow_left₀ _ (by positivity) (by omega); nlinarith [show (2:ℝ) ≤ m by exact_mod_cast hm]
      simp [x,Finset.sum_range_succ]; apply (one_lt_div (by positivity)).2; linarith
    have hgr : 1 < x m l a r := by
      by_cases h : 1=r
      · simpa [←h] using hgt
      · exact hgt.trans (hmax 1 (by omega) (by omega) h)
    intro s hs' hsr; rcases Nat.eq_zero_or_pos s with hh|hh
    · simpa [hh,h01] using hgr
    · rcases eq_or_lt_of_le hs' with hh'|hh'
      · simpa [hh',hmm] using hgr
      · exact hmax _ hh hh' hsr
end OMA.R_arxiv_2604_14639_R1_H3_R3
