import OMAReductions.R_arxiv_2511_19744_R2_H1_R1
import Mathlib

/-! Each new prime either witnesses the Toda condition or enlarges the product
known to divide the putative counterexample. -/
open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R2

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H1_R1.H1 := by
  intro n d q hd hp hq hnew hprev
  by_cases hqn : q ∣ n
  · exact Or.inl ((hp.coprime_iff_not_dvd.mpr hnew).symm.mul_dvd_of_dvd_of_dvd hd hqn)
  · refine Or.inr ⟨q, by omega, isTodaPrime_of hp (hp.odd_of_ne_two (by omega)) ?_ hqn⟩
    exact dvd_trans hprev (Nat.mul_dvd_mul_left 4 hd)
