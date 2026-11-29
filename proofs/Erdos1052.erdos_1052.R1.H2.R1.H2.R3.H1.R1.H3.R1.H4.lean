import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R1_H3_R1.H4 := by
  refine ⟨8, ?_⟩
  intro n _hn _hsq S _hq1 _hq2 _hq3 _h4le _h4dvd hord _hfact _hex P _hcard _hdvd _hq hmod
  let a := padicValNat 2 n
  have ha_eq : 2 ^ a.factorization 2 = a := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self a 2
    rw [hord, mul_one] at h1
    exact h1
  have hk_le : a.factorization 2 ≤ 3 := by
    by_contra hgt
    have hd16 : 2 ^ 4 ∣ a := by
      rw [← ha_eq]
      exact pow_dvd_pow 2 (by omega)
    change a % 16 = _ at hmod
    omega
  calc
    a = 2 ^ a.factorization 2 := ha_eq.symm
    _ ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hk_le
    _ = 8 := by decide
