import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R3_H2_R1.H1 := by
  intro p q r hp hodd hdvd
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hcop : Nat.Coprime q p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    have hpqr : p ∣ q ^ r := hpq.trans (dvd_pow_self q (by omega))
    have hp1 : p ∣ 1 := (Nat.dvd_add_left hpqr).mp hdvd
    exact hp.not_dvd_one hp1
  exact ⟨hrpos, hcop⟩
