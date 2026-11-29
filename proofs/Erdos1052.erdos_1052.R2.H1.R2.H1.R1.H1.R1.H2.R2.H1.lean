import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R2.H1 := by
  intro p q e hp hodd hdvd2
  have hdvd : p ∣ 1 + q ^ e := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd2
  have hepos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hcop : Nat.Coprime q p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpq
    exact hp.not_dvd_one ((Nat.dvd_add_left (hpq.trans (dvd_pow_self q (by omega)))).mp hdvd)
  refine ⟨hepos, hcop, ?_⟩
  rintro ⟨k, hk⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hz : ((1 + q ^ (k + k) : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (hk ▸ hdvd)
  have hsq : ((q : ZMod p) ^ k) ^ 2 = -1 := by
    rw [← pow_mul, mul_two]
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(q : ZMod p) ^ k, by simpa [sq] using hsq.symm⟩
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hodd
  omega
