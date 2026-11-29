import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_oddp1 (p q r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ r) : 0 < r ∧ Nat.Coprime q p := by
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hd
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
      exact absurd this hp2
    · exact h
  refine ⟨hr, ?_⟩
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hq
  have h1 : p ∣ q ^ r := dvd_pow hq hr.ne'
  have : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

private lemma od_sqm4 (p q r : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hr : Even r) (hd : p ∣ 1 + q ^ r) : p % 4 = 1 := by
  haveI := Fact.mk hp
  obtain ⟨s, rfl⟩ := hr
  have hz : ((1 + q ^ (s + s) : ℕ) : ZMod p) = 0 := by
    first
    | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hd
    | exact (ZMod.natCast_eq_zero_iff_dvd _ p).mpr hd
    | exact (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨(q : ZMod p) ^ s, by linear_combination (-1 : ZMod p) * hz⟩
  have h3 := (ZMod.exists_sq_eq_neg_one_iff).mp hsq
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2.H1
  intro p q r hp hp2 h
  have hd : p ∣ 1 + q ^ r := (dvd_pow_self p two_ne_zero).trans h
  obtain ⟨h1, h2⟩ := od_oddp1 p q r hp hp2 hd
  exact ⟨h1, h2, fun hr => od_sqm4 p q r hp hp2 hr hd⟩

end ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R3_H2_R2_H1.leaf
