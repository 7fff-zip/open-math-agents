import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
import Mathlib

-- Proof of step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2
-- Credit: @DPS0340

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T _hD _ha hT hbal p hpT r hr hr3 hrp
  have hr_lhs : r ∣ (2 ^ a + 1) * (∏ q ∈ T, (1 + q)) :=
    (hrp.trans (Finset.dvd_prod_of_mem (fun q => 1 + q) hpT)).trans (dvd_mul_left _ _)
  rw [hbal, mul_assoc] at hr_lhs
  have hr2 : r ≠ 2 := by omega
  have hcop : Nat.Coprime r (2 ^ (a + 1 - k)) :=
    (hr.coprime_iff_not_dvd.mpr fun h =>
      hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)).pow_right _
  have hr_rhs : r ∣ D * ∏ q ∈ T, q := hcop.dvd_of_dvd_mul_left hr_lhs
  rcases hr.dvd_mul.mp hr_rhs with hD' | hP'
  · exact Or.inl hD'
  · obtain ⟨q, hqT, hrq⟩ := (hr.prime.dvd_finsetProd_iff id).mp hP'
    have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr (hT q hqT).1).mp hrq
    exact Or.inr (heq ▸ hqT)
