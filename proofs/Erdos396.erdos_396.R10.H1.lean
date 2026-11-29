import OMAReductions.R_Erdos396_erdos_396_R10
import Mathlib

namespace OMAA6deR10H1

theorem main : ∀ k n : ℕ, k < n →
    (Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n →
      ∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    ((∀ p : ℕ, p.Prime → p = 2 ∨ 3 * p ≤ 2 * n →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) →
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n) := by
  intro k n hkn
  have hd0 : Nat.descFactorial n (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have hc0 : Nat.centralBinom n ≠ 0 := Nat.centralBinom_ne_zero n
  constructor
  · intro hdvd p hp hp3 hbig hpd
    have hpn : p ≤ n := by
      have hle : Nat.descFactorial n (k + 1) ∣ n.factorial :=
        ⟨(n - (k + 1)).factorial, by rw [mul_comm]; exact (Nat.factorial_mul_descFactorial (by omega)).symm⟩
      have := (Nat.Prime.dvd_factorial hp).mp (dvd_trans hpd hle)
      exact this
    have hn2 : 2 < n := by omega
    have h0 := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn2 hpn hbig
    have hpc : p ∣ Nat.centralBinom n := dvd_trans hpd hdvd
    have : 0 < (Nat.centralBinom n).factorization p :=
      (Nat.Prime.factorization_pos_of_dvd hp hc0 hpc)
    omega
  · intro hsmall hbig
    rw [← Nat.factorization_le_iff_dvd hd0 hc0]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p = 2 ∨ 3 * p ≤ 2 * n
      · exact hsmall p hp h
      · push Not at h
        have hp3 : 3 ≤ p := by
          have := hp.two_le; omega
        have hnd := hbig p hp hp3 (by omega)
        rw [Nat.factorization_eq_zero_of_not_dvd hnd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMAA6deR10H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10.H1 := OMAA6deR10H1.main
