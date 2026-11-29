import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2
import Mathlib

/-! The unitary perfect number plays no role in this step. If `q ^ j` divides the binary exponent
`m`, the step's own hypothesis at `t = q ^ j` says every prime factor of `(4 ^ (q ^ j) + 1) / 5`
is `1` modulo `12`. So the step follows from a statement about `q` alone: some level `j` carries a
prime factor that is not `1` modulo `12`. The two hypotheses are the two residue classes of `q`
modulo `8`. Congruences do not settle them: each quotient
`(4 ^ (q ^ i) + 1) / (4 ^ (q ^ (i - 1)) + 1)` is `1` modulo `12`. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R2.H2
-- Credit: @goncalomsdias

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2_H2_R1

-- For q = 1 mod 8, some (4^(q^j)+1)/5 has a prime factor that is not 1 mod 12.
def H1 : Prop := ∀ q : ℕ, q.Prime → 100 ≤ q → q % 8 = 1 →
  ∃ j p : ℕ, p.Prime ∧ p ∣ (4 ^ (q ^ j) + 1) / 5 ∧ p % 12 ≠ 1

-- For q = 3 mod 8, some (4^(q^j)+1)/5 has a prime factor that is not 1 mod 12.
def H2 : Prop := ∀ q : ℕ, q.Prime → 100 ≤ q → q % 8 = 3 →
  ∃ j p : ℕ, p.Prime ∧ p ∣ (4 ^ (q ^ j) + 1) / 5 ∧ p % 12 ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2.H2 := by
  intro h1 h2 q hq hq100 hq8
  have core : ∃ j p : ℕ, p.Prime ∧ p ∣ (4 ^ (q ^ j) + 1) / 5 ∧ p % 12 ≠ 1 := by
    rcases hq8 with h | h
    · exact h1 q hq hq100 h
    · exact h2 q hq hq100 h
  obtain ⟨j, p, hp, hpd, hp12⟩ := core
  refine ⟨j, ?_⟩
  intro n _ _ _ m hm _ _ hall
  by_contra hlt
  have hlt' : j ≤ m.factorization q := by omega
  have hm0 : m ≠ 0 := by omega
  have hdvd : q ^ j ∣ m := (hq.pow_dvd_iff_le_factorization hm0).mpr hlt'
  have hodd : Odd (q ^ j) := (hq.odd_of_ne_two (by omega)).pow
  have h5 : ¬ 5 ∣ q ^ j := by
    intro h
    have h' := Nat.prime_five.dvd_of_dvd_pow h
    have h'' := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp h'
    omega
  exact hp12 ((hall (q ^ j) hodd h5 hdvd).2 p hp hpd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R2_H2_R1
