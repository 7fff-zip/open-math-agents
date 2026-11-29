import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4

/-!
Erdős 1052, odd part bound for unitary perfect numbers with at least four distinct prime factors.

H1 states the 2-adic valuation lower bound: every unitary perfect number with k distinct prime
factors (k at least 4) is divisible by 2 ^ (k - 2).
H2 states the Subbarao and Warren (1966) exclusion of four distinct prime factors.
H3 retains the remaining open core: boundedness of the odd part for unitary perfect numbers with
at least five distinct prime factors and divisibility by 8.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    2 ^ (n.primeFactors.card - 2) ∣ n

def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 4

def H3 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card → 8 ∣ n →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3
  obtain ⟨M, hM⟩ := h3
  refine ⟨M, fun n hn hc => ?_⟩
  have hne4 := h2 n hn
  have h5 : 5 ≤ n.primeFactors.card := by omega
  have hpow := h1 n hn hc
  have h8 : 8 ∣ n := dvd_trans (pow_dvd_pow 2 (by omega : 3 ≤ n.primeFactors.card - 2)) hpow
  exact hM n hn h5 h8

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4_H2_R3
