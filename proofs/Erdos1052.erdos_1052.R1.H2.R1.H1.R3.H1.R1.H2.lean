import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1.H2 := by
  intro n hn ha1 S _ P hbal
  set a := padicValNat 2 n
  have haeq : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2m : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hd : 2 ^ a + 1 ∣ 2 ^ (a + 1) * (n / 2 ^ a) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd,
      ← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m
  have hc2 : (2 ^ a + 1).Coprime (2 ^ (a + 1)) := by
    apply Nat.Coprime.pow_right
    obtain ⟨k, hk⟩ := dvd_pow_self 2 (by omega : a ≠ 0)
    rw [Nat.coprime_two_right, Nat.odd_iff]; omega
  refine ⟨hc2.dvd_of_dvd_mul_left hd, fun q hq => ?_⟩
  have hqd : q ^ n.factorization q ∣
      (1 + 2 ^ a) * (∏ r ∈ S, (1 + r ^ n.factorization r)) * ∏ p ∈ P, (1 + p) := by
    rw [hbal]
    exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
  rw [← Finset.mul_prod_erase S _ hq, mul_left_comm (1 + 2 ^ a),
    mul_assoc (1 + q ^ n.factorization q)] at hqd
  have hcop : (q ^ n.factorization q).Coprime (1 + q ^ n.factorization q) := by
    simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact hcop.dvd_of_dvd_mul_left hqd
