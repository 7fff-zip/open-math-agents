import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3
import Mathlib

-- Proof adapted from the identical merged step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H2.

-- Proof adapted from the identical merged step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H2.R3.H2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H2 := by
  intro n hpos hprod
  have hge1 : ∀ p ∈ n.primeFactors.erase 2, 1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    obtain ⟨k, hk⟩ := (hpr.odd_of_ne_two hp2).pow (n := n.factorization p)
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp hdvd
  have hf := congrArg (fun x => x.factorization 2) hprod
  rw [Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by omega) hpos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self] at hf
  have hsub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)
  have hcard : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc (n.primeFactors.erase 2).card
        = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum hge1
  omega
