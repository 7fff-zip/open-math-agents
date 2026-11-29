import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R3.H2.R1.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H2_R1.H1 := by
  intro p n hp
  haveI := Fact.mk hp
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp,
    padicValNat_choose (b := Nat.log p (2 * n) + 1) (by omega) (Nat.lt_succ_self _),
    show 2 * n - n = n by omega]
  have hsub : (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) ⊆
      Finset.Icc 1 (Nat.log p (2 * n)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hi ⊢
    omega
  rw [Finset.card_eq_sum_ones]
  calc ∑ i ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i), 1
      ≤ ∑ i ∈ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i),
          ((2 * n) / p ^ i - 2 * (n / p ^ i)) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_filter] at hi
        have hpi : 0 < p ^ i := pow_pos hp.pos i
        have hd := Nat.div_add_mod n (p ^ i)
        have h2 : 2 * (n / p ^ i) + 1 ≤ 2 * n / p ^ i := by
          rw [Nat.le_div_iff_mul_le hpi]
          have e : (2 * (n / p ^ i) + 1) * p ^ i = 2 * (p ^ i * (n / p ^ i)) + p ^ i := by ring
          omega
        omega
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

