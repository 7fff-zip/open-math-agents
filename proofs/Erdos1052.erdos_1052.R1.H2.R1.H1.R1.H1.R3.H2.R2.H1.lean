import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R2.H1: for a unitary perfect n whose odd part is not
-- squarefree, take the 2-adic valuation of the product of 1 + p^(a_p) over the primes of n, which is 2n, and split
-- the odd primes into P (exponent 1) and Q (exponent at least 2). Q is nonempty, since otherwise every odd prime of
-- n has exponent 1 and n / 2^v2(n) is squarefree.
-- The valuation split is adapted from the merged proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean
-- (Jiho Lee, DPS0340), run with prod_eq_two_mul and two_dvd_of_isUnitaryPerfect of
-- reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean.

namespace Desk2R62953H1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

theorem h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2.H1 := by
  intro n hn hnsq
  dsimp only
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hPdef
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hQdef
  have hn0 : n ≠ 0 := hn.2.ne'
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ha1 : 1 ≤ n.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp (two_dvd_of_isUnitaryPerfect hn)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hodd_part : n.primeFactors.erase 2 = Q ∪ P := by
    ext p
    simp only [P, Q, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Q P := Finset.disjoint_left.mpr fun p hpQ hpP =>
    (Finset.mem_filter.mp hpQ).2.2 (Finset.mem_filter.mp hpP).2.2
  have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2mem] at hv
  have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  rw [hodd2, zero_add, hodd_part, Finset.sum_union hdisj] at hv
  have hP_eq : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ P, (p + 1).factorization 2 :=
    Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hP_eq] at hv
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- `Q` is nonempty, else the odd part of `n` is squarefree
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro hQe
    apply hnsq
    have hdvd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have hm0 : n / 2 ^ padicValNat 2 n ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) (by positivity)).ne'
    rw [Nat.squarefree_iff_factorization_le_one hm0]
    intro p
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, Nat.Prime.factorization_pow Nat.prime_two]
    by_cases hp2 : p = 2
    · subst hp2
      rw [Finsupp.single_eq_same, haeq]; omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hp2), Nat.sub_zero]
      by_contra hgt
      have hpos : n.factorization p ≠ 0 := by omega
      have hpf : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hpos
      have hpQ : p ∈ Q := Finset.mem_filter.mpr ⟨hpf, hp2, by omega⟩
      rw [hQe] at hpQ
      exact Finset.notMem_empty p hpQ
  · intro q hq
    obtain ⟨hpf, _, hne⟩ := Finset.mem_filter.mp hq
    have hpos : n.factorization q ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hpf
    omega
  · intro q hq
    obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
      (n := n.factorization q)
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩

end Desk2R62953H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R2.H1 :=
  Desk2R62953H1.h1
