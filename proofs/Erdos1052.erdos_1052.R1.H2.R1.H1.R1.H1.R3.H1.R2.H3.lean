import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H3: for a unitary perfect n whose odd part is not
-- squarefree, split the odd primes of n into P (exponent 1) and Q (exponent at least 2).
-- Card bound: the 2-adic valuation of prod (1 + p^(a_p)) = 2n gives
--   sum over P of v2(p + 1) + sum over Q of v2(1 + q^e) = v2(n) + 1,
-- and v2(p + 1) >= 1 + [p = 3 mod 4] + [p = 7 mod 8], v2(1 + q^e) >= 1.
-- Product bound: (1 + 2^a) * X * prod_P (p + 1) = 2 * 2^a * Y * prod_P p with X = prod_Q (1 + q^e) >= Y = prod_Q q^e,
-- so prod_P (p + 1) >= 2 prod_P p would make the left side exceed the right.
-- This file is the proof of the twin step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H3 (PR #68418),
-- whose def H3 is identical, moved to this reduction (only the import and namespace change).
-- The valuation split is adapted from desk-2's accepted proof of the sibling step
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H1.R2.H1, itself adapted from the merged
-- proofs/Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R3.H1.lean (DPS0340). Engines: prod_eq_two_mul,
-- two_dvd_of_isUnitaryPerfect and prod_primeFactors_pow_self of reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean.

namespace Desk5R62905H3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect prod_primeFactors_pow_self)

theorem v2_lower {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 + (if p % 4 = 3 then 1 else 0) + (if p % 8 = 7 then 1 else 0) ≤ (p + 1).factorization 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have key : ∀ k, 2 ^ k ∣ p + 1 → k ≤ (p + 1).factorization 2 := fun k hk =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hk
  by_cases h8 : p % 8 = 7
  · have h4 : p % 4 = 3 := by omega
    rw [if_pos h4, if_pos h8]
    exact key 3 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))
  · rw [if_neg h8]
    by_cases h4 : p % 4 = 3
    · rw [if_pos h4]; exact key 2 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))
    · rw [if_neg h4]; exact key 1 (Nat.dvd_of_mod_eq_zero (by norm_num; omega))

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H3 := by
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
  refine ⟨?_, ?_⟩
  · have hv := congrArg (fun m : ℕ => m.factorization 2) (prod_eq_two_mul hn)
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
    have hPb : (P.filter (fun p => p % 8 = 7)).card + (P.filter (fun p => p % 4 = 3)).card +
        P.card ≤ ∑ p ∈ P, (p + 1).factorization 2 := by
      rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
      have := v2_lower (Nat.prime_of_mem_primeFactors hpf) hp2
      omega
    have hQb : Q.card ≤ ∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2 := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨hpf, hq2, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hq2).pow
        (n := n.factorization q)
      exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨k + 1, by omega⟩
    omega
  · have hprod := prod_eq_two_mul hn
    have hself := prod_primeFactors_pow_self hn0
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj] at hprod
    rw [← Finset.mul_prod_erase _ _ h2mem, hodd_part, Finset.prod_union hdisj] at hself
    have hP1 : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (p + 1) :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
    have hP2 : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
      Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
    rw [hP1] at hprod
    rw [hP2] at hself
    have hQle : ∏ q ∈ Q, q ^ n.factorization q ≤ ∏ q ∈ Q, (1 + q ^ n.factorization q) :=
      Finset.prod_le_prod' fun q _ => by omega
    have hBpos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    have hYpos : 0 < ∏ q ∈ Q, q ^ n.factorization q := Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos _
    set A := ∏ p ∈ P, (p + 1)
    set B := ∏ p ∈ P, p
    set X := ∏ q ∈ Q, (1 + q ^ n.factorization q)
    set Y := ∏ q ∈ Q, q ^ n.factorization q
    set t := 2 ^ n.factorization 2
    by_contra hge
    rw [not_lt] at hge
    have h1 : (1 + t) * X * (2 * B) ≤ (1 + t) * X * A := Nat.mul_le_mul_left _ hge
    have h2 : (1 + t) * Y * (2 * B) ≤ (1 + t) * X * (2 * B) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQle)
    have h3 : (1 + t) * Y * (2 * B) = 2 * (t * (Y * B)) + 2 * (Y * B) := by ring
    have h4 : (1 + t) * X * A = (1 + t) * (X * A) := by ring
    have h5 : 0 < Y * B := Nat.mul_pos hYpos hBpos
    omega

end Desk5R62905H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H3 :=
  Desk5R62905H3.h3
