import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R3.H3 (reduction head 6106dbf358): for a unitary
-- perfect n whose odd part is not squarefree, with P the odd primes of exponent 1 and Q the odd primes of
-- exponent at least 2: the odd prime count splits as |P| + |Q|, is at most v2(n) + 1, Q is nonempty, and
-- each q^e with q in Q divides (1 + 2^v2(n)) * prod over Q minus q of (1 + r^e_r) * prod over P of (1 + p).
-- The split is a filter partition, the bound is card_odd_primeFactors_le of the R1 reduction, a prime
-- square in the odd part gives an element of Q, and the last claim comes from the balance equation
-- prod (1 + p^e) = 2n (prod_eq_two_mul of the R1 reduction) since q^e is coprime to 1 + q^e.
-- Same proof as our fleet's accepted file for the identical H3 of the R2.H1.R3 reduction (PR 68158).

namespace QDiv1052

theorem core (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hcard : (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1)
    (h2 : 2 ∣ n)
    (hnsq : ¬ Squarefree (n / 2 ^ padicValNat 2 n)) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (n.primeFactors.erase 2).card = P.card + Q.card ∧
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧
    (∀ q ∈ Q, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) *
        (∏ p ∈ P, (1 + p))) := by
  intro P Q
  have hn0 : n ≠ 0 := hn.2.ne'
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hE : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) :=
    (Finset.filter_ne' _ _).symm
  have hP : P = (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_erase]
    tauto
  have hQ : Q = (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) := by
    ext p
    simp only [Q, Finset.mem_filter, Finset.mem_erase]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hP, hQ]
    exact (Finset.card_filter_add_card_filter_not _).symm
  · rw [hE]
    exact hcard
  · rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, hq, hqq⟩ := hnsq
    have hmdvd : n / 2 ^ padicValNat 2 n ∣ n := Nat.div_dvd_of_dvd pow_padicValNat_dvd
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2m : 2 ∣ n / 2 ^ padicValNat 2 n := (Dvd.intro 2 rfl).trans hqq
      rw [← hf2] at h2m
      exact Nat.not_dvd_ordCompl Nat.prime_two hn0 h2m
    have hqn : q ^ 2 ∣ n := by
      rw [sq]
      exact hqq.trans hmdvd
    have hle : 2 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn0).mp hqn
    have hqmem : q ∈ Q := by
      simp only [Q, Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hq, (dvd_pow_self q two_ne_zero).trans hqn, hn0⟩, hq2, by omega⟩
    exact Finset.card_pos.mpr ⟨q, hqmem⟩
  · intro q hqQ
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
    have hsplit1 : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) =
        (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
      rw [← Finset.mul_prod_erase _ _ h2mem, hf2]
    have hsplit2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        (∏ p ∈ P, (1 + p)) * ∏ p ∈ Q, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
        (fun p => n.factorization p = 1), ← hP, ← hQ]
      congr 1
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp1 : n.factorization p = 1 := by
        simp only [P, Finset.mem_filter] at hp
        exact hp.2.2
      rw [hp1, pow_one]
    have hsplit3 : ∏ p ∈ Q, (1 + p ^ n.factorization p) =
        (1 + q ^ n.factorization q) * ∏ r ∈ Q.erase q, (1 + r ^ n.factorization r) :=
      (Finset.mul_prod_erase _ _ hqQ).symm
    have heq : 2 * n = (1 + q ^ n.factorization q) *
        ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ Q.erase q, (1 + r ^ n.factorization r)) *
          (∏ p ∈ P, (1 + p))) := by
      rw [← hprod, hsplit1, hsplit2, hsplit3]
      ring
    have hdvd : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (Dvd.intro_left 2 rfl)
    have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
      rw [Nat.coprime_add_self_right]
      exact Nat.coprime_one_right _
    rw [heq] at hdvd
    exact hcop.dvd_of_dvd_mul_left hdvd

end QDiv1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R3.H3 := by
  intro n hn hnsq
  exact QDiv1052.core n hn (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn) hnsq
