import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3.R1.H1
-- Credit: @tsik2011-dev

/-!
Unconditional Subbarao-Wall `mod 4` weighted 2-adic count over `n.primeFactors.erase 2` and
Fermat seed 2-part ceiling `2 ^ (v_2(a) + 1) + 1 ≤ z`.
-/

namespace Scratch_Erdos1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H1

open scoped BigOperators

private lemma two_dvd_one_add_of_odd {x : ℕ} (hx : Odd x) : 2 ∣ 1 + x := by
  obtain ⟨m, rfl⟩ := hx
  exact ⟨m + 1, by ring⟩

private lemma four_dvd_one_add_pow_of_mod4_three {p e : ℕ} (hp : p % 4 = 3) (he : Odd e) :
    2 ^ 2 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ 2) % 4 = 1 := by
    rw [pow_two, Nat.mul_mod, hp]
  have hpow : (p ^ (2 * k + 1)) % 4 = 3 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, hp]
    norm_num
  have hmod0 : (1 + p ^ (2 * k + 1)) % 4 = 0 := by
    rw [Nat.add_mod, hpow]
  show 4 ∣ 1 + p ^ (2 * k + 1)
  exact Nat.dvd_of_mod_eq_zero hmod0

private lemma seed_two_part_bound {z d v : ℕ} (hzpr : z.Prime) (hz2 : z ≠ 2)
    (h2d : 2 * d + 1 ≤ z) (hv : d.factorization 2 = v) :
    2 ^ (v + 1) + 1 ≤ z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · subst hv
    simp only [Nat.factorization_zero, Finsupp.zero_apply, zero_add, pow_one]
    have h2le := hzpr.two_le
    omega
  · have hdvd : 2 ^ d.factorization 2 ∣ d := Nat.ordProj_dvd d 2
    have hle : 2 ^ v ≤ d := hv ▸ Nat.le_of_dvd hd0 hdvd
    have hmul : 2 ^ (v + 1) ≤ 2 * d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 hle
    exact (Nat.add_le_add_right hmul 1).trans h2d

end Scratch_Erdos1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H1

open Scratch_Erdos1052_R1_H2_R1_H1_R3_H1_R2_H3_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R1.H1 := by
  intro n _ hsum
  refine ⟨?_, fun z d hzpr hz2 h2d hv => seed_two_part_bound hzpr hz2 h2d hv⟩
  set Q := n.primeFactors.erase 2
  set A := Q.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  set B := Q.filter (fun p => ¬ (p % 4 = 3 ∧ Odd (n.factorization p)))
  have hcard_split : A.card + B.card = Q.card :=
    Finset.card_filter_add_card_filter_not (s := Q) (p := fun p => p % 4 = 3 ∧ Odd (n.factorization p))
  have hsum_split :
      (∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2) +
        (∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2) =
      ∑ p ∈ Q, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_filter_add_sum_filter_not Q (fun p => p % 4 = 3 ∧ Odd (n.factorization p))
      (fun p => (1 + p ^ n.factorization p).factorization 2)
  have hA_le : 2 * A.card ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * A.card = ∑ _p ∈ A, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ A, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp4, hodd_e⟩ := Finset.mem_filter.mp hp
        have hdvd4 : 2 ^ 2 ∣ 1 + p ^ n.factorization p :=
          four_dvd_one_add_pow_of_mod4_three hp4 hodd_e
        exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hdvd4
  have hB_le : B.card ≤ ∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2 := by
    calc B.card = ∑ _p ∈ B, 1 := by simp
      _ ≤ ∑ p ∈ B, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpQ : p ∈ Q := (Finset.mem_filter.mp hp).1
        obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpQ
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
        have hdvd2 : 2 ∣ 1 + p ^ n.factorization p :=
          two_dvd_one_add_of_odd ((hpp.odd_of_ne_two hp2).pow)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hdvd2
  have htot : Q.card + A.card = 2 * A.card + B.card := by
    rw [← hcard_split]
    ring
  rw [htot, hsum, ← hsum_split]
  exact Nat.add_le_add hA_le hB_le
