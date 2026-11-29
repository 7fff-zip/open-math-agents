import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3
import Mathlib

/-!
Structural decomposition of unitary perfect numbers with squarefree odd part
`s = n / 2 ^ v2(n)` in Erdos problem 1052.

Every unitary perfect number with squarefree odd part satisfies `1 <= v2(n)`,
`2 ^ v2(n) + 1 | s`, `Squarefree (2 ^ v2(n) + 1)`, and
`(2 ^ v2(n) + 1) * prod (p + 1) = 2 * n`.
This reduces the 2-adic valuation bound to:
1. `H1`: at most 3 odd prime factors (`(n.primeFactors.erase 2).card <= 3`), where `v2(n) <= 3`.
2. `H2`: at least 4 odd prime factors with `3 | n`.
3. `H3`: at least 4 odd prime factors with `not (3 | n)`, which forces `Even (v2(n))` and
   `p % 6 = 1` for every odd prime factor `p | n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1

open scoped BigOperators

theorem squarefree_odd_part_pos_v2 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : Squarefree (n / 2 ^ n.factorization 2)) : 1 ≤ n.factorization 2 := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  by_contra hlt
  have ha0 : n.factorization 2 = 0 := by omega
  have hnot2 : ¬ 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).not.mpr (by omega)
  have hmem2 : 2 ∉ n.primeFactors := fun h => hnot2 (Nat.dvd_of_mem_primeFactors h)
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  have hsqn : Squarefree n := by simpa [ha0] using hsq
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with hc0 | hc1 | hc2
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hemp, Finset.prod_empty] at hform
    omega
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hpmem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hfac1 : n.factorization p = 1 := by
      have hle : n.factorization p ≤ 1 := by
        by_contra hgt
        have hp2 : p * p ∣ n := by
          rw [← sq]
          exact (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
        exact hpp.ne_one (Nat.isUnit_iff.mp (hsqn p hp2))
      have hge : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp
        (Nat.dvd_of_mem_primeFactors hpmem)
      omega
    have hprod_n : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
      Nat.prod_factorization_pow_eq_self hn0
    rw [hp_eq, Finset.prod_singleton, hfac1, pow_one] at hprod_n hform
    have hp2 : 2 ≤ p := hpp.two_le
    omega
  · have h2pow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [← Finset.prod_const]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
      have hp2 : p ≠ 2 := fun h => hmem2 (h ▸ hp)
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
      rcases hodd with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
    rw [hform] at h2pow
    have h4dvd : 2 ^ 2 ∣ 2 ^ n.primeFactors.card := Nat.pow_dvd_pow 2 hc2
    have h4_2n : 4 ∣ 2 * n := h4dvd.trans h2pow
    obtain ⟨k, hk⟩ := h4_2n
    exact hnot2 ⟨k, by omega⟩

theorem squarefree_odd_part_formula {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : Squarefree (n / 2 ^ n.factorization 2)) :
    (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n ∧
    (2 ^ n.factorization 2 + 1) ∣ n / 2 ^ n.factorization 2 ∧
    Squarefree (2 ^ n.factorization 2 + 1) := by
  have hpos : 0 < n := hn.2
  have hn0 : n ≠ 0 := hpos.ne'
  have ha1 : 1 ≤ n.factorization 2 := squarefree_odd_part_pos_v2 hn hsq
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr ha1
  have hmem2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  rw [← Finset.mul_prod_erase _ _ hmem2] at hform
  have hodd_pow : Odd (2 ^ n.factorization 2 + 1) := by
    have heven : Even (2 ^ n.factorization 2) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
    rcases heven with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) :=
    (Nat.coprime_two_right.mpr hodd_pow).pow_right _
  have hpow_dvd_n : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
  have hn_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    calc 2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by
          rw [Nat.mul_div_cancel' hpow_dvd_n]
      _ = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
          rw [pow_succ', mul_assoc]
  have hdvd_mul : (2 ^ n.factorization 2 + 1) ∣ 2 * n := by
    refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
    rw [← hform, add_comm 1 (2 ^ n.factorization 2)]
  rw [hn_eq] at hdvd_mul
  have hdvd_s : (2 ^ n.factorization 2 + 1) ∣ n / 2 ^ n.factorization 2 :=
    hcop.dvd_of_dvd_mul_left hdvd_mul
  exact ⟨hform, hdvd_s, hsq.squarefree_of_dvd hdvd_s⟩

theorem not_three_dvd_constraints {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsq : Squarefree (n / 2 ^ n.factorization 2)) (h3 : ¬ 3 ∣ n) :
    Even (n.factorization 2) ∧ ∀ p ∈ n.primeFactors.erase 2, p % 6 = 1 := by
  obtain ⟨hform, -, -⟩ := squarefree_odd_part_formula hn hsq
  have h3_2n : ¬ 3 ∣ 2 * n := fun h => h3 ((Nat.prime_three.dvd_mul.mp h).resolve_left (by decide))
  have h3_prod : ¬ 3 ∣ (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rwa [hform]
  have h3_pow : ¬ 3 ∣ 1 + 2 ^ n.factorization 2 := fun h =>
    h3_prod (dvd_mul_of_dvd_left h _)
  have heven_a : Even (n.factorization 2) := by
    by_contra hodd
    have ho : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp hodd
    rcases ho with ⟨k, hk⟩
    have hmod : (1 + 2 ^ n.factorization 2) % 3 = 0 := by
      rw [hk, pow_add, pow_mul, pow_one]
      norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    exact h3_pow (Nat.dvd_of_mod_eq_zero hmod)
  refine ⟨heven_a, fun p hp => ?_⟩
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hp_mem : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hpdvd)
  have h3_factor : ¬ 3 ∣ 1 + p ^ n.factorization p := by
    intro h
    apply h3_prod
    exact dvd_mul_of_dvd_right (dvd_trans h (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp)) _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs_pos : 0 < n / 2 ^ n.factorization 2 :=
    Nat.div_pos (Nat.le_of_dvd hn.2 (Nat.ordProj_dvd n 2)) (by positivity)
  have hfac_eq : (n / 2 ^ n.factorization 2).factorization p = n.factorization p := by
    rw [Nat.factorization_div (Nat.ordProj_dvd n 2), Finsupp.tsub_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_apply,
      if_neg (Ne.symm hp_ne2), tsub_zero]
  have hfac_le : n.factorization p ≤ 1 := by
    by_contra hgt
    have hp2 : p * p ∣ n / 2 ^ n.factorization 2 := by
      rw [← sq]
      exact (hpp.pow_dvd_iff_le_factorization hs_pos.ne').mpr (by rw [hfac_eq]; omega)
    exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
  have hfac_ge : 1 ≤ n.factorization p := (hpp.dvd_iff_one_le_factorization hn0).mp hpdvd
  have hfac1 : n.factorization p = 1 := by omega
  rw [hfac1, pow_one] at h3_factor
  have hmod2 : p % 2 = 1 := by
    have := hpp.eq_two_or_odd
    omega
  have hmod3 : p % 3 ≠ 0 := fun h => hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
    (Nat.dvd_of_mod_eq_zero h)).symm
  have hmod3_2 : p % 3 ≠ 2 := by
    intro h
    apply h3_factor
    exact Nat.dvd_of_mod_eq_zero (by omega)
  omega

/-- Small-support regime: unitary perfect numbers with squarefree odd part and at most 3 odd primes satisfy `v2(n) <= 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    (n.primeFactors.erase 2).card ≤ 3 → n.factorization 2 ≤ 3

/-- Large-support `3 | n` branch with squarefree seed divisibility invariants exposed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    4 ≤ (n.primeFactors.erase 2).card → 3 ∣ n →
    Squarefree (2 ^ n.factorization 2 + 1) →
    (2 ^ n.factorization 2 + 1) ∣ n / 2 ^ n.factorization 2 →
    n.factorization 2 ≤ A

/-- Large-support `not (3 | n)` branch with forced `Even (v2(n))` and `p % 6 = 1` constraints exposed. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Squarefree (n / 2 ^ n.factorization 2) →
    4 ≤ (n.primeFactors.erase 2).card → ¬ 3 ∣ n →
    Even (n.factorization 2) → (∀ p ∈ n.primeFactors.erase 2, p % 6 = 1) →
    Squarefree (2 ^ n.factorization 2 + 1) →
    (2 ^ n.factorization 2 + 1) ∣ n / 2 ^ n.factorization 2 →
    n.factorization 2 ≤ A

/-- Combines the small-support bound with the `3 | n` and `not (3 | n)` large-support branches. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3.H1 := by
  rintro h1 ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 3 (max A2 A3), fun n hn hsq => ?_⟩
  by_cases hcard : (n.primeFactors.erase 2).card ≤ 3
  · exact (h1 n hn hsq hcard).trans (le_max_left 3 (max A2 A3))
  · have h4 : 4 ≤ (n.primeFactors.erase 2).card := by omega
    obtain ⟨-, hdvd_s, hsq_seed⟩ := squarefree_odd_part_formula hn hsq
    by_cases h3 : 3 ∣ n
    · exact (hA2 n hn hsq h4 h3 hsq_seed hdvd_s).trans
        (le_trans (le_max_left A2 A3) (le_max_right 3 (max A2 A3)))
    · obtain ⟨heven_a, hmod6⟩ := not_three_dvd_constraints hn hsq h3
      exact (hA3 n hn hsq h4 h3 heven_a hmod6 hsq_seed hdvd_s).trans
        (le_trans (le_max_right A2 A3) (le_max_right 3 (max A2 A3)))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H1_R1
