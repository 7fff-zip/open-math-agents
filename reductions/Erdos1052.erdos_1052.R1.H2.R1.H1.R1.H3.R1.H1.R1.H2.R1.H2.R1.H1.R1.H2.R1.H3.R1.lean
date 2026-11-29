import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Reduction for Erdos 1052 subbranch v3(n) = 2, v5(n) = 1, v2(n) % 32 = 16, 65537^4 | n.
Proves unconditionally that 65537^2 | 2^a + 1 forces a % (32 * 65537) = 16 * 65537 and 65537 | a,
and splits on v2(n.factorization 65537) into e % 8 = 4 (forcing 17 in S, 17^4 | n, 3 <= S.card,
and 542584411746660593 | n), e % 16 = 8 (forcing 257 | n with 257 = t or 257^4 | n), and 16 | e.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H3
-- Credit: @alpofreely

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

private lemma two_pow_add_one_int_dvd (k : ℕ) :
    ((65537 : ℤ) ^ 2) ∣ ((2 : ℤ) ^ (16 * (2 * k + 1)) + 1 - (2 * (k : ℤ) + 1) * 65537) := by
  induction k with
  | zero =>
    norm_num
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have hexp : 16 * (2 * (k + 1) + 1) = 32 + 16 * (2 * k + 1) := by ring
    refine ⟨2 ^ 32 * c + (2 * (k : ℤ) + 1) * 65535 - 1, ?_⟩
    rw [hexp, pow_add]
    push_cast
    linear_combination (2 : ℤ) ^ 32 * hc

private lemma dvd_65537_of_sq_dvd_two_pow_add_one {a : ℕ}
    (ha : a % 32 = 16) (hd : 65537 ^ 2 ∣ 2 ^ a + 1) :
    a % (32 * 65537) = 16 * 65537 ∧ 65537 ∣ a := by
  set k := a / 32
  have haeq : a = 16 * (2 * k + 1) := by omega
  rw [haeq] at hd
  have hd_int : ((65537 : ℤ) ^ 2) ∣ ((2 : ℤ) ^ (16 * (2 * k + 1)) + 1) := by
    exact_mod_cast hd
  have hsub := dvd_sub hd_int (two_pow_add_one_int_dvd k)
  have hmul : ((65537 : ℤ) ^ 2) ∣ (2 * (k : ℤ) + 1) * 65537 := by
    simpa only [sub_sub_cancel] using hsub
  have hmul_nat : 65537 ^ 2 ∣ (2 * k + 1) * 65537 := by
    exact_mod_cast hmul
  have hdiv' : 65537 * 65537 ∣ (2 * k + 1) * 65537 := by
    simpa only [sq] using hmul_nat
  have h65537_dvd : 65537 ∣ 2 * k + 1 :=
    Nat.dvd_of_mul_dvd_mul_right (by norm_num) hdiv'
  obtain ⟨m, hm⟩ := h65537_dvd
  have hm_odd : m % 2 = 1 := by
    have h2 : (65537 * m) % 2 = 1 := by
      rw [← hm, Nat.add_mod, Nat.mul_mod_right]
    rw [Nat.mul_mod] at h2
    have h65537_mod2 : 65537 % 2 = 1 := by norm_num
    rw [h65537_mod2, one_mul, Nat.mod_mod] at h2
    exact h2
  have hq : a = 32 * 65537 * (m / 2) + 16 * 65537 := by
    have hmd : m = 2 * (m / 2) + 1 := by
      have := Nat.div_add_mod m 2
      linarith
    linarith
  have hmod : a % (32 * 65537) = 16 * 65537 := by
    rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by norm_num)]
  exact ⟨hmod, ⟨16 * m, by linarith⟩⟩

private lemma odd_factor_dvd_n_of_one_add_pow {n q d : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hd_odd : d % 2 = 1) (hd : d ∣ 1 + q ^ n.factorization q) : d ∣ n := by
  have hprod : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hq
  have hd2n : d ∣ 2 * n := dvd_trans hd hprod
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    omega
  exact hcop.dvd_of_dvd_mul_left hd2n

private lemma dvd_one_add_pow_of_mod_two_mul {q e m : ℕ}
    (he : e % (2 * m) = m) : 1 + q ^ m ∣ 1 + q ^ e := by
  have hdiv := Nat.div_add_mod e (2 * m)
  have hshape : e = m * (2 * (e / (2 * m)) + 1) := by linarith
  have hodd : Odd (2 * (e / (2 * m)) + 1) := ⟨e / (2 * m), by ring⟩
  rw [hshape, pow_mul, add_comm 1 (q ^ m), add_comm 1 ((q ^ m) ^ _)]
  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (q ^ m) 1

private lemma two_fifty_seven_dvd_one_add_65537_pow_eight :
    257 ∣ 1 + 65537 ^ 8 := by
  have h1 : 65537 ≡ 2 [MOD 257] := rfl
  have h2 : 1 + 65537 ^ 8 ≡ 1 + 2 ^ 8 [MOD 257] := (h1.pow 8).add_left 1
  exact Nat.dvd_of_mod_eq_zero (by rw [h2]; rfl)

private lemma card_ge_three_of_three_mem {S : Finset ℕ} {a b c : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ S.card := by
  have hsub : ({a, b, c} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  linarith [Finset.card_le_card hsub]

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n ∧
      ((padicValNat 2 n % (32 * 65537) = 16 * 65537 ∧ 65537 ∣ padicValNat 2 n) ∨
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q) ∧
      n.factorization 65537 % 8 = 4 ∧
      17 ∈ n.primeFactors ∧ 17 ≠ t ∧ 17 ∈ S ∧ 4 ∣ n.factorization 17 ∧ 17 ^ 4 ∣ n ∧
      542584411746660593 ∣ n ∧ 3 ≤ S.card) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n ∧
      ((padicValNat 2 n % (32 * 65537) = 16 * 65537 ∧ 65537 ∣ padicValNat 2 n) ∨
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q) ∧
      n.factorization 65537 % 16 = 8 ∧
      257 ∈ n.primeFactors ∧
      (257 = t ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n ∧ 3 ≤ S.card))) →
    padicValNat 2 n ≤ A

def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    n.factorization 3 = 2 → n.factorization 5 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (∀ q ∈ n.primeFactors, q ≠ 3 → ¬5 ∣ 1 + q ^ n.factorization q) →
    (∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2) = padicValNat 2 n + 1 →
    (∀ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization 2 =
      if q % 4 = 3 ∧ n.factorization q % 2 = 1 then (1 + q).factorization 2 else 1) →
    padicValNat 2 n % 32 = 16 →
    (∃ t ∈ n.primeFactors.erase 5,
      t ≠ 2 ∧ (t % 9 = 2 ∨ t % 9 = 5) ∧ (t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3) ∧
      (n.factorization t % 6 = 1 ∨ n.factorization t % 6 = 5) ∧
      (1 + t ^ n.factorization t).factorization 3 = 1 ∧
      (∀ q ∈ n.primeFactors.erase 5, q ≠ t → ¬3 ∣ 1 + q ^ n.factorization q) ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 3 → q ≠ 5 → q ≠ t →
        (q % 3 = 2 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (q % 5 = 4 → 2 ∣ n.factorization q ∧ q ∈ S) ∧
        (n.factorization q % 2 = 1 → q % 15 = 1 ∨ q % 15 = 7 ∨ q % 15 = 13)) ∧
      (∀ q ∈ n.primeFactors, q ≠ t → q % 3 = 2 → (q % 5 = 2 ∨ q % 5 = 3) →
        4 ∣ n.factorization q ∧ q ^ 4 ∣ n) ∧
      65537 ≠ t ∧ 65537 ∈ S ∧ 4 ∣ n.factorization 65537 ∧ 65537 ^ 4 ∣ n ∧
      ((padicValNat 2 n % (32 * 65537) = 16 * 65537 ∧ 65537 ∣ padicValNat 2 n) ∨
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q) ∧
      16 ∣ n.factorization 65537 ∧ 65537 ^ 16 ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hScard h3S hv3 hv5 hsupply h5only hv2sum hv2each ha32 ht
  rcases ht with ⟨t, ht_er, ht2, ht9, ht5, het, hv3t, h3only, hobs, h4obs,
    h65537_ne_t, h65537_S, h4_65537, hpow4_65537⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have h65537_prime : Nat.Prime 65537 := ((hS 65537).mp h65537_S).1
  have h65537_dvd : 65537 ∣ n := dvd_trans (dvd_pow_self 65537 (by norm_num)) hpow4_65537
  have h65537_mem : 65537 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h65537_prime, h65537_dvd, hn0⟩
  have h65537_supply :
      (padicValNat 2 n % (32 * 65537) = 16 * 65537 ∧ 65537 ∣ padicValNat 2 n) ∨
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 65537 ∧ 65537 ∣ 1 + q ^ n.factorization q := by
    rcases hsupply 65537 h65537_S with hsq | hex
    · exact Or.inl (dvd_65537_of_sq_dvd_two_pow_add_one ha32 hsq)
    · exact Or.inr hex
  by_cases hmod8 : n.factorization 65537 % 8 = 4
  · have hdiv_pow4 : 1 + 65537 ^ 4 ∣ 1 + 65537 ^ n.factorization 65537 :=
      dvd_one_add_pow_of_mod_two_mul hmod8
    have h17_dvd_pow4 : 17 ∣ 1 + 65537 ^ 4 := ⟨1085168823493321186, by norm_num⟩
    have hbig_dvd_pow4 : 542584411746660593 ∣ 1 + 65537 ^ 4 := ⟨34, by norm_num⟩
    have h17_dvd_n : 17 ∣ n :=
      odd_factor_dvd_n_of_one_add_pow hn h65537_mem (by norm_num) (dvd_trans h17_dvd_pow4 hdiv_pow4)
    have hbig_dvd_n : 542584411746660593 ∣ n :=
      odd_factor_dvd_n_of_one_add_pow hn h65537_mem (by norm_num) (dvd_trans hbig_dvd_pow4 hdiv_pow4)
    have h17_prime : Nat.Prime 17 := by decide
    have h17_mem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h17_prime, h17_dvd_n, hn0⟩
    have h17_ne_t : 17 ≠ t := by
      intro h
      subst h
      exact absurd ht9 (by decide)
    have h17_S : 17 ∈ S := ((hobs 17 h17_mem (by decide) (by decide) (by decide) h17_ne_t).1 (by decide)).2
    have h17_4 : 4 ∣ n.factorization 17 ∧ 17 ^ 4 ∣ n :=
      h4obs 17 h17_mem h17_ne_t (by decide) (Or.inl (by decide))
    have hS3 : 3 ≤ S.card :=
      card_ge_three_of_three_mem h3S h17_S h65537_S (by decide) (by decide) (by decide)
    have hle : padicValNat 2 n ≤ A1 :=
      hA1 n hn S hS hScard h3S hv3 hv5 hsupply h5only hv2sum hv2each ha32
        ⟨t, ht_er, ht2, ht9, ht5, het, hv3t, h3only, hobs, h4obs,
          h65537_ne_t, h65537_S, h4_65537, hpow4_65537, h65537_supply,
          hmod8, h17_mem, h17_ne_t, h17_S, h17_4.1, h17_4.2, hbig_dvd_n, hS3⟩
    exact le_trans hle (le_max_left _ _)
  · by_cases hmod16 : n.factorization 65537 % 16 = 8
    · have hdiv_pow8 : 1 + 65537 ^ 8 ∣ 1 + 65537 ^ n.factorization 65537 :=
        dvd_one_add_pow_of_mod_two_mul hmod16
      have h257_dvd_n : 257 ∣ n :=
        odd_factor_dvd_n_of_one_add_pow hn h65537_mem (by norm_num)
          (dvd_trans two_fifty_seven_dvd_one_add_65537_pow_eight hdiv_pow8)
      have h257_prime : Nat.Prime 257 := by norm_num
      have h257_mem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h257_prime, h257_dvd_n, hn0⟩
      have h257_disj : 257 = t ∨ (257 ∈ S ∧ 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n ∧ 3 ≤ S.card) := by
        by_cases h257_t : 257 = t
        · exact Or.inl h257_t
        · have h257_S : 257 ∈ S :=
            ((hobs 257 h257_mem (by decide) (by decide) (by decide) h257_t).1 (by decide)).2
          have h257_4 : 4 ∣ n.factorization 257 ∧ 257 ^ 4 ∣ n :=
            h4obs 257 h257_mem h257_t (by decide) (Or.inl (by decide))
          have hS3 : 3 ≤ S.card :=
            card_ge_three_of_three_mem h3S h257_S h65537_S (by decide) (by decide) (by decide)
          exact Or.inr ⟨h257_S, h257_4.1, h257_4.2, hS3⟩
      have hle : padicValNat 2 n ≤ A2 :=
        hA2 n hn S hS hScard h3S hv3 hv5 hsupply h5only hv2sum hv2each ha32
          ⟨t, ht_er, ht2, ht9, ht5, het, hv3t, h3only, hobs, h4obs,
            h65537_ne_t, h65537_S, h4_65537, hpow4_65537, h65537_supply,
            hmod16, h257_mem, h257_disj⟩
      exact le_trans hle (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h16_dvd : 16 ∣ n.factorization 65537 := by omega
      have hpos : 0 < n.factorization 65537 := h65537_prime.factorization_pos_of_dvd hn0 h65537_dvd
      have hge16 : 16 ≤ n.factorization 65537 := by omega
      have hpow16 : 65537 ^ 16 ∣ n :=
        (h65537_prime.pow_dvd_iff_le_factorization hn0).mpr hge16
      have hle : padicValNat 2 n ≤ A3 :=
        hA3 n hn S hS hScard h3S hv3 hv5 hsupply h5only hv2sum hv2each ha32
          ⟨t, ht_er, ht2, ht9, ht5, het, hv3t, h3only, hobs, h4obs,
            h65537_ne_t, h65537_S, h4_65537, hpow4_65537, h65537_supply,
            h16_dvd, hpow16⟩
      exact le_trans hle (le_trans (le_max_right _ _) (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
