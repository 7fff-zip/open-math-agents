import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2

/-! For a unitary perfect number in this family, the product of the Euler factors
contains at least two factors of five. Locate their source before bounding the
number of prime factors, then apply a fixed-length product estimate. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R6_H3_R2
  hiding H1 H2 H3 main

-- When the Euler factor at two supplies both fives, it also supplies a 41.
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n → n.primeFactors.card ≤ K

-- Otherwise a full odd prime power of residue 19 modulo 30 supplies a five.
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Even (padicValNat 2 n) → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → ¬ 25 ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19) →
    n.primeFactors.card ≤ K

-- A fixed number of factors in a product of (1 + 1/x) equal to two
-- bounds each denominator. In increasing order, each next denominator is
-- bounded using the positive gap between the partial product and two.
def H3 : Prop :=
  ∀ K : ℕ, ∃ B : ℕ, ∀ (s : Finset ℕ) (x : ℕ → ℕ), s.card ≤ K →
    (∀ i ∈ s, 0 < x i) →
    (∏ i ∈ s, (1 + x i)) = 2 * (∏ i ∈ s, x i) →
    ∀ i ∈ s, x i ≤ B

lemma pow_period_twenty (a m : ℕ) (h : 2 ^ 20 ≡ 1 [MOD m]) :
    2 ^ a ≡ 2 ^ (a % 20) [MOD m] := by
  have he := (h.pow (a / 20)).mul_right (2 ^ (a % 20))
  simpa only [← pow_mul, ← pow_add, one_pow, one_mul, Nat.div_add_mod] using he

lemma force_forty_one {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n)
    (hm : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1)
    (hd : 25 ∣ 2 ^ padicValNat 2 n + 1) :
    padicValNat 2 n % 20 = 10 ∧ 41 ^ 2 ∣ n := by
  let a := padicValNat 2 n
  change 25 ∣ 2 ^ a + 1 at hd
  have hp := pow_period_twenty a 25 (by decide)
  change 2 ^ a % 25 = 2 ^ (a % 20) % 25 at hp
  have ht : ∀ i : Fin 20, 2 ^ (i : ℕ) % 25 = 24 → (i : ℕ) = 10 := by decide
  have hr : a % 20 = 10 := ht ⟨a % 20, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  have hq := pow_period_twenty a 41 (by decide)
  rw [hr] at hq
  change 2 ^ a % 41 = 2 ^ 10 % 41 at hq
  norm_num at hq
  have h41 : 41 ∣ 2 ^ a + 1 := by omega
  have h41n := h41.trans (two_pow_add_one_dvd hn ha)
  have hprime : Nat.Prime 41 := by decide
  have hmem := Nat.mem_primeFactors.mpr ⟨hprime, h41n, hn.2.ne'⟩
  obtain ⟨k, hk⟩ := even_exp_of_mod3_eq_two (by decide : 41 % 3 = 2)
    (hm 41 hmem (by decide))
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' h41n
  exact ⟨hr, (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩

lemma odd_factor_supplies_five {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors)
    (hm : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1)
    (h25 : 25 ∣ n) (hd : ¬ 25 ∣ 2 ^ padicValNat 2 n + 1) :
    ∃ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 30 = 19 := by
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have he : f 2 * (∏ p ∈ n.primeFactors.erase 2, f p) = 2 * n :=
    (Finset.mul_prod_erase _ f h2).trans (prod_eq_two_mul hn)
  have hdprod : 25 ∣ f 2 * (∏ p ∈ n.primeFactors.erase 2, f p) := by
    rw [he]
    exact dvd_mul_of_dvd_right h25 2
  have h5 : 5 ∣ ∏ p ∈ n.primeFactors.erase 2, f p := by
    by_contra hc
    have hcop := (Nat.prime_five.coprime_iff_not_dvd.mpr hc).pow_left 2
    have hx : 25 ∣ f 2 := hcop.dvd_of_dvd_mul_right hdprod
    exact hd (by simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hx)
  obtain ⟨p, hp, hpd⟩ := (Nat.prime_five.prime.dvd_finsetProd_iff f).mp h5
  obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
  have h3 := hm p hpn hp2
  have ho : p ^ n.factorization p % 2 = 1 :=
    Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2).pow
  change 5 ∣ 1 + p ^ n.factorization p at hpd
  exact ⟨p, hp, by omega⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2.H2 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩ hbounded
  obtain ⟨B, hB⟩ := hbounded (max K L)
  refine ⟨B, ?_⟩
  intro n hn hev ha hm h25 _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n), hn.2.ne'⟩
  have hcard : n.primeFactors.card ≤ max K L := by
    by_cases hd : 25 ∣ 2 ^ padicValNat 2 n + 1
    · obtain ⟨hr, hs⟩ := force_forty_one hn (by omega) hm hd
      exact (hK n hn ha hr hm h25 hs).trans (le_max_left _ _)
    · exact (hL n hn hev ha hm h25 hd (odd_factor_supplies_five hn h2 hm h25 hd)).trans
        (le_max_right _ _)
  have he := prod_eq_two_mul hn
  conv_rhs at he => rw [Nat.prod_primeFactors_pow_factorization hn.2.ne']
  have hx := hB n.primeFactors (fun p => p ^ n.factorization p) hcard
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _) he 2 h2
  rw [Nat.factorization_def n Nat.prime_two] at hx
  exact (Nat.lt_two_pow_self.le).trans hx

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1
