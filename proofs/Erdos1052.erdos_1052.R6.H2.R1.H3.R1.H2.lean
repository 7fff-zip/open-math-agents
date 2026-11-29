import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

-- Step Erdos1052.erdos_1052.R6.H2.R1.H3.R1.H2: the slice with 2-adic valuation 2: 5 (B + 1) (X + 1) = 8 B X gives n = 60, and two extra prime powers are impossible

namespace OMA.P_Erdos1052_slice2

-- The lemmas up to sum_udiv_eq_prod are copied from the merged root reduction Erdos1052.erdos_1052.R2 (its author's proof of the product formula).

-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)


-- A unitary perfect number is even: otherwise every factor 1 + p ^ e is even, so there is one prime and 1 + p ^ e = 2 p ^ e.
theorem two_dvd (n : ℕ) (hn0 : n ≠ 0)
    (hsum : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n) : 2 ∣ n := by
  by_contra hodd
  have hne2 : ∀ p ∈ n.primeFactors, p ≠ 2 := by
    intro p hp h
    exact hodd (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have h1 : ∏ _p ∈ n.primeFactors, 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two (hne2 p hp)).pow
    exact ⟨k + 1, by omega⟩
  rw [Finset.prod_const, hsum] at h1
  have hk1 : n.primeFactors.card ≤ 1 := by
    by_contra h
    have h2 : (2 : ℕ) ^ 2 ∣ 2 ^ n.primeFactors.card := pow_dvd_pow 2 (by omega)
    have h3 := h2.trans h1
    have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h4] at h3
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1'
  · have h2 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [h2, Finset.prod_empty] at hsum
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hpm : p ∈ n.primeFactors := by
      rw [hp]
      exact Finset.mem_singleton_self p
    rw [hp, Finset.prod_singleton] at hsum hpp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpm)
    have h2 := hpr.two_le
    omega

theorem ppow (n p : ℕ) (hn0 : n ≠ 0) (hp : p ∈ (n.primeFactors.erase 2).erase 3) :
    5 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 2 = 1 ∧ p ^ n.factorization p % 3 ≠ 0 := by
  obtain ⟨hp3, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp'
  have hpr := Nat.prime_of_mem_primeFactors hpm
  have he : n.factorization p ≠ 0 := by
    have := (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
    omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
  have h5 : 5 ≤ p := by
    have := hpr.two_le
    omega
  refine ⟨h5.trans (Nat.le_self_pow he p), Nat.odd_iff.mp ((hpr.odd_of_ne_two hp2).pow), ?_⟩
  intro h
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
  exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp h3).symm

theorem ppow_ne (n p q : ℕ) (hn0 : n ≠ 0) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : p ^ n.factorization p ≠ q ^ n.factorization q := by
  intro h
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hqr := Nat.prime_of_mem_primeFactors hq
  have he : n.factorization p ≠ 0 := by
    have := (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    omega
  have h1 : p ∣ q ^ n.factorization q := by
    rw [← h]
    exact dvd_pow_self p he
  exact hne ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp (hpr.dvd_of_dvd_pow h1))

theorem pow2 (a : ℕ) (ha : 1 ≤ a) : 2 ^ a = 2 ∨ 2 ^ a = 4 ∨ 8 ≤ 2 ^ a := by
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | h
  · left
    norm_num
  · right
    left
    norm_num
  · right
    right
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h

theorem pow3 (b : ℕ) (hb : 1 ≤ b) : (3 ^ b = 3 ∨ 3 ^ b = 9 ∨ 27 ≤ 3 ^ b) ∧ 3 ^ b % 2 = 1 := by
  refine ⟨?_, Nat.odd_iff.mp (Odd.pow (by decide))⟩
  rcases (by omega : b = 1 ∨ b = 2 ∨ 3 ≤ b) with rfl | rfl | h
  · left
    norm_num
  · right
    left
    norm_num
  · right
    right
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h

-- If c (t + 1) <= d t for each variable then the product of the c's times the product of the (t + 1) is at most the product of the d's times the product of the t's.
theorem contra3 (A B X cA dA cB dB cX dX : ℕ) (hA : cA * (A + 1) ≤ dA * A)
    (hB : cB * (B + 1) ≤ dB * B) (hX : cX * (X + 1) ≤ dX * X)
    (h : (A + 1) * (B + 1) * (X + 1) = 2 * (A * B * X)) (hpos : 0 < A * B * X)
    (hc : dA * dB * dX < 2 * (cA * cB * cX)) : False := by
  have hb : cA * cB * cX * ((A + 1) * (B + 1) * (X + 1)) ≤ dA * dB * dX * (A * B * X) := by
    calc cA * cB * cX * ((A + 1) * (B + 1) * (X + 1))
        = (cA * (A + 1)) * (cB * (B + 1)) * (cX * (X + 1)) := by ring
      _ ≤ (dA * A) * (dB * B) * (dX * X) := Nat.mul_le_mul (Nat.mul_le_mul hA hB) hX
      _ = dA * dB * dX * (A * B * X) := by ring
  rw [h] at hb
  have h2 := mul_lt_mul_of_pos_right hc hpos
  have h3 : cA * cB * cX * (2 * (A * B * X)) = 2 * (cA * cB * cX) * (A * B * X) := by ring
  rw [h3] at hb
  exact lt_irrefl _ (lt_of_le_of_lt hb h2)

theorem contra4 (A B X Y cA dA cB dB cX dX cY dY : ℕ) (hA : cA * (A + 1) ≤ dA * A)
    (hB : cB * (B + 1) ≤ dB * B) (hX : cX * (X + 1) ≤ dX * X) (hY : cY * (Y + 1) ≤ dY * Y)
    (h : (A + 1) * (B + 1) * (X + 1) * (Y + 1) = 2 * (A * B * X * Y)) (hpos : 0 < A * B * X * Y)
    (hc : dA * dB * dX * dY < 2 * (cA * cB * cX * cY)) : False := by
  have hb : cA * cB * cX * cY * ((A + 1) * (B + 1) * (X + 1) * (Y + 1)) ≤
      dA * dB * dX * dY * (A * B * X * Y) := by
    calc cA * cB * cX * cY * ((A + 1) * (B + 1) * (X + 1) * (Y + 1))
        = (cA * (A + 1)) * (cB * (B + 1)) * (cX * (X + 1)) * (cY * (Y + 1)) := by ring
      _ ≤ (dA * A) * (dB * B) * (dX * X) * (dY * Y) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hX) hY
      _ = dA * dB * dX * dY * (A * B * X * Y) := by ring
  rw [h] at hb
  have h2 := mul_lt_mul_of_pos_right hc hpos
  have h3 : cA * cB * cX * cY * (2 * (A * B * X * Y)) =
      2 * (cA * cB * cX * cY) * (A * B * X * Y) := by ring
  rw [h3] at hb
  exact lt_irrefl _ (lt_of_le_of_lt hb h2)
-- The slice v2(n) = 2: at most two prime powers beyond 4 and 3 ^ b; one of them: 5 (B + 1) (X + 1) = 8 B X forces B = 3, X = 5.

theorem slice2 : ∀ n : ℕ, 0 < n → 3 ∣ n →
    padicValNat 2 n = 2 → 1 ≤ n.factorization 3 →
    n = 2 ^ padicValNat 2 n * 3 ^ n.factorization 3 *
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 3 →
    ((1 : ℚ) + ((2 : ℚ) ^ 2)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    n = 60 := by
  intro n hpos h3 ha hb hn hcard hq
  have hn0 : n ≠ 0 := hpos.ne'
  rw [ha] at hn
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩⟩
  have hcR : ((n.primeFactors.erase 2).erase 3).card ≤ 2 := by
    rw [Finset.card_erase_of_mem h3mem]
    omega
  have hB0 : ((3 : ℚ) ^ n.factorization 3) ≠ 0 := by positivity
  have hX0 : ∀ p ∈ (n.primeFactors.erase 2).erase 3, ((p : ℚ) ^ n.factorization p) ≠ 0 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
    exact pow_ne_zero _ hp0
  have hcases : ((n.primeFactors.erase 2).erase 3).card = 0 ∨ ((n.primeFactors.erase 2).erase 3).card = 1 ∨ ((n.primeFactors.erase 2).erase 3).card = 2 := by omega
  rcases hcases with h0 | hc1 | hc2
  · exfalso
    rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hq
    have key : 5 * (3 ^ n.factorization 3 + 1) = 8 * 3 ^ n.factorization 3 := by
      have hq' : (5 : ℚ) * ((3 : ℚ) ^ n.factorization 3 + 1) = 8 * (3 : ℚ) ^ n.factorization 3 := by
        field_simp at hq
        linarith
      exact_mod_cast hq'
    omega
  · obtain ⟨p, hR⟩ := Finset.card_eq_one.mp hc1
    have hpR : p ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hpm := ppow n p hn0 hpR
    have hX := hX0 p hpR
    rw [hR, Finset.prod_singleton] at hn hq
    have key : 5 * (3 ^ n.factorization 3 + 1) * (p ^ n.factorization p + 1) =
        8 * 3 ^ n.factorization 3 * p ^ n.factorization p := by
      have hq' : (5 : ℚ) * ((3 : ℚ) ^ n.factorization 3 + 1) * ((p : ℚ) ^ n.factorization p + 1) =
          8 * (3 : ℚ) ^ n.factorization 3 * (p : ℚ) ^ n.factorization p := by
        field_simp at hq
        linarith
      exact_mod_cast hq'
    by_cases hb1 : n.factorization 3 = 1
    · rw [hb1] at key hn
      have hX5 : p ^ n.factorization p = 5 := by omega
      rw [hX5] at hn
      calc n = 2 ^ 2 * 3 ^ 1 * 5 := hn
        _ = 60 := by norm_num
    · exfalso
      have hb2 : 2 ≤ n.factorization 3 := by omega
      have hB9 : 9 ≤ 3 ^ n.factorization 3 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) hb2
      have hX5 := hpm.1
      generalize 3 ^ n.factorization 3 = B at key hB9
      generalize p ^ n.factorization p = X at key hX5
      obtain ⟨B', rfl⟩ := Nat.exists_eq_add_of_le hB9
      obtain ⟨X', rfl⟩ := Nat.exists_eq_add_of_le hX5
      nlinarith [Nat.zero_le (B' * X')]
  · exfalso
    obtain ⟨p, q, hpq, hR⟩ := Finset.card_eq_two.mp hc2
    have hpR : p ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hqR : q ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hpm := ppow n p hn0 hpR
    have hqm := ppow n q hn0 hqR
    have hX := hX0 p hpR
    have hY := hX0 q hqR
    have hne := ppow_ne n p q hn0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpR))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqR)) hpq
    have hp_not : p ∉ ({q} : Finset ℕ) := by
      simp [hpq]
    rw [hR, Finset.prod_insert hp_not, Finset.prod_singleton] at hq
    have key : 5 * (3 ^ n.factorization 3 + 1) * (p ^ n.factorization p + 1) *
        (q ^ n.factorization q + 1) =
        8 * 3 ^ n.factorization 3 * p ^ n.factorization p * q ^ n.factorization q := by
      have hq' : (5 : ℚ) * ((3 : ℚ) ^ n.factorization 3 + 1) * ((p : ℚ) ^ n.factorization p + 1) *
          ((q : ℚ) ^ n.factorization q + 1) =
          8 * (3 : ℚ) ^ n.factorization 3 * (p : ℚ) ^ n.factorization p *
            (q : ℚ) ^ n.factorization q := by
        field_simp at hq
        linarith
      exact_mod_cast hq'
    by_cases hb1 : n.factorization 3 = 1
    · rw [hb1] at key
      generalize p ^ n.factorization p = X at key hpm
      generalize q ^ n.factorization q = Y at key hqm
      have hx : X = 2 * (X / 2) + 1 := by omega
      have hy : Y = 2 * (Y / 2) + 1 := by omega
      generalize X / 2 = x at hx
      generalize Y / 2 = y at hy
      subst hx hy
      have h2 : 20 * (x * y) + 20 * x + 20 * y + 20 = 24 * (x * y) + 12 * x + 12 * y + 6 := by
        nlinarith [key]
      omega
    · have hb2 : 2 ≤ n.factorization 3 := by omega
      have hB9 : 9 ≤ 3 ^ n.factorization 3 := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) hb2
      generalize 3 ^ n.factorization 3 = B at key hB9
      generalize p ^ n.factorization p = X at key hpm hne
      generalize q ^ n.factorization q = Y at key hqm hne
      have h : (4 + 1) * (B + 1) * (X + 1) * (Y + 1) = 2 * (4 * B * X * Y) := by
        calc (4 + 1) * (B + 1) * (X + 1) * (Y + 1) = 5 * (B + 1) * (X + 1) * (Y + 1) := by ring
          _ = 8 * B * X * Y := key
          _ = 2 * (4 * B * X * Y) := by ring
      have hposs : 0 < 4 * B * X * Y :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega)) (by omega)
      by_cases hx7 : 7 ≤ X
      · exact contra4 4 B X Y 4 5 9 10 7 8 5 6 (by norm_num) (by omega) (by omega) (by omega)
          h hposs (by norm_num)
      · have hy7 : 7 ≤ Y := by omega
        exact contra4 4 B X Y 4 5 9 10 5 6 7 8 (by norm_num) (by omega) (by omega) (by omega)
          h hposs (by norm_num)

end OMA.P_Erdos1052_slice2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H2 :=
  OMA.P_Erdos1052_slice2.slice2
