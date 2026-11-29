import OMAReductions.R_Erdos1052_erdos_1052_R10

-- Step Erdos1052.erdos_1052.R10.H1: a unitary perfect number with 2-adic valuation at most 4 is 6, 60 or 90

namespace OMA.P_Erdos1052_lowfour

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

-- Two prime powers: only 2 * 3.
theorem arith2 (A B : ℕ) (hA : A = 2 ∨ A = 4 ∨ 8 ≤ A) (hB : B = 3 ∨ B = 9 ∨ 27 ≤ B)
    (h : (1 + A) * (1 + B) = 2 * (A * B)) : A * B = 6 := by
  rcases hA with rfl | rfl | hA
  · have : B = 3 := by omega
    subst this
    norm_num
  · exfalso
    omega
  · rcases hB with rfl | rfl | hB
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      nlinarith [Nat.mul_le_mul_right B hA, Nat.mul_le_mul_left A hB]

-- Three prime powers: only 4 * 3 * 5 and 2 * 9 * 5.
theorem arith3 (A B X : ℕ) (hA : A = 2 ∨ A = 4 ∨ 8 ≤ A) (hB : B = 3 ∨ B = 9 ∨ 27 ≤ B)
    (hX : 5 ≤ X) (h0 : (1 + A) * ((1 + B) * (1 + X)) = 2 * (A * (B * X))) :
    A * (B * X) = 60 ∨ A * (B * X) = 90 := by
  have h : (A + 1) * (B + 1) * (X + 1) = 2 * (A * B * X) := by
    calc (A + 1) * (B + 1) * (X + 1) = (1 + A) * ((1 + B) * (1 + X)) := by ring
      _ = 2 * (A * (B * X)) := h0
      _ = 2 * (A * B * X) := by ring
  rw [← mul_assoc]
  have hpos : 0 < A * B * X := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rcases hA with rfl | rfl | hA
  · rcases hB with rfl | rfl | hB
    · exfalso
      omega
    · right
      have : X = 5 := by omega
      subst this
      norm_num
    · exact (contra3 2 B X 2 3 27 28 5 6 (by omega) (by omega) (by omega) h hpos (by norm_num)).elim
  · rcases hB with rfl | rfl | hB
    · left
      have : X = 5 := by omega
      subst this
      norm_num
    · exfalso
      omega
    · exact (contra3 4 B X 4 5 9 10 5 6 (by omega) (by omega) (by omega) h hpos (by norm_num)).elim
  · exact (contra3 A B X 8 9 3 4 5 6 (by omega) (by omega) (by omega) h hpos (by norm_num)).elim

-- Four prime powers 2^a, 3^b, X, Y: impossible.
theorem arith4 (A B X Y : ℕ) (hA : A = 2 ∨ A = 4 ∨ 8 ≤ A) (hB : B = 3 ∨ B = 9 ∨ 27 ≤ B)
    (hBo : B % 2 = 1) (hX : 5 ≤ X) (hX2 : X % 2 = 1) (hX3 : X % 3 ≠ 0)
    (hY : 5 ≤ Y) (hY2 : Y % 2 = 1) (hY3 : Y % 3 ≠ 0) (hXY : X ≠ Y)
    (h0 : (1 + A) * ((1 + B) * ((1 + X) * (1 + Y))) = 2 * (A * (B * (X * Y)))) : False := by
  have h : (A + 1) * (B + 1) * (X + 1) * (Y + 1) = 2 * (A * B * X * Y) := by
    calc (A + 1) * (B + 1) * (X + 1) * (Y + 1) = (1 + A) * ((1 + B) * ((1 + X) * (1 + Y))) := by ring
      _ = 2 * (A * (B * (X * Y))) := h0
      _ = 2 * (A * B * X * Y) := by ring
  have hpos : 0 < A * B * X * Y :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  obtain ⟨u, hu⟩ : ∃ u, B + 1 = 2 * u := ⟨(B + 1) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, X + 1 = 2 * v := ⟨(X + 1) / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, Y + 1 = 2 * w := ⟨(Y + 1) / 2, by omega⟩
  have ho : (B * X * Y) % 2 = 1 :=
    Nat.odd_iff.mp (((Nat.odd_iff.mpr hBo).mul (Nat.odd_iff.mpr hX2)).mul (Nat.odd_iff.mpr hY2))
  rcases hA with rfl | rfl | hA
  · have h1 := h
    rw [hu, hv, hw] at h1
    have e : (2 + 1) * (2 * u) * (2 * v) * (2 * w) = 24 * (u * v * w) := by ring
    have e2 : 2 * (2 * B * X * Y) = 4 * (B * X * Y) := by ring
    rw [e, e2] at h1
    omega
  · have h1 := h
    rw [hu, hv, hw] at h1
    have e : (4 + 1) * (2 * u) * (2 * v) * (2 * w) = 40 * (u * v * w) := by ring
    have e2 : 2 * (4 * B * X * Y) = 8 * (B * X * Y) := by ring
    rw [e, e2] at h1
    have huvw : (u * v * w) % 2 = 1 := by omega
    have ho' := Nat.odd_iff.mpr huvw
    rw [Nat.odd_mul, Nat.odd_mul] at ho'
    obtain ⟨⟨ou, ov⟩, ow⟩ := ho'
    rw [Nat.odd_iff] at ou ov ow
    have hB9 : 9 ≤ B := by omega
    have hX4 : X % 4 = 1 := by omega
    have hY4 : Y % 4 = 1 := by omega
    clear hu hv hw h1 ou ov ow huvw e e2 ho
    rcases (by omega : X = 5 ∨ 13 ≤ X) with hx | hx
    · have hy : 13 ≤ Y := by
        by_contra hlt
        have h9 : Y = 5 ∨ Y = 9 := by omega
        omega
      exact contra4 4 B X Y 4 5 9 10 5 6 13 14 (by omega) (by omega) (by omega) (by omega) h hpos
        (by norm_num)
    · exact contra4 4 B X Y 4 5 9 10 13 14 5 6 (by omega) (by omega) (by omega) (by omega) h hpos
        (by norm_num)
  · rcases hB with rfl | hB
    · rcases (by omega : X = 5 ∨ X = 7 ∨ 11 ≤ X) with rfl | rfl | hx
      · rcases (by omega : Y = 7 ∨ 11 ≤ Y) with rfl | hy
        · omega
        · exact contra4 A 3 5 Y 8 9 3 4 5 6 11 12 (by omega) (by omega) (by omega) (by omega) h hpos
            (by norm_num)
      · rcases (by omega : Y = 5 ∨ 11 ≤ Y) with rfl | hy
        · omega
        · exact contra4 A 3 7 Y 8 9 3 4 7 8 11 12 (by omega) (by omega) (by omega) (by omega) h hpos
            (by norm_num)
      · exact contra4 A 3 X Y 8 9 3 4 11 12 5 6 (by omega) (by omega) (by omega) (by omega) h hpos
          (by norm_num)
    · have hB9 : 9 ≤ B := by omega
      rcases (by omega : X = 5 ∨ 7 ≤ X) with rfl | hx
      · have hy : 7 ≤ Y := by omega
        exact contra4 A B 5 Y 8 9 9 10 5 6 7 8 (by omega) (by omega) (by omega) (by omega) h hpos
          (by norm_num)
      · exact contra4 A B X Y 8 9 9 10 7 8 5 6 (by omega) (by omega) (by omega) (by omega) h hpos
          (by norm_num)

-- A unitary perfect multiple of 3 with at most four prime factors is 6, 60 or 90.
theorem classify : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → n.primeFactors.card ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hn h3 hc
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2d := two_dvd n hn0 hsum hpp
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have h3mem : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩⟩
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have hb : 1 ≤ n.factorization 3 := (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp h3
  have e1 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have e1b : (1 + 3 ^ n.factorization 3) *
      ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) h3mem
  have e2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  have e2b : 3 ^ n.factorization 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) h3mem
  rw [← e1b, hsum] at e1
  rw [← e2b, hpp] at e2
  have hcR : ((n.primeFactors.erase 2).erase 3).card ≤ 2 := by
    rw [Finset.card_erase_of_mem h3mem, Finset.card_erase_of_mem h2mem]
    omega
  have hA := pow2 (n.factorization 2) ha
  obtain ⟨hB, hBo⟩ := pow3 (n.factorization 3) hb
  generalize 2 ^ n.factorization 2 = A at e1 e2 hA
  generalize 3 ^ n.factorization 3 = B at e1 e2 hB hBo
  rcases (by omega : ((n.primeFactors.erase 2).erase 3).card = 0 ∨
      ((n.primeFactors.erase 2).erase 3).card = 1 ∨
      ((n.primeFactors.erase 2).erase 3).card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty, mul_one] at e1 e2
    have h := arith2 A B hA hB (by rw [e2]; exact e1)
    left
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm := ppow n p hn0 (by rw [hp]; exact Finset.mem_singleton_self p)
    rw [hp, Finset.prod_singleton] at e1 e2
    generalize p ^ n.factorization p = X at e1 e2 hpm
    have h := arith3 A B X hA hB hpm.1 (by rw [e2]; exact e1)
    rw [e2] at h
    right
    exact h
  · obtain ⟨p, q, hpq, hp⟩ := Finset.card_eq_two.mp h2
    have hpR : p ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hp]
      exact Finset.mem_insert_self p _
    have hqR : q ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hp]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hpm := ppow n p hn0 hpR
    have hqm := ppow n q hn0 hqR
    have hne := ppow_ne n p q hn0 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpR))
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqR)) hpq
    rw [hp, Finset.prod_pair hpq] at e1 e2
    generalize p ^ n.factorization p = X at e1 e2 hpm hne
    generalize q ^ n.factorization q = Y at e1 e2 hqm hne
    exact (arith4 A B X Y hA hB hBo hpm.1 hpm.2.1 hpm.2.2 hqm.1 hqm.2.1 hqm.2.2 hne
      (by rw [e2]; exact e1)).elim

-- A unitary perfect number prime to 3 has 2^a >= 4 and every odd prime power >= 7, which is too small for at most four prime factors.
theorem no3 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → n.primeFactors.card ≤ 4 → False := by
  intro n hn h3 hc
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2d := two_dvd n hn0 hsum hpp
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have hdiv : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n := by
    intro p hp
    have h := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp
    rw [hsum] at h
    exact h
  have hA4 : 4 ≤ 2 ^ n.factorization 2 := by
    have h1 := hdiv 2 h2mem
    have ha2 : 2 ≤ n.factorization 2 := by
      by_contra hlt
      have e : n.factorization 2 = 1 := by omega
      rw [e] at h1
      have e3 : 1 + 2 ^ 1 = 3 := by norm_num
      rw [e3] at h1
      omega
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha2
  have hX : ∀ p ∈ n.primeFactors.erase 2,
      7 * (1 + p ^ n.factorization p) ≤ 8 * p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have hpd := Nat.dvd_of_mem_primeFactors hpm
    have hp3 : p ≠ 3 := by
      rintro rfl
      exact h3 hpd
    have he : n.factorization p ≠ 0 := by
      have := (hpr.dvd_iff_one_le_factorization hn0).mp hpd
      omega
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
    have h5 : 5 ≤ p := by
      have := hpr.two_le
      omega
    have hge := h5.trans (Nat.le_self_pow he p)
    have hXodd : p ^ n.factorization p % 2 = 1 := Nat.odd_iff.mp ((hpr.odd_of_ne_two hp2).pow)
    have hd := hdiv p hpm
    generalize p ^ n.factorization p = X at hge hXodd hd ⊢
    have hX5 : X ≠ 5 := by
      rintro rfl
      omega
    omega
  have e1 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have e2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  rw [hsum] at e1
  rw [hpp] at e2
  have hb : ∏ p ∈ n.primeFactors.erase 2, (7 * (1 + p ^ n.factorization p)) ≤
      ∏ p ∈ n.primeFactors.erase 2, (8 * p ^ n.factorization p) :=
    Finset.prod_le_prod (fun p _ => Nat.zero_le _) hX
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at hb
  have hcR : (n.primeFactors.erase 2).card ≤ 3 := by
    rw [Finset.card_erase_of_mem h2mem]
    omega
  generalize (n.primeFactors.erase 2).card = c at hb hcR
  generalize ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = Lr at e1 hb
  generalize ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = Pr at e2 hb
  generalize 2 ^ n.factorization 2 = A at e1 e2 hA4
  have key : 4 * 7 ^ c * (2 * n) ≤ 5 * 8 ^ c * n := by
    calc 4 * 7 ^ c * (2 * n) = 4 * (1 + A) * (7 ^ c * Lr) := by
          rw [← e1]
          ring
      _ ≤ 5 * A * (8 ^ c * Pr) := Nat.mul_le_mul (by omega) hb
      _ = 5 * 8 ^ c * n := by
          rw [← e2]
          ring
  interval_cases c <;> omega

-- A unitary perfect number with at most four prime factors is 6, 60 or 90.
theorem classify_all : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hn hc
  by_cases h3 : 3 ∣ n
  · exact classify n hn h3 hc
  · exact (no3 n hn h3 hc).elim

-- Comparing 2-adic valuations in the product formula; a factor 1 + p ^ e with p = 3 mod 4 and e odd is divisible by 4.
theorem balance : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n ∧
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ∧
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two]
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2d := two_dvd n hn0 hsum hpp
  have ha : 1 ≤ n.factorization 2 := (Nat.prime_two.dvd_iff_one_le_factorization hn0).mp h2d
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hn0⟩
  have hF : ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      1 + n.factorization 2 := by
    have h : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 =
        (2 * n).factorization 2 := by rw [hsum]
    rw [Nat.factorization_prod (fun p _ => (Nat.add_pos_left Nat.one_pos _).ne'),
      Finsupp.finsetSum_apply, Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h
    exact h
  have hz : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by
      have : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      omega)
  have hA : (1 + 2 ^ n.factorization 2).factorization 2 +
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem
  have hpt : ∀ p ∈ n.primeFactors.erase 2,
      1 + (if p % 4 = 3 ∧ Odd (n.factorization p) then 1 else 0) ≤
        (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hne : 1 + p ^ n.factorization p ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
    split_ifs with hc
    · have h := hc.2.nat_add_dvd_pow_add_pow p 1
      rw [one_pow, add_comm (p ^ n.factorization p) 1] at h
      have h3 : 4 ∣ p + 1 := by omega
      have h4 : 4 ∣ 1 + p ^ n.factorization p := h3.trans h
      have h22 : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [← h22] at h4
      have h5 := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h4
      omega
    · obtain ⟨k, hk⟩ : Odd (p ^ n.factorization p) :=
        (hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1).pow
      have h2 : 2 ∣ 1 + p ^ n.factorization p := ⟨k + 1, by omega⟩
      have h5 := (Nat.prime_two.dvd_iff_one_le_factorization hne).mp h2
      omega
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, ← Finset.card_filter] at hs
  refine ⟨ha, by omega, by omega⟩

theorem mod4 (p e : ℕ) (hodd : p % 2 = 1) (h : ¬ (p % 4 = 3 ∧ Odd e)) : p ^ e % 4 = 1 := by
  by_cases h1 : p % 4 = 1
  · have e1 := Nat.pow_mod p e 4
    rw [h1, one_pow] at e1
    omega
  · have h3 : p % 4 = 3 := by omega
    have he : Even e := by
      rcases Nat.even_or_odd e with he | ho
      · exact he
      · exact absurd ⟨h3, ho⟩ h
    obtain ⟨k, rfl⟩ := he
    rw [pow_add]
    obtain ⟨j, hj⟩ : ∃ j, p ^ k = 2 * j + 1 := (Nat.odd_iff.mpr hodd).pow
    rw [hj]
    have e : (2 * j + 1) * (2 * j + 1) = 4 * (j * j + j) + 1 := by ring
    rw [e]
    omega

theorem contra5 (A B X Y Z cA dA cB dB cX dX cY dY cZ dZ : ℕ) (hA : cA * (A + 1) ≤ dA * A)
    (hB : cB * (B + 1) ≤ dB * B) (hX : cX * (X + 1) ≤ dX * X) (hY : cY * (Y + 1) ≤ dY * Y)
    (hZ : cZ * (Z + 1) ≤ dZ * Z)
    (h : (A + 1) * (B + 1) * (X + 1) * (Y + 1) * (Z + 1) = 2 * (A * B * X * Y * Z))
    (hpos : 0 < A * B * X * Y * Z)
    (hc : dA * dB * dX * dY * dZ < 2 * (cA * cB * cX * cY * cZ)) : False := by
  have hb : cA * cB * cX * cY * cZ * ((A + 1) * (B + 1) * (X + 1) * (Y + 1) * (Z + 1)) ≤
      dA * dB * dX * dY * dZ * (A * B * X * Y * Z) := by
    calc cA * cB * cX * cY * cZ * ((A + 1) * (B + 1) * (X + 1) * (Y + 1) * (Z + 1))
        = (cA * (A + 1)) * (cB * (B + 1)) * (cX * (X + 1)) * (cY * (Y + 1)) * (cZ * (Z + 1)) := by
          ring
      _ ≤ (dA * A) * (dB * B) * (dX * X) * (dY * Y) * (dZ * Z) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA hB) hX) hY) hZ
      _ = dA * dB * dX * dY * dZ * (A * B * X * Y * Z) := by ring
  rw [h] at hb
  have h2 := mul_lt_mul_of_pos_right hc hpos
  have h3 : cA * cB * cX * cY * cZ * (2 * (A * B * X * Y * Z)) =
      2 * (cA * cB * cX * cY * cZ) * (A * B * X * Y * Z) := by ring
  rw [h3] at hb
  exact lt_irrefl _ (lt_of_le_of_lt hb h2)

-- 2^3, a power of 3 that is at least 9 and three distinct prime powers that are 1 mod 4: too small.
theorem arith5 (B X Y Z : ℕ) (hB : 9 ≤ B)
    (hX : 5 ≤ X) (hX4 : X % 4 = 1) (hX3 : X % 3 ≠ 0)
    (hY : 5 ≤ Y) (hY4 : Y % 4 = 1) (hY3 : Y % 3 ≠ 0)
    (hZ : 5 ≤ Z) (hZ4 : Z % 4 = 1) (hZ3 : Z % 3 ≠ 0)
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (h0 : (1 + 2 ^ 3) * ((1 + B) * ((1 + X) * ((1 + Y) * (1 + Z)))) =
      2 * (2 ^ 3 * (B * (X * (Y * Z))))) : False := by
  have h : (8 + 1) * (B + 1) * (X + 1) * (Y + 1) * (Z + 1) = 2 * (8 * B * X * Y * Z) := by
    calc (8 + 1) * (B + 1) * (X + 1) * (Y + 1) * (Z + 1)
        = (1 + 2 ^ 3) * ((1 + B) * ((1 + X) * ((1 + Y) * (1 + Z)))) := by ring
      _ = 2 * (2 ^ 3 * (B * (X * (Y * Z)))) := h0
      _ = 2 * (8 * B * X * Y * Z) := by ring
  have hpos : 0 < 8 * B * X * Y * Z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (by omega))
      (by omega)) (by omega)
  have hx : X = 5 ∨ 13 ≤ X := by omega
  have hy : Y = 5 ∨ 13 ≤ Y := by omega
  have hz : Z = 5 ∨ 13 ≤ Z := by omega
  rcases hx with hx | hx
  · have hy' : 13 ≤ Y := by omega
    have hz' : 13 ≤ Z := by omega
    exact contra5 8 B X Y Z 8 9 9 10 5 6 13 14 13 14 (by omega) (by omega) (by omega) (by omega)
      (by omega) h hpos (by norm_num)
  · rcases hy with hy | hy
    · have hz' : 13 ≤ Z := by omega
      exact contra5 8 B X Y Z 8 9 9 10 13 14 5 6 13 14 (by omega) (by omega) (by omega) (by omega)
        (by omega) h hpos (by norm_num)
    · exact contra5 8 B X Y Z 8 9 9 10 13 14 13 14 5 6 (by omega) (by omega) (by omega) (by omega)
        (by omega) h hpos (by norm_num)

-- A unitary perfect number with 2-adic valuation at most 3 is 6, 60 or 90.
theorem lowtwo : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 3 →
    n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hn ha3
  by_cases hc : n.primeFactors.card ≤ 4
  · exact classify_all n hn hc
  · exfalso
    obtain ⟨ha1, -, hcard⟩ := balance n hn
    rw [← Nat.factorization_def n Nat.prime_two] at ha1 hcard ha3
    obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [sum_udiv_eq_prod hpos.ne'] at hsum
    have hn0 : n ≠ 0 := hpos.ne'
    have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
    have hce := Finset.card_erase_of_mem h2mem
    have ha : n.factorization 2 = 3 := by omega
    have hf0 : ((n.primeFactors.erase 2).filter
        (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card = 0 := by omega
    have hcE : (n.primeFactors.erase 2).card = 4 := by omega
    have hmod4 : ∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p % 4 = 1 := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
      have hodd := Nat.odd_iff.mp (hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1)
      apply mod4 p _ hodd
      intro hcon
      have hmem : p ∈ (n.primeFactors.erase 2).filter
          (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) := Finset.mem_filter.mpr ⟨hp, hcon⟩
      rw [Finset.card_eq_zero.mp hf0] at hmem
      simp at hmem
    have h9 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    rw [hsum] at h9
    have e9 : 1 + 2 ^ n.factorization 2 = 9 := by
      rw [ha]
      norm_num
    rw [e9] at h9
    have h3 : 3 ∣ n := by omega
    have e32 : (3 : ℕ) ^ 2 = 9 := by norm_num
    have h9n : 3 ^ 2 ∣ n := by
      rw [e32]
      omega
    have hb2 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h9n
    have hB9 : 9 ≤ 3 ^ n.factorization 3 := by
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) hb2
    have h3mem : 3 ∈ n.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨by norm_num, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn0⟩⟩
    have e1 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
    have e1b : (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) =
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
      Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) h3mem
    have e2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
    have e2b : 3 ^ n.factorization 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p =
        ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) h3mem
    rw [← e1b, hsum, ha] at e1
    rw [← e2b, hpp, ha] at e2
    have hcR : ((n.primeFactors.erase 2).erase 3).card = 3 := by
      rw [Finset.card_erase_of_mem h3mem]
      omega
    obtain ⟨p, q, r, hpq, hpr, hqr, hR⟩ := Finset.card_eq_three.mp hcR
    have hpR : p ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hqR : q ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hrR : r ∈ (n.primeFactors.erase 2).erase 3 := by
      rw [hR]
      simp
    have hpm := ppow n p hn0 hpR
    have hqm := ppow n q hn0 hqR
    have hrm := ppow n r hn0 hrR
    have hp4 := hmod4 p (Finset.mem_of_mem_erase hpR)
    have hq4 := hmod4 q (Finset.mem_of_mem_erase hqR)
    have hr4 := hmod4 r (Finset.mem_of_mem_erase hrR)
    have hpP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpR)
    have hqP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqR)
    have hrP := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrR)
    have hne1 := ppow_ne n p q hn0 hpP hqP hpq
    have hne2 := ppow_ne n p r hn0 hpP hrP hpr
    have hne3 := ppow_ne n q r hn0 hqP hrP hqr
    have hp_not : p ∉ ({q, r} : Finset ℕ) := by
      simp [hpq, hpr]
    have hq_not : q ∉ ({r} : Finset ℕ) := by
      simp [hqr]
    rw [hR, Finset.prod_insert hp_not, Finset.prod_insert hq_not, Finset.prod_singleton] at e1 e2
    generalize 3 ^ n.factorization 3 = B at e1 e2 hB9
    generalize p ^ n.factorization p = X at e1 e2 hpm hp4 hne1 hne2
    generalize q ^ n.factorization q = Y at e1 e2 hqm hq4 hne1 hne3
    generalize r ^ n.factorization r = Z at e1 e2 hrm hr4 hne2 hne3
    exact arith5 B X Y Z hB9 hpm.1 hp4 hpm.2.2 hqm.1 hq4 hqm.2.2 hrm.1 hr4 hrm.2.2 hne1 hne2 hne3
      (by rw [e2]; exact e1)

-- If every g p is at least m, the product of the factors (1 + g p) / g p is at most ((m + 1) / m) ^ card.
theorem allge (T : Finset ℕ) (g : ℕ → ℕ) (m : ℕ) (h : ∀ p ∈ T, m ≤ g p) :
    m ^ T.card * ∏ p ∈ T, (1 + g p) ≤ (m + 1) ^ T.card * ∏ p ∈ T, g p := by
  rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    exact Nat.zero_le _
  · intro p hp
    have := h p hp
    nlinarith

-- Distinct values, each equal to v or at least m (v ≤ m): at most one factor is as large as (v + 1) / v.
theorem sharp (T : Finset ℕ) (g : ℕ → ℕ) (v m k : ℕ) (hvm : v ≤ m) (hk : T.card = k + 1)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → g p ≠ g q)
    (h : ∀ p ∈ T, g p = v ∨ m ≤ g p) :
    v * m ^ k * ∏ p ∈ T, (1 + g p) ≤ (v + 1) * (m + 1) ^ k * ∏ p ∈ T, g p := by
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  have key : ∃ p0 ∈ T, v * (1 + g p0) ≤ (v + 1) * g p0 ∧ ∀ q ∈ T.erase p0, m ≤ g q := by
    by_cases hex : ∃ p0 ∈ T, g p0 = v
    · obtain ⟨p0, hp0, hg⟩ := hex
      refine ⟨p0, hp0, le_of_eq (by rw [hg]; ring), ?_⟩
      intro q hq
      obtain ⟨hne, hqT⟩ := Finset.mem_erase.mp hq
      rcases h q hqT with h1 | h1
      · exact absurd (h1.trans hg.symm) (hinj q hqT p0 hp0 hne)
      · exact h1
    · have hall : ∀ q ∈ T, m ≤ g q := fun q hq =>
        (h q hq).resolve_left (fun e => hex ⟨q, hq, e⟩)
      obtain ⟨p0, hp0⟩ := hT
      refine ⟨p0, hp0, ?_, fun q hq => hall q (Finset.mem_of_mem_erase hq)⟩
      have := hall p0 hp0
      nlinarith
  obtain ⟨p0, hp0, hk0, hrest⟩ := key
  have hb := allge (T.erase p0) g m hrest
  rw [Finset.card_erase_of_mem hp0, hk, Nat.add_sub_cancel] at hb
  have ea : (1 + g p0) * ∏ p ∈ T.erase p0, (1 + g p) = ∏ p ∈ T, (1 + g p) :=
    Finset.mul_prod_erase T (fun p => 1 + g p) hp0
  have eb : g p0 * ∏ p ∈ T.erase p0, g p = ∏ p ∈ T, g p := Finset.mul_prod_erase T g hp0
  rw [← ea, ← eb]
  calc v * m ^ k * ((1 + g p0) * ∏ p ∈ T.erase p0, (1 + g p))
      = (v * (1 + g p0)) * (m ^ k * ∏ p ∈ T.erase p0, (1 + g p)) := by ring
    _ ≤ ((v + 1) * g p0) * ((m + 1) ^ k * ∏ p ∈ T.erase p0, g p) := Nat.mul_le_mul hk0 hb
    _ = (v + 1) * (m + 1) ^ k * (g p0 * ∏ p ∈ T.erase p0, g p) := by ring

-- A unitary perfect number with 2-adic valuation at most 4 is 6, 60 or 90.
-- For valuation 4: 17 * prod (1 + q) = 32 * prod q over the odd prime powers q, of which there are 4 or 5
-- (2-adic balance), with at most 5 - (their number) of them 3 mod 4; the product is then too small.
theorem lowfour : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90 := by
  intro n hn ha4
  by_cases ha3 : padicValNat 2 n ≤ 3
  · exact lowtwo n hn ha3
  by_cases hc : n.primeFactors.card ≤ 4
  · exact classify_all n hn hc
  exfalso
  obtain ⟨ha1, -, hcard⟩ := balance n hn
  rw [← Nat.factorization_def n Nat.prime_two] at ha1 hcard ha4 ha3
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hce := Finset.card_erase_of_mem h2mem
  have ha : n.factorization 2 = 4 := by omega
  have e1 : (1 + 2 ^ n.factorization 2) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem
  have e2 : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem
  rw [hsum, ha] at e1
  rw [hpp, ha] at e2
  have hEq : 17 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 32 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    have h17 : (1 + 2 ^ 4 : ℕ) = 17 := by norm_num
    have h16 : (2 ^ 4 : ℕ) = 16 := by norm_num
    rw [h17] at e1
    rw [h16] at e2
    omega
  have hposQ : 0 < ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Finset.prod_pos (fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _)
  have hinjE : ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2, p ≠ q →
      p ^ n.factorization p ≠ q ^ n.factorization q := fun p hp q hq hne =>
    ppow_ne n p q hn0 (Finset.mem_of_mem_erase hp) (Finset.mem_of_mem_erase hq) hne
  have hmod4 : ∀ p ∈ n.primeFactors.erase 2, ¬ (p % 4 = 3 ∧ Odd (n.factorization p)) → p ^ n.factorization p % 4 = 1 := by
    intro p hp hcon
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact mod4 p _ (Nat.odd_iff.mp (hpr.odd_of_ne_two (Finset.mem_erase.mp hp).1)) hcon
  have hge3 : ∀ p ∈ n.primeFactors.erase 2, 3 ≤ p ^ n.factorization p := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpm
    have he : n.factorization p ≠ 0 := by
      have := (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpm)
      omega
    have h3 : 3 ≤ p := by
      have := hpr.two_le
      omega
    exact h3.trans (Nat.le_self_pow he p)
  by_cases hE5 : (n.primeFactors.erase 2).card = 5
  · have hf0 : ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card = 0 := by omega
    have hprop : ∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = 5 ∨ 9 ≤ p ^ n.factorization p := by
      intro p hp
      have h4 := hmod4 p hp (by
        intro hcon
        have hmem : p ∈ (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) := Finset.mem_filter.mpr ⟨hp, hcon⟩
        rw [Finset.card_eq_zero.mp hf0] at hmem
        simp at hmem)
      have h3 := hge3 p hp
      omega
    have hs : 5 * 9 ^ 4 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≤ (5 + 1) * (9 + 1) ^ 4 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
      sharp _ (fun p => p ^ n.factorization p) 5 9 4 (by norm_num) hE5 hinjE hprop
    generalize ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = P at hs hEq
    generalize ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = Q at hs hEq hposQ
    norm_num at hs
    omega
  · have hE4 : (n.primeFactors.erase 2).card = 4 := by omega
    have hF : ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤ 1 := by omega
    by_cases h3 : 3 ∈ n.primeFactors
    · have h3mem : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3⟩
      have e1b : (1 + 3 ^ n.factorization 3) * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) =
          ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) :=
        Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => 1 + p ^ n.factorization p) h3mem
      have e2b : 3 ^ n.factorization 3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p = ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
        Finset.mul_prod_erase (n.primeFactors.erase 2) (fun p => p ^ n.factorization p) h3mem
      rw [← e1b, ← e2b] at hEq
      have hR3 : ((n.primeFactors.erase 2).erase 3).card = 3 := by
        rw [Finset.card_erase_of_mem h3mem]
        omega
      have hinjR : ∀ p ∈ (n.primeFactors.erase 2).erase 3, ∀ q ∈ (n.primeFactors.erase 2).erase 3, p ≠ q → p ^ n.factorization p ≠ q ^ n.factorization q :=
        fun p hp q hq hne =>
          hinjE p (Finset.mem_of_mem_erase hp) q (Finset.mem_of_mem_erase hq) hne
      have hposR : 0 < ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p :=
        Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).pos _)
      have hb1 : 1 ≤ n.factorization 3 :=
        (Nat.prime_three.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors h3)
      by_cases hb : n.factorization 3 = 1
      · have h3f : 3 ∈ (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
          Finset.mem_filter.mpr ⟨h3mem, by norm_num, by rw [hb]; exact odd_one⟩
        have hprop : ∀ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p = 5 ∨ 13 ≤ p ^ n.factorization p := by
          intro p hp
          have hpE := Finset.mem_of_mem_erase hp
          have h4 := hmod4 p hpE (by
            intro hcon
            have hpf : p ∈ (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) := Finset.mem_filter.mpr ⟨hpE, hcon⟩
            exact (Finset.mem_erase.mp hp).1 (Finset.card_le_one.mp hF p hpf 3 h3f))
          have hm := ppow n p hn0 hp
          omega
        have hs : 5 * 13 ^ 2 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) ≤
            (5 + 1) * (13 + 1) ^ 2 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p :=
          sharp _ (fun p => p ^ n.factorization p) 5 13 2 (by norm_num) hR3 hinjR hprop
        rw [hb] at hEq
        generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) = P at hs hEq
        generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p = Q at hs hEq hposR
        norm_num at hs hEq
        omega
      · have hb2 : 2 ≤ n.factorization 3 := by omega
        have hB9 : 9 ≤ 3 ^ n.factorization 3 := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ n.factorization 3 := Nat.pow_le_pow_right (by norm_num) hb2
        have hprop : ∀ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p = 5 ∨ 7 ≤ p ^ n.factorization p := by
          intro p hp
          have hm := ppow n p hn0 hp
          omega
        have hs : 5 * 7 ^ 2 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) ≤
            (5 + 1) * (7 + 1) ^ 2 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p :=
          sharp _ (fun p => p ^ n.factorization p) 5 7 2 (by norm_num) hR3 hinjR hprop
        generalize 3 ^ n.factorization 3 = B at hEq hB9
        generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) = P at hs hEq
        generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p = Q at hs hEq hposR
        norm_num at hs
        have h2' : 245 * ((1 + B) * P) ≤ 384 * (Q + B * Q) := by
          calc 245 * ((1 + B) * P) = (1 + B) * (245 * P) := by ring
            _ ≤ (1 + B) * (384 * Q) := Nat.mul_le_mul_left (1 + B) hs
            _ = 384 * (Q + B * Q) := by ring
        have hX : 9 * Q ≤ B * Q := Nat.mul_le_mul_right Q hB9
        omega
    · have hprop : ∀ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = 5 ∨ 7 ≤ p ^ n.factorization p := by
        intro p hp
        have hp3 : p ≠ 3 := fun e => h3 (by rw [← e]; exact Finset.mem_of_mem_erase hp)
        have hm := ppow n p hn0 (Finset.mem_erase.mpr ⟨hp3, hp⟩)
        omega
      have hs : 5 * 7 ^ 3 * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≤ (5 + 1) * (7 + 1) ^ 3 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
        sharp _ (fun p => p ^ n.factorization p) 5 7 3 (by norm_num) hE4 hinjE hprop
      generalize ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = P at hs hEq
      generalize ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = Q at hs hEq hposQ
      norm_num at hs
      omega

end OMA.P_Erdos1052_lowfour

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R10.H1 :=
  OMA.P_Erdos1052_lowfour.lowfour
