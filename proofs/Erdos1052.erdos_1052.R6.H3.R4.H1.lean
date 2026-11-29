import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R4

-- Step Erdos1052.erdos_1052.R6.H3.R4.H1: ten distinct prime powers that are 1 mod 6 give a product of (1+1/x) below 8/5, and 5/4 times 8/5 is 2, so the product formula needs at least eleven

namespace OMA.P_Erdos1052_elevenprimes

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
theorem one_add_sum_le (S : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ x ∈ S, 0 ≤ f x) :
    1 + ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 + f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have h2 := hf a (Finset.mem_insert_self a s)
    have h3 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith [mul_nonneg h2 h3, mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℚ) ≤ 1 + f a)]

-- Rational form of the product formula with the factor at 2 split off, and Bernoulli's inequality for the sum.
theorem recip : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ padicValNat 2 n →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 ∧
    ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ < 1 := by
  intro n hn ha
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  have hn0 : n ≠ 0 := hpos.ne'
  have hpp : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  have hQ : ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) = 2 := by
    have h1 : ∀ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) ^ n.factorization p)) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have h0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      hsum, hpp]
    have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    push_cast
    field_simp
  simp only [one_div] at hQ
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.factorization_def n Nat.prime_two] at ha
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  have hB : ((1:ℚ) + (((2:ℕ):ℚ) ^ n.factorization 2)⁻¹) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + ((p:ℚ) ^ n.factorization p)⁻¹) =
      ∏ p ∈ n.primeFactors, (1 + ((p:ℚ) ^ n.factorization p)⁻¹) :=
    Finset.mul_prod_erase n.primeFactors (fun p : ℕ => 1 + ((p:ℚ) ^ n.factorization p)⁻¹) h2
  rw [hQ, Nat.factorization_def n Nat.prime_two] at hB
  simp only [Nat.cast_ofNat] at hB
  have h1 := one_add_sum_le (n.primeFactors.erase 2) (fun p => ((p : ℚ) ^ n.factorization p)⁻¹)
    (fun x _ => by positivity)
  have hS0 : (0:ℚ) ≤ ∑ p ∈ n.primeFactors.erase 2, ((p : ℚ) ^ n.factorization p)⁻¹ :=
    Finset.sum_nonneg (fun p _ => by positivity)
  have hX : (0:ℚ) < ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hP : (0:ℚ) < ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
    linarith
  have hXP := mul_pos hX hP
  refine ⟨hB, ?_⟩
  nlinarith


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

-- k + 1 distinct numbers that are 1 mod 6 and at least 7 reach 7 + 6 k.
theorem maxbound (T : Finset ℕ) (k : ℕ) (hT : ∀ x ∈ T, 7 ≤ x ∧ x % 6 = 1) (hc : T.card = k + 1)
    (m : ℕ) (hm : ∀ x ∈ T, x ≤ m) : 7 + 6 * k ≤ m := by
  have h := Finset.card_le_card_of_injOn (s := T) (t := Finset.range ((m - 7) / 6 + 1))
    (fun x => (x - 7) / 6)
    (by
      intro x hx
      have hx' : x ∈ T := hx
      show (x - 7) / 6 ∈ Finset.range ((m - 7) / 6 + 1)
      have h1 := hm x hx'
      have h2 := hT x hx'
      rw [Finset.mem_range]
      omega)
    (by
      intro x hx y hy hxy
      have hx' : x ∈ T := hx
      have hy' : y ∈ T := hy
      have h1 := hT x hx'
      have h2 := hT y hy'
      have h3 : (x - 7) / 6 = (y - 7) / 6 := hxy
      omega)
  rw [Finset.card_range, hc] at h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have h1 := hm x hx
  have h2 := hT x hx
  omega

-- The product of 1 + 1/x over k distinct such numbers is at most the product over the first k of them.
theorem prodbound : ∀ k : ℕ, ∀ T : Finset ℕ, T.card = k → (∀ x ∈ T, 7 ≤ x ∧ x % 6 = 1) →
    ∏ x ∈ T, (1 + ((x : ℚ))⁻¹) ≤ ∏ i ∈ Finset.range k, (1 + (((7 + 6 * i : ℕ) : ℚ))⁻¹) := by
  intro k
  induction k with
  | zero =>
    intro T hc _
    rw [Finset.card_eq_zero.mp hc]
    simp
  | succ k ih =>
    intro T hc hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := Finset.max'_mem T hne
    have hmax := maxbound T k hT hc (T.max' hne) (fun x hx => Finset.le_max' T x hx)
    generalize T.max' hne = m at hmem hmax
    have ih' := ih (T.erase m) (by
      have := Finset.card_erase_of_mem hmem
      omega) (fun x hx => hT x (Finset.mem_of_mem_erase hx))
    have e : (1 + ((m : ℚ))⁻¹) * ∏ x ∈ T.erase m, (1 + ((x : ℚ))⁻¹) =
        ∏ x ∈ T, (1 + ((x : ℚ))⁻¹) :=
      Finset.mul_prod_erase T (fun x : ℕ => 1 + ((x : ℚ))⁻¹) hmem
    rw [← e, Finset.prod_range_succ, mul_comm (1 + ((m : ℚ))⁻¹) _]
    have h7 : (0 : ℚ) < ((7 + 6 * k : ℕ) : ℚ) := by positivity
    have hle : ((7 + 6 * k : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hmax
    have hinv := inv_anti₀ h7 hle
    exact mul_le_mul ih' (by linarith) (by positivity)
      (Finset.prod_nonneg (fun i _ => by positivity))

-- With every odd prime power at least 7 and 1 mod 6, ten of them give a product below 8/5, too small for the product formula.
theorem step : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors.erase 2,
      7 ≤ p ^ n.factorization p ∧ p ^ n.factorization p % 6 = 1) →
    11 ≤ (n.primeFactors.erase 2).card := by
  intro n hn ha hX
  obtain ⟨hprod, -⟩ := recip n hn (by omega)
  have hn0 : n ≠ 0 := hn.2.ne'
  by_contra hlt
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors.erase 2 : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hp' : p ∈ n.primeFactors.erase 2 := hp
    have hq' : q ∈ n.primeFactors.erase 2 := hq
    exact ppow_ne n p q hn0 (Finset.mem_of_mem_erase hp') (Finset.mem_of_mem_erase hq') hne hpq
  have hb := prodbound _ ((n.primeFactors.erase 2).image (fun p => p ^ n.factorization p)) rfl (by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact hX p hp)
  rw [Finset.prod_image hinj, Finset.card_image_of_injOn hinj] at hb
  simp only [Nat.cast_pow] at hb
  have hc : (n.primeFactors.erase 2).card ≤ 10 := by omega
  have hmono : ∏ i ∈ Finset.range (n.primeFactors.erase 2).card, (1 + (((7 + 6 * i : ℕ) : ℚ))⁻¹) ≤
      ∏ i ∈ Finset.range 10, (1 + (((7 + 6 * i : ℕ) : ℚ))⁻¹) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hc)
      (fun i _ => by positivity)
      (fun i _ _ => by
        have h0 : (0 : ℚ) ≤ (((7 + 6 * i : ℕ) : ℚ))⁻¹ := by positivity
        linarith)
  have hval : ∏ i ∈ Finset.range 10, (1 + (((7 + 6 * i : ℕ) : ℚ))⁻¹) < 8 / 5 := by
    norm_num [Finset.prod_range_succ]
  have h2 : ((2 : ℚ) ^ padicValNat 2 n)⁻¹ ≤ 1 / 4 := by
    have h4 : (4 : ℚ) ≤ 2 ^ padicValNat 2 n := by
      calc (4 : ℚ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ padicValNat 2 n := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have hx0 : (0 : ℚ) ≤ ((2 : ℚ) ^ padicValNat 2 n)⁻¹ := by positivity
  have hP0 : (0 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  have hPlt := lt_of_le_of_lt (hb.trans hmono) hval
  generalize ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = P at hprod hP0 hPlt
  generalize ((2 : ℚ) ^ padicValNat 2 n)⁻¹ = x at hprod h2 hx0
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) hP0]

end OMA.P_Erdos1052_elevenprimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R4.H1 :=
  OMA.P_Erdos1052_elevenprimes.step
