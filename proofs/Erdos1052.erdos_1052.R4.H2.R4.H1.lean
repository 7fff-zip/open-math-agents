import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R4

-- Step Erdos1052.erdos_1052.R4.H2.R4.H1: repeated odd primes contribute less than 4 / 3 (odd prime squares product), so 2-part times simple odd primes exceeds 3 / 2 and a simple odd prime exists

namespace OMA.P_Erdos1052_cl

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


-- One step of the telescoping bound over odd k = 15 + 2 y: (2k-3)/(2k-2) * (1 + 1/k^2) <= (2k+1)/(2k+2).
theorem step_ineq (y : ℝ) (hy : 0 ≤ y) :
    28 / 27 * ((27 + 4 * y) / (28 + 4 * y)) * (1 + 1 / (15 + 2 * y) ^ 2) ≤
      28 / 27 * ((27 + 4 * (y + 1)) / (28 + 4 * (y + 1))) := by
  have h1 : (0 : ℝ) < 28 + 4 * y := by linarith
  have h2 : (0 : ℝ) < 28 + 4 * (y + 1) := by linarith
  have h3 : (0 : ℝ) < 15 + 2 * y := by linarith
  have key : 28 / 27 * ((27 + 4 * (y + 1)) / (28 + 4 * (y + 1))) -
      28 / 27 * ((27 + 4 * y) / (28 + 4 * y)) * (1 + 1 / (15 + 2 * y) ^ 2)
      = 28 / 27 * ((36 + 4 * y) / ((28 + 4 * y) * (28 + 4 * (y + 1)) * (15 + 2 * y) ^ 2)) := by
    field_simp
    ring
  have hpos : (0 : ℝ) ≤
      28 / 27 * ((36 + 4 * y) / ((28 + 4 * y) * (28 + 4 * (y + 1)) * (15 + 2 * y) ^ 2)) :=
    mul_nonneg (by norm_num)
      (div_nonneg (by linarith) (le_of_lt (mul_pos (mul_pos h1 h2) (pow_pos h3 2))))
  linarith

theorem tele (N : ℕ) :
    ∏ j ∈ Finset.range N, (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) ≤
      28 / 27 * ((27 + 4 * (N : ℝ)) / (28 + 4 * (N : ℝ))) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ]
    have h2 : (0 : ℝ) ≤ 1 + 1 / ((15 + 2 * (N : ℝ)) ^ 2) := by positivity
    have h3 := mul_le_mul_of_nonneg_right ih h2
    have h4 := step_ineq (N : ℝ) (Nat.cast_nonneg N)
    push_cast
    linarith

-- Any finite set of odd k >= 15 has product of 1 + 1/k^2 at most 28/27.
theorem bigbound (W : Finset ℕ) (hW : ∀ k ∈ W, 15 ≤ k ∧ k % 2 = 1) :
    ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) ≤ 28 / 27 := by
  have hinj : Set.InjOn (fun k : ℕ => (k - 15) / 2) (W : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x ∈ W := hx
    have hy' : y ∈ W := hy
    have h1 := hW x hx'
    have h2 := hW y hy'
    have h3 : (x - 15) / 2 = (y - 15) / 2 := hxy
    omega
  have e1 : ∏ k ∈ W, (1 + (((k ^ 2 : ℕ) : ℝ))⁻¹) =
      ∏ j ∈ W.image (fun k : ℕ => (k - 15) / 2), (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) := by
    rw [Finset.prod_image hinj]
    refine Finset.prod_congr rfl (fun k hk => ?_)
    show 1 + (((k ^ 2 : ℕ) : ℝ))⁻¹ = 1 + 1 / ((15 + 2 * ((((k - 15) / 2 : ℕ)) : ℝ)) ^ 2)
    have h1 := hW k hk
    have hk' : k = 15 + 2 * ((k - 15) / 2) := by omega
    have hk'' : (k : ℝ) = 15 + 2 * (((k - 15) / 2 : ℕ) : ℝ) := by exact_mod_cast hk'
    rw [← hk'', one_div, Nat.cast_pow]
  obtain ⟨M, hM⟩ := (W.image (fun k : ℕ => (k - 15) / 2)).exists_nat_subset_range
  rw [e1]
  have hmono : ∏ j ∈ W.image (fun k : ℕ => (k - 15) / 2), (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) ≤
      ∏ j ∈ Finset.range M, (1 + 1 / ((15 + 2 * (j : ℝ)) ^ 2)) :=
    Finset.prod_le_prod_of_subset_of_one_le hM (fun j _ => by positivity) (fun j _ _ => by
      have h0 : (0 : ℝ) ≤ 1 / ((15 + 2 * (j : ℝ)) ^ 2) := by positivity
      linarith)
  have ht := tele M
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hfrac : (27 + 4 * (M : ℝ)) / (28 + 4 * (M : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  linarith

-- Split at 15: the primes 3, 5, 7, 11, 13 are handled exactly, the rest by the telescoping bound.
theorem step : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≠ 2) →
    ∏ p ∈ S, (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) < 5 / 4 := by
  intro S hS
  have hsplit := Finset.prod_filter_mul_prod_filter_not S (fun p => p < 15)
    (fun p : ℕ => 1 + ((p ^ 2 : ℕ) : ℝ)⁻¹)
  have hbig : ∏ p ∈ S.filter (fun p => ¬ p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤ 28 / 27 := by
    apply bigbound
    intro k hk
    obtain ⟨hkS, hk15⟩ := Finset.mem_filter.mp hk
    obtain ⟨hpr, hp2⟩ := hS k hkS
    rcases hpr.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨by omega, h⟩
  have hsmall : ∏ p ∈ S.filter (fun p => p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) ≤
      10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169) := by
    have hG : ∀ p ∈ S.filter (fun p => p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) =
        (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else 1) := by
      intro p hp
      obtain ⟨hpS, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpr, hp2⟩ := hS p hpS
      have hc : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
        interval_cases p <;> first | omega | (exfalso; revert hpr; norm_num; done)
      rw [if_pos hc]
    rw [Finset.prod_congr rfl hG]
    have hsub : S.filter (fun p => p < 15) ⊆ Finset.range 15 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hle := Finset.prod_le_prod_of_subset_of_one_le hsub
      (f := fun p : ℕ => (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then
        (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else 1))
      (fun p _ => by split_ifs <;> positivity)
      (fun p _ _ => by
        split_ifs
        · have h0 : (0 : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ)⁻¹ := by positivity
          linarith
        · exact le_rfl)
    have hval : ∏ p ∈ Finset.range 15, (if p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 then
        (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) else (1 : ℝ)) =
        10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169) := by
      norm_num [Finset.prod_range_succ]
    exact le_trans hle (le_of_eq hval)
  have hb0 : (0 : ℝ) ≤ ∏ p ∈ S.filter (fun p => ¬ p < 15), (1 + ((p ^ 2 : ℕ) : ℝ)⁻¹) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  rw [← hsplit]
  calc _ ≤ (10 / 9 * (26 / 25) * (50 / 49) * (122 / 121) * (170 / 169)) * (28 / 27) :=
        mul_le_mul hsmall hbig hb0 (by norm_num)
    _ < 5 / 4 := by norm_num


-- Odd prime powers with exponent at least 2: compare with the product over odd prime squares (< 5 / 4).
theorem part1 (R : Finset ℕ) (e : ℕ → ℕ) (hR : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) < 4 / 3 := by
  have h1 := step R (fun q hq => ⟨(hR q hq).1, (hR q hq).2.1⟩)
  have h2 : ((∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) : ℚ) : ℝ) ≤
      ∏ q ∈ R, (1 + ((q ^ 2 : ℕ) : ℝ)⁻¹) := by
    push_cast
    apply Finset.prod_le_prod
    · intro q _
      positivity
    · intro q hq
      obtain ⟨hpr, -, he⟩ := hR q hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hpr.one_lt.le
      have hpow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (e q) := pow_le_pow_right₀ hq1 he
      have hpos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      have hinv := inv_anti₀ hpos hpow
      rw [one_div]
      linarith
  have h3 : ((∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) : ℚ) : ℝ) < ((4 / 3 : ℚ) : ℝ) := by
    have h43 : ((4 / 3 : ℚ) : ℝ) = 4 / 3 := by norm_num
    rw [h43]
    linarith
  exact Rat.cast_lt.mp h3

theorem abc (A Bp C : ℚ) (h : A * (Bp * C) = 2) (hC0 : 0 < C) (hC : C < 4 / 3) :
    3 / 2 < A * Bp := by
  by_contra hcon
  have h' := not_lt.mp hcon
  have h2 := mul_le_mul_of_nonneg_right h' hC0.le
  nlinarith

-- Both parts: the bound for repeated odd primes, and consequently the simple odd primes carry more than 3 / 2.
theorem cl : (∀ (R : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) < 4 / 3) ∧
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 / 2 : ℚ) < (1 + 1 / ((2 ^ n.factorization 2 : ℕ) : ℚ)) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + 1 / (p : ℚ)) ∧
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).Nonempty := by
  refine ⟨part1, ?_⟩
  intro n hn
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
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hQ : ∏ x ∈ n.primeFactors, (1 + 1 / ((x ^ n.factorization x : ℕ) : ℚ)) = 2 := by
    have h1 : ∀ x ∈ n.primeFactors, (1 + 1 / ((x ^ n.factorization x : ℕ) : ℚ)) =
        ((1 + x ^ n.factorization x : ℕ) : ℚ) / ((x ^ n.factorization x : ℕ) : ℚ) := by
      intro x hx
      have hx0 : ((x ^ n.factorization x : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (pow_pos (Nat.prime_of_mem_primeFactors hx).pos _).ne'
      field_simp
      push_cast
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      hsum, hpp]
    push_cast
    field_simp
  have hP : n.primeFactors = insert 2 ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) ∪ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      by_cases h2 : x = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization x = 1
        · exact Or.inr (Or.inl ⟨hx, h2, h1⟩)
        · exact Or.inr (Or.inr ⟨hx, h2, h1⟩)
    · rintro (h | h | h)
      · rw [h]
        exact h2mem
      · exact h.1
      · exact h.1
  have h2notin : 2 ∉ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) ∪ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
    simp
  have hdisj : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) :=
    Finset.disjoint_left.mpr (fun x hs hr =>
      (Finset.mem_filter.mp hr).2.2 (Finset.mem_filter.mp hs).2.2)
  rw [hP, Finset.prod_insert h2notin, Finset.prod_union hdisj] at hQ
  have hS1 : ∏ x ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + 1 / ((x ^ n.factorization x : ℕ) : ℚ)) = ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + 1 / (p : ℚ)) :=
    Finset.prod_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2.2, pow_one])
  rw [hS1] at hQ
  have hC := part1 (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) n.factorization (fun q hq => by
    obtain ⟨hqm, hq2, hq1⟩ := Finset.mem_filter.mp hq
    have hpr := Nat.prime_of_mem_primeFactors hqm
    have h1 := (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hqm)
    exact ⟨hpr, hq2, by omega⟩)
  have hC0 : (0 : ℚ) < ∏ x ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + 1 / ((x ^ n.factorization x : ℕ) : ℚ)) :=
    Finset.prod_pos (fun q _ => by positivity)
  have hgt := abc _ _ _ hQ hC0 hC
  refine ⟨hgt, ?_⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne, Finset.prod_empty, mul_one] at hgt
  have h2a : (2 : ℚ) ≤ ((2 ^ n.factorization 2 : ℕ) : ℚ) := by
    have h : 2 ≤ 2 ^ n.factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
    exact_mod_cast h
  have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2a
  linarith

end OMA.P_Erdos1052_cl

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R4.H1 :=
  OMA.P_Erdos1052_cl.cl
