import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H2.R2.H1
-- Credit: @dogaozden (Claude Opus 5.5); the unitary-divisor product formula is from @adammcarter / @mijuny (merged step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1)
-- Each odd p in S gives a factor 2 of 1 + p; the identity's 2-adic valuation is a + 1.

namespace OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H1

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

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_dvd_one_add_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ∣ 1 + p ^ e := by
  have hodd : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  rcases hodd with ⟨k, hk⟩
  exact ⟨k + 1, by omega⟩

theorem one_le_fact_two {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd (by positivity) (two_dvd_one_add_pow hp hp2)

theorem card_le_sum_fact_two (P : Finset ℕ) (e : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    P.card ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 2 := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun p hp => one_le_fact_two (hP p hp).1 (hP p hp).2

theorem card_erase_two_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hn : n ≠ 0 := h.2.ne'
  have hid := prod_eq_two_mul h
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have rhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have lower := card_le_sum_fact_two (n.primeFactors.erase 2) (fun p => n.factorization p)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp), Finset.ne_of_mem_erase hp⟩)
  have sub : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 ≤
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
  rw [← key, hid, rhs] at sub
  omega

theorem odd_dvd_of_dvd_two_mul {r m : ℕ} (hr : Odd r) (h : r ∣ 2 * m) : r ∣ m := by
  have hcop : Nat.Coprime r 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hr.not_two_dvd_nat).symm
  exact hcop.dvd_of_dvd_mul_left h

theorem sq_dvd_of_two_factors {n r q s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hs : s ∈ n.primeFactors) (hqs : q ≠ s)
    (hrq : r ∣ 1 + q ^ n.factorization q) (hrs : r ∣ 1 + s ^ n.factorization s) (hr : Odd r) :
    r ^ 2 ∣ n := by
  have hid := prod_eq_two_mul hn
  have hsub : ({q, s} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h1 := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rw [Finset.prod_pair hqs, hid] at h1
  have h2 : r * r ∣ 2 * n := (Nat.mul_dvd_mul hrq hrs).trans h1
  rw [← pow_two] at h2
  exact odd_dvd_of_dvd_two_mul (hr.pow) h2

theorem dvd_of_dvd_factor {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ n.primeFactors)
    (hq : Odd q) (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hid := prod_eq_two_mul hn
  have h1 : (1 + p ^ n.factorization p) ∣ ∏ x ∈ n.primeFactors, (1 + x ^ n.factorization x) :=
    Finset.dvd_prod_of_mem _ hp
  rw [hid] at h1
  exact odd_dvd_of_dvd_two_mul hq (hd.trans h1)

theorem odd_fermat {a : ℕ} (ha : 1 ≤ a) : Odd (2 ^ a + 1) :=
  (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one

theorem two_mem_pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), h.2.ne'⟩

theorem fermat_dvd_n {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2)
    (hd : q ∣ 2 ^ n.factorization 2 + 1) : q ∣ n :=
  dvd_of_dvd_factor h (two_mem_pf h ha) ((odd_fermat ha).of_dvd_nat hd) (by rw [add_comm]; exact hd)

theorem pf_fermat_sub {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (odd_fermat ha)) (even_iff_two_dvd.mpr hpd)
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, fermat_dvd_n h ha hpd, h.2.ne'⟩⟩

theorem sum_fact_two_erase {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have hid := prod_eq_two_mul h
  have hne : ∀ p ∈ n.primeFactors, (1 + p ^ n.factorization p) ≠ 0 := fun p _ => by positivity
  have key : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2
      = ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have rhs : (2 * n).factorization 2 = 1 + n.factorization 2 := by
    rw [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
  have h0 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    exact (odd_fermat ha).not_two_dvd_nat
  have hs := Finset.sum_erase n.primeFactors
    (f := fun p => (1 + p ^ n.factorization p).factorization 2) (a := 2) h0
  rw [hs, ← key, hid, rhs]
  omega

theorem fermat_sub_dvd {a : ℕ} (ha : a ≠ 0) :
    2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨m, hm⟩ : 2 ^ a.factorization 2 ∣ a :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr le_rfl
  have hmo : Odd m := by
    rw [Nat.odd_iff, ← Nat.two_dvd_ne_zero]
    rintro ⟨k, rfl⟩
    have h2 : 2 ^ (a.factorization 2 + 1) ∣ a := ⟨k, by rw [pow_succ]; linear_combination hm⟩
    have := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp h2
    omega
  have := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1 hmo
  rw [one_pow, ← pow_mul, ← hm] at this
  exact this

theorem rat_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have hid := prod_eq_two_mul h
  have hpow := prod_primeFactors_pow_self hn
  have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have e1 : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [add_div, div_self (hne p hp), one_div, add_comm]
  rw [e1, Finset.prod_div_distrib]
  have c1 : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hid
  have c2 : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
    exact_mod_cast hpow
  rw [c1, c2]
  have : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [mul_div_assoc, div_self this, mul_one]

theorem rat_identity_erase {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have := Finset.mul_prod_erase n.primeFactors
    (fun p => (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) (two_mem_pf h ha)
  rw [rat_identity h] at this
  simpa using this

theorem prod_erase_ge {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 4 ≤ n.factorization 2) :
    (32 / 17 : ℚ) ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) := by
  have hid := rat_identity_erase h (by omega)
  have hP0 : 0 ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) :=
    Finset.prod_nonneg fun p _ => by positivity
  have h16 : 2 ^ 4 ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
  norm_num at h16
  have hy : (16 : ℚ) ≤ (2 : ℚ) ^ n.factorization 2 := by exact_mod_cast h16
  have hy0 : ((2 : ℚ) ^ n.factorization 2) ≠ 0 := by positivity
  have hxy := mul_inv_cancel₀ hy0
  have hx0 : 0 ≤ ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hx16 : 16 * ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hP0 (sub_nonneg.mpr hx16)]

theorem sum_v2_S_le {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 1 ≤ a)
    (hP : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := Nat.odd_iff.mp hc
    omega
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hP2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, fun h => (hP p hp).2 (h ▸ h2b)⟩
  generalize hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) = u at heq
  have hu0 : u ≠ 0 := by
    rw [← hu]
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hS0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hSp0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).1.ne_zero)
  have hnd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
    exact (hP2 p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP2 p hp).1).mp hd).symm
  have hB : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hS2 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have key := congrArg (fun x : ℕ => x.factorization 2) heq
  rw [Nat.factorization_mul hu0 hS0, Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hSp0,
    Nat.factorization_mul two_ne_zero hb0] at key
  simp only [Finsupp.add_apply, hS2, hB, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnd] at key
  omega

theorem distinct_sum_bound (J : Finset ℕ) :
    (∀ j ∈ J, 2 ≤ j) → J.card * (J.card + 3) ≤ 2 * ∑ j ∈ J, j := by
  refine Finset.induction_on_max J (by simp) ?_
  intro a s hlt ih hJ
  have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
  have ih' := ih (fun j hj => hJ j (Finset.mem_insert_of_mem hj))
  have hsub : s ⊆ Finset.Ico 2 a := fun x hx =>
    Finset.mem_Ico.mpr ⟨hJ x (Finset.mem_insert_of_mem hx), hlt x hx⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have ha2 : 2 ≤ a := hJ a (Finset.mem_insert_self a s)
  have hc' : s.card + 2 ≤ a := by omega
  rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
  nlinarith

theorem prod_split3 {n : ℕ} (f : ℕ → ℕ) (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors, f p =
      f 2 * (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p) := by
  rw [← Finset.mul_prod_erase n.primeFactors f h2, mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun p => n.factorization p ≠ 1)]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase, not_not]
    tauto

theorem prod_split_identity {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ n.factorization 2) :
    (1 + 2 ^ n.factorization 2) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), (1 + q ^ n.factorization q)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
      2 ^ (n.factorization 2 + 1) *
        (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), q ^ n.factorization q) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h2 := two_mem_pf h ha
  have hid := prod_eq_two_mul h
  have hpow := prod_primeFactors_pow_self h.2.ne'
  rw [prod_split3 (fun p => 1 + p ^ n.factorization p) h2] at hid
  rw [prod_split3 (fun p => p ^ n.factorization p) h2] at hpow
  have e1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have e2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [e1] at hid
  rw [e2] at hpow
  rw [hid]
  conv_lhs => rw [← hpow]
  ring

theorem card_SR_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤ n.factorization 2 + 1 := by
  have hcard := card_erase_two_le h
  have hdisj : Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    exact h2.2 h1.2
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ∪
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) ⊆ n.primeFactors.erase 2 := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨h2, h1⟩
    · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp h
      exact Finset.mem_erase.mpr ⟨h2, h1⟩
  have hc := Finset.card_le_card hsub
  have hu := Finset.card_union_add_card_inter
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1))
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty] at hu
  omega

theorem S_eq_R {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hp2, hd⟩
    have h2 := (hp.pow_dvd_iff_le_factorization hn).mp hd
    exact ⟨⟨hp, (dvd_pow_self p two_ne_zero).trans hd, hn⟩, hp2, by omega⟩
  · rintro ⟨⟨hp, hpn, -⟩, hp2, h1⟩
    have h0 := (hp.dvd_iff_one_le_factorization hn).mp hpn
    exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩


end OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H1

open OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2.H1
  intro c hc _ a S
  dsimp only
  intro ha hP heq
  have hsum := sum_v2_S_le hc (by omega) hP heq
  have hne : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, fun h => (hP p hp).2 (by rw [h]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)⟩
  have hcard := card_le_sum_fact_two S (fun _ => 1) hne
  simp only [pow_one] at hcard
  omega

