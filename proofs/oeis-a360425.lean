import OMAStatements.S_oeis_a360425
import Mathlib

namespace OMA.P_oeis_a360425
open OMA.S_oeis_a360425 Finset

theorem pillai_range (n : ℕ) : pillai n = ∑ k ∈ range n, Nat.gcd n k := by
  have h1 : ∑ k ∈ range (n + 1), Nat.gcd n k = ∑ k ∈ range n, Nat.gcd n k + n := by
    rw [sum_range_succ, Nat.gcd_self]
  have h2 : ∑ k ∈ range (n + 1), Nat.gcd n k = pillai n + n := by
    rw [sum_range_succ', Nat.gcd_zero_right, pillai, add_left_inj]
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun i _ => ?_
    rw [Nat.gcd_comm]; ring_nf
  omega

theorem pillai_div (n : ℕ) : pillai n = ∑ d ∈ n.divisors, d * Nat.totient (n / d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [pillai]
  rw [pillai_range, ← sum_fiberwise_of_maps_to (g := fun k => Nat.gcd n k) (t := n.divisors)]
  · refine sum_congr rfl fun d hd => ?_
    rw [Nat.totient_div_of_dvd (Nat.dvd_of_mem_divisors hd)]
    rw [sum_congr rfl (g := fun _ => d) (fun x hx => (mem_filter.1 hx).2), sum_const, smul_eq_mul,
      mul_comm]
  · intro k _
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_left _ _, hn.ne'⟩

def T : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩

theorem T_mult : T.IsMultiplicative :=
  ⟨rfl, fun h => Nat.totient_mul h⟩

theorem pillai_eq (n : ℕ) : pillai n = (ArithmeticFunction.id * T) n := by
  rw [pillai_div, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => ArithmeticFunction.id x * T y)]
  rfl

theorem pillai_mul {m n : ℕ} (h : Nat.Coprime m n) : pillai (m * n) = pillai m * pillai n := by
  simp only [pillai_eq]
  exact (ArithmeticFunction.isMultiplicative_id.mul T_mult).map_mul_of_coprime h

theorem pillai_pow_aux {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pillai (p ^ k) = ∑ i ∈ range (k + 1), p ^ (k - i) * Nat.totient (p ^ i) := by
  rw [pillai_eq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.id x * T y),
    Nat.divisors_prime_pow hp, sum_map]
  refine sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk, ArithmeticFunction.id_apply]
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]
  rfl

theorem pillai_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    pillai (p ^ (k + 1)) = p * pillai (p ^ k) + p ^ k * (p - 1) := by
  rw [pillai_pow_aux hp, pillai_pow_aux hp, sum_range_succ, Nat.sub_self, pow_zero, one_mul,
    Nat.totient_prime_pow_succ hp, mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
  rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]; ring

theorem pillai_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p * pillai (p ^ k) + k * p ^ k = (k + 1) * p ^ (k + 1) := by
  induction k with
  | zero => simp [pillai]
  | succ k ih =>
    rw [pillai_pow_succ hp]
    have h1 : 1 ≤ p := hp.one_lt.le
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at *
    rw [pow_succ] at ih ⊢
    rw [pow_succ]
    zify at ih ⊢
    linear_combination ((q:ℤ) + 1) * ih

theorem pillai_ge (n : ℕ) : n ≤ pillai n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [pillai_range]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  simp

theorem pillai_two_pow (x : ℕ) : 2 * pillai (2 ^ x) = 2 ^ x * (x + 2) := by
  have h := pillai_pow Nat.prime_two x
  rw [pow_succ] at h
  nlinarith

theorem pillai_prime_pow {l : ℕ} (hl : l.Prime) (y : ℕ) :
    l * pillai (l ^ y) = l ^ y * (y * (l - 1) + l) := by
  have h := pillai_pow hl y
  obtain ⟨q, rfl⟩ : ∃ q, l = q + 1 := ⟨l - 1, by have := hl.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ] at h
  zify at h ⊢
  linear_combination h

theorem decomp {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    ∃ s, n = p ^ n.factorization p * s ∧ Nat.Coprime p s :=
  ⟨_, (Nat.ordProj_mul_ordCompl_eq_self n p).symm, Nat.coprime_ordCompl hp hn⟩

/-- the move r -> 9 r / 8 -/
theorem move_up {r : ℕ} (hr : r ≠ 0) (h25 : 2 ^ 25 ∣ r) :
    ∃ n, r < n ∧ 8 * n = 9 * r ∧ pillai r < pillai n := by
  obtain ⟨m, hm, hm2⟩ := decomp Nat.prime_two hr
  set a := r.factorization 2 with ha
  have ha25 : 25 ≤ a := (Nat.prime_two.pow_dvd_iff_le_factorization hr).1 h25
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hr hm
  obtain ⟨s, hs, hs3⟩ := decomp Nat.prime_three hm0
  set b := m.factorization 3 with hb
  have hs2 : Nat.Coprime 2 s := Nat.Coprime.coprime_dvd_right ⟨3 ^ b, by rw [hs]; ring⟩ hm2
  obtain ⟨c, hc⟩ : ∃ c, a = c + 3 := ⟨a - 3, by omega⟩
  rw [hc] at hm
  clear_value a b
  refine ⟨2 ^ c * (3 ^ (b + 2) * s), ?_, ?_, ?_⟩
  · rw [hm, hs]
    have : 0 < 2 ^ c * 3 ^ b * s := by
      have : s ≠ 0 := by rintro rfl; simp at hs; exact hm0 hs
      positivity
    have e1 : 2 ^ (c + 3) * (3 ^ b * s) = 8 * (2 ^ c * 3 ^ b * s) := by ring
    have e2 : 2 ^ c * (3 ^ (b + 2) * s) = 9 * (2 ^ c * 3 ^ b * s) := by ring
    omega
  · rw [hm, hs]; ring
  · have cop1 : Nat.Coprime (2 ^ (c + 3)) (3 ^ b * s) :=
      Nat.Coprime.pow_left _ (hs ▸ hm2)
    have cop2 : Nat.Coprime (2 ^ c) (3 ^ (b + 2) * s) :=
      Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (by norm_num) hs2)
    rw [hm, hs, pillai_mul cop1, pillai_mul cop2, pillai_mul (Nat.Coprime.pow_left _ hs3),
      pillai_mul (Nat.Coprime.pow_left _ hs3)]
    have hs0 : 0 < pillai s := by
      have : s ≠ 0 := by rintro rfl; simp at hs; exact hm0 hs
      have := pillai_ge s; omega
    have hX := pillai_two_pow c
    have hY := pillai_two_pow (c + 3)
    have hZ := pillai_prime_pow Nat.prime_three (b + 2)
    have hW := pillai_prime_pow Nat.prime_three b
    have hA : 0 < 2 ^ c := by positivity
    have hB : 0 < 3 ^ b := by positivity
    have key : 8 * (c + 5) * (2 * b + 3) < 9 * (c + 2) * (2 * b + 7) := by nlinarith
    have k2 : (2 * pillai (2 ^ (c + 3))) * (3 * pillai (3 ^ b)) <
        (2 * pillai (2 ^ c)) * (3 * pillai (3 ^ (b + 2))) := by
      rw [hX, hY, hZ, hW]
      have e1 : 2 ^ (c + 3) * (c + 3 + 2) * (3 ^ b * (b * (3 - 1) + 3)) =
          (2 ^ c * 3 ^ b) * (8 * (c + 5) * (2 * b + 3)) := by ring_nf
      have e2 : 2 ^ c * (c + 2) * (3 ^ (b + 2) * ((b + 2) * (3 - 1) + 3)) =
          (2 ^ c * 3 ^ b) * (9 * (c + 2) * (2 * b + 7)) := by ring_nf
      rw [e1, e2]
      exact Nat.mul_lt_mul_of_pos_left key (by positivity)
    have k3 : pillai (2 ^ (c + 3)) * pillai (3 ^ b) < pillai (2 ^ c) * pillai (3 ^ (b + 2)) := by
      nlinarith
    calc pillai (2 ^ (c + 3)) * (pillai (3 ^ b) * pillai s)
        = (pillai (2 ^ (c + 3)) * pillai (3 ^ b)) * pillai s := by ring
      _ < (pillai (2 ^ c) * pillai (3 ^ (b + 2))) * pillai s :=
          Nat.mul_lt_mul_of_pos_right k3 hs0
      _ = _ := by ring

theorem down_ineq {r a m l e s g : ℕ} (hrec : IsRecord r) (hr : r = 2 ^ a * m)
    (hm2 : Nat.Coprime 2 m) (hl : l.Prime) (hl2 : l ≠ 2) (hm : m = l ^ e * s)
    (hls : Nat.Coprime l s) (hg1 : 1 ≤ g) (hge : g ≤ e) :
    (a + Nat.log 2 (l ^ g) + 2) * ((e - g) * (l - 1) + l) < 2 * (a + 2) * (e * (l - 1) + l) := by
  set k := Nat.log 2 (l ^ g) with hk
  have hlodd : Odd l := hl.eq_two_or_odd'.resolve_left hl2
  have hlg0 : l ^ g ≠ 0 := pow_ne_zero _ hl.ne_zero
  have hk1 : 2 ^ k ≤ l ^ g := Nat.pow_log_le_self 2 hlg0
  have hk2 : l ^ g < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hk3 : 2 ^ k < l ^ g := by
    rcases hk1.lt_or_eq with h | h
    · exact h
    · exfalso
      have ho : Odd (l ^ g) := hlodd.pow
      rw [← h] at ho
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, pow_zero] at h
        have := Nat.one_lt_pow (by omega) hl.one_lt (n := g)
        omega
      · exact (Nat.not_even_iff_odd.2 ho) (Nat.even_pow.2 ⟨even_two, h0.ne'⟩)
  have hs0 : s ≠ 0 := by
    have := hrec.1
    rintro rfl; rw [mul_zero] at hm; rw [hm, mul_zero] at hr; omega
  have h2s : Nat.Coprime 2 s := Nat.Coprime.coprime_dvd_right ⟨l ^ e, by rw [hm]; ring⟩ hm2
  have h2l : Nat.Coprime 2 l := (Nat.coprime_primes Nat.prime_two hl).2 (Ne.symm hl2)
  have hel : l ^ e = l ^ (e - g) * l ^ g := by rw [← pow_add]; congr 1; omega
  -- the competitor
  have hj : pillai (2 ^ (a + k) * (l ^ (e - g) * s)) < pillai r := by
    apply hrec.2
    · have : 0 < 2 ^ (a + k) * (l ^ (e - g) * s) :=
        Nat.mul_pos (by positivity) (Nat.mul_pos (pow_pos hl.pos _) (Nat.pos_of_ne_zero hs0))
      omega
    · rw [hr, hm, hel, pow_add]
      have : 0 < 2 ^ a * l ^ (e - g) * s :=
        Nat.mul_pos (Nat.mul_pos (by positivity) (pow_pos hl.pos _)) (Nat.pos_of_ne_zero hs0)
      have e1 : 2 ^ a * 2 ^ k * (l ^ (e - g) * s) = (2 ^ a * l ^ (e - g) * s) * 2 ^ k := by ring
      have e2 : 2 ^ a * (l ^ (e - g) * l ^ g * s) = (2 ^ a * l ^ (e - g) * s) * l ^ g := by ring
      rw [e1, e2]
      exact Nat.mul_lt_mul_of_pos_left hk3 this
  have cop1 : Nat.Coprime (2 ^ (a + k)) (l ^ (e - g) * s) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2l) h2s)
  have cop2 : Nat.Coprime (2 ^ a) (l ^ e * s) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2l) h2s)
  rw [hr, hm, pillai_mul cop1, pillai_mul cop2, pillai_mul (Nat.Coprime.pow_left _ hls),
    pillai_mul (Nat.Coprime.pow_left _ hls)] at hj
  have hsp : 0 < pillai s := by have := pillai_ge s; omega
  have h1 : pillai (2 ^ (a + k)) * pillai (l ^ (e - g)) < pillai (2 ^ a) * pillai (l ^ e) := by
    have := hj
    rw [← mul_assoc, ← mul_assoc] at this
    exact Nat.lt_of_mul_lt_mul_right this
  have h2 : (2 * pillai (2 ^ (a + k))) * (l * pillai (l ^ (e - g))) <
      (2 * pillai (2 ^ a)) * (l * pillai (l ^ e)) := by
    have e1 : (2 * pillai (2 ^ (a + k))) * (l * pillai (l ^ (e - g))) =
        (2 * l) * (pillai (2 ^ (a + k)) * pillai (l ^ (e - g))) := by ring
    have e2 : (2 * pillai (2 ^ a)) * (l * pillai (l ^ e)) =
        (2 * l) * (pillai (2 ^ a) * pillai (l ^ e)) := by ring
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_left h1 (by have := hl.pos; omega)
  rw [pillai_two_pow, pillai_two_pow, pillai_prime_pow hl, pillai_prime_pow hl, hel, pow_add] at h2
  set X := (e - g) * (l - 1) + l
  set Y := e * (l - 1) + l
  have h3 : (2 ^ a * l ^ (e - g)) * (2 ^ k * ((a + k + 2) * X)) <
      (2 ^ a * l ^ (e - g)) * ((a + 2) * (l ^ g * Y)) := by
    calc (2 ^ a * l ^ (e - g)) * (2 ^ k * ((a + k + 2) * X))
        = 2 ^ a * 2 ^ k * (a + k + 2) * (l ^ (e - g) * X) := by ring
      _ < 2 ^ a * (a + 2) * (l ^ (e - g) * l ^ g * Y) := h2
      _ = _ := by ring
  have h4 := Nat.lt_of_mul_lt_mul_left h3
  have h5 : (a + 2) * (l ^ g * Y) ≤ (a + 2) * (2 ^ (k + 1) * Y) := by
    gcongr
  have h6 : 2 ^ k * ((a + k + 2) * X) < 2 ^ k * (2 * (a + 2) * Y) := by
    calc 2 ^ k * ((a + k + 2) * X) < (a + 2) * (2 ^ (k + 1) * Y) := lt_of_lt_of_le h4 h5
      _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left h6

theorem bound_prime {a k e q : ℕ} (ha : a ≤ 24) (he : 1 ≤ e)
    (h : (a + k + 2) * ((e - 1) * q + (q + 1)) < 2 * (a + 2) * (e * q + (q + 1))) : k < 78 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  by_contra hk
  replace hk := Nat.le_of_not_lt hk
  set X := e' * q + (q + 1)
  have hY : (e' + 1) * q + (q + 1) ≤ 2 * X := by simp only [X]; nlinarith
  have h1 : 4 * (a + 2) ≤ a + k + 2 := by omega
  have h2 : 2 * (a + 2) * ((e' + 1) * q + (q + 1)) ≤ 4 * (a + 2) * X := by
    calc 2 * (a + 2) * ((e' + 1) * q + (q + 1)) ≤ 2 * (a + 2) * (2 * X) := by gcongr
      _ = _ := by ring
  have h3 : 4 * (a + 2) * X ≤ (a + k + 2) * X := by gcongr
  omega

theorem bound_exp {a k g t q : ℕ} (ha : a ≤ 24) (hkg : g ≤ k) (ht : t ≤ 1)
    (h : (a + k + 2) * ((2 * g + t - g) * q + (q + 1)) <
      2 * (a + 2) * ((2 * g + t) * q + (q + 1))) : g < 130 := by
  by_contra hk
  replace hk := Nat.le_of_not_lt hk
  have e1 : 2 * g + t - g = g + t := by omega
  rw [e1] at h
  set X := (g + t) * q + (q + 1)
  have hY : (2 * g + t) * q + (q + 1) ≤ 3 * X := by simp only [X]; nlinarith
  have h1 : 6 * (a + 2) ≤ a + k + 2 := by omega
  have h2 : 2 * (a + 2) * ((2 * g + t) * q + (q + 1)) ≤ 6 * (a + 2) * X := by
    calc 2 * (a + 2) * ((2 * g + t) * q + (q + 1)) ≤ 2 * (a + 2) * (3 * X) := by gcongr
      _ = _ := by ring
  have h3 : 6 * (a + 2) * X ≤ (a + k + 2) * X := by gcongr
  omega

/-- every odd prime power exactly dividing a record with small 2-adic valuation is bounded -/
theorem pp_bound {r a m l e s : ℕ} (hrec : IsRecord r) (hr : r = 2 ^ a * m) (ha : a ≤ 24)
    (hm2 : Nat.Coprime 2 m) (hl : l.Prime) (hl2 : l ≠ 2) (hm : m = l ^ e * s)
    (hls : Nat.Coprime l s) (he : 1 ≤ e) : l < 2 ^ 78 ∧ e < 260 := by
  obtain ⟨q, hq⟩ : ∃ q, l = q + 1 := ⟨l - 1, by have := hl.one_lt; omega⟩
  subst hq
  have hql : q + 1 - 1 = q := by omega
  constructor
  · have h := down_ineq hrec hr hm2 hl hl2 hm hls le_rfl he
    rw [hql, pow_one] at h
    have hk := bound_prime ha he h
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (q + 1)
    calc q + 1 < 2 ^ (Nat.log 2 (q + 1)).succ := this
      _ ≤ 2 ^ 78 := Nat.pow_le_pow_right (by norm_num) hk
  · by_contra hcon
    replace hcon := Nat.le_of_not_lt hcon
    set g := e / 2
    set t := e % 2
    have hgt : e = 2 * g + t := (Nat.div_add_mod e 2).symm
    have ht : t ≤ 1 := by omega
    have hg1 : 1 ≤ g := by omega
    have h := down_ineq hrec hr hm2 hl hl2 hm hls hg1 (by omega)
    have hkg : g ≤ Nat.log 2 ((q + 1) ^ g) := by
      apply Nat.le_log_of_pow_le (by norm_num)
      exact Nat.pow_le_pow_left hl.two_le g
    clear_value g t
    rw [hql, hgt] at h
    have := bound_exp ha hkg ht h
    omega

theorem small_v2 : ∃ R, ∀ r, IsRecord r → r.factorization 2 ≤ 24 → r ≤ R := by
  obtain ⟨L, hL⟩ : ∃ L, 2 ^ 78 = L := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [← hL]; exact Nat.one_le_two_pow
  refine ⟨2 ^ 24 * (L ^ 260) ^ L, fun r hrec ha => ?_⟩
  have hr0 : r ≠ 0 := by have := hrec.1; omega
  obtain ⟨m, hm, hm2⟩ := decomp Nat.prime_two hr0
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hr0 hm
  have hmprod : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm0]
    rfl
  have hfac : ∀ p ∈ m.primeFactors, p < L ∧ m.factorization p < 260 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Nat.prime_two.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hm2 hpd)
    obtain ⟨s, hs, hps⟩ := decomp hpp hm0
    rw [← hL]
    exact pp_bound hrec hm ha hm2 hpp hp2 hs hps (hpp.factorization_pos_of_dvd hm0 hpd)
  have hC : ∀ p ∈ m.primeFactors, p ^ m.factorization p ≤ L ^ 260 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hfac p hp
    calc p ^ m.factorization p ≤ L ^ m.factorization p := Nat.pow_le_pow_left h1.le _
      _ ≤ L ^ 260 := Nat.pow_le_pow_right hL1 h2.le
  have hcard : m.primeFactors.card ≤ L := by
    have : m.primeFactors ⊆ range L := fun p hp => mem_range.2 (hfac p hp).1
    have := card_le_card this
    rwa [card_range] at this
  have hmle : m ≤ (L ^ 260) ^ L := by
    rw [hmprod]
    calc ∏ p ∈ m.primeFactors, p ^ m.factorization p ≤ (L ^ 260) ^ m.primeFactors.card :=
          prod_le_pow_card _ _ _ hC
      _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hL1) hcard
  rw [hm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha) hmle

theorem first_above (B : ℕ) : ∃ m, IsRecord m ∧ (∀ j < m, pillai j ≤ B) ∧ B < pillai m := by
  have h : ∃ m, B < pillai m := ⟨B + 1, lt_of_lt_of_le (Nat.lt_succ_self B) (pillai_ge _)⟩
  classical
  refine ⟨Nat.find h, ⟨?_, fun j _ hj => ?_⟩, fun j hj => ?_, Nat.find_spec h⟩
  · by_contra h0
    have : Nat.find h = 0 := by omega
    have h1 := Nat.find_spec h
    rw [this] at h1
    simp [pillai] at h1
  · exact lt_of_le_of_lt (Nat.le_of_not_lt (Nat.find_min h hj)) (Nat.find_spec h)
  · exact Nat.le_of_not_lt (Nat.find_min h hj)

theorem rec_infinite : (Set.ofPred IsRecord).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨m, hm, hle, hlt⟩ := first_above (∑ j ∈ range (N + 1), pillai j)
  refine ⟨m, hm, ?_⟩
  by_contra hc
  have : pillai m ≤ ∑ j ∈ range (N + 1), pillai j :=
    single_le_sum (f := pillai) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  omega

theorem next_le {r n : ℕ} (hr : IsRecord r) (hn : pillai r < pillai n) :
    ∃ m, IsRecord m ∧ r < m ∧ m ≤ n := by
  obtain ⟨m, hm, hle, hlt⟩ := first_above (pillai r)
  refine ⟨m, hm, ?_, ?_⟩
  · by_contra hc
    rcases (Nat.le_of_not_lt hc).lt_or_eq with h | h
    · have := hr.2 m hm.1 h; omega
    · rw [h] at hlt; omega
  · by_contra hc
    have := hle n (by omega); omega

theorem nth_succ_le {k m : ℕ} (hm : IsRecord m) (hk : Nat.nth IsRecord k < m) :
    Nat.nth IsRecord (k + 1) ≤ m := by
  classical
  have hmono := Nat.nth_strictMono rec_infinite
  by_contra hc
  have hc' : m < Nat.nth IsRecord (k + 1) := by omega
  rw [← Nat.nth_count hm] at hk hc'
  have h1 := hmono.lt_iff_lt.1 hk
  have h2 := hmono.lt_iff_lt.1 hc'
  omega

theorem ratio_eventually : ∃ K, ∀ k ≥ K, 8 * Nat.nth IsRecord (k + 1) ≤ 9 * Nat.nth IsRecord k := by
  obtain ⟨R, hR⟩ := small_v2
  refine ⟨R + 1, fun k hk => ?_⟩
  have hmono := Nat.nth_strictMono rec_infinite
  have hrec := Nat.nth_mem_of_infinite rec_infinite k
  set r := Nat.nth IsRecord k with hrdef
  have hkr : k ≤ r := hmono.id_le k
  have hr0 : r ≠ 0 := by have := hrec.1; omega
  have h25 : 2 ^ 25 ∣ r := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hr0]
    by_contra hc
    have := hR r hrec (by omega)
    omega
  obtain ⟨n, hrn, h8, hpn⟩ := move_up hr0 h25
  obtain ⟨m, hm, hrm, hmn⟩ := next_le hrec hpn
  have := nth_succ_le hm hrm
  omega

end OMA.P_oeis_a360425

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a360425.main) := by
  intro h
  have hv : ∀ᶠ n : ℕ in atTop, Real.exp (4 * ((n : ℝ) - 1) / 21) ≠ 0 :=
    Eventually.of_forall fun n => (Real.exp_pos _).ne'
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one hv).1 h
  have h1 : ∀ᶠ n : ℕ in atTop, ((fun n : ℕ => ((OMA.S_oeis_a360425.a n : ℕ) : ℝ)) /
      (fun n : ℕ => Real.exp (4 * ((n : ℝ) - 1) / 21))) n ∈ Set.Ioo (0.98 : ℝ) 1.02 :=
    ht (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨K, hK⟩ := OMA.P_oeis_a360425.ratio_eventually
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  set n := max N (K + 1) with hn
  have hA := (hN (n + 1) (by omega)).1
  have hB := (hN n (by omega)).2
  simp only [Pi.div_apply] at hA hB
  have hr := hK (n - 1) (by omega)
  have e1 : OMA.S_oeis_a360425.a (n + 1) = Nat.nth OMA.S_oeis_a360425.IsRecord (n - 1 + 1) := by
    simp only [OMA.S_oeis_a360425.a]; congr 1; omega
  have e2 : OMA.S_oeis_a360425.a n = Nat.nth OMA.S_oeis_a360425.IsRecord (n - 1) := rfl
  rw [← e1, ← e2] at hr
  have hr' : (8 : ℝ) * (OMA.S_oeis_a360425.a (n + 1) : ℝ) ≤ 9 * (OMA.S_oeis_a360425.a n : ℝ) := by
    exact_mod_cast hr
  set v := Real.exp (4 * ((n : ℝ) - 1) / 21) with hvdef
  have hvpos : 0 < v := Real.exp_pos _
  have hv1 : Real.exp (4 * (((n + 1 : ℕ) : ℝ) - 1) / 21) = v * Real.exp (4 / 21) := by
    rw [hvdef, ← Real.exp_add]; congr 1; push_cast; ring
  rw [hv1] at hA
  have hE : (25 / 21 : ℝ) ≤ Real.exp (4 / 21) := by
    have := Real.add_one_le_exp (4 / 21 : ℝ); linarith
  have hw : 0 < v * Real.exp (4 / 21) := by positivity
  rw [lt_div_iff₀ hw] at hA
  rw [div_lt_iff₀ hvpos] at hB
  nlinarith
