import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R1
-- Credit: @alecsadl3r-eng

namespace W2K

open Finset
open scoped BigOperators

-- Euler product for unitary divisors: adapted from the merged proof of
-- Erdos1052.erdos_1052.R3.H2.R3.H1 (credit @DPS0340, @adammcarter).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_erase, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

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
    (∏ p ∈ S, p ^ n.factorization p).factorization q =
      if q ∈ S then n.factorization q else 0 := by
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
    (∏ p ∈ S, p ^ n.factorization p) ∈
      Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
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

theorem h1 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  intro n ⟨hs, hpos⟩
  refine ⟨hpos, ?_⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ (self_mem_udiv hpos.ne'), ← proper_eq_erase, hs]
    ring
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hpos.ne'))
    (fun S hS => ppart_mem_udiv hpos.ne' (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)).symm


/-- Unitary perfect, in product form. -/
abbrev UP (n : ℕ) : Prop :=
  0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

theorem up_of {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : UP n := h1 n hn

theorem four_pow_mod3 (k : ℕ) : (2 ^ 2) ^ k % 3 = 1 := by
  rw [Nat.pow_mod]; norm_num

theorem mod3_dichotomy : ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e) := by
  intro p e
  constructor
  · rintro ⟨hp, k, rfl⟩
    have h : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod, four_pow_mod3]
    omega
  · rintro (hp | ⟨hp, k, rfl⟩)
    · have h : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]; norm_num
      omega
    · have h : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, pow_mul, four_pow_mod3]
      omega

theorem card3 (P : Finset ℕ) (e : ℕ → ℕ) :
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  rw [Nat.factorization_prod_apply (fun p _ => by omega)]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by omega)).mp
          ((mod3_dichotomy p (e p)).1 hp')
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem cop1 (m : ℕ) : Nat.Coprime (1 + m) m := by
  have h : Nat.gcd (1 + m) m = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_add_self_right]; simp
  exact h

theorem v2_two_factor {e : ℕ} (he : 0 < e) : (1 + 2 ^ e).factorization 2 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have h2 : 2 ∣ 2 ^ e := dvd_pow_self 2 he.ne'
  have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2).mp hd
  omega

theorem odd_of_mem {n p : ℕ} (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) : p % 2 = 1 :=
  (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left h2

theorem one_le_v2 {p : ℕ} (hp : p % 2 = 1) (e : ℕ) : 1 ≤ (1 + p ^ e).factorization 2 := by
  have h : (1 + p ^ e) % 2 = 0 := by
    have h' : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hp]; norm_num
    omega
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mod_eq_zero h)

theorem one_le_v2' {p : ℕ} (hp : p % 2 = 1) : 1 ≤ (1 + p).factorization 2 :=
  (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)

theorem pow_mod4 {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) : q ^ e % 4 = 3 := by
  obtain ⟨k, rfl⟩ := he
  have h1 : (q ^ 2) ^ k % 4 = 1 := by
    rw [Nat.pow_mod, Nat.pow_mod q 2 4, hq]; norm_num
  rw [pow_succ, pow_mul, Nat.mul_mod, h1, hq]

theorem two_le_v2 {q e : ℕ} (hq : q % 4 = 3) (he : Odd e) :
    2 ≤ (1 + q ^ e).factorization 2 := by
  have h := pow_mod4 hq he
  have hd : 2 ^ 2 ∣ 1 + q ^ e := Nat.dvd_of_mod_eq_zero (by omega)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hd

theorem v2_total {n : ℕ} (h : UP n) :
    ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  rw [← Nat.factorization_prod_apply (fun p _ => by omega), h.2,
    Nat.factorization_mul (by norm_num) h.1.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self]
  omega

theorem prodself {n : ℕ} (hpos : 0 < n) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  rw [← Nat.prod_factorization_eq_prod_primeFactors]
  exact Nat.prod_factorization_pow_eq_self hpos.ne'

theorem even_of_up {n : ℕ} (h : UP n) : 2 ∣ n := by
  obtain ⟨hpos, hprod⟩ := h
  by_contra h2
  have hv : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2
  have htot := v2_total ⟨hpos, hprod⟩
  rw [hv] at htot
  have hodd : ∀ p ∈ n.primeFactors, p % 2 = 1 := by
    intro p hp
    apply odd_of_mem hp
    rintro rfl
    exact h2 (Nat.dvd_of_mem_primeFactors hp)
  have hcard : n.primeFactors.card ≤ 1 := by
    calc n.primeFactors.card = ∑ p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
          Finset.sum_le_sum (fun p hp => one_le_v2 (hodd p hp) _)
      _ = 1 := by rw [htot]
  have hself := prodself hpos
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have he : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [he, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (le_antisymm hcard h1)
    rw [hp, Finset.prod_singleton] at hprod hself
    have hn1 : n = 1 := by omega
    rw [hn1] at hp
    simp at hp

theorem two_mem {n : ℕ} (h : UP n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_of_up h, h.1.ne'⟩

theorem a_pos {n : ℕ} (h : UP n) : 1 ≤ n.factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd h.1.ne' (even_of_up h)

theorem v2_odd_total {n : ℕ} (h : UP n) :
    ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
  rw [← v2_total h]
  exact Finset.sum_erase _ (v2_two_factor (a_pos h))

theorem card_odd_le {n : ℕ} (h : UP n) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  rw [← v2_odd_total h]
  calc (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors.erase 2, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum (fun p hp =>
        one_le_v2 (odd_of_mem (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)) _)

theorem erase_eq_union (n : ℕ) :
    n.primeFactors.erase 2 =
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) ∪
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  ext p
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
  by_cases h : n.factorization p = 1 <;> tauto

theorem disjRS (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  simp only [Finset.mem_filter] at h1 h2
  exact h1.2.2 h2.2.2

theorem prod_erase_split {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors.erase 2, f p =
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [erase_eq_union, Finset.prod_union (disjRS n)]

theorem sum_erase_split (n : ℕ) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors.erase 2, f p =
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p) +
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p := by
  rw [erase_eq_union, Finset.sum_union (disjRS n)]

theorem S_eq {n : ℕ} (hpos : 0 < n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
  ext p
  rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, h2, hd⟩
    have h := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hd
    exact ⟨⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hd, hpos.ne'⟩, h2, by omega⟩
  · rintro ⟨⟨hp, hd, _⟩, h2, he⟩
    have h1 := hp.factorization_pos_of_dvd hpos.ne' hd
    exact ⟨hp, h2, (hp.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)⟩

theorem sdiff_eq (n : ℕ) :
    (n.primeFactors.erase 2) \ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)) =
      n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter]
  tauto

theorem balance {n : ℕ} (h : UP n) :
    (1 + 2 ^ n.factorization 2) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
    2 ^ (n.factorization 2 + 1) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q ^ n.factorization q) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
  have h2 := two_mem h
  have hself := prodself h.1
  have hprod := h.2
  have e1 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  have e2 : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  have l1 := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2
  have l2 := Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2
  rw [prod_erase_split, e1] at l1
  rw [prod_erase_split, e2] at l2
  rw [hprod] at l1
  rw [hself] at l2
  calc _ = 2 * n := by rw [← l1]; ring
    _ = _ := by
      conv_lhs => rw [← l2]
      ring

theorem v2_split {n : ℕ} (h : UP n) :
    n.factorization 2 + 1 =
      (∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p).factorization 2) := by
  rw [← v2_odd_total h, sum_erase_split]
  congr 1
  exact Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])

theorem one_le_R (n : ℕ) :
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
  intro q hq
  rw [Finset.mem_filter] at hq
  exact one_le_v2 (odd_of_mem hq.1 hq.2.1) _

theorem one_le_S (n : ℕ) :
    ∀ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      1 ≤ (1 + p).factorization 2 := by
  intro q hq
  rw [Finset.mem_filter] at hq
  exact one_le_v2' (odd_of_mem hq.1 hq.2.1)

theorem card_bound {n : ℕ} (h : UP n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  rw [v2_split h]
  have h1 : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      ∑ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + q ^ n.factorization q).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (one_le_R n)
  have h2 : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + p).factorization 2 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (one_le_S n)
  omega

theorem seed_dvd {n : ℕ} (h : UP n) :
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  have h2 := two_mem h
  have ha := a_pos h
  have hd : (1 + 2 ^ n.factorization 2) ∣ 2 * n := by
    rw [← h.2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  have hx := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hn : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    conv_lhs => rw [← hx]
    ring
  rw [hn] at hd
  have hc : Nat.Coprime (1 + 2 ^ n.factorization 2) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro hdv
    have h2' : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2').mp hdv
    omega
  rw [add_comm]
  exact hc.dvd_of_dvd_mul_left hd

theorem odd_seed {a : ℕ} (ha : a ≠ 0) : Odd (2 ^ a + 1) :=
  (Nat.even_pow.mpr ⟨even_two, ha⟩).add_one

theorem seed_sub {n : ℕ} (hpos : 0 < n) {F : ℕ} (hF : Odd F)
    (hd : F ∣ n / 2 ^ n.factorization 2) :
    F.primeFactors ⊆ n.primeFactors.erase 2 := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpF := Nat.dvd_of_mem_primeFactors hp
  rw [Finset.mem_erase, Nat.mem_primeFactors]
  refine ⟨?_, hpp, dvd_trans hpF (dvd_trans hd (Nat.ordCompl_dvd n 2)), hpos.ne'⟩
  rintro rfl
  exact hF.not_two_dvd_nat hpF

theorem cross_dvd {n : ℕ} (h : UP n) :
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      q ^ n.factorization q ∣
        (1 + 2 ^ n.factorization 2) *
          (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
            (1 + r ^ n.factorization r)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) := by
  intro q hq
  have hb := balance h
  have hsplit := Finset.mul_prod_erase
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1))
    (fun r => 1 + r ^ n.factorization r) hq
  have hd : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) *
      ((1 + 2 ^ n.factorization 2) *
          (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
            (1 + r ^ n.factorization r)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) := by
    have e : (1 + q ^ n.factorization q) *
      ((1 + 2 ^ n.factorization 2) *
          (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase q,
            (1 + r ^ n.factorization r)) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))) =
        2 ^ (n.factorization 2 + 1) *
          (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
            q ^ n.factorization q) *
          (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p) := by
      rw [← hb, ← hsplit]; ring
    rw [e]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left
      (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hq) _) _
  exact (cop1 (q ^ n.factorization q)).symm.dvd_of_dvd_mul_left hd

theorem oddpart_prod_dvd (S : Finset ℕ) (k X Y : ℕ)
    (h : X * ∏ p ∈ S, (1 + p) = 2 ^ k * Y) :
    (∏ p ∈ S, (1 + p) / 2 ^ (1 + p).factorization 2) ∣ Y := by
  have hd : (∏ p ∈ S, (1 + p) / 2 ^ (1 + p).factorization 2) ∣ 2 ^ k * Y := by
    rw [← h]
    exact Dvd.dvd.mul_left
      (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.ordCompl_dvd (1 + p) 2)) _
  have hodd : ¬ 2 ∣ ∏ p ∈ S, (1 + p) / 2 ^ (1 + p).factorization 2 := by
    intro h2
    obtain ⟨p, _, hp⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hp
  have hc : Nat.Coprime (∏ p ∈ S, (1 + p) / 2 ^ (1 + p).factorization 2) (2 ^ k) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact hodd
  exact hc.dvd_of_dvd_mul_left hd

theorem oddS_dvd {n : ℕ} (h : UP n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + p) / 2 ^ (1 + p).factorization 2) ∣
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        q ^ n.factorization q) *
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p :=
  oddpart_prod_dvd _ _ _ _ ((balance h).trans (mul_assoc _ _ _))

theorem one_add_inv {x : ℚ} (hx : x ≠ 0) : 1 + x⁻¹ = (1 + x) / x := by
  rw [div_eq_mul_inv, add_mul, one_mul, mul_inv_cancel₀ hx, add_comm]

theorem rat_total {n : ℕ} (h : UP n) :
    ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
  have hself := prodself h.1
  have hprod := h.2
  have hne : ∀ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) ≠ 0 := fun p hp =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have e1 : ∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
        ∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl (fun p hp => one_add_inv (hne p hp))
  have e2 : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
    exact_mod_cast hprod
  have e3 : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
    exact_mod_cast hself
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  rw [e1, e2, e3, mul_div_assoc, div_self hn0, mul_one]

theorem rat_odd {n : ℕ} (h : UP n) :
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ p ∈ n.primeFactors.erase 2, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have h2 := Finset.mul_prod_erase n.primeFactors
    (fun p : ℕ => (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) (two_mem h)
  rw [rat_total h] at h2
  simp only [Nat.cast_ofNat] at h2
  exact h2

theorem rat_split {n : ℕ} (h : UP n) :
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (1 + (p : ℚ)⁻¹)) = 2 := by
  have h2 := rat_odd h
  rw [prod_erase_split] at h2
  have e : ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
      (1 + ((p : ℚ) ^ n.factorization p)⁻¹) =
      ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one])
  rw [e, ← mul_assoc] at h2
  exact h2

theorem sixteen_ninths {a : ℕ} (h3 : 3 ≤ a) {X : ℚ}
    (hr : ((1 : ℚ) + ((2 : ℚ) ^ a)⁻¹) * X = 2) : (16 / 9 : ℚ) ≤ X := by
  have h8 : (2 : ℚ) ^ 3 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h3
  have hpos : (0 : ℚ) < 2 ^ a := by positivity
  have hinv : ((2 : ℚ) ^ a)⁻¹ ≤ 1 / 8 := by
    calc ((2 : ℚ) ^ a)⁻¹ ≤ ((2 : ℚ) ^ 3)⁻¹ := inv_anti₀ (by positivity) h8
      _ = 1 / 8 := by norm_num
  have hinv0 : 0 < ((2 : ℚ) ^ a)⁻¹ := inv_pos.mpr hpos
  generalize ((2 : ℚ) ^ a)⁻¹ = t at hr hinv hinv0
  have hX : 0 < X := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonneg hinv0.le (neg_nonneg.mpr hneg)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hinv) hX.le]

theorem lt_two_of {w X : ℚ} (hw : 1 < w) (hX : 0 < X) (h : w * X = 2) : X < 2 := by
  nlinarith [mul_pos (sub_pos.mpr hw) hX]

theorem one_le_prod_rat (S : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p ∈ S, 1 ≤ f p) :
    1 ≤ ∏ p ∈ S, f p := by
  calc (1 : ℚ) = ∏ p ∈ S, (1 : ℚ) := by simp
    _ ≤ ∏ p ∈ S, f p := Finset.prod_le_prod (fun _ _ => zero_le_one) h

theorem int_subcrit (S : Finset ℕ) (h0 : ∀ p ∈ S, p ≠ 0)
    (h : ∏ p ∈ S, (1 + (p : ℚ)⁻¹) < 2) : ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p := by
  have e : ∏ p ∈ S, (1 + (p : ℚ)⁻¹) =
      (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl
      (fun p hp => one_add_inv (Nat.cast_ne_zero.mpr (h0 p hp)))
  have hpos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (h0 p hp)))
  rw [e, div_lt_iff₀ hpos] at h
  have h' : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast
    exact h
  exact Nat.cast_lt.mp h'

theorem S_nonempty {n : ℕ} (hpos : 0 < n)
    (hsq : ¬ Squarefree (n / 2 ^ n.factorization 2)) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) : S.Nonempty := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨p, hp, hd⟩ := hsq
  refine ⟨p, (hS p).mpr ⟨hp, ?_, ?_⟩⟩
  · rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two hpos.ne' (dvd_trans (Dvd.intro _ rfl) hd)
  · rw [pow_two]; exact dvd_trans hd (Nat.ordCompl_dvd n 2)

theorem odd_prime_of_not_pow2 {x : ℕ} (hx : x ≠ 0) (h : x ≠ 2 ^ x.factorization 2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ x := by
  have hm := Nat.ordProj_mul_ordCompl_eq_self x 2
  have h1 : x / 2 ^ x.factorization 2 ≠ 1 := by
    intro h1; rw [h1, mul_one] at hm; exact h hm.symm
  refine ⟨(x / 2 ^ x.factorization 2).minFac, Nat.minFac_prime h1, ?_,
    dvd_trans (Nat.minFac_dvd _) (Nat.ordCompl_dvd x 2)⟩
  intro h2
  have hdv := Nat.minFac_dvd (x / 2 ^ x.factorization 2)
  rw [h2] at hdv
  exact Nat.not_dvd_ordCompl Nat.prime_two hx hdv

theorem fermat_split (a : ℕ) (ha : a ≠ 0) :
    Odd (a / 2 ^ a.factorization 2) ∧ (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) ∧
    Odd ((2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)) := by
  have hm : ¬ 2 ∣ a / 2 ^ a.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two ha
  have hodd : Odd (a / 2 ^ a.factorization 2) := Nat.odd_iff.mpr (by omega)
  have hd : (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) := by
    have h := Odd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1 hodd
    rw [one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self a 2] at h
    exact h
  refine ⟨hodd, hd, ?_⟩
  obtain ⟨Q, hQ⟩ := hd
  have hF : 0 < 2 ^ (2 ^ a.factorization 2) + 1 := by positivity
  rw [hQ, Nat.mul_div_cancel_left _ hF, Nat.odd_iff]
  by_contra hc
  have h2Q : 2 ∣ Q := by omega
  have h2a : 2 ∣ 2 ^ a + 1 := by rw [hQ]; exact Dvd.dvd.mul_left h2Q _
  have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h2a
  omega

theorem order_two_pow {p q r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 1 + q ^ r) :
    0 < r ∧ 2 ^ (padicValNat 2 r + 1) ∣ p - 1 := by
  have hr : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  refine ⟨Nat.pos_of_ne_zero hr, ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat 2 r = r.factorization 2 := (Nat.factorization_def r Nat.prime_two).symm
  rw [hv]
  have hrm := Nat.ordProj_mul_ordCompl_eq_self r 2
  have h1 : ((q : ZMod p)) ^ r = -1 := by
    have h0 : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hx1 : ((q : ZMod p) ^ (r / 2 ^ r.factorization 2)) ^ 2 ^ r.factorization 2 = -1 := by
    rw [← pow_mul, mul_comm, hrm]; exact h1
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by linear_combination (-1 : ZMod p) * h
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h2'))
  have hx2 : ((q : ZMod p) ^ (r / 2 ^ r.factorization 2)) ^ 2 ^ (r.factorization 2 + 1) = 1 := by
    rw [pow_succ, pow_mul, hx1]; norm_num
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf ((q : ZMod p) ^ (r / 2 ^ r.factorization 2)) = 2 ^ (r.factorization 2 + 1) :=
    orderOf_eq_prime_pow (by rw [hx1]; exact hne) hx2
  have hx0 : (q : ZMod p) ^ (r / 2 ^ r.factorization 2) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hx1
    have h10 : (1 : ZMod p) = 0 := by linear_combination hx1
    exact one_ne_zero h10
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hx0)

theorem v2_budget {c a U : ℕ} (hc : Odd c) (S : Finset ℕ) (hU : U ≠ 0)
    (hS : ∀ p ∈ S, p % 2 = 1)
    (h : U * ∏ q ∈ S, (1 + q) = 2 * (2 ^ a * c) * ∏ q ∈ S, q) :
    ∑ t ∈ S, (1 + t).factorization 2 ≤ a + 1 := by
  have hP : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by omega)
  have hodd : ¬ 2 ∣ c * ∏ q ∈ S, q := by
    intro hd
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h1 | h1
    · exact hc.not_two_dvd_nat h1
    · obtain ⟨q, hq, h2⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h1
      have := hS q hq
      omega
  have hm0 : c * ∏ q ∈ S, q ≠ 0 := by
    intro h0; rw [h0] at hodd; exact hodd (dvd_zero 2)
  have e : 2 * (2 ^ a * c) * ∏ q ∈ S, q = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by ring
  have hv : (U * ∏ q ∈ S, (1 + q)).factorization 2 = a + 1 := by
    rw [h, e, Nat.factorization_mul (by positivity) hm0, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hodd, add_zero]
  rw [Nat.factorization_mul hU hP, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => by omega)] at hv
  omega

end W2K

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2.H1 := by
  intro n hn
  exact W2K.up_of hn
