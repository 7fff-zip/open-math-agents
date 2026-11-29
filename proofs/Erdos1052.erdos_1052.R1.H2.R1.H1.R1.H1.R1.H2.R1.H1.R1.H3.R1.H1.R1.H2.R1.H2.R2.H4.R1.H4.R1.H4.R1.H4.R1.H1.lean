import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R3.H2.R2.H3.R2
-- Unitary divisor product formula copied from the merged reduction Erdos1052.erdos_1052.R1.H2.R1 (by @adammcarter).

namespace OMA.FastOneUPN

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

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

end OMA.FastOneUPN


namespace OMA.PF3

private theorem zmod_ne_one {p c : ℕ} (h1 : 1 < c) (h2 : c < p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro heq
  have hdvd : p ∣ c - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega), Nat.cast_one, heq, sub_self]
  have := Nat.le_of_dvd (by omega) hdvd
  omega

private theorem zmod_sq_step {q a b : ℕ} (h : (a * a) % q = b) :
    (((a : ℕ) : ZMod q) ^ 2) = ((b : ℕ) : ZMod q) := by
  rw [sq, ← Nat.cast_mul, ← ZMod.natCast_mod, h]

private theorem dvd_two_pow_add_one {d q : ℕ} (hq : 1 < q)
    (h : (2 : ZMod q) ^ d = ((q - 1 : ℕ) : ZMod q)) : q ∣ 2 ^ d + 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, h]
  have h1 : (((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q)) = ((q : ℕ) : ZMod q) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  simpa using h1.trans (ZMod.natCast_self q)

private theorem pow_add_dvd_of_mod {a d : ℕ} (hmod : a % (2 * d) = d) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  set m := a / (2 * d)
  have ha : a = d * (2 * m + 1) := by
    have hdm := Nat.div_add_mod a (2 * d)
    rw [hmod] at hdm
    change 2 * d * m + d = a at hdm
    linarith
  rw [ha, pow_mul]
  have h1 : 2 ^ d + 1 ∣ (2 ^ d) ^ (2 * m + 1) + 1 ^ (2 * m + 1) :=
    Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 ⟨m, rfl⟩
  simpa using h1

private theorem seed_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have h2dvd : 2 ∣ n := by
    have : 1 ≤ n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact hpos
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr this
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  rw [Nat.factorization_def n Nat.prime_two, add_comm] at hd
  have heven : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 hpos.ne'
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right heven).mp h2; omega)).symm
  exact hcop.dvd_of_dvd_mul_left hd

private theorem simple_info {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ n) :
    q ∈ n.primeFactors ∧ n.factorization q = 1 ∧ q + 1 ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hn0⟩
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hdvd
  have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hq3 ((hiff q).mp ⟨hq, hq2, hsq⟩)
  have hle1 : ¬ 2 ≤ n.factorization q := fun h => hnsq ((hq.pow_dvd_iff_le_factorization hn0).mpr h)
  have hfac1 : n.factorization q = 1 := by omega
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have hd : q + 1 ∣ 2 * n := by
    rw [← hprod]
    have h1 := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
    rw [hfac1, pow_one, add_comm] at h1
    exact h1
  exact ⟨hmem, hfac1, hd⟩

private theorem step_dvd {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ∣ q + 1) : r ∣ n := by
  have hq1 := (simple_info hn hiff hq hq2 hq3 hqn).2.2
  have hcop : Nat.Coprime r 2 := hr.coprime_iff_not_dvd.mpr
    (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
  exact hcop.dvd_of_dvd_mul_left (hrq.trans hq1)

private theorem contra_sq {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqn : q ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3) (hsq : r ^ 2 ∣ q + 1) : False := by
  have hq1 := (simple_info hn hiff hq hq2 hq3 hqn).2.2
  have hcop : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2
    (hr.coprime_iff_not_dvd.mpr (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)))
  have hr2n : r ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left (hsq.trans hq1)
  exact hr3 ((hiff r).mp ⟨hr, hr2, hr2n⟩)

private theorem contra_dup {n q1 q2 r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hq1 : q1.Prime) (hq1_2 : q1 ≠ 2) (hq1_3 : q1 ≠ 3) (hq1n : q1 ∣ n)
    (hq2 : q2.Prime) (hq2_2 : q2 ≠ 2) (hq2_3 : q2 ≠ 3) (hq2n : q2 ∣ n)
    (hne : q1 ≠ q2)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd1 : r ∣ q1 + 1) (hd2 : r ∣ q2 + 1) : False := by
  have hi1 := simple_info hn hiff hq1 hq1_2 hq1_3 hq1n
  have hi2 := simple_info hn hiff hq2 hq2_2 hq2_3 hq2n
  have hprod := OMA.FastOneUPN.prod_eq_two_mul hn
  have hsub : ({q1, q2} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi1.1
    · exact hi2.1
  have hpdvd : (q1 + 1) * (q2 + 1) ∣ 2 * n := by
    rw [← hprod]
    have h1 := Finset.prod_dvd_prod_of_subset ({q1, q2} : Finset ℕ) n.primeFactors
      (fun p => 1 + p ^ n.factorization p) hsub
    rw [Finset.prod_pair hne, hi1.2.1, hi2.2.1, pow_one, pow_one, add_comm 1 q1, add_comm 1 q2] at h1
    exact h1
  have hr2_2n : r ^ 2 ∣ 2 * n := by
    have hsq : r ^ 2 ∣ (q1 + 1) * (q2 + 1) := by rw [sq]; exact mul_dvd_mul hd1 hd2
    exact hsq.trans hpdvd
  have hcop : Nat.Coprime (r ^ 2) 2 := Nat.Coprime.pow_left 2
    (hr.coprime_iff_not_dvd.mpr (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)))
  exact hr3 ((hiff r).mp ⟨hr, hr2, hcop.dvd_of_dvd_mul_left hr2_2n⟩)

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_257 : Nat.Prime 257 := by norm_num

private theorem prime_4289 : Nat.Prime 4289 := by
  refine lucas_primality 4289 (3 : ZMod 4289) ?_ (fun q hq hd => ?_)
  · rw [show 4289 - 1 = 4288 from by norm_num]
    reduce_mod_char
  · have e : 4289 - 1 = [2 ^ 6, 67 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4289 - 1) / 2 = 2144 from by norm_num]
      have h2 : (3 : ZMod 4289) ^ 2144 = ((4288 : ℕ) : ZMod 4289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (4289 - 1) / 67 = 64 from by norm_num]
      have h2 : (3 : ZMod 4289) ^ 64 = ((119 : ℕ) : ZMod 4289) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_19777 : Nat.Prime 19777 := by
  refine lucas_primality 19777 (11 : ZMod 19777) ?_ (fun q hq hd => ?_)
  · rw [show 19777 - 1 = 19776 from by norm_num]
    reduce_mod_char
  · have e : 19777 - 1 = [2 ^ 6, 3 ^ 1, 103 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19777 - 1) / 2 = 9888 from by norm_num]
      have h2 : (11 : ZMod 19777) ^ 9888 = ((19776 : ℕ) : ZMod 19777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19777 - 1) / 3 = 6592 from by norm_num]
      have h2 : (11 : ZMod 19777) ^ 6592 = ((5630 : ℕ) : ZMod 19777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19777 - 1) / 103 = 192 from by norm_num]
      have h2 : (11 : ZMod 19777) ^ 192 = ((9895 : ℕ) : ZMod 19777) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_744721 : Nat.Prime 744721 := by
  refine lucas_primality 744721 (33 : ZMod 744721) ?_ (fun q hq hd => ?_)
  · rw [show 744721 - 1 = 744720 from by norm_num]
    reduce_mod_char
  · have e : 744721 - 1 = [2 ^ 4, 3 ^ 1, 5 ^ 1, 29 ^ 1, 107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (744721 - 1) / 2 = 372360 from by norm_num]
      have h2 : (33 : ZMod 744721) ^ 372360 = ((744720 : ℕ) : ZMod 744721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (744721 - 1) / 3 = 248240 from by norm_num]
      have h2 : (33 : ZMod 744721) ^ 248240 = ((631770 : ℕ) : ZMod 744721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (744721 - 1) / 5 = 148944 from by norm_num]
      have h2 : (33 : ZMod 744721) ^ 148944 = ((302156 : ℕ) : ZMod 744721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (744721 - 1) / 29 = 25680 from by norm_num]
      have h2 : (33 : ZMod 744721) ^ 25680 = ((180674 : ℕ) : ZMod 744721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (744721 - 1) / 107 = 6960 from by norm_num]
      have h2 : (33 : ZMod 744721) ^ 6960 = ((397781 : ℕ) : ZMod 744721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_1489441 : Nat.Prime 1489441 := by
  refine lucas_primality 1489441 (11 : ZMod 1489441) ?_ (fun q hq hd => ?_)
  · rw [show 1489441 - 1 = 1489440 from by norm_num]
    reduce_mod_char
  · have e : 1489441 - 1 = [2 ^ 5, 3 ^ 1, 5 ^ 1, 29 ^ 1, 107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1489441 - 1) / 2 = 744720 from by norm_num]
      have h2 : (11 : ZMod 1489441) ^ 744720 = ((1489440 : ℕ) : ZMod 1489441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1489441 - 1) / 3 = 496480 from by norm_num]
      have h2 : (11 : ZMod 1489441) ^ 496480 = ((444394 : ℕ) : ZMod 1489441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1489441 - 1) / 5 = 297888 from by norm_num]
      have h2 : (11 : ZMod 1489441) ^ 297888 = ((1412614 : ℕ) : ZMod 1489441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1489441 - 1) / 29 = 51360 from by norm_num]
      have h2 : (11 : ZMod 1489441) ^ 51360 = ((19079 : ℕ) : ZMod 1489441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (1489441 - 1) / 107 = 13920 from by norm_num]
      have h2 : (11 : ZMod 1489441) ^ 13920 = ((834104 : ℕ) : ZMod 1489441) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem prime_59170049 : Nat.Prime 59170049 := by
  refine lucas_primality 59170049 (3 : ZMod 59170049) ?_ (fun q hq hd => ?_)
  · rw [show 59170049 - 1 = 59170048 from by norm_num]
    reduce_mod_char
  · have e : 59170049 - 1 = [2 ^ 8, 7 ^ 2, 53 ^ 1, 89 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59170049 - 1) / 2 = 29585024 from by norm_num]
      have h2 : (3 : ZMod 59170049) ^ 29585024 = ((59170048 : ℕ) : ZMod 59170049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59170049 - 1) / 7 = 8452864 from by norm_num]
      have h2 : (3 : ZMod 59170049) ^ 8452864 = ((3464150 : ℕ) : ZMod 59170049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59170049 - 1) / 53 = 1116416 from by norm_num]
      have h2 : (3 : ZMod 59170049) ^ 1116416 = ((49991208 : ℕ) : ZMod 59170049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (59170049 - 1) / 89 = 664832 from by norm_num]
      have h2 : (3 : ZMod 59170049) ^ 664832 = ((35744016 : ℕ) : ZMod 59170049) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num) (by norm_num)

private theorem dvd_536_257 : 257 ∣ 2 ^ 536 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 257) ^ 536 = ((256 : ℕ) : ZMod 257) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_536_4289 : 4289 ∣ 2 ^ 536 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 4289) ^ 536 = ((4288 : ℕ) : ZMod 4289) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_712_59170049 : 59170049 ∣ 2 ^ 712 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 59170049) ^ 712 = ((59170048 : ℕ) : ZMod 59170049) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_824_257 : 257 ∣ 2 ^ 824 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 257) ^ 824 = ((256 : ℕ) : ZMod 257) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_824_19777 : 19777 ∣ 2 ^ 824 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 19777) ^ 824 = ((19776 : ℕ) : ZMod 19777) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_856_257 : 257 ∣ 2 ^ 856 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 257) ^ 856 = ((256 : ℕ) : ZMod 257) := by
    push_cast
    reduce_mod_char
  exact h

private theorem dvd_856_1489441 : 1489441 ∣ 2 ^ 856 + 1 := by
  apply dvd_two_pow_add_one (by norm_num)
  have h : (2 : ZMod 1489441) ^ 856 = ((1489440 : ℕ) : ZMod 1489441) := by
    push_cast
    reduce_mod_char
  exact h

theorem kill_67 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1072 = 536) : False := by
  have hpos : 0 < padicValNat 2 n := by omega
  have hseed : 2 ^ 536 + 1 ∣ n := (pow_add_dvd_of_mod hmod).trans (seed_dvd hn hpos)
  have hd_4289 : 4289 ∣ n := dvd_536_4289.trans hseed
  have hd_257 : 257 ∣ n := dvd_536_257.trans hseed
  have hd_43 : 43 ∣ n := step_dvd hn hiff prime_257 (by norm_num) (by norm_num) hd_257 prime_43 (by norm_num) (by norm_num)
  exact contra_dup hn hiff prime_4289 (by norm_num) (by norm_num) hd_4289 prime_43 (by norm_num) (by norm_num) hd_43 (by norm_num) prime_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem kill_103 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1648 = 824) : False := by
  have hpos : 0 < padicValNat 2 n := by omega
  have hseed : 2 ^ 824 + 1 ∣ n := (pow_add_dvd_of_mod hmod).trans (seed_dvd hn hpos)
  have hd_19777 : 19777 ∣ n := dvd_824_19777.trans hseed
  have hd_257 : 257 ∣ n := dvd_824_257.trans hseed
  have hd_43 : 43 ∣ n := step_dvd hn hiff prime_257 (by norm_num) (by norm_num) hd_257 prime_43 (by norm_num) (by norm_num)
  exact contra_dup hn hiff prime_19777 (by norm_num) (by norm_num) hd_19777 prime_43 (by norm_num) (by norm_num) hd_43 (by norm_num) prime_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem kill_107 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1712 = 856) : False := by
  have hpos : 0 < padicValNat 2 n := by omega
  have hseed : 2 ^ 856 + 1 ∣ n := (pow_add_dvd_of_mod hmod).trans (seed_dvd hn hpos)
  have hd_257 : 257 ∣ n := dvd_856_257.trans hseed
  have hd_43 : 43 ∣ n := step_dvd hn hiff prime_257 (by norm_num) (by norm_num) hd_257 prime_43 (by norm_num) (by norm_num)
  have hd_1489441 : 1489441 ∣ n := dvd_856_1489441.trans hseed
  have hd_744721 : 744721 ∣ n := step_dvd hn hiff prime_1489441 (by norm_num) (by norm_num) hd_1489441 prime_744721 (by norm_num) (by norm_num)
  exact contra_dup hn hiff prime_43 (by norm_num) (by norm_num) hd_43 prime_744721 (by norm_num) (by norm_num) hd_744721 (by norm_num) prime_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem kill_89 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1424 = 712) : False := by
  have hpos : 0 < padicValNat 2 n := by omega
  have hseed : 2 ^ 712 + 1 ∣ n := (pow_add_dvd_of_mod hmod).trans (seed_dvd hn hpos)
  have hd_59170049 : 59170049 ∣ n := dvd_712_59170049.trans hseed
  exact contra_sq hn hiff prime_59170049 (by norm_num) (by norm_num) hd_59170049 prime_5 (by norm_num) (by norm_num) (by norm_num)

end OMA.PF3


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1.H1 := by
  refine ⟨0, fun n hn hiff hk => ?_⟩
  obtain ⟨k, hkm, hmod⟩ := hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hkm
  rcases hkm with rfl | rfl | rfl | rfl
  · exact False.elim (OMA.PF3.kill_67 hn hiff hmod)
  · exact False.elim (OMA.PF3.kill_103 hn hiff hmod)
  · exact False.elim (OMA.PF3.kill_107 hn hiff hmod)
  · exact False.elim (OMA.PF3.kill_89 hn hiff hmod)
