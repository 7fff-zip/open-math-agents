import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H4:
every odd primitive abundant number below 10^21 coprime to 3 with 13 distinct prime factors
and 5^3 dividing it is pseudoperfect. -/

namespace OddWeird13V5

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- Section 1: Basic divisor-sum and subset-sum helpers -/

lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma sigma_mul_prod_pred_lt (m : ℕ) (hm : 2 ≤ m) :
    sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig_prod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hsig_prod]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < sigma 1 (p ^ m.factorization p) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (pow_pos hp'.pos _)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp'.ne_zero)⟩
    exact Nat.mul_pos hsig_pos (by have := hp'.two_le; omega)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 := sigma_prime_pow_mul_pred_add_one hp' (m.factorization p)
    rw [pow_succ] at h1
    omega
  · exact hne

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

lemma excess_lt_sigma_ordCompl5 {n : ℕ} (hn0 : n ≠ 0) (hk : 3 ≤ n.factorization 5)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[5] n) := by
  set k := n.factorization 5
  set u := ordCompl[5] n
  have h5 : Nat.Prime 5 := by decide
  have hn_eq : n = 5 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 5).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (5 ^ k) u := (Nat.coprime_ordCompl h5 hn0).pow_left k
  have hcop1 : Nat.Coprime (5 ^ (k - 1)) u := (Nat.coprime_ordCompl h5 hn0).pow_left (k - 1)
  set m := 5 ^ (k - 1) * u
  have hm_mul : 5 * m = n := by
    rw [hn_eq]
    have hpow : 5 * 5 ^ (k - 1) = 5 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    calc 5 * (5 ^ (k - 1) * u) = (5 * 5 ^ (k - 1)) * u := by ring
      _ = 5 ^ k * u := by rw [hpow]
  have hm_pos : 0 < m := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    omega
  have hm_pdiv : m ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨5, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig5 : sigma 1 (5 ^ k) = 1 + 5 * sigma 1 (5 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hk1]
    rw [sigma_one_apply_prime_pow h5, sigma_one_apply_prime_pow h5,
      Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ']
  have hsn : sigma 1 n = sigma 1 (5 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (5 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 5 * sigma 1 m := by
    rw [hsn, hsm, hsig5]; ring
  omega

/- Section 2: Covered intervals, multiplicative lifting, and 35 base triples -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := by
    intro t
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · have hlo' : C ≤ x - p * T := by omega
    have hhi' : x - p * T ≤ S - C := by omega
    obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) hlo' hhi'
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C := by
      have hy2 : y ≤ (x - C) / p := min_le_right _ _
      calc p * y ≤ p * ((x - C) / p) := Nat.mul_le_mul_left p hy2
        _ ≤ x - C := Nat.mul_div_le (x - C) p
    set z := x - p * y
    have hz_lo : C ≤ z := by omega
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z hz_lo hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m) (hD_lt : ∀ d ∈ D, d < m)
    (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C))
    (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hS_ge : 2 * C ≤ S := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS,
        sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ 1 := Nat.le_mul_of_pos_right m (pow_pos hp.pos 1)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd) dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_lt d hd) hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by
        rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by
      have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
        rw [sigma_one_apply_prime_pow hp]
        have h0 : p ^ 0 ≤ ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        simpa using h0
      nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ (k + 1 + 1) := Nat.le_mul_of_pos_right m (pow_pos hp.pos _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

lemma sigma_prime_pow_ge_succ {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p + 1 ≤ sigma 1 (p ^ e) := by
  have h1 : sigma 1 (p ^ 1) ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [sigma_one_prime_pow_one hp] at h1
  exact h1

lemma covered_mul_list {f : ℕ → ℕ} {C : ℕ} (hC : 1 ≤ C) :
    ∀ {rem : List ℕ} {m S : ℕ} {D : Finset ℕ},
      rem.Pairwise (· < ·) →
      (∀ r ∈ rem, r.Prime ∧ 1 ≤ f r) →
      (∀ r ∈ rem, ¬ r ∣ m) →
      (∀ d ∈ D, d ∣ m ∧ d < m) →
      ∑ d ∈ D, d = S →
      Covered D C (S - C) →
      (∀ r ∈ rem, (r + 2) * C ≤ S + 1) →
      ∃ D' : Finset ℕ,
        (∀ d ∈ D', d ∣ m * (rem.map (fun r => r ^ f r)).prod ∧
          d < m * (rem.map (fun r => r ^ f r)).prod) ∧
        ∑ d ∈ D', d = (rem.map (fun r => sigma 1 (r ^ f r))).prod * S ∧
        Covered D' C ((rem.map (fun r => sigma 1 (r ^ f r))).prod * S - C)
  | [], m, S, D, _, _, _, hD, hS, hcov, _ => by
    exact ⟨D, by simpa using hD, by simpa using hS, by simpa using hcov⟩
  | r :: rs, m, S, D, hpw, hpr, hnd, hD, hS, hcov, hstep => by
    obtain ⟨hr_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hrp, hrf⟩ := hpr r (by simp)
    obtain ⟨D1, hD1, hS1, hcov1⟩ := covered_mul_prime_pow hrp (hnd r (by simp)) hrf hC
      (fun d hd => (hD d hd).1) (fun d hd => (hD d hd).2) hS hcov (hstep r (by simp))
    have hnd1 : ∀ x ∈ rs, ¬ x ∣ m * r ^ f r := by
      intro x hx hdiv
      have hxp := (hpr x (by simp [hx])).1
      rcases hxp.dvd_mul.mp hdiv with h1 | h2
      · exact hnd x (by simp [hx]) h1
      · have hxr := (Nat.prime_dvd_prime_iff_eq hxp hrp).mp (hxp.dvd_of_dvd_pow h2)
        have := hr_lt x hx
        omega
    have hsig_ge1 : 1 ≤ sigma 1 (r ^ f r) := by
      have := sigma_prime_pow_ge_succ hrp hrf; omega
    have hstep1 : ∀ x ∈ rs, (x + 2) * C ≤ sigma 1 (r ^ f r) * S + 1 := by
      intro x hx
      have h1 := hstep x (by simp [hx])
      have h2 : S ≤ sigma 1 (r ^ f r) * S := Nat.le_mul_of_pos_left S hsig_ge1
      omega
    obtain ⟨D2, hD2, hS2, hcov2⟩ := covered_mul_list hC hpw'
      (fun x hx => hpr x (by simp [hx])) hnd1 hD1 hS1 hcov1 hstep1
    refine ⟨D2, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨h1, h2⟩ := hD2 d hd
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ⟨h1, h2⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [hS2]; ring
    · simp only [List.map_cons, List.prod_cons]
      have heq : (rs.map (fun r => sigma 1 (r ^ f r))).prod * (sigma 1 (r ^ f r) * S) =
          sigma 1 (r ^ f r) * (rs.map (fun r => sigma 1 (r ^ f r))).prod * S := by ring
      rwa [heq] at hcov2

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S - C + d) :=
      subsetSumIntervalInsert hdD hcov (by omega)
    have hcov1' : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact hcov1
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1'
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

def tripleProperDivs (q1 q2 q3 : ℕ) : List ℕ :=
  let all := [1, 5, 25, 125].flatMap (fun a =>
    [1, q1].flatMap (fun b =>
      [1, q2].flatMap (fun c =>
        [1, q3].map (fun d => a * b * c * d))))
  insSort (all.filter (· < 125 * q1 * q2 * q3))

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def checkTriple (q1 q2 q3 prefLen C : ℕ) : Bool :=
  let m := 125 * q1 * q2 * q3
  let ds := tripleProperDivs q1 q2 q3
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let S_pref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == 156 * (q1 + 1) * (q2 + 1) * (q3 + 1) - m) &&
  decide (84539 ≤ ds.sum ∧ 31 * (q1 + 1) * (q2 + 1) * (q3 + 1) ≤ ds.sum) &&
  decide (1 ≤ C ∧ 2 * C ≤ S_pref ∧ C ≤ 574) &&
  checkBitsRange bits C (S_pref - C) &&
  checkGreedy C S_pref rest

lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

lemma checkTriple_sound {q1 q2 q3 prefLen C : ℕ}
    (hchk : checkTriple q1 q2 q3 prefLen C = true) :
    let m := 125 * q1 * q2 * q3
    let S := 156 * (q1 + 1) * (q2 + 1) * (q3 + 1) - m
    1 ≤ C ∧ C ≤ 574 ∧ 84539 ≤ S ∧ 31 * (q1 + 1) * (q2 + 1) * (q3 + 1) ≤ S ∧
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = S ∧
      Covered D C (S - C) := by
  simp only [checkTriple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum⟩, hSlo, hS31⟩, hC1, hC2, hC3⟩, hbits⟩, hgreedy⟩ := hchk
  set m := 125 * q1 * q2 * q3
  set ds := tripleProperDivs q1 q2 q3
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_app : (pref ++ rest).Nodup := hsplit ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_app).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_app).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hx1 hx2
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hx1 hx2)
  have hcov_all := checkGreedy_sound hgreedy hnd_rest hdisj (by omega) hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨hC1, hC3, hsum ▸ hSlo, hsum ▸ hS31, ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have hdm := List.mem_toFinset.mp hd
    obtain ⟨h1, h2⟩ := hdvd d hdm
    exact ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  · rw [list_sum_eq_toFinset_sum hnd, hsum]

def baseTriples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7, 11, 13, 9, 35), (7, 11, 17, 9, 46), (7, 11, 19, 9, 70), (7, 11, 23, 9, 58),
  (7, 11, 29, 9, 58), (7, 13, 17, 9, 77), (7, 13, 19, 10, 95), (7, 13, 23, 11, 88),
  (7, 13, 29, 11, 94), (7, 17, 19, 10, 107), (7, 17, 23, 10, 130), (7, 17, 29, 11, 130),
  (7, 19, 23, 12, 130), (7, 19, 29, 12, 124), (7, 23, 29, 12, 143), (11, 13, 17, 10, 118),
  (11, 13, 19, 11, 148), (11, 13, 23, 10, 148), (11, 13, 29, 11, 154), (11, 17, 19, 12, 220),
  (11, 17, 23, 10, 136), (11, 17, 29, 12, 220), (11, 19, 23, 12, 203), (11, 19, 29, 13, 328),
  (11, 23, 29, 12, 268), (13, 17, 19, 11, 172), (13, 17, 23, 10, 118), (13, 17, 29, 11, 183),
  (13, 19, 23, 10, 118), (13, 19, 29, 11, 202), (13, 23, 29, 12, 346), (17, 19, 23, 13, 430),
  (17, 19, 29, 13, 532), (17, 23, 29, 14, 544), (19, 23, 29, 15, 574)
]

theorem all_baseTriples_ok :
    baseTriples.all (fun (q1, q2, q3, k, C) => checkTriple q1 q2 q3 k C) = true := by
  decide

lemma baseTriple_exists {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h7 : 7 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h29 : q3 ≤ 29) :
    ∃ k C, (q1, q2, q3, k, C) ∈ baseTriples := by
  have hmem : ∀ q, q.Prime → 7 ≤ q → q ≤ 29 → q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 := by
    intro q hqp hlo hhi
    interval_cases q <;> first | (exfalso; revert hqp; decide) | simp
  rcases hmem q1 hq1 h7 (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hmem q2 hq2 (by omega) (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hmem q3 hq3 (by omega) h29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | (simp [baseTriples])

/- Section 3: smallPrimes, SuffixComplete, dfs4, and dfsSmallE -/

def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

def hasNoOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else hasNoOddDiv p (d + 2) fuel

def isOddPrimeB (p : ℕ) : Bool :=
  decide (3 ≤ p) && (p % 2 == 1) && hasNoOddDiv p 3 15

lemma hasNoOddDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (d fuel : ℕ), 3 ≤ d → hasNoOddDiv p d fuel = true
  | _, 0, _ => rfl
  | d, fuel + 1, hd => by
    simp only [hasNoOddDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact hasNoOddDiv_of_prime hp (d + 2) fuel (by omega)

lemma isOddPrimeB_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    isOddPrimeB p = true := by
  simp only [isOddPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hp2 := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  exact ⟨⟨by omega, by omega⟩, hasNoOddDiv_of_prime hp 3 15 (by omega)⟩

theorem smallPrimes_props :
    strictlyInc smallPrimes = true ∧
    smallPrimes.all (fun p => decide (7 ≤ p ∧ p ≤ 359)) = true ∧
    (List.range 177).all (fun k =>
      let p := 2 * k + 7
      !isOddPrimeB p || smallPrimes.contains p) = true := by
  decide

def SuffixComplete (lo : ℕ) (ps : List ℕ) : Prop :=
  7 ≤ lo ∧
  ps.Pairwise (· < ·) ∧
  (∀ x ∈ ps, lo ≤ x ∧ x ≤ 359) ∧
  (∀ q, q.Prime → Odd q → lo ≤ q → q ≤ 359 → q ∈ ps)

lemma suffixComplete_smallPrimes : SuffixComplete 7 smallPrimes := by
  refine ⟨le_rfl, strictlyInc_pairwise smallPrimes_props.1, ?_, ?_⟩
  · intro x hx
    have h := List.all_eq_true.mp smallPrimes_props.2.1 x hx
    simpa using h
  · intro q hqp hqo hlo hhi
    obtain ⟨m, hm⟩ := hqo
    have hk : (q - 7) / 2 ∈ List.range 177 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp smallPrimes_props.2.2 ((q - 7) / 2) hk
    dsimp only at h
    have hqeq : 2 * ((q - 7) / 2) + 7 = q := by omega
    rw [hqeq, isOddPrimeB_of_prime hqp ⟨m, hm⟩] at h
    simpa using h

lemma suffixComplete_cons {lo h : ℕ} {rest : List ℕ}
    (hs : SuffixComplete lo (h :: rest)) : SuffixComplete (h + 1) rest := by
  obtain ⟨hlo7, hpw, hbounds, hcomp⟩ := hs
  obtain ⟨hh_lt, hpw'⟩ := List.pairwise_cons.mp hpw
  have hh_lo := (hbounds h (by simp)).1
  refine ⟨by omega, hpw', ?_, ?_⟩
  · intro x hx
    exact ⟨by have := hh_lt x hx; omega, (hbounds x (by simp [hx])).2⟩
  · intro q hqp hqo hlo hhi
    have hq_ge : lo ≤ q := by omega
    have hmem := hcomp q hqp hqo hq_ge hhi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact hrest

lemma forall2_take_of_suffixComplete :
    ∀ {ps qs : List ℕ} {lo : ℕ},
      SuffixComplete lo ps →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ Odd q ∧ lo ≤ q) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | h :: ps', q :: rest, lo, hs, hpw, hpr, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    obtain ⟨hq_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hqp, hqo, hqlo⟩ := hpr q (by simp)
    have hh_le_q : h ≤ q := by
      by_cases h359 : q ≤ 359
      · have hmem := hs.2.2.2 q hqp hqo hqlo h359
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hs.2.1).1 q hrest).le
      · have := (hs.2.2.1 h (by simp)).2; omega
    refine .cons hh_le_q (forall2_take_of_suffixComplete (suffixComplete_cons hs) hpw' ?_ (by simp at hlen; omega))
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hpr r (by simp [hr])
    have := hq_lt r hr
    exact ⟨hrp, hro, by omega⟩

lemma prod_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    bs.prod ≤ qs.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hab ih

lemma cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hb2 : 2 ≤ b := hb b (by simp)
    have hstep : q * (b - 1) ≤ b * (q - 1) := by
      zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
      nlinarith
    have hih := ih (fun x hx => hb x (by simp [hx]))
    calc q * qs.prod * ((b - 1) * (bs.map (· - 1)).prod)
        = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = b * bs.prod * ((q - 1) * (qs.map (· - 1)).prod) := by ring

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdDen ps
    (p * a, (p - 1) * b)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdDen, ih]

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

lemma prime_dvd_map_pow_prod {r : ℕ} (hr : r.Prime) {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x.Prime) → r ∣ (l.map (fun x => x ^ f x)).prod → r ∈ l
  | [], _, h => by simp at h; exact (hr.ne_one h).elim
  | a :: as, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have ha := hpr a (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h1)
      simp [heq]
    · exact List.mem_cons_of_mem a (prime_dvd_map_pow_prod hr (fun x hx => hpr x (by simp [hx])) h2)

lemma list_prod_le_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → l.prod ≤ (l.map (fun x => x ^ f x)).prod
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.prod_cons, List.map_cons]
    have ⟨ha1, haf⟩ := h a (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a)
      (list_prod_le_pow_prod (fun x hx => h x (by simp [hx])))

def quadDivs574 (p2 p3 p4 p5 : ℕ) : List ℕ :=
  let all := [1, 5, 25, 125].flatMap (fun a =>
    [1, p2].flatMap (fun b =>
      [1, p3].flatMap (fun c =>
        [1, p4].flatMap (fun d =>
          [1, p5].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· ≤ 574))

def isSpecialSmallE (E : ℕ) (chosen : List ℕ) : Bool :=
  E == 2 || E == 10 || E == 34 || E == 46 ||
  (E == 14 && !chosen.contains 13 && decide (13 < chosen.headD 0)) ||
  (E == 22 && !chosen.contains 17 && decide (17 < chosen.headD 0)) ||
  (E == 18 && !chosen.contains 11 && !chosen.contains 13 && !chosen.contains 17 &&
    decide (17 < chosen.headD 0)) ||
  (E == 50 && !chosen.contains 13 && !chosen.contains 17 && !chosen.contains 19 &&
    decide (19 < chosen.headD 0)) ||
  (E == 98 && !chosen.contains 11 && !chosen.contains 13 && !chosen.contains 17 &&
    decide (17 < chosen.headD 0))

def checkQuad (chosen : List ℕ) (prod den : ℕ) (ps : List ℕ) : Bool :=
  if ps.length < 8 then false
  else
    let (mp, md) := listProdDen (ps.take 8)
    if 125 * prod * mp ≥ LIMIT then true
    else if 5 * prod * mp ≤ 2 * 4 * den * md then true
    else
      match chosen with
      | [p5, p4, p3, p2] =>
        let ds := quadDivs574 p2 p3 p4 p5
        let bits := subsetMask ds
        strictlyInc ds &&
        ds.all (fun d => (125 * prod) % d == 0) &&
        (List.range 144).all (fun i =>
          let E := 4 * i + 2
          bits.testBit E || isSpecialSmallE E chosen)
      | _ => false

def dfs4 : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | ps, 0, prod, den, chosen => checkQuad chosen prod den ps
  | [], _ + 1, _, _, _ => false
  | q :: rest, r + 1, prod, den, chosen =>
    let need := r + 1 + 8
    if (q :: rest).length < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if 125 * prod * mp ≥ LIMIT then true
      else if 5 * prod * mp ≤ 2 * 4 * den * md then true
      else
        dfs4 rest (r + 1) prod den chosen &&
        dfs4 rest r (prod * q) (den * (q - 1)) (q :: chosen)

theorem dfs4_ok : dfs4 smallPrimes 4 1 1 [] = true := by decide

def count5 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, x => if x % 5 == 0 then 1 + count5 fuel (x / 5) else 0

lemma count5_dvd : ∀ (fuel x : ℕ), 5 ^ count5 fuel x ∣ x
  | 0, _ => by simp [count5]
  | fuel + 1, x => by
    simp only [count5]
    split_ifs with h
    · have hmod : x % 5 = 0 := by simpa using h
      have hx : 5 * (x / 5) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [add_comm 1, pow_succ']
      have h1 := mul_dvd_mul_left 5 (count5_dvd fuel (x / 5))
      rwa [hx] at h1
    · simp

lemma not_pow5_dvd_of_count5 : ∀ (fuel x : ℕ), 0 < x → x < 5 ^ fuel → ¬ 5 ^ (count5 fuel x + 1) ∣ x
  | 0, x, hx, hlt => by simp at hlt; omega
  | fuel + 1, x, hx, hlt => by
    simp only [count5]
    split_ifs with h
    · have hmod : x % 5 = 0 := by simpa using h
      have h5x : 5 ∣ x := Nat.dvd_of_mod_eq_zero hmod
      have hx' : 5 * (x / 5) = x := Nat.mul_div_cancel' h5x
      have hpos' : 0 < x / 5 := by omega
      have hlt' : x / 5 < 5 ^ fuel := by rw [pow_succ'] at hlt; omega
      intro hdvd
      have hpow : 5 ^ (1 + count5 fuel (x / 5) + 1) = 5 * 5 ^ (count5 fuel (x / 5) + 1) := by
        rw [show 1 + count5 fuel (x / 5) + 1 = (count5 fuel (x / 5) + 1) + 1 by omega, pow_succ']
      rw [hpow] at hdvd
      exact not_pow5_dvd_of_count5 fuel (x / 5) hpos' hlt'
        ((mul_dvd_mul_iff_left (by decide : (5 : ℕ) ≠ 0)).mp (hx'.symm ▸ hdvd))
    · simp only [zero_add, pow_one]
      intro hdvd
      have : x % 5 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [this] at h

lemma count5_le_two {E : ℕ} (hE : 0 < E) (hE125 : E < 125) : count5 5 E ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ count5 5 E := by omega
  have h125 : 5 ^ 3 ∣ E := (pow_dvd_pow 5 h3).trans (count5_dvd 5 E)
  have hle := Nat.le_of_dvd hE h125
  omega

def dfsSmallEExp (E v5E q remMin w s v5s : ℕ)
    (chosenP : List ℕ) (recurse : ℕ → ℕ → ℕ → ℕ → Bool) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | expFuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let nv5 := v5s + count5 5 sp
      let okCur :=
        if nv5 > v5E then true
        else if chosenP.any (fun r => r != 5 && E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else recurse (w * qe) (s * sp) nv5 sp
      okCur && dfsSmallEExp E v5E q remMin w s v5s chosenP recurse (qe * q) (sp * q + 1) expFuel

def dfsSmallE (E v5E : ℕ) (forb : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, 0, _, _, _, _, _ => false
  | [], _, _, _, _, _, _ => false
  | pmin :: _, 1, w, s, _, _, _ =>
    if s ≥ 2 * w then true
    else if w * pmin ≥ LIMIT then true
    else if s * pmin ≤ 2 * w * (pmin - 1) then true
    else if w * pmin * pmin < LIMIT then false
    else
      let D := 2 * w - s
      if s > E && (s - E) % D == 0 then
        let q := (s - E) / D
        !(decide (q ≥ pmin) && decide (w * q < LIMIT))
      else true
  | q :: rest, left + 2, w, s, v5s, chosenP, chosenS =>
    let need := left + 2
    if (q :: rest).length < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else
        let okSkip := dfsSmallE E v5E forb rest (left + 2) w s v5s chosenP chosenS
        let okTake :=
          if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
          else
            let remMin := (listProdDen (rest.take (left + 1))).1
            dfsSmallEExp E v5E q remMin w s v5s chosenP
              (fun nw ns nv5 sp =>
                dfsSmallE E v5E forb rest (left + 1) nw ns nv5
                  (q :: chosenP) (sp :: chosenS))
              q (q + 1) 15
        okSkip && okTake

def checkSmallE (E : ℕ) (forb : List ℕ) : Bool :=
  let v5E := count5 5 E
  [(125, 156), (625, 781), (3125, 3906), (15625, 19531)].all (fun (w5, s5) =>
    dfsSmallE E v5E forb smallPrimes 12 w5 s5 0 [5] [s5])

theorem smallE_all_ok :
    checkSmallE 2 [] = true ∧
    checkSmallE 10 [] = true ∧
    checkSmallE 14 [13] = true ∧
    checkSmallE 18 [11, 13, 17] = true ∧
    checkSmallE 22 [17] = true ∧
    checkSmallE 34 [] = true ∧
    checkSmallE 46 [] = true ∧
    checkSmallE 50 [13, 17, 19] = true ∧
    checkSmallE 98 [11, 13, 17] = true := by
  decide

/- Section 4: Soundness of dfs4 and checkSmallE -/

lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant)
    (hw_pos : 0 < w)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ 1 ≤ f p)
    (hrem_nd : ∀ p ∈ rem, ¬ p ∣ w)
    (hrem_ne : rem ≠ [])
    (hn_eq : n = w * (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set tail := (rem.map (fun p => p ^ f p)).prod
  have htail_ge2 : 2 ≤ tail := by
    cases rem with
    | nil => contradiction
    | cons p rs =>
      simp only [tail, List.map_cons, List.prod_cons]
      have ⟨hp, hfp⟩ := hrem_pr p (by simp)
      have h1 : 2 ≤ p ^ f p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have h2 : 1 ≤ (rs.map (fun x => x ^ f x)).prod :=
        Nat.one_le_of_lt (List.prod_pos fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact pow_pos (hrem_pr r (by simp [hr])).1.pos _)
      exact le_trans (by omega : 2 ≤ p ^ f p * 1) (Nat.mul_le_mul_left _ h2)
  have hcop : Nat.Coprime w tail := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
  have hpf_tail : tail.primeFactors = rem.toFinset := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true,
      and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hrt⟩
      exact prime_dvd_map_pow_prod hr (fun x hx => (hrem_pr x hx).1) hrt
    · intro hr
      have ⟨hrp, hrf⟩ := hrem_pr r hr
      have hmem : r ^ f r ∈ rem.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hrp, (dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)⟩
  have hnd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
  have hprod_pf : ∏ r ∈ tail.primeFactors, r = rem.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd (g := fun r => r)
    simpa [hpf_tail] using h1.symm
  have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (rem.map (· - 1)).prod := by
    rw [hpf_tail, ← prod_map_eq_finset_prod_of_nodup hnd]
  have hsig_lt := sigma_mul_prod_pred_lt tail htail_ge2
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hsn : sigma 1 n = sigma 1 w * sigma 1 tail := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hab : 2 * w * tail < sigma 1 w * sigma 1 tail := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsn, hn_eq] at h1
    linarith
  have hden_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have hsw_pos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hw_pos)
      ⟨1, Nat.one_mem_divisors.mpr hw_pos.ne'⟩
  have h1 : 2 * w * tail * (rem.map (· - 1)).prod < sigma 1 w * (tail * rem.prod) := by
    calc 2 * w * tail * (rem.map (· - 1)).prod
        < (sigma 1 w * sigma 1 tail) * (rem.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = sigma 1 w * (sigma 1 tail * (rem.map (· - 1)).prod) := by ring
      _ < sigma 1 w * (tail * rem.prod) := Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
  have htail_pos : 0 < tail := by omega
  exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)

lemma abundancy_bound_full {n : ℕ} {tail : List ℕ} {k : ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant) (_hk : 1 ≤ k)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p)
    (hn_eq : n = 5 ^ k * (tail.map (fun p => p ^ f p)).prod) :
    2 * 4 * (tail.map (· - 1)).prod < 5 * tail.prod := by
  have h5 : Nat.Prime 5 := by decide
  have h5k_pos : 0 < 5 ^ k := pow_pos (by decide) k
  have h5k_lt : sigma 1 (5 ^ k) * 4 < 5 * 5 ^ k := by
    have h1 := sigma_prime_pow_mul_pred_add_one h5 k
    rw [pow_succ'] at h1
    omega
  have htail_ne : tail ≠ [] → 2 * 5 ^ k * (tail.map (· - 1)).prod < sigma 1 (5 ^ k) * tail.prod := by
    intro hne
    exact abundancy_bound_split ha h5k_pos htail_pw
      (fun p hp => ⟨(htail_pr p hp).1, (htail_pr p hp).2.2⟩)
      (fun p hp hdiv => by
        have hp' := (htail_pr p hp).1
        have hp5 := (Nat.prime_dvd_prime_iff_eq hp' h5).mp (hp'.dvd_of_dvd_pow hdiv)
        have := (htail_pr p hp).2.1; omega)
      hne hn_eq
  by_cases hne : tail = []
  · subst hne
    simp only [List.map_nil, List.prod_nil, mul_one] at hn_eq ⊢
    have hab := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hn_eq] at hab
    omega
  · have h1 := htail_ne hne
    have h2 : 2 * 4 * (tail.map (· - 1)).prod * 5 ^ k < 5 * tail.prod * 5 ^ k := by
      have ht_pos : 0 < tail.prod := List.prod_pos (fun p hp => (htail_pr p hp).1.pos)
      calc 2 * 4 * (tail.map (· - 1)).prod * 5 ^ k
          = (2 * 5 ^ k * (tail.map (· - 1)).prod) * 4 := by ring
        _ < (sigma 1 (5 ^ k) * tail.prod) * 4 := Nat.mul_lt_mul_of_pos_right h1 (by decide)
        _ = (sigma 1 (5 ^ k) * 4) * tail.prod := by ring
        _ < (5 * 5 ^ k) * tail.prod := Nat.mul_lt_mul_of_pos_right h5k_lt ht_pos
        _ = 5 * tail.prod * 5 ^ k := by ring
    exact (Nat.mul_lt_mul_right h5k_pos).mp h2

lemma dfs4_lim_contra {n k lo prod : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (hn_lim : n < LIMIT) (hk : 3 ≤ k)
    (hsuf : SuffixComplete lo ps)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p)
    (hprod : prod = chosen.prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 ^ k * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hcut : LIMIT ≤ 125 * prod * (ps.take rem.length).prod) : False := by
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) hlen
  have hmp_le : (ps.take rem.length).prod ≤ rem.prod := prod_le_of_forall2 hf2
  have h125 : 125 ≤ 5 ^ k := le_trans (by decide : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
  have hch_le : prod ≤ (chosen.reverse.map (fun p => p ^ f p)).prod := by
    rw [hprod, ← List.prod_reverse]
    exact list_prod_le_pow_prod (fun x hx => by
      have hx' := List.mem_reverse.mp hx
      exact ⟨(hch_pr x hx').1.pos, (hch_pr x hx').2.2⟩)
  have hrem_le : rem.prod ≤ (rem.map (fun p => p ^ f p)).prod :=
    list_prod_le_pow_prod (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩)
  have htot : 125 * prod * (ps.take rem.length).prod ≤ n := by
    rw [hn_eq, List.map_append, List.prod_append]
    calc 125 * prod * (ps.take rem.length).prod
        ≤ 125 * prod * rem.prod := Nat.mul_le_mul_left _ hmp_le
      _ ≤ 5 ^ k * ((chosen.reverse.map (fun p => p ^ f p)).prod * (rem.map (fun p => p ^ f p)).prod) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul h125 (Nat.mul_le_mul hch_le hrem_le)
  omega

lemma dfs4_ab_contra {n k lo prod den : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (ha : n.Abundant) (hk : 3 ≤ k)
    (hsuf : SuffixComplete lo ps)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pw : chosen.Pairwise (· > ·))
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p)
    (hch_lt : ∀ c ∈ chosen, ∀ r ∈ rem, c < r)
    (hprod : prod = chosen.prod)
    (hden : den = (chosen.map (· - 1)).prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 ^ k * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hcut : 5 * prod * (ps.take rem.length).prod ≤ 2 * 4 * den * ((ps.take rem.length).map (· - 1)).prod) :
    False := by
  have htail_pw : (chosen.reverse ++ rem).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_reverse.mpr hch_pw, hrem_pw, fun c hc r hr =>
      hch_lt c (List.mem_reverse.mp hc) r hr⟩
  have htail_pr : ∀ p ∈ chosen.reverse ++ rem, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hch_pr p (List.mem_reverse.mp h1)
    · have ⟨h1, _, h3, h4⟩ := hrem_pr p h2
      exact ⟨h1, le_trans hsuf.1 h3, h4⟩
  have hab := abundancy_bound_full ha (by omega) htail_pw htail_pr hn_eq
  rw [List.prod_append, List.prod_reverse, List.map_append, List.prod_append,
    List.map_reverse, List.prod_reverse, ← hprod, ← hden] at hab
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) hlen
  have hcross := cross_le_of_forall2 hf2 (fun b hb => by
    have h1 := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
    have := hsuf.1; omega)
  have hmd_pos : 0 < ((ps.take rem.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
    have := hsuf.1; omega
  have hrem_den_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have h1 : 2 * 4 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod <
      5 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by
    calc 2 * 4 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod
        = (2 * 4 * (den * (rem.map (· - 1)).prod)) * ((ps.take rem.length).map (· - 1)).prod := by ring
      _ < (5 * (prod * rem.prod)) * ((ps.take rem.length).map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hmd_pos
      _ = 5 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) := by ring
      _ ≤ 5 * prod * ((ps.take rem.length).prod * (rem.map (· - 1)).prod) :=
          Nat.mul_le_mul_left _ hcross
      _ = 5 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by ring
  have h2 := (Nat.mul_lt_mul_right hrem_den_pos).mp h1
  omega

lemma dfs4_sound {n k : ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant) (hk : 3 ≤ k)
    (hE_lt : sigma 1 n - 2 * n < 574) (hE_mod : (sigma 1 n - 2 * n) % 4 = 2) :
    ∀ {ps : List ℕ} {left lo prod den : ℕ} {chosen rem : List ℕ},
      dfs4 ps left prod den chosen = true →
      SuffixComplete lo ps →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      chosen.Pairwise (· > ·) →
      (∀ p ∈ chosen, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p) →
      (∀ c ∈ chosen, ∀ r ∈ rem, c < r) →
      prod = chosen.prod →
      den = (chosen.map (· - 1)).prod →
      chosen.length + left = 4 →
      rem.length = left + 8 →
      n = 5 ^ k * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod →
      n.Pseudoperfect ∨ isSpecialSmallE (sigma 1 n - 2 * n) (chosen.reverse ++ rem.take left).reverse = true
  | ps, 0, lo, prod, den, chosen, rem, hchk, hsuf, hrem_pw, hrem_pr, hch_pw, hch_pr, hch_lt,
      hprod, hden, hch_len, hrem_len, hn_eq => by
    simp only [dfs4, checkQuad] at hchk
    have hlen_ge : ¬ ps.length < 8 := by
      intro hlt; rw [if_pos hlt] at hchk; simp at hchk
    rw [if_neg hlen_ge] at hchk
    simp only [listProdDen_eq] at hchk
    have hlim_not : ¬ 125 * prod * (ps.take 8).prod ≥ LIMIT := by
      intro hcut
      exact dfs4_lim_contra hn_lim hk hsuf hrem_pw hrem_pr hch_pr hprod (by omega) hn_eq
        (by simpa [hrem_len] using hcut)
    rw [if_neg hlim_not] at hchk
    have hab_not : ¬ 5 * prod * (ps.take 8).prod ≤ 2 * 4 * den * ((ps.take 8).map (· - 1)).prod := by
      intro hcut
      exact dfs4_ab_contra ha hk hsuf hrem_pw hrem_pr hch_pw hch_pr hch_lt hprod hden
        (by omega) hn_eq (by simpa [hrem_len] using hcut)
    rw [if_neg hab_not] at hchk
    rcases chosen with _ | ⟨p5, _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | _⟩⟩⟩⟩ <;> try (simp at hch_len)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hchk
    obtain ⟨⟨hinc, hdvd⟩, hrange⟩ := hchk
    set E := sigma 1 n - 2 * n
    have hi : (E - 2) / 4 ∈ List.range 144 := List.mem_range.mpr (by omega)
    have hE_eq : 4 * ((E - 2) / 4) + 2 = E := by omega
    have hres := hrange ((E - 2) / 4) hi
    rw [hE_eq] at hres
    rcases hres with htb | hsp
    · left
      set ds := quadDivs574 p2 p3 p4 p5
      have hnd : ds.Nodup := strictlyInc_nodup hinc
      obtain ⟨t, ht, htsum⟩ := subsetSum_of_testBit hnd htb
      have hprod_dvd_n : 125 * prod ∣ n := by
        rw [hn_eq, List.map_append, List.prod_append]
        have h125 : 125 ∣ 5 ^ k := by
          change 5 ^ 3 ∣ 5 ^ k; exact pow_dvd_pow 5 hk
        have hp_dvd : prod ∣ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
          rw [hprod]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have h2 : p2 ∣ p2 ^ f p2 := dvd_pow_self p2 (by have := (hch_pr p2 (by simp)).2.2; omega)
          have h3 : p3 ∣ p3 ^ f p3 := dvd_pow_self p3 (by have := (hch_pr p3 (by simp)).2.2; omega)
          have h4 : p4 ∣ p4 ^ f p4 := dvd_pow_self p4 (by have := (hch_pr p4 (by simp)).2.2; omega)
          have h5 : p5 ∣ p5 ^ f p5 := dvd_pow_self p5 (by have := (hch_pr p5 (by simp)).2.2; omega)
          have hm : p2 * (p3 * (p4 * p5)) ∣ p2 ^ f p2 * (p3 ^ f p3 * (p4 ^ f p4 * p5 ^ f p5)) :=
            mul_dvd_mul h2 (mul_dvd_mul h3 (mul_dvd_mul h4 h5))
          convert hm using 1; ring
        exact mul_dvd_mul h125 (dvd_mul_of_dvd_left hp_dvd _)
      have hprod_lt_n : 125 * prod < n := by
        have hrem_gt1 : 1 < (rem.map (fun p => p ^ f p)).prod := by
          cases rem with
          | nil => simp at hrem_len
          | cons r rs =>
            simp only [List.map_cons, List.prod_cons]
            have ⟨hrp, _, _, hrf⟩ := hrem_pr r (by simp)
            have h1 : 1 < r ^ f r := one_lt_pow₀ hrp.one_lt (by omega)
            have h2 : 1 ≤ (rs.map (fun p => p ^ f p)).prod :=
              Nat.one_le_of_lt (List.prod_pos (fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                exact pow_pos (hrem_pr y (by simp [hy])).1.pos _))
            exact lt_of_lt_of_le (by simpa using h1) (Nat.mul_le_mul_left _ h2)
        have h125_le : 125 ≤ 5 ^ k := le_trans (by decide : 125 ≤ 5 ^ 3) (Nat.pow_le_pow_right (by decide) hk)
        have hp_pos : 0 < prod := by
          rw [hprod]; exact List.prod_pos (fun x hx => (hch_pr x hx).1.pos)
        have hp_le : prod ≤ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
          rw [hprod, ← List.prod_reverse]
          exact list_prod_le_pow_prod (fun x hx => by
            have hx' := List.mem_reverse.mp hx
            exact ⟨(hch_pr x hx').1.pos, (hch_pr x hx').2.2⟩)
        rw [hn_eq, List.map_append, List.prod_append]
        calc 125 * prod = 125 * prod * 1 := (mul_one _).symm
          _ < 125 * prod * (rem.map (fun p => p ^ f p)).prod :=
              Nat.mul_lt_mul_of_pos_left hrem_gt1 (by positivity)
          _ ≤ 5 ^ k * ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod *
                (rem.map (fun p => p ^ f p)).prod :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h125_le hp_le)
          _ = 5 ^ k * (([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod *
                (rem.map (fun p => p ^ f p)).prod) := by ring
      have ht_pdiv : t ⊆ n.properDivisors := by
        intro d hd
        have hdm := List.mem_toFinset.mp (ht hd)
        have hd_dvd : d ∣ 125 * prod := Nat.dvd_of_mod_eq_zero (hdvd d hdm)
        have hd_le : d ≤ 125 * prod := Nat.le_of_dvd (by
          have : 0 < prod := by rw [hprod]; exact List.prod_pos (fun x hx => (hch_pr x hx).1.pos)
          omega) hd_dvd
        exact Nat.mem_properDivisors.mpr ⟨hd_dvd.trans hprod_dvd_n, lt_of_le_of_lt hd_le hprod_lt_n⟩
      exact pseudoperfect_of_excess_subset ha ht_pdiv (by rwa [← sigma_one_apply])
    · right
      simpa using hsp
  | [], _ + 1, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _ => by simp [dfs4] at hchk
  | q :: rest, r + 1, lo, prod, den, chosen, rem, hchk, hsuf, hrem_pw, hrem_pr, hch_pw, hch_pr,
      hch_lt, hprod, hden, hch_len, hrem_len, hn_eq => by
    simp only [dfs4] at hchk
    have hlen_ge : ¬ (q :: rest).length < r + 1 + 8 := by
      intro hlt; rw [if_pos hlt] at hchk; simp at hchk
    rw [if_neg hlen_ge] at hchk
    simp only [listProdDen_eq] at hchk
    have hlim_not : ¬ 125 * prod * ((q :: rest).take (r + 1 + 8)).prod ≥ LIMIT := by
      intro hcut
      exact dfs4_lim_contra hn_lim hk hsuf hrem_pw hrem_pr hch_pr hprod (by omega) hn_eq
        (by simpa [hrem_len] using hcut)
    rw [if_neg hlim_not] at hchk
    have hab_not : ¬ 5 * prod * ((q :: rest).take (r + 1 + 8)).prod ≤
        2 * 4 * den * (((q :: rest).take (r + 1 + 8)).map (· - 1)).prod := by
      intro hcut
      exact dfs4_ab_contra ha hk hsuf hrem_pw hrem_pr hch_pw hch_pr hch_lt hprod hden
        (by omega) hn_eq (by simpa [hrem_len] using hcut)
    rw [if_neg hab_not] at hchk
    obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hchk
    cases rem with
    | nil => simp at hrem_len
    | cons h rem' =>
      obtain ⟨hh_lt, hrem'_pw⟩ := List.pairwise_cons.mp hrem_pw
      obtain ⟨hhp, hho, hhlo, hhf⟩ := hrem_pr h (by simp)
      have hq_le_h : q ≤ h := by
        by_cases h359 : h ≤ 359
        · have hmem := hsuf.2.2.2 h hhp hho hhlo h359
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsuf.2.1).1 h hrest).le
        · have := (hsuf.2.2.1 q (by simp)).2; omega
      by_cases heq : h = q
      · subst heq
        have hch_pw' : (h :: chosen).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun c hc => hch_lt c hc h (by simp), hch_pw⟩
        have hch_pr' : ∀ p ∈ h :: chosen, p.Prime ∧ 7 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hhp, le_trans hsuf.1 hhlo, hhf⟩
          · exact hch_pr p hp
        have hch_lt' : ∀ c ∈ h :: chosen, ∀ x ∈ rem', c < x := by
          intro c hc x hx
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hh_lt x hx
          · exact hch_lt c hc x (by simp [hx])
        have hrem'_pr : ∀ p ∈ rem', p.Prime ∧ Odd p ∧ h + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
          exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        have hn_eq' : n = 5 ^ k * (((h :: chosen).reverse ++ rem').map (fun p => p ^ f p)).prod := by
          simpa [List.reverse_cons, List.append_assoc] using hn_eq
        have hres := dfs4_sound hn_lim ha hk hE_lt hE_mod htake (suffixComplete_cons hsuf)
          hrem'_pw hrem'_pr hch_pw' hch_pr' hch_lt' (by simp [hprod, mul_comm])
          (by simp [hden, mul_comm]) (by simp; omega) (by simp at hrem_len; omega) hn_eq'
        simpa [List.reverse_cons, List.append_assoc] using hres
      · have hq_lt_h : q + 1 ≤ h := by omega
        have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hhp, hho, hq_lt_h, hhf⟩
          · obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
            exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        exact dfs4_sound hn_lim ha hk hE_lt hE_mod hskip (suffixComplete_cons hsuf)
          hrem_pw hrem_pr' hch_pw hch_pr hch_lt hprod hden hch_len hrem_len hn_eq

lemma dfsSmallEExp_sound {E v5E q remMin w s v5s m : ℕ} {chosenP : List ℕ}
    {recurse : ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ {expFuel k qe sp : ℕ},
      dfsSmallEExp E v5E q remMin w s v5s chosenP recurse qe sp expFuel = true →
      q.Prime → 1 ≤ k → k ≤ m →
      qe = q ^ k → sp = sigma 1 (q ^ k) →
      w * q ^ m * remMin < LIMIT →
      v5s + count5 5 (sigma 1 (q ^ m)) ≤ v5E →
      (∀ r ∈ chosenP, r ≠ 5 → E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ m)) →
      s * sigma 1 (q ^ m) < 2 * (w * q ^ m) →
      (recurse (w * q ^ m) (s * sigma 1 (q ^ m)) (v5s + count5 5 (sigma 1 (q ^ m)))
        (sigma 1 (q ^ m)) = true → False) →
      False
  | 0, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _ => by simp [dfsSmallEExp] at hchk
  | expFuel + 1, k, qe, sp, hchk, hq, hk1, hkm, hqe, hsp, hlim, hv5, hforb, hdef, hrec => by
    simp only [dfsSmallEExp] at hchk
    have hqe_le : qe ≤ q ^ m := by rw [hqe]; exact Nat.pow_le_pow_right hq.pos hkm
    have hlim_cur : w * qe * remMin < LIMIT := by
      have : w * qe * remMin ≤ w * q ^ m * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left w hqe_le)
      omega
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hqe, hsp] at hokCur
      have h1 : ¬ v5s + count5 5 (sigma 1 (q ^ k)) > v5E := by omega
      have h2 : (chosenP.any (fun r => r != 5 && E % r != 0 && sigma 1 (q ^ k) % r == 0)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        obtain ⟨r, hr, hcond⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        exact hforb r hr hcond.1.1 hcond.1.2 (Nat.dvd_of_mod_eq_zero hcond.2)
      rw [if_neg h1, h2] at hokCur
      simp only [Bool.false_eq_true, ite_false] at hokCur
      rw [if_neg (by linarith)] at hokCur
      exact hrec hokCur
    · have hklt : k + 1 ≤ m := by omega
      have hqe' : qe * q = q ^ (k + 1) := by rw [hqe, pow_succ]
      have hsp' : sp * q + 1 = sigma 1 (q ^ (k + 1)) := by rw [hsp, ← sigma_prime_pow_succ hq]
      exact dfsSmallEExp_sound hnext hq (by omega) hklt hqe' hsp' hlim hv5 hforb hdef hrec

lemma dfsSmallE_sound {n E v5E : ℕ} {forb : List ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hE_pos : 0 < E) (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hv5_bound : ¬ 5 ^ (v5E + 1) ∣ sigma 1 n) :
    ∀ {ps : List ℕ} {left lo w v5s : ℕ} {chosenP chosenS rem : List ℕ},
      dfsSmallE E v5E forb ps left w (sigma 1 w) v5s chosenP chosenS = true →
      SuffixComplete lo ps →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      rem.length = left →
      0 < w →
      (∀ p ∈ rem, ¬ p ∣ w) →
      (∀ r ∈ chosenP, r ∣ w) →
      (∀ sg ∈ chosenS, sg ∣ sigma 1 w) →
      5 ^ v5s ∣ sigma 1 w →
      n = w * (rem.map (fun p => p ^ f p)).prod →
      False
  | _, 0, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _ => by simp [dfsSmallE] at hchk
  | [], _ + 1, _, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _ => by simp [dfsSmallE] at hchk
  | pmin :: ps', 1, lo, w, v5s, chosenP, chosenS, rem, hchk, hsuf, hrem_pw, hrem_pr, hrem_len,
      hw_pos, hrem_nd, _, _, _, hn_eq => by
    cases rem with
    | nil => simp at hrem_len
    | cons q rest =>
      cases rest with
      | cons _ _ => simp at hrem_len
      | nil =>
        simp only [List.map_singleton, List.prod_singleton] at hn_eq
        obtain ⟨hq, hqo, hqlo, hqf⟩ := hrem_pr q (by simp)
        have hqw : ¬ q ∣ w := hrem_nd q (by simp)
        have hw_pdiv : w ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right w _, ?_⟩
          rw [hn_eq]
          have h1 : 1 < q ^ f q := one_lt_pow₀ hq.one_lt (by omega)
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h1 hw_pos
        have hw_def : sigma 1 w < 2 * w := by
          have hd := hprim w hw_pdiv
          unfold Nat.Deficient at hd
          rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        have hpmin_le_q : pmin ≤ q := by
          by_cases h359 : q ≤ 359
          · have hmem := hsuf.2.2.2 q hq hqo hqlo h359
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
          · have := (hsuf.2.2.1 pmin (by simp)).2; omega
        have hpmin_ge7 : 7 ≤ pmin := le_trans hsuf.1 (hsuf.2.2.1 pmin (by simp)).1
        have hw_pmin_lt : w * pmin < LIMIT := by
          have h1 : pmin ≤ q ^ f q := le_trans hpmin_le_q (Nat.le_self_pow (by omega) q)
          have h2 : w * pmin ≤ n := hn_eq ▸ Nat.mul_le_mul_left w h1
          omega
        have hab_pmin : 2 * w * (pmin - 1) < sigma 1 w * pmin := by
          have hab1 := abundancy_bound_split ha hw_pos hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.2.2⟩) hrem_nd (by simp)
            (by simpa using hn_eq)
          simp only [List.map_singleton, List.prod_singleton] at hab1
          have hstep : q * (pmin - 1) ≤ (q - 1) * pmin := by
            zify [show 1 ≤ pmin by omega, show 1 ≤ q by omega]
            nlinarith
          have h1 : 2 * w * (pmin - 1) * q < sigma 1 w * pmin * q := by
            calc 2 * w * (pmin - 1) * q = 2 * w * (q * (pmin - 1)) := by ring
              _ ≤ 2 * w * ((q - 1) * pmin) := Nat.mul_le_mul_left (2 * w) hstep
              _ = (2 * w * (q - 1)) * pmin := by ring
              _ < (sigma 1 w * q) * pmin := Nat.mul_lt_mul_of_pos_right hab1 (by omega)
              _ = sigma 1 w * pmin * q := by ring
          exact (Nat.mul_lt_mul_right hq.pos).mp h1
        simp only [dfsSmallE] at hchk
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hchk
        have hlim2 : ¬ w * pmin * pmin < LIMIT := by
          intro hlt; rw [if_pos hlt] at hchk; simp at hchk
        rw [if_neg hlim2] at hchk
        have he1 : f q = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ f q := by omega
          have hq2 : pmin * pmin ≤ q ^ f q := by
            calc pmin * pmin ≤ q * q := Nat.mul_le_mul hpmin_le_q hpmin_le_q
              _ = q ^ 2 := (sq q).symm
              _ ≤ q ^ f q := Nat.pow_le_pow_right hq.pos hge2
          have : w * pmin * pmin ≤ n := by
            rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hq2
          omega
        have hcop : Nat.Coprime w (q ^ 1) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right 1
        have hsn : sigma 1 n = sigma 1 w * (q + 1) := by
          rw [hn_eq, he1, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime_pow_one hq]
        rw [hsn, hn_eq, he1, pow_one] at hsig_n
        set D := 2 * w - sigma 1 w
        have hD_pos : 0 < D := by omega
        have hDq_eq : D * q + E = sigma 1 w := by
          dsimp only [D]; zify [hw_def.le] at hsig_n ⊢; nlinarith
        have hsE : E < sigma 1 w := by nlinarith
        have hmod : (sigma 1 w - E) % D = 0 := by
          have : sigma 1 w - E = q * D := by rw [mul_comm]; omega
          rw [this, Nat.mul_mod_left]
        have hdiv : (sigma 1 w - E) / D = q := by
          have : sigma 1 w - E = q * D := by rw [mul_comm]; omega
          rw [this, Nat.mul_div_cancel _ hD_pos]
        have hwq : w * q < LIMIT := by rw [hn_eq, he1, pow_one] at hn_lim; exact hn_lim
        have hcond : (decide (sigma 1 w > E) && ((sigma 1 w - E) % D == 0)) = true := by
          simp [hsE, hmod]
        rw [if_pos hcond] at hchk
        simp [hdiv, hpmin_le_q, hwq] at hchk
  | q :: rest, left + 2, lo, w, v5s, chosenP, chosenS, rem, hchk, hsuf, hrem_pw, hrem_pr, hrem_len,
      hw_pos, hrem_nd, hchP, hchS, hv5w, hn_eq => by
    simp only [dfsSmallE] at hchk
    have hlen_ge : ¬ (q :: rest).length < left + 2 := by
      intro hlt; rw [if_pos hlt] at hchk; simp at hchk
    rw [if_neg hlen_ge] at hchk
    simp only [listProdDen_eq] at hchk
    have hlim_not : ¬ w * ((q :: rest).take (left + 2)).prod ≥ LIMIT := by
      intro hlim_cut
      have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
        (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
      rw [hrem_len] at hf2
      have hmp_le := prod_le_of_forall2 hf2
      have hrem_le : rem.prod ≤ (rem.map (fun p => p ^ f p)).prod :=
        list_prod_le_pow_prod (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩)
      have htot : w * ((q :: rest).take (left + 2)).prod ≤ n := by
        rw [hn_eq]; exact Nat.mul_le_mul_left w (le_trans hmp_le hrem_le)
      omega
    rw [if_neg hlim_not] at hchk
    have hab_not : ¬ sigma 1 w * ((q :: rest).take (left + 2)).prod ≤
        2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod := by
      intro hab_cut
      have hrem_ne : rem ≠ [] := by intro h; rw [h] at hrem_len; simp at hrem_len
      have hab := abundancy_bound_split ha hw_pos hrem_pw
        (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.2.2⟩) hrem_nd hrem_ne hn_eq
      have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
        (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
      rw [hrem_len] at hf2
      have hcross := cross_le_of_forall2 hf2 (fun b hb => by
        have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
        have := hsuf.1; omega)
      have hmd_pos : 0 < (((q :: rest).take (left + 2)).map (· - 1)).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
        have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
        have := hsuf.1; omega
      have hrem_den_pos : 0 < (rem.map (· - 1)).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have := (hrem_pr r hr).1.two_le; omega
      have h1 : 2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod * (rem.map (· - 1)).prod <
          sigma 1 w * ((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod := by
        calc 2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod * (rem.map (· - 1)).prod
            = (2 * w * (rem.map (· - 1)).prod) * (((q :: rest).take (left + 2)).map (· - 1)).prod := by ring
          _ < (sigma 1 w * rem.prod) * (((q :: rest).take (left + 2)).map (· - 1)).prod :=
              Nat.mul_lt_mul_of_pos_right hab hmd_pos
          _ = sigma 1 w * (rem.prod * (((q :: rest).take (left + 2)).map (· - 1)).prod) := by ring
          _ ≤ sigma 1 w * (((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod) :=
              Nat.mul_le_mul_left _ hcross
          _ = sigma 1 w * ((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod := by ring
      have h2 := (Nat.mul_lt_mul_right hrem_den_pos).mp h1
      omega
    rw [if_neg hab_not] at hchk
    obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hchk
    cases rem with
    | nil => simp at hrem_len
    | cons h rem' =>
      obtain ⟨hh_lt, hrem'_pw⟩ := List.pairwise_cons.mp hrem_pw
      obtain ⟨hhp, hho, hhlo, hhf⟩ := hrem_pr h (by simp)
      have hq_le_h : q ≤ h := by
        by_cases h359 : h ≤ 359
        · have hmem := hsuf.2.2.2 h hhp hho hhlo h359
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsuf.2.1).1 h hrest).le
        · have := (hsuf.2.2.1 q (by simp)).2; omega
      by_cases heq : h = q
      · subst heq
        have hqn : h ∣ n := by
          rw [hn_eq, List.map_cons, List.prod_cons]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self h (by omega)) _) _
        have hcop_w_tail : Nat.Coprime w (h ^ f h * (rem'.map (fun p => p ^ f p)).prod) := by
          apply Nat.Coprime.mul_right
          · exact ((hhp.coprime_iff_not_dvd.mpr (hrem_nd h (by simp))).symm).pow_right _
          · apply coprime_list_prod_right
            intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact (((hrem_pr r (by simp [hr])).1.coprime_iff_not_dvd.mpr
              (hrem_nd r (by simp [hr]))).symm).pow_right _
        have hsw_dvd_sn : sigma 1 w ∣ sigma 1 n := by
          rw [hn_eq, List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop_w_tail]
          exact dvd_mul_right _ _
        have hnot_forb : forb.contains h = false := by
          rw [Bool.eq_false_iff]; intro hm
          exact hforb_n h (List.contains_iff_mem.mp hm) hqn
        have hnot_chS : (E % h != 0 && chosenS.any (fun sg => sg % h == 0)) = false := by
          rw [Bool.eq_false_iff]; intro hc
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hc
          obtain ⟨hEh, sg, hsg, hmod⟩ := hc
          have hsg_dvd_sn : sg ∣ sigma 1 n := (hchS sg hsg).trans hsw_dvd_sn
          have hh_dvd_sn : h ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod).trans hsg_dvd_sn
          rw [hsig_n] at hh_dvd_sn
          have hh_dvd_E : h ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp hh_dvd_sn
          exact hEh (Nat.mod_eq_zero_of_dvd hh_dvd_E)
        rw [hnot_forb, hnot_chS] at htake
        simp only [Bool.or_self, Bool.false_eq_true, ite_false] at htake
        have hrem'_pr : ∀ p ∈ rem', p.Prime ∧ Odd p ∧ h + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
          exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        have hremMin_le : (listProdDen (rest.take (left + 1))).1 ≤
            (rem'.map (fun p => p ^ f p)).prod := by
          rw [listProdDen_eq]
          have hf2 := forall2_take_of_suffixComplete (suffixComplete_cons hsuf) hrem'_pw
            (fun p hp => ⟨(hrem'_pr p hp).1, (hrem'_pr p hp).2.1, (hrem'_pr p hp).2.2.1⟩)
            (by simp at hlen_ge hrem_len; omega)
          rw [show rem'.length = left + 1 by simp at hrem_len; omega] at hf2
          exact le_trans (prod_le_of_forall2 hf2)
            (list_prod_le_pow_prod (fun x hx => ⟨(hrem'_pr x hx).1.pos, (hrem'_pr x hx).2.2.2⟩))
        have hlim_exp : w * h ^ f h * (listProdDen (rest.take (left + 1))).1 < LIMIT := by
          have : w * h ^ f h * (listProdDen (rest.take (left + 1))).1 ≤ n := by
            rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]
            exact Nat.mul_le_mul_left _ hremMin_le
          omega
        set nw := w * h ^ f h
        have hcop_wh : Nat.Coprime w (h ^ f h) :=
          ((hhp.coprime_iff_not_dvd.mpr (hrem_nd h (by simp))).symm).pow_right _
        have hsig_nw : sigma 1 nw = sigma 1 w * sigma 1 (h ^ f h) :=
          isMultiplicative_sigma.map_mul_of_coprime hcop_wh
        have hcop_nw_rem' : Nat.Coprime nw (rem'.map (fun p => p ^ f p)).prod := by
          apply coprime_list_prod_right
          intro x hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          have hrp := (hrem'_pr r hr).1
          apply Nat.Coprime.pow_right
          apply Nat.Coprime.mul_left
          · exact (hrp.coprime_iff_not_dvd.mpr (hrem_nd r (by simp [hr]))).symm
          · exact ((Nat.coprime_primes hhp hrp).mpr (Nat.ne_of_lt (hh_lt r hr))).pow_left _
        have hsn_nw : sigma 1 n = sigma 1 nw * sigma 1 (rem'.map (fun p => p ^ f p)).prod := by
          have hn_split : n = nw * (rem'.map (fun p => p ^ f p)).prod := by
            rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc]
          rw [hn_split, isMultiplicative_sigma.map_mul_of_coprime hcop_nw_rem']
        have hv5_nw : 5 ^ (v5s + count5 5 (sigma 1 (h ^ f h))) ∣ sigma 1 nw := by
          rw [pow_add, hsig_nw]
          exact mul_dvd_mul hv5w (count5_dvd 5 _)
        have hv5_le : v5s + count5 5 (sigma 1 (h ^ f h)) ≤ v5E := by
          by_contra hgt
          have hge : v5E + 1 ≤ v5s + count5 5 (sigma 1 (h ^ f h)) := by omega
          have hdvd : 5 ^ (v5E + 1) ∣ sigma 1 n :=
            ((pow_dvd_pow 5 hge).trans hv5_nw).trans (hsn_nw ▸ dvd_mul_right _ _)
          exact hv5_bound hdvd
        have hforb_exp : ∀ r ∈ chosenP, r ≠ 5 → E % r ≠ 0 → ¬ r ∣ sigma 1 (h ^ f h) := by
          intro r hr _ hEr hdvd
          have hrn : r ∣ n := (hchP r hr).trans (hn_eq ▸ dvd_mul_right w _)
          have hrsn : r ∣ sigma 1 n :=
            (hdvd.trans (hsig_nw ▸ dvd_mul_left _ _)).trans (hsn_nw ▸ dvd_mul_right _ _)
          rw [hsig_n] at hrsn
          exact hEr (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hrn 2)).mp hrsn))
        have hnw_pdiv : nw ∈ n.properDivisors := by
          have hn_split : n = nw * (rem'.map (fun p => p ^ f p)).prod := by
            rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc]
          have hrem'_gt1 : 1 < (rem'.map (fun p => p ^ f p)).prod := by
            cases rem' with
            | nil => simp at hrem_len
            | cons r rs =>
              simp only [List.map_cons, List.prod_cons]
              have ⟨hrp, _, _, hrf⟩ := hrem'_pr r (by simp)
              have h1 : 1 < r ^ f r := one_lt_pow₀ hrp.one_lt (by omega)
              have h2 : 1 ≤ (rs.map (fun p => p ^ f p)).prod :=
                Nat.one_le_of_lt (List.prod_pos (fun x hx => by
                  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                  exact pow_pos (hrem'_pr y (by simp [hy])).1.pos _))
              exact lt_of_lt_of_le (by simpa using h1) (Nat.mul_le_mul_left _ h2)
          refine Nat.mem_properDivisors.mpr ⟨hn_split ▸ dvd_mul_right nw _, ?_⟩
          rw [hn_split]
          simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem'_gt1
            (Nat.mul_pos hw_pos (pow_pos hhp.pos _))
        have hnw_def : sigma 1 w * sigma 1 (h ^ f h) < 2 * nw := by
          rw [← hsig_nw]
          have hd := hprim nw hnw_pdiv
          unfold Nat.Deficient at hd
          rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        apply dfsSmallEExp_sound htake hhp le_rfl hhf (pow_one h).symm
          (sigma_one_prime_pow_one hhp).symm (by simpa [listProdDen_eq] using hlim_exp) hv5_le hforb_exp hnw_def
        intro hrec
        rw [← hsig_nw] at hrec
        have hrem'_nd : ∀ p ∈ rem', ¬ p ∣ nw := by
          intro p hp hdiv
          have hpp := (hrem'_pr p hp).1
          rcases hpp.dvd_mul.mp hdiv with h1 | h2
          · exact hrem_nd p (by simp [hp]) h1
          · have hph := (Nat.prime_dvd_prime_iff_eq hpp hhp).mp (hpp.dvd_of_dvd_pow h2)
            have := hh_lt p hp; omega
        have hchP' : ∀ r ∈ h :: chosenP, r ∣ nw := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) w
          · exact dvd_mul_of_dvd_left (hchP r hr) _
        have hchS' : ∀ sg ∈ sigma 1 (h ^ f h) :: chosenS, sg ∣ sigma 1 nw := by
          intro sg hsg
          rcases List.mem_cons.mp hsg with rfl | hsg
          · exact hsig_nw ▸ dvd_mul_left _ _
          · exact (hchS sg hsg).trans (hsig_nw ▸ dvd_mul_right _ _)
        exact dfsSmallE_sound hn_lim ha hprim hsig_n hE_pos hforb_n hv5_bound
          hrec (suffixComplete_cons hsuf) hrem'_pw hrem'_pr (by simp at hrem_len; omega)
          (Nat.mul_pos hw_pos (pow_pos hhp.pos _)) hrem'_nd hchP' hchS' hv5_nw
          (by rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc])
      · have hq_lt_h : q + 1 ≤ h := by omega
        have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hhp, hho, hq_lt_h, hhf⟩
          · obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
            exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        exact dfsSmallE_sound hn_lim ha hprim hsig_n hE_pos hforb_n hv5_bound
          hskip (suffixComplete_cons hsuf) hrem_pw hrem_pr' hrem_len
          hw_pos hrem_nd hchP hchS hv5w hn_eq

lemma checkSmallE_sound {n k E : ℕ} {forb tail : List ℕ}
    (hchk : checkSmallE E forb = true)
    (hE_pos : 0 < E) (hE_125 : E < 125)
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hk_lo : 3 ≤ k) (hk_hi : k ≤ 6)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 12)
    (hn_eq : n = 5 ^ k * (tail.map (fun p => p ^ n.factorization p)).prod) :
    False := by
  have h125_dvd : 125 ∣ n := by
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 5 hk_lo) _
  have hv5_le2 := count5_le_two hE_pos hE_125
  have hv5_bound : ¬ 5 ^ (count5 5 E + 1) ∣ sigma 1 n := by
    intro hdvd
    rw [hsig_n] at hdvd
    have hpow_dvd_125 : 5 ^ (count5 5 E + 1) ∣ 125 := by
      change 5 ^ (count5 5 E + 1) ∣ 5 ^ 3
      exact pow_dvd_pow 5 (by omega)
    have hpow_dvd_2n : 5 ^ (count5 5 E + 1) ∣ 2 * n :=
      dvd_mul_of_dvd_right (hpow_dvd_125.trans h125_dvd) 2
    exact not_pow5_dvd_of_count5 5 E hE_pos (by omega) ((Nat.dvd_add_right hpow_dvd_2n).mp hdvd)
  have hnd5 : ∀ p ∈ tail, ¬ p ∣ 5 ^ k := by
    intro p hp hdiv
    have h5 : Nat.Prime 5 := by decide
    have hp' := (htail_pr p hp).1
    have hp5 := (Nat.prime_dvd_prime_iff_eq hp' h5).mp (hp'.dvd_of_dvd_pow hdiv)
    have := (htail_pr p hp).2.2.1; omega
  simp only [checkSmallE, List.all_eq_true] at hchk
  have h5p : Nat.Prime 5 := by decide
  have hs5_0 : sigma 1 (5 ^ 0) = 1 := by simp
  have hs5_1 : sigma 1 (5 ^ 1) = 6 := by rw [sigma_prime_pow_succ h5p 0, hs5_0]
  have hs5_2 : sigma 1 (5 ^ 2) = 31 := by rw [sigma_prime_pow_succ h5p 1, hs5_1]
  have hs5_3 : sigma 1 (5 ^ 3) = 156 := by rw [sigma_prime_pow_succ h5p 2, hs5_2]
  have hs5_4 : sigma 1 (5 ^ 4) = 781 := by rw [sigma_prime_pow_succ h5p 3, hs5_3]
  have hs5_5 : sigma 1 (5 ^ 5) = 3906 := by rw [sigma_prime_pow_succ h5p 4, hs5_4]
  have hs5_6 : sigma 1 (5 ^ 6) = 19531 := by rw [sigma_prime_pow_succ h5p 5, hs5_5]
  have hstep : ∀ {w s : ℕ}, w = 5 ^ k → s = sigma 1 (5 ^ k) →
      dfsSmallE E (count5 5 E) forb smallPrimes 12 w s 0 [5] [s] = true → False := by
    intro w s hw hs h
    subst hw hs
    exact dfsSmallE_sound hn_lim ha hprim hsig_n hE_pos hforb_n hv5_bound h
      suffixComplete_smallPrimes htail_pw htail_pr htail_len (pow_pos (by decide) _) hnd5
      (by intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact dvd_pow_self 5 (by omega))
      (by intro sg hsg; simp only [List.mem_singleton] at hsg; subst hsg; exact dvd_rfl)
      (one_dvd _) hn_eq
  interval_cases k
  · exact hstep rfl hs5_3.symm (hchk (125, 156) (by simp))
  · exact hstep rfl hs5_4.symm (hchk (625, 781) (by simp))
  · exact hstep rfl hs5_5.symm (hchk (3125, 3906) (by simp))
  · exact hstep rfl hs5_6.symm (hchk (15625, 19531) (by simp))

/- Section 5: Structural bounds on n, large excess, and main theorem -/

lemma suffixComplete_drop {lo : ℕ} {ps : List ℕ} (hs : SuffixComplete lo ps) :
    ∀ k (h : k < ps.length), SuffixComplete (ps[k]) (ps.drop k)
  | 0, h => by
    cases ps with
    | nil => simp at h
    | cons a as =>
      simp only [List.drop_zero, List.getElem_cons_zero]
      refine ⟨le_trans hs.1 (hs.2.2.1 a (by simp)).1, hs.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨le_rfl, (hs.2.2.1 x (by simp)).2⟩
        · exact ⟨((List.pairwise_cons.mp hs.2.1).1 x hmem).le, (hs.2.2.1 x (by simp [hmem])).2⟩
      · intro q hqp hqo hlo hhi
        exact hs.2.2.2 q hqp hqo (le_trans (hs.2.2.1 a (by simp)).1 hlo) hhi
  | k + 1, h => by
    cases ps with
    | nil => simp at h
    | cons a as =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact suffixComplete_drop (suffixComplete_cons hs) k (by simp at h; omega)

lemma sublist_getElem_le :
    ∀ {l1 l2 : List ℕ}, l1.Sublist l2 → l2.Pairwise (· < ·) →
      ∀ i (hi : i < l1.length),
        ∃ j, ∃ (hj : j < l2.length), j ≤ i + (l2.length - l1.length) ∧ l1[i] = l2[j]
  | [], _, _, _, i, hi => by simp at hi
  | a :: as, b :: bs, .cons _ hsub, hpw, i, hi => by
    obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hsub (List.pairwise_cons.mp hpw).2 i hi
    have hlen : (a :: as).length ≤ bs.length := hsub.length_le
    refine ⟨j + 1, by simp; omega, by simp at hlen hle ⊢; omega, by simpa using heq⟩
  | a :: as, _ :: bs, .cons_cons _ hsub, hpw, 0, _ =>
    ⟨0, by simp, by simp, rfl⟩
  | a :: as, _ :: bs, .cons_cons _ hsub, hpw, i + 1, hi => by
    obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hsub (List.pairwise_cons.mp hpw).2 i (by simp at hi; omega)
    refine ⟨j + 1, by simp; omega, by simp; omega, by simpa using heq⟩

lemma pairwise_lt_getElem_le {l : List ℕ} (hpw : l.Pairwise (· < ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw i j (by omega) hj hlt).le

lemma filter_length_add_not (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : p a <;> simp [h] <;> omega

lemma prod_erase_mul {p : ℕ} {l : List ℕ} (h : p ∈ l) : p * (l.erase p).prod = l.prod := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    by_cases heq : a = p
    · subst heq; simp [List.erase_cons_head]
    · have hne : ¬ (a == p) = true := by simp [heq]
      simp only [List.erase_cons_tail hne, List.prod_cons]
      have hmem : p ∈ as := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact (heq rfl).elim
        · exact hmem
      rw [← ih hmem]; ring

lemma not_dvd_of_lt_take4 {n : ℕ} {tail : List ℕ} {r : ℕ}
    (hn0 : n ≠ 0) (hr_prime : r.Prime) (hr7 : 7 ≤ r)
    (hsort : n.primeFactors.sort (· ≤ ·) = 5 :: tail)
    (htail_pw : tail.Pairwise (· < ·))
    (hnot : (tail.take 4).reverse.contains r = false)
    (hlt : r < (tail.take 4).reverse.headD 0) :
    ¬ r ∣ n := by
  intro hrn
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hrn, hn0⟩
  have hr_sort : r ∈ 5 :: tail := by rw [← hsort, Finset.mem_sort]; exact hr_pf
  have hr_tail : r ∈ tail := by
    rcases List.mem_cons.mp hr_sort with rfl | h
    · omega
    · exact h
  have hsplit : tail.take 4 ++ tail.drop 4 = tail := List.take_append_drop 4 tail
  rw [← hsplit] at hr_tail
  rcases List.mem_append.mp hr_tail with h1 | h2
  · have hm : (tail.take 4).reverse.contains r = true :=
      List.contains_iff_mem.mpr (List.mem_reverse.mpr h1)
    rw [hm] at hnot; simp at hnot
  · cases htk : tail.take 4 with
    | nil => simp [htk] at hlt
    | cons a as =>
      have hlast_mem : (a :: as).reverse.headD 0 ∈ tail.take 4 := by
        rw [htk]
        cases hrev : (a :: as).reverse with
        | nil => have := congrArg List.length hrev; simp at this
        | cons x xs =>
          simp only [List.headD_cons]
          exact List.mem_reverse.mp (by rw [hrev]; simp)
      have hpw_app := List.pairwise_append.mp (hsplit ▸ htail_pw)
      have hlt2 := hpw_app.2.2 _ hlast_mem r h2
      rw [htk] at hlt
      omega

theorem main_proof :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 13 → 3 ≤ n.factorization 5 → n.Pseudoperfect := by
  intro n hn_lim ho ha hprim h3nd hcard hk
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set k := n.factorization 5
  have h5_prime : Nat.Prime 5 := by decide
  have h5_pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h5_prime, (Nat.Prime.dvd_iff_one_le_factorization h5_prime hn0).mpr (by omega), hn0⟩
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 13 := by rw [Finset.length_sort]; exact hcard
  have hps_nd : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hps_pw : ps.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hps_nd).imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
  have hps_mem : ∀ x, x ∈ ps ↔ x ∈ n.primeFactors := fun x => Finset.mem_sort _
  have hps_ge5 : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpf := (hps_mem p).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpdvd := Nat.dvd_of_mem_primeFactors hpf
    have hodd : Odd p := by
      rw [Nat.odd_iff]
      by_contra h2
      have hp2 : p = 2 := by have := hpr.eq_two_or_odd; omega
      subst hp2
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdvd)
    have hne3 : p ≠ 3 := by rintro rfl; exact h3nd hpdvd
    have hge5 : 5 ≤ p := by
      have := hpr.two_le; obtain ⟨m, hm⟩ := hodd; omega
    have hf : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    exact ⟨hpr, hodd, hge5, hf⟩
  -- ps starts with 5
  have hps_cons : ∃ tail, ps = 5 :: tail := by
    cases hps_eq : ps with
    | nil => simp [hps_eq] at hps_len
    | cons a tail =>
      have ha5 : 5 ≤ a := (hps_ge5 a (by rw [hps_eq]; simp)).2.2.1
      have h5in : 5 ∈ a :: tail := by rw [← hps_eq]; exact (hps_mem 5).mpr h5_pf
      rcases List.mem_cons.mp h5in with rfl | hmem
      · exact ⟨tail, rfl⟩
      · have hpw' := hps_eq ▸ hps_pw
        have := (List.pairwise_cons.mp hpw').1 5 hmem
        omega
  obtain ⟨tail, hps_eq⟩ := hps_cons
  have htail_len : tail.length = 12 := by rw [hps_eq] at hps_len; simp at hps_len; exact hps_len
  have htail_pw : tail.Pairwise (· < ·) := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).2
  have h5_lt_tail : ∀ p ∈ tail, 5 < p := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).1
  have htail_nd : tail.Nodup := htail_pw.imp Nat.ne_of_lt
  have htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hps_ge5 p (by rw [hps_eq]; simp [hp])
    have h5p := h5_lt_tail p hp
    obtain ⟨m, hm⟩ := h2
    exact ⟨h1, ⟨m, hm⟩, by omega, h4⟩
  have hpf_eq : n.primeFactors = (5 :: tail).toFinset := by
    ext x; rw [← hps_mem, hps_eq, List.mem_toFinset]
  have hn_eq : n = 5 ^ k * (tail.map (fun p => p ^ n.factorization p)).prod := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      ← prod_map_eq_finset_prod_of_nodup (hps_eq ▸ hps_nd), List.map_cons, List.prod_cons] at hprod
    exact hprod.symm
  -- Extra factor and basic structural bounds
  have hpow_split : (tail.map (fun p => p ^ n.factorization p)).prod =
      tail.prod * (tail.map (fun p => p ^ (n.factorization p - 1))).prod := by
    have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ n.factorization p) →
        (l.map (fun p => p ^ n.factorization p)).prod =
          l.prod * (l.map (fun p => p ^ (n.factorization p - 1))).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        have ha := hl a (by simp)
        have hpow : a ^ n.factorization a = a * a ^ (n.factorization a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha]
        rw [hpow, ih (fun x hx => hl x (by simp [hx]))]
        ring
    exact haux tail (fun p hp => (htail_pr p hp).2.2.2)
  set extra := 5 ^ (k - 3) * (tail.map (fun p => p ^ (n.factorization p - 1))).prod
  have hn_extra : n = 125 * tail.prod * extra := by
    have h5k : 5 ^ k = 125 * 5 ^ (k - 3) := by
      change 5 ^ k = 5 ^ 3 * 5 ^ (k - 3)
      rw [← pow_add, Nat.add_sub_of_le hk]
    rw [hn_eq, h5k, hpow_split]
    ring
  have hf2_12 := forall2_take_of_suffixComplete suffixComplete_smallPrimes htail_pw
    (fun p hp => ⟨(htail_pr p hp).1, (htail_pr p hp).2.1, (htail_pr p hp).2.2.1⟩) (by rw [htail_len]; decide)
  rw [htail_len] at hf2_12
  have htail_prod_ge : 20496326086283047 ≤ tail.prod := by
    have h1 := prod_le_of_forall2 hf2_12
    have h2 : (smallPrimes.take 12).prod = 20496326086283047 := by decide
    omega
  have hextra_le : extra ≤ 390 := by
    have : 125 * 20496326086283047 * extra ≤ n := by
      rw [hn_extra]
      exact Nat.mul_le_mul_right extra (Nat.mul_le_mul_left 125 htail_prod_ge)
    omega
  have hextra_pos : 0 < extra := by
    apply Nat.mul_pos (pow_pos (by decide) _)
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (htail_pr p hp).1.pos _
  have hk_le6 : k ≤ 6 := by
    have h5k_le : 5 ^ (k - 3) ≤ extra := by
      have hpos : 0 < (tail.map (fun p => p ^ (n.factorization p - 1))).prod := by
        apply List.prod_pos
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (htail_pr p hp).1.pos _
      exact Nat.le_mul_of_pos_right _ hpos
    by_contra hk7
    have hge4 : 4 ≤ k - 3 := by omega
    have : 625 ≤ 5 ^ (k - 3) := le_trans (by decide : 625 ≤ 5 ^ 4) (Nat.pow_le_pow_right (by decide) hge4)
    omega
  -- hi = primes in tail with exp >= 2
  set hi := tail.filter (fun p => decide (2 ≤ n.factorization p))
  have hhi_prod_le_extra : hi.prod ≤ extra := by
    have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ p) →
        (l.filter (fun p => decide (2 ≤ n.factorization p))).prod ≤
          (l.map (fun p => p ^ (n.factorization p - 1))).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons, List.prod_cons]
        have ha := hl a (by simp)
        split_ifs with h
        · simp only [decide_eq_true_eq] at h
          simp only [List.prod_cons]
          exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a) (ih (fun x hx => hl x (by simp [hx])))
        · exact le_trans (ih (fun x hx => hl x (by simp [hx])))
            (Nat.le_mul_of_pos_left _ (pow_pos ha _))
    have h1 := haux tail (fun p hp => (htail_pr p hp).1.pos)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  have hhi_le2 : hi.length ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ hi.length := by omega
    have hhi_sub : hi.Sublist tail := List.filter_sublist
    have hhi_pw : hi.Pairwise (· < ·) := htail_pw.sublist hhi_sub
    have hhi_pr : ∀ p ∈ hi, p.Prime ∧ Odd p ∧ 7 ≤ p := fun p hp =>
      let h := htail_pr p (hhi_sub.subset hp); ⟨h.1, h.2.1, h.2.2.1⟩
    have hf2_hi := forall2_take_of_suffixComplete suffixComplete_smallPrimes
      (hhi_pw.sublist (List.take_sublist 3 hi))
      (fun p hp => hhi_pr p (List.mem_of_mem_take hp)) (by simp [hge3]; decide)
    rw [List.length_take, Nat.min_eq_left hge3] at hf2_hi
    have h1 : (smallPrimes.take 3).prod ≤ (hi.take 3).prod := prod_le_of_forall2 hf2_hi
    have h2 : (hi.take 3).prod ≤ hi.prod := by
      have hsplit := List.take_append_drop 3 hi
      nth_rw 2 [← hsplit]
      rw [List.prod_append]
      exact Nat.le_mul_of_pos_right _ (List.prod_pos (fun p hp => (hhi_pr p (List.mem_of_mem_drop hp)).1.pos))
    have h3 : (smallPrimes.take 3).prod = 1001 := by decide
    omega
  -- exp1 = primes in tail with exp = 1
  set exp1 := tail.filter (fun p => n.factorization p == 1)
  have hexp1_eq : exp1 = tail.filter (fun p => !decide (2 ≤ n.factorization p)) := by
    apply List.filter_congr
    intro p hp
    have h1 := (htail_pr p hp).2.2.2
    by_cases h2 : 2 ≤ n.factorization p
    · simp [h2, show n.factorization p ≠ 1 by omega]
    · simp [show n.factorization p = 1 by omega]
  have hexp1_len : 10 ≤ exp1.length := by
    have hsum := filter_length_add_not (fun p => decide (2 ≤ n.factorization p)) tail
    rw [← hexp1_eq] at hsum
    change hi.length + exp1.length = tail.length at hsum
    omega
  -- E = sigma 1 n - 2 * n, prove E % 4 = 2
  set E := sigma 1 n - 2 * n
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE_pos : 0 < E := by omega
  have hsig_n_eq : sigma 1 n = 2 * n + E := by omega
  have h4_dvd_sig : 4 ∣ sigma 1 n := by
    have hexp1_sub : exp1.Sublist tail := List.filter_sublist
    have hexp1_pw : exp1.Pairwise (· < ·) := htail_pw.sublist hexp1_sub
    rcases hexp1_eq2 : exp1 with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [hexp1_eq2] at hexp1_len
    · simp [hexp1_eq2] at hexp1_len
    · have ha_mem : a ∈ exp1 := by rw [hexp1_eq2]; simp
      have hb_mem : b ∈ exp1 := by rw [hexp1_eq2]; simp
      have ha_t : a ∈ tail := hexp1_sub.subset ha_mem
      have hb_t : b ∈ tail := hexp1_sub.subset hb_mem
      have ha_f : n.factorization a = 1 := by
        have := (List.mem_filter.mp ha_mem).2; simpa using this
      have hb_f : n.factorization b = 1 := by
        have := (List.mem_filter.mp hb_mem).2; simpa using this
      have hab_lt : a < b := (List.pairwise_cons.mp (hexp1_eq2 ▸ hexp1_pw)).1 b (by simp)
      have ⟨hap, hao, _, _⟩ := htail_pr a ha_t
      have ⟨hbp, hbo, _, _⟩ := htail_pr b hb_t
      have hcop_ab : Nat.Coprime a b := (Nat.coprime_primes hap hbp).mpr (Nat.ne_of_lt hab_lt)
      have ha_dvd : a ∣ n := Nat.dvd_of_mem_primeFactors ((hps_mem a).mp (by rw [hps_eq]; simp [ha_t]))
      have hb_dvd : b ∣ n := Nat.dvd_of_mem_primeFactors ((hps_mem b).mp (by rw [hps_eq]; simp [hb_t]))
      have hab_dvd : a * b ∣ n := hcop_ab.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
      have hcop_rest : Nat.Coprime (a * b) (n / (a * b)) := by
        apply Nat.Coprime.mul_left
        · apply hap.coprime_iff_not_dvd.mpr
          intro hdiv
          have ha2 : a ^ 2 ∣ n := by
            rw [sq, ← Nat.mul_div_cancel' hab_dvd]
            calc a * a ∣ a * (n / (a * b)) := mul_dvd_mul_left a hdiv
              _ ∣ (a * b) * (n / (a * b)) := mul_dvd_mul_right (dvd_mul_right a b) _
          have := (hap.pow_dvd_iff_le_factorization hn0).mp ha2
          omega
        · apply hbp.coprime_iff_not_dvd.mpr
          intro hdiv
          have hb2 : b ^ 2 ∣ n := by
            rw [sq, ← Nat.mul_div_cancel' hab_dvd]
            calc b * b ∣ b * (n / (a * b)) := mul_dvd_mul_left b hdiv
              _ ∣ (a * b) * (n / (a * b)) := mul_dvd_mul_right (dvd_mul_left b a) _
          have := (hbp.pow_dvd_iff_le_factorization hn0).mp hb2
          omega
      have hsig_dvd : sigma 1 (a * b) ∣ sigma 1 n := by
        conv_rhs => rw [← Nat.mul_div_cancel' hab_dvd]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rest]
        exact dvd_mul_right _ _
      have h2a : 2 ∣ sigma 1 a := by
        rw [← pow_one a, sigma_one_prime_pow_one hap]
        obtain ⟨m, rfl⟩ := hao; exact ⟨m + 1, by omega⟩
      have h2b : 2 ∣ sigma 1 b := by
        rw [← pow_one b, sigma_one_prime_pow_one hbp]
        obtain ⟨m, rfl⟩ := hbo; exact ⟨m + 1, by omega⟩
      have h4ab : 4 ∣ sigma 1 (a * b) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_ab]
        exact mul_dvd_mul h2a h2b
      exact h4ab.trans hsig_dvd
  have hE_mod4 : E % 4 = 2 := by
    obtain ⟨m, hm⟩ := ho
    obtain ⟨t, ht⟩ := h4_dvd_sig
    omega
  -- Case split on E >= 574 vs E < 574
  by_cases hE_big : 574 ≤ E
  · -- LARGE EXCESS CASE (E >= 574)
    -- Bound every p in tail <= 18344
    have hp_le_18344 : ∀ p ∈ tail, p ≤ 18344 := by
      intro p hp
      have her_len : (tail.erase p).length = 11 := by
        rw [List.length_erase_of_mem hp, htail_len]
      have her_sub : (tail.erase p).Sublist tail := List.erase_sublist
      have hf2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
        (htail_pw.sublist her_sub)
        (fun q hq => let h := htail_pr q (her_sub.subset hq); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by rw [her_len]; decide)
      rw [her_len] at hf2
      have h1 : 436092044389001 ≤ (tail.erase p).prod := by
        have := prod_le_of_forall2 hf2
        have heq : (smallPrimes.take 11).prod = 436092044389001 := by decide
        omega
      have h2 : 125 * (p * 436092044389001) ≤ n := by
        rw [hn_extra]
        have hpm := prod_erase_mul hp
        calc 125 * (p * 436092044389001) ≤ 125 * (p * (tail.erase p).prod) :=
              Nat.mul_le_mul_left 125 (Nat.mul_le_mul_left p h1)
          _ = 125 * tail.prod := by rw [hpm]
          _ ≤ 125 * tail.prod * extra := Nat.le_mul_of_pos_right _ hextra_pos
      omega
    -- Bound tail[4] <= 53 and tail[5] <= 83
    have htail4_le : tail[4]'(by omega) ≤ 53 := by
      by_contra hgt
      have h59 : 59 ≤ tail[4]'(by omega) := by
        have ⟨hpr, hodd, _, _⟩ := htail_pr (tail[4]'(by omega)) (List.getElem_mem _)
        have : tail[4]'(by omega) ≠ 55 := by intro h; rw [h] at hpr; revert hpr; decide
        have : tail[4]'(by omega) ≠ 57 := by intro h; rw [h] at hpr; revert hpr; decide
        obtain ⟨m, hm⟩ := hodd; omega
      have hsuf59 : SuffixComplete 59 (smallPrimes.drop 13) := by
        have h := suffixComplete_drop suffixComplete_smallPrimes 13 (by decide)
        simpa [smallPrimes] using h
      have htk4 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
        (htail_pw.sublist (List.take_sublist 4 tail))
        (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by simp [htail_len]; decide)
      rw [List.length_take, htail_len] at htk4
      have hdr4 := forall2_take_of_suffixComplete hsuf59
        (htail_pw.sublist (List.drop_sublist 4 tail))
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_drop] at *
          have h := htail_pr (tail[4 + i]'(by simp at hi; omega)) (List.getElem_mem _)
          have hle := pairwise_lt_getElem_le htail_pw (show 4 ≤ 4 + i by omega) (by simp at hi; omega)
          exact ⟨h.1, h.2.1, le_trans h59 hle⟩)
        (by simp [htail_len]; decide)
      rw [List.length_drop, htail_len] at hdr4
      have h1 := prod_le_of_forall2 htk4
      have h2 := prod_le_of_forall2 hdr4
      have hprod_eq : (tail.take 4).prod * (tail.drop 4).prod = tail.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have h3 : 125 * (smallPrimes.take 4).prod * ((smallPrimes.drop 13).take 8).prod ≥ LIMIT := by decide
      have h4 : 125 * (smallPrimes.take 4).prod * ((smallPrimes.drop 13).take 8).prod ≤ n := by
        rw [hn_extra, ← hprod_eq]
        calc 125 * (smallPrimes.take 4).prod * ((smallPrimes.drop 13).take 8).prod
            ≤ 125 * (tail.take 4).prod * (tail.drop 4).prod :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 125 h1) h2
          _ = 125 * ((tail.take 4).prod * (tail.drop 4).prod) := by ring
          _ ≤ 125 * ((tail.take 4).prod * (tail.drop 4).prod) * extra := Nat.le_mul_of_pos_right _ hextra_pos
      unfold LIMIT at h3; omega
    have htail5_le : tail[5]'(by omega) ≤ 83 := by
      by_contra hgt
      have h89 : 89 ≤ tail[5]'(by omega) := by
        have ⟨hpr, hodd, _, _⟩ := htail_pr (tail[5]'(by omega)) (List.getElem_mem _)
        have : tail[5]'(by omega) ≠ 85 := by intro h; rw [h] at hpr; revert hpr; decide
        have : tail[5]'(by omega) ≠ 87 := by intro h; rw [h] at hpr; revert hpr; decide
        obtain ⟨m, hm⟩ := hodd; omega
      have hsuf89 : SuffixComplete 89 (smallPrimes.drop 20) := by
        have h := suffixComplete_drop suffixComplete_smallPrimes 20 (by decide)
        simpa [smallPrimes] using h
      have htk5 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
        (htail_pw.sublist (List.take_sublist 5 tail))
        (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by simp [htail_len]; decide)
      rw [List.length_take, htail_len] at htk5
      have hdr5 := forall2_take_of_suffixComplete hsuf89
        (htail_pw.sublist (List.drop_sublist 5 tail))
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_drop] at *
          have h := htail_pr (tail[5 + i]'(by simp at hi; omega)) (List.getElem_mem _)
          have hle := pairwise_lt_getElem_le htail_pw (show 5 ≤ 5 + i by omega) (by simp at hi; omega)
          exact ⟨h.1, h.2.1, le_trans h89 hle⟩)
        (by simp [htail_len]; decide)
      rw [List.length_drop, htail_len] at hdr5
      have h1 := prod_le_of_forall2 htk5
      have h2 := prod_le_of_forall2 hdr5
      have hprod_eq : (tail.take 5).prod * (tail.drop 5).prod = tail.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have h3 : 125 * (smallPrimes.take 5).prod * ((smallPrimes.drop 20).take 7).prod ≥ LIMIT := by decide
      have h4 : 125 * (smallPrimes.take 5).prod * ((smallPrimes.drop 20).take 7).prod ≤ n := by
        rw [hn_extra, ← hprod_eq]
        calc 125 * (smallPrimes.take 5).prod * ((smallPrimes.drop 20).take 7).prod
            ≤ 125 * (tail.take 5).prod * (tail.drop 5).prod :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 125 h1) h2
          _ = 125 * ((tail.take 5).prod * (tail.drop 5).prod) := by ring
          _ ≤ 125 * ((tail.take 5).prod * (tail.drop 5).prod) * extra := Nat.le_mul_of_pos_right _ hextra_pos
      unfold LIMIT at h3; omega
    -- Pick q1 < q2 < q3 = first 3 elements of exp1
    have hexp1_sub : exp1.Sublist tail := List.filter_sublist
    have hexp1_pw : exp1.Pairwise (· < ·) := htail_pw.sublist hexp1_sub
    rcases hexp1_cons : exp1 with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, exp1_rest⟩⟩⟩
    · simp [hexp1_cons] at hexp1_len
    · simp [hexp1_cons] at hexp1_len
    · simp [hexp1_cons] at hexp1_len
    · have hq1_e : q1 ∈ exp1 := by rw [hexp1_cons]; simp
      have hq2_e : q2 ∈ exp1 := by rw [hexp1_cons]; simp
      have hq3_e : q3 ∈ exp1 := by rw [hexp1_cons]; simp
      have hq1_t : q1 ∈ tail := hexp1_sub.subset hq1_e
      have hq2_t : q2 ∈ tail := hexp1_sub.subset hq2_e
      have hq3_t : q3 ∈ tail := hexp1_sub.subset hq3_e
      have hq1_f : n.factorization q1 = 1 := by simpa using (List.mem_filter.mp hq1_e).2
      have hq2_f : n.factorization q2 = 1 := by simpa using (List.mem_filter.mp hq2_e).2
      have hq3_f : n.factorization q3 = 1 := by simpa using (List.mem_filter.mp hq3_e).2
      have hpw_q := hexp1_cons ▸ hexp1_pw
      have hq12 : q1 < q2 := (List.pairwise_cons.mp hpw_q).1 q2 (by simp)
      have hq23 : q2 < q3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_q).2).1 q3 (by simp)
      have ⟨hq1p, _, hq1_7, _⟩ := htail_pr q1 hq1_t
      have ⟨hq2p, _, _, _⟩ := htail_pr q2 hq2_t
      have ⟨hq3p, hq3o, _, _⟩ := htail_pr q3 hq3_t
      -- Prove q3 <= 29
      have hq3_le29 : q3 ≤ 29 := by
        by_contra hgt
        have h31 : 31 ≤ q3 := by obtain ⟨m, hm⟩ := hq3o; omega
        set lt31 := tail.filter (fun p => decide (p < 31))
        set hi_lt31 := tail.filter (fun p => decide (p < 31 ∧ 2 ≤ n.factorization p))
        have hlt31_le : lt31.length ≤ 2 + hi_lt31.length := by
          have hsub_e : (exp1.filter (fun p => decide (p < 31))).length ≤ 2 := by
            rw [hexp1_cons]
            have hrest_ge31 : ∀ x ∈ exp1_rest, ¬ x < 31 := by
              intro x hx
              have hq3x := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_q).2).2).1 x hx
              omega
            have hfilt_rest : exp1_rest.filter (fun p => decide (p < 31)) = [] :=
              List.filter_eq_nil_iff.mpr (fun x hx => by simp [hrest_ge31 x hx])
            simp only [List.filter_cons, decide_eq_true_eq, show ¬ q3 < 31 by omega, ite_false, hfilt_rest]
            split_ifs <;> simp
          have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ n.factorization p) →
              (l.filter (fun p => decide (p < 31))).length ≤
                ((l.filter (fun p => n.factorization p == 1)).filter (fun p => decide (p < 31))).length +
                (l.filter (fun p => decide (p < 31 ∧ 2 ≤ n.factorization p))).length := by
            intro l hl
            induction l with
            | nil => simp
            | cons a as ih =>
              have ha := hl a (by simp)
              have hih := ih (fun x hx => hl x (by simp [hx]))
              simp only [List.filter_cons]
              by_cases hlt : a < 31
              · by_cases h1 : n.factorization a = 1
                · have hb1 : decide (a < 31) = true := decide_eq_true hlt
                  have hb2 : (n.factorization a == 1) = true := beq_iff_eq.mpr h1
                  have hb3 : decide (a < 31 ∧ 2 ≤ n.factorization a) = false := decide_eq_false (by omega)
                  rw [hb1, hb2, hb3]
                  simp only [Bool.false_eq_true, ite_true, ite_false, List.filter_cons, hb1, List.length_cons]
                  omega
                · have h2 : 2 ≤ n.factorization a := by omega
                  have hb1 : decide (a < 31) = true := decide_eq_true hlt
                  have hb2 : (n.factorization a == 1) = false := beq_eq_false_iff_ne.mpr h1
                  have hb3 : decide (a < 31 ∧ 2 ≤ n.factorization a) = true := decide_eq_true ⟨hlt, h2⟩
                  rw [hb1, hb2, hb3]
                  simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons]
                  omega
              · have hb1 : decide (a < 31) = false := decide_eq_false hlt
                have hb3 : decide (a < 31 ∧ 2 ≤ n.factorization a) = false := decide_eq_false (by omega)
                rw [hb1, hb3]
                simp only [Bool.false_eq_true, ite_false]
                by_cases h1 : (n.factorization a == 1) = true
                · rw [if_pos h1, List.filter_cons, hb1]; simp only [Bool.false_eq_true, ite_false]; exact hih
                · rw [if_neg h1]; exact hih
          have h1 := haux tail (fun p hp => (htail_pr p hp).2.2.2)
          change lt31.length ≤ (exp1.filter (fun p => decide (p < 31))).length + hi_lt31.length at h1
          omega
        have hhi31_sub : hi_lt31.Sublist hi := by
          have : ∀ l : List ℕ,
              (l.filter (fun p => decide (p < 31 ∧ 2 ≤ n.factorization p))).Sublist
              (l.filter (fun p => decide (2 ≤ n.factorization p))) := by
            intro l; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.filter_cons]
              by_cases h2 : 2 ≤ n.factorization a
              · have hb2 : decide (2 ≤ n.factorization a) = true := decide_eq_true h2
                rw [hb2]; simp only [ite_true]
                by_cases hlt : a < 31
                · have hb1 : decide (a < 31 ∧ 2 ≤ n.factorization a) = true := decide_eq_true ⟨hlt, h2⟩
                  rw [hb1]; simp only [ite_true]; exact .cons_cons _ ih
                · have hb1 : decide (a < 31 ∧ 2 ≤ n.factorization a) = false := decide_eq_false (by omega)
                  rw [hb1]; simp only [Bool.false_eq_true, ite_false]; exact .cons _ ih
              · have hb2 : decide (2 ≤ n.factorization a) = false := decide_eq_false h2
                have hb1 : decide (a < 31 ∧ 2 ≤ n.factorization a) = false := decide_eq_false (by omega)
                rw [hb1, hb2]; simp only [Bool.false_eq_true, ite_false]; exact ih
          exact this tail
        have hhi31_le : hi_lt31.length ≤ 2 := le_trans hhi31_sub.length_le hhi_le2
        have hsuf31 : SuffixComplete 31 (smallPrimes.drop 7) := by
          have h := suffixComplete_drop suffixComplete_smallPrimes 7 (by decide)
          simpa [smallPrimes] using h
        have hdrop_ge31 : ∀ d, lt31.length ≤ d → ∀ p ∈ tail.drop d, 31 ≤ p := by
          intro d hd p hp
          by_contra hlt
          have hlt' : p < 31 := by omega
          -- Every element of tail.take d is < p, hence < 31, hence in lt31!
          have htk_sub : ∀ x ∈ tail.take d, x < 31 := by
            intro x hx
            have hpw_app := List.pairwise_append.mp ((List.take_append_drop d tail) ▸ htail_pw)
            have hxp := hpw_app.2.2 x hx p hp
            omega
          have hlen_lt : (tail.take d).length < lt31.length := by
            have hmem_lt : p ∈ lt31 := List.mem_filter.mpr ⟨List.mem_of_mem_drop hp, by simpa using hlt'⟩
            have hsub_tk : (tail.take d).Sublist lt31 := by
              have h1 : tail.take d = (tail.take d).filter (fun x => decide (x < 31)) :=
                (List.filter_eq_self.mpr (fun x hx => by simpa using htk_sub x hx)).symm
              rw [h1]
              exact (List.take_sublist d tail).filter _
            have hnot_in : p ∉ tail.take d := by
              intro hm
              have hpw_app := List.pairwise_append.mp ((List.take_append_drop d tail) ▸ htail_pw)
              exact lt_irrefl p (hpw_app.2.2 p hm p hp)
            have hcard_lt : (tail.take d).toFinset.card < lt31.toFinset.card := by
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset (fun x hx => List.mem_toFinset.mpr (hsub_tk.subset (List.mem_toFinset.mp hx)))]
              exact ⟨p, List.mem_toFinset.mpr hmem_lt, by simpa using hnot_in⟩
            rw [List.toFinset_card_of_nodup (htail_nd.sublist (List.take_sublist d tail)),
                List.toFinset_card_of_nodup (htail_nd.sublist List.filter_sublist)] at hcard_lt
            exact hcard_lt
          have hd_le12 : d ≤ tail.length := by
            by_contra hgt12
            have : tail.drop d = [] := List.drop_eq_nil_of_le (by omega)
            rw [this] at hp; simp at hp
          rw [List.length_take, Nat.min_eq_left hd_le12] at hlen_lt
          omega
        rcases Nat.lt_trichotomy hi_lt31.length 1 with h0 | h1 | h2
        · -- hi_lt31.length = 0 => lt31.length <= 2 => tail.drop 2 all >= 31 => ab < 2!
          have hlt2 : lt31.length ≤ 2 := by omega
          have htk2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
            (htail_pw.sublist (List.take_sublist 2 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
            (by simp [htail_len]; decide)
          rw [List.length_take, htail_len] at htk2
          have hdr2 := forall2_take_of_suffixComplete hsuf31
            (htail_pw.sublist (List.drop_sublist 2 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_drop hp); ⟨h.1, h.2.1, hdrop_ge31 2 hlt2 p hp⟩)
            (by simp [htail_len]; decide)
          rw [List.length_drop, htail_len] at hdr2
          have hab := abundancy_bound_full ha (by omega) htail_pw
            (fun p hp => let h := htail_pr p hp; ⟨h.1, h.2.2.1, h.2.2.2⟩) hn_eq
          have hc1 := cross_le_of_forall2 htk2 (fun b hb => by
            have := (suffixComplete_smallPrimes.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
          have hc2 := cross_le_of_forall2 hdr2 (fun b hb => by
            have := (hsuf31.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
          have hbs_prod : (tail.take 2).prod * (tail.drop 2).prod = tail.prod := by
            rw [← List.prod_append, List.take_append_drop]
          have hbs_den : ((tail.take 2).map (· - 1)).prod * ((tail.drop 2).map (· - 1)).prod =
              (tail.map (· - 1)).prod := by
            rw [← List.prod_append, ← List.map_append, List.take_append_drop]
          have hdec : 5 * ((smallPrimes.take 2).prod * ((smallPrimes.drop 7).take 10).prod) ≤
              2 * 4 * (((smallPrimes.take 2).map (· - 1)).prod *
                (((smallPrimes.drop 7).take 10).map (· - 1)).prod) := by decide
          have hd_pos1 : 0 < (((smallPrimes.take 2).map (· - 1)).prod *
              (((smallPrimes.drop 7).take 10).map (· - 1)).prod) := by decide
          have ht_den_pos : 0 < (tail.map (· - 1)).prod :=
            List.prod_pos (fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail_pr r hr).1.two_le; omega)
          have hmul : 2 * 4 * (tail.map (· - 1)).prod *
                (((smallPrimes.take 2).map (· - 1)).prod * (((smallPrimes.drop 7).take 10).map (· - 1)).prod) <
              5 * ((smallPrimes.take 2).prod * ((smallPrimes.drop 7).take 10).prod) *
                (tail.map (· - 1)).prod := by
            calc 2 * 4 * (tail.map (· - 1)).prod *
                  (((smallPrimes.take 2).map (· - 1)).prod * (((smallPrimes.drop 7).take 10).map (· - 1)).prod)
                < 5 * tail.prod * (((smallPrimes.take 2).map (· - 1)).prod *
                    (((smallPrimes.drop 7).take 10).map (· - 1)).prod) :=
                  Nat.mul_lt_mul_of_pos_right hab hd_pos1
              _ = 5 * (((tail.take 2).prod * ((smallPrimes.take 2).map (· - 1)).prod) *
                    ((tail.drop 2).prod * (((smallPrimes.drop 7).take 10).map (· - 1)).prod)) := by
                  rw [← hbs_prod]; ring
              _ ≤ 5 * (((smallPrimes.take 2).prod * ((tail.take 2).map (· - 1)).prod) *
                    (((smallPrimes.drop 7).take 10).prod * ((tail.drop 2).map (· - 1)).prod)) :=
                  Nat.mul_le_mul_left 5 (Nat.mul_le_mul hc1 hc2)
              _ = 5 * ((smallPrimes.take 2).prod * ((smallPrimes.drop 7).take 10).prod) *
                    (tail.map (· - 1)).prod := by rw [← hbs_den]; ring
          have hmul2 : 5 * ((smallPrimes.take 2).prod * ((smallPrimes.drop 7).take 10).prod) *
                (tail.map (· - 1)).prod ≤
              2 * 4 * (((smallPrimes.take 2).map (· - 1)).prod *
                (((smallPrimes.drop 7).take 10).map (· - 1)).prod) * (tail.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ hdec
          linarith
        · -- hi_lt31.length = 1 => lt31.length <= 3, extra >= 7 => n >= LIMIT
          have hlt3 : lt31.length ≤ 3 := by omega
          have hextra7 : 7 ≤ extra := by
            have hne : hi.length ≥ 1 := by have := hhi31_sub.length_le; omega
            cases hhi_eq : hi with
            | nil => simp [hhi_eq] at hne
            | cons a as =>
              have ha_hi : a ∈ hi := by rw [hhi_eq]; simp
              have ha7 : 7 ≤ a := (htail_pr a (List.filter_sublist.subset ha_hi)).2.2.1
              have has_pos : 0 < as.prod := List.prod_pos (fun x hx => by
                have hx_hi : x ∈ hi := by rw [hhi_eq]; simp [hx]
                exact (htail_pr x (List.filter_sublist.subset hx_hi)).1.pos)
              have : a ≤ hi.prod := by rw [hhi_eq, List.prod_cons]; exact Nat.le_mul_of_pos_right a has_pos
              omega
          have htk3 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
            (htail_pw.sublist (List.take_sublist 3 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
            (by simp [htail_len]; decide)
          rw [List.length_take, htail_len] at htk3
          have hdr3 := forall2_take_of_suffixComplete hsuf31
            (htail_pw.sublist (List.drop_sublist 3 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_drop hp); ⟨h.1, h.2.1, hdrop_ge31 3 hlt3 p hp⟩)
            (by simp [htail_len]; decide)
          rw [List.length_drop, htail_len] at hdr3
          have h1 := prod_le_of_forall2 htk3
          have h2 := prod_le_of_forall2 hdr3
          have hprod_eq : (tail.take 3).prod * (tail.drop 3).prod = tail.prod := by
            rw [← List.prod_append, List.take_append_drop]
          have h3 : 125 * ((smallPrimes.take 3).prod * ((smallPrimes.drop 7).take 9).prod) * 7 ≥ LIMIT := by decide
          have h4 : 125 * ((smallPrimes.take 3).prod * ((smallPrimes.drop 7).take 9).prod) * 7 ≤ n := by
            rw [hn_extra, ← hprod_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 125 (Nat.mul_le_mul h1 h2)) hextra7
          unfold LIMIT at h3; omega
        · -- hi_lt31.length = 2 => lt31.length <= 4, extra >= 77 => n >= LIMIT
          have hlt4 : lt31.length ≤ 4 := by omega
          have hextra77 : 77 ≤ extra := by
            have hge2 : 2 ≤ hi.length := by have := hhi31_sub.length_le; omega
            have hsp_len : smallPrimes.length = 69 := by decide
            have hf2_hi := forall2_take_of_suffixComplete suffixComplete_smallPrimes
              (htail_pw.sublist List.filter_sublist)
              (fun p hp => let h := htail_pr p (List.filter_sublist.subset hp); ⟨h.1, h.2.1, h.2.2.1⟩)
              (by change hi.length ≤ smallPrimes.length; omega)
            have hhi_eq2 : hi.length = 2 := by omega
            change List.Forall₂ (· ≤ ·) (smallPrimes.take hi.length) hi at hf2_hi
            rw [hhi_eq2] at hf2_hi
            have h1 := prod_le_of_forall2 hf2_hi
            have h2 : (smallPrimes.take 2).prod = 77 := by decide
            omega
          have htk4 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
            (htail_pw.sublist (List.take_sublist 4 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
            (by simp [htail_len]; decide)
          rw [List.length_take, htail_len] at htk4
          have hdr4 := forall2_take_of_suffixComplete hsuf31
            (htail_pw.sublist (List.drop_sublist 4 tail))
            (fun p hp => let h := htail_pr p (List.mem_of_mem_drop hp); ⟨h.1, h.2.1, hdrop_ge31 4 hlt4 p hp⟩)
            (by simp [htail_len]; decide)
          rw [List.length_drop, htail_len] at hdr4
          have h1 := prod_le_of_forall2 htk4
          have h2 := prod_le_of_forall2 hdr4
          have hprod_eq : (tail.take 4).prod * (tail.drop 4).prod = tail.prod := by
            rw [← List.prod_append, List.take_append_drop]
          have h3 : 125 * ((smallPrimes.take 4).prod * ((smallPrimes.drop 7).take 8).prod) * 77 ≥ LIMIT := by decide
          have h4 : 125 * ((smallPrimes.take 4).prod * ((smallPrimes.drop 7).take 8).prod) * 77 ≤ n := by
            rw [hn_extra, ← hprod_eq]
            exact Nat.mul_le_mul (Nat.mul_le_mul_left 125 (Nat.mul_le_mul h1 h2)) hextra77
          unfold LIMIT at h3; omega
      -- Base triple (q1, q2, q3) is in baseTriples!
      obtain ⟨prefLen, C, hmem_bt⟩ := baseTriple_exists hq1p hq2p hq3p hq1_7 hq12 hq23 hq3_le29
      have hchk_bt := List.all_eq_true.mp all_baseTriples_ok (q1, q2, q3, prefLen, C) hmem_bt
      obtain ⟨hC1, hC574, hS0_ge, hS0_31, D0, hD0_prop, hD0_sum, hD0_cov⟩ := checkTriple_sound hchk_bt
      set m0 := 125 * q1 * q2 * q3
      set S0 := 156 * (q1 + 1) * (q2 + 1) * (q3 + 1) - m0
      -- Remaining 9 primes rem = tail without {q1, q2, q3}
      set rem := tail.filter (fun p => p != q1 && p != q2 && p != q3)
      have hrem_sub : rem.Sublist tail := List.filter_sublist
      have hrem_pw : rem.Pairwise (· < ·) := htail_pw.sublist hrem_sub
      have hrem_nd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
      have hrem_len : rem.length = 9 := by
        have hcomp_len : (tail.filter (fun p => !(p != q1 && p != q2 && p != q3))).length = 3 := by
          have hmem3 : ∀ x, x ∈ tail.filter (fun p => !(p != q1 && p != q2 && p != q3)) ↔ x ∈ ([q1, q2, q3] : List ℕ) := by
            intro x
            simp only [List.mem_filter, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true',
              bne_eq_false_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
            constructor
            · rintro ⟨_, (rfl | rfl) | rfl⟩ <;> simp
            · rintro (rfl | rfl | rfl)
              · exact ⟨hq1_t, by simp⟩
              · exact ⟨hq2_t, by simp⟩
              · exact ⟨hq3_t, by simp⟩
          have hpw1 : (tail.filter (fun p => !(p != q1 && p != q2 && p != q3))).Pairwise (· < ·) :=
            htail_pw.sublist List.filter_sublist
          have hpw2 : ([q1, q2, q3] : List ℕ).Pairwise (· < ·) := by
            simp [hq12, hq23, hq12.trans hq23]
          have hperm := (List.perm_ext_iff_of_nodup (hpw1.imp Nat.ne_of_lt) (hpw2.imp Nat.ne_of_lt)).mpr hmem3
          simpa using hperm.length_eq
        have hsum := filter_length_add_not (fun p => p != q1 && p != q2 && p != q3) tail
        change rem.length + (tail.filter (fun p => !(p != q1 && p != q2 && p != q3))).length = tail.length at hsum
        omega
      have hrem_not_dvd_m0 : ∀ r ∈ rem, ¬ r ∣ m0 := by
        intro r hr hdiv
        have hr_t := hrem_sub.subset hr
        have hrp := (htail_pr r hr_t).1
        have hr_filt := (List.mem_filter.mp hr).2
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hr_filt
        have h5 : Nat.Prime 5 := by decide
        have hr5 : r ≠ 5 := by have := (htail_pr r hr_t).2.2.1; omega
        have h125 : ¬ r ∣ 125 := by
          intro h; change r ∣ 5 ^ 3 at h
          exact hr5 ((Nat.prime_dvd_prime_iff_eq hrp h5).mp (hrp.dvd_of_dvd_pow h))
        rcases hrp.dvd_mul.mp hdiv with h1 | h2
        · rcases hrp.dvd_mul.mp h1 with h11 | h12
          · rcases hrp.dvd_mul.mp h11 with h111 | h112
            · exact h125 h111
            · exact hr_filt.1.1 ((Nat.prime_dvd_prime_iff_eq hrp hq1p).mp h112)
          · exact hr_filt.1.2 ((Nat.prime_dvd_prime_iff_eq hrp hq2p).mp h12)
        · exact hr_filt.2 ((Nat.prime_dvd_prime_iff_eq hrp hq3p).mp h2)
      -- Split rem = r1 :: r2 :: r3 :: rem3
      rcases hrem_eq : rem with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rem3⟩⟩⟩
      · simp [hrem_eq] at hrem_len
      · simp [hrem_eq] at hrem_len
      · simp [hrem_eq] at hrem_len
      · have hr1_le : r1 ≤ 53 := by
          obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 0 (by omega)
          have hr1_eq : r1 = tail[j] := by simp [hrem_eq] at heq; exact heq
          have hj4 : j ≤ 4 := by omega
          have := pairwise_lt_getElem_le htail_pw hj4 (by omega)
          omega
        have hr2_le : r2 ≤ 53 := by
          obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 1 (by omega)
          have hr2_eq : r2 = tail[j] := by simp [hrem_eq] at heq; exact heq
          have hj4 : j ≤ 4 := by omega
          have := pairwise_lt_getElem_le htail_pw hj4 (by omega)
          omega
        have hr3_le : r3 ≤ 83 := by
          obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 2 (by omega)
          have hr3_eq : r3 = tail[j] := by simp [hrem_eq] at heq; exact heq
          have hj5 : j ≤ 5 := by omega
          have := pairwise_lt_getElem_le htail_pw hj5 (by omega)
          omega
        have hrem_pw' := hrem_eq ▸ hrem_pw
        have hr1_lt := (List.pairwise_cons.mp hrem_pw').1
        have hr2_lt := (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).1
        have hr3_lt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).1
        have hrem3_pw := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).2
        have ⟨hr1p, _, hr1_7, hr1f⟩ := htail_pr r1 (hrem_sub.subset (by rw [hrem_eq]; simp))
        have ⟨hr2p, _, hr2_7, hr2f⟩ := htail_pr r2 (hrem_sub.subset (by rw [hrem_eq]; simp))
        have ⟨hr3p, _, hr3_7, hr3f⟩ := htail_pr r3 (hrem_sub.subset (by rw [hrem_eq]; simp))
        -- Lift step 1: r1
        obtain ⟨D1, hD1, hS1, hcov1⟩ := covered_mul_prime_pow hr1p
          (hrem_not_dvd_m0 r1 (by rw [hrem_eq]; simp)) hr1f hC1
          (fun d hd => (hD0_prop d hd).1) (fun d hd => (hD0_prop d hd).2)
          hD0_sum hD0_cov (by nlinarith only [hC574, hr1_le, hS0_ge])
        have hs1_ge : 8 * 84539 ≤ sigma 1 (r1 ^ n.factorization r1) * S0 := by
          have hge := sigma_prime_pow_ge_succ hr1p hr1f; nlinarith only [hge, hr1_7, hS0_ge]
        -- Lift step 2: r2
        have hr2_nd : ¬ r2 ∣ m0 * r1 ^ n.factorization r1 := by
          intro hdiv
          rcases hr2p.dvd_mul.mp hdiv with h1 | h2
          · exact hrem_not_dvd_m0 r2 (by rw [hrem_eq]; simp) h1
          · have heq := (Nat.prime_dvd_prime_iff_eq hr2p hr1p).mp (hr2p.dvd_of_dvd_pow h2)
            have := hr1_lt r2 (by simp); omega
        obtain ⟨D2, hD2, hS2, hcov2⟩ := covered_mul_prime_pow hr2p hr2_nd hr2f hC1
          (fun d hd => (hD1 d hd).1) (fun d hd => (hD1 d hd).2)
          hS1 hcov1 (by nlinarith only [hC574, hr2_le, hs1_ge])
        have hs2_ge : 8 * (8 * 84539) ≤ sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0) := by
          have hge := sigma_prime_pow_ge_succ hr2p hr2f; nlinarith only [hge, hr2_7, hs1_ge]
        -- Lift step 3: r3
        have hr3_nd : ¬ r3 ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 := by
          intro hdiv
          rcases hr3p.dvd_mul.mp hdiv with h1 | h2
          · rcases hr3p.dvd_mul.mp h1 with h11 | h12
            · exact hrem_not_dvd_m0 r3 (by rw [hrem_eq]; simp) h11
            · have heq := (Nat.prime_dvd_prime_iff_eq hr3p hr1p).mp (hr3p.dvd_of_dvd_pow h12)
              have := hr1_lt r3 (by simp); omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hr3p hr2p).mp (hr3p.dvd_of_dvd_pow h2)
            have := hr2_lt r3 (by simp); omega
        obtain ⟨D3, hD3, hS3, hcov3⟩ := covered_mul_prime_pow hr3p hr3_nd hr3f hC1
          (fun d hd => (hD2 d hd).1) (fun d hd => (hD2 d hd).2)
          hS2 hcov2 (by nlinarith only [hC574, hr3_le, hs2_ge])
        have hs3_ge : 8 * (8 * (8 * 84539)) ≤
            sigma 1 (r3 ^ n.factorization r3) *
              (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0)) := by
          have hge := sigma_prime_pow_ge_succ hr3p hr3f; nlinarith only [hge, hr3_7, hs2_ge]
        -- Lift step 4: rem3
        have hrem3_nd : ∀ r ∈ rem3, ¬ r ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 := by
          intro r hr hdiv
          have hrp := (htail_pr r (hrem_sub.subset (by rw [hrem_eq]; simp [hr]))).1
          rcases hrp.dvd_mul.mp hdiv with h1 | h2
          · rcases hrp.dvd_mul.mp h1 with h11 | h12
            · rcases hrp.dvd_mul.mp h11 with h111 | h112
              · exact hrem_not_dvd_m0 r (by rw [hrem_eq]; simp [hr]) h111
              · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr1p).mp (hrp.dvd_of_dvd_pow h112)
                have := hr1_lt r (by simp [hr]); omega
            · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr2p).mp (hrp.dvd_of_dvd_pow h12)
              have := hr2_lt r (by simp [hr]); omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr3p).mp (hrp.dvd_of_dvd_pow h2)
            have := hr3_lt r hr; omega
        obtain ⟨Df, hDf, hSf, hcovf⟩ := covered_mul_list (f := n.factorization) hC1 hrem3_pw
          (fun r hr => let h := htail_pr r (hrem_sub.subset (by rw [hrem_eq]; simp [hr])); ⟨h.1, h.2.2.2⟩)
          hrem3_nd hD3 hS3 hcov3
          (fun r hr => by
            have hle := hp_le_18344 r (hrem_sub.subset (by rw [hrem_eq]; simp [hr]))
            nlinarith only [hC574, hle, hs3_ge])
        -- Show m_final = 125 * ordCompl[5] n <= n and divides n
        set u := ordCompl[5] n
        have hu_eq : u = (tail.map (fun p => p ^ n.factorization p)).prod := by
          have h1 : 5 ^ k * u = n := Nat.ordProj_mul_ordCompl_eq_self n 5
          exact (Nat.mul_right_inj (pow_pos (by decide : 0 < 5) k).ne').mp (h1.trans hn_eq)
        have htail_perm : tail.Perm (q1 :: q2 :: q3 :: rem) := by
          apply (List.perm_ext_iff_of_nodup htail_nd ?_).mpr
          · intro x
            simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
            constructor
            · intro hx
              by_cases h1 : x = q1; · exact Or.inl h1
              by_cases h2 : x = q2; · exact Or.inr (Or.inl h2)
              by_cases h3 : x = q3; · exact Or.inr (Or.inr (Or.inl h3))
              exact Or.inr (Or.inr (Or.inr ⟨hx, ⟨h1, h2⟩, h3⟩))
            · rintro (rfl | rfl | rfl | ⟨hx, _⟩)
              · exact hq1_t
              · exact hq2_t
              · exact hq3_t
              · exact hx
          · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrem_nd⟩⟩⟩
            · simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
              rintro (h | h | ⟨_, ⟨h, _⟩, _⟩) <;> omega
            · simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
              rintro (h | ⟨_, ⟨_, h⟩, _⟩) <;> omega
            · simp only [rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
              rintro ⟨_, _, h⟩; exact h rfl
        have hu_split : u = q1 * q2 * q3 * (rem.map (fun p => p ^ n.factorization p)).prod := by
          rw [hu_eq, (htail_perm.map _).prod_eq]
          simp only [List.map_cons, List.prod_cons, hq1_f, hq2_f, hq3_f, pow_one]
          ring
        have hmf_eq : m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 *
            (rem3.map (fun r => r ^ n.factorization r)).prod = 125 * u := by
          rw [hu_split, hrem_eq]
          simp only [m0, List.map_cons, List.prod_cons]
          ring
        have h125u_dvd : 125 * u ∣ n := by
          rw [hn_eq, ← hu_eq]
          exact mul_dvd_mul_right (pow_dvd_pow 5 hk) u
        have h125u_le : 125 * u ≤ n := Nat.le_of_dvd hn_pos h125u_dvd
        have hDf_pdiv : Df ⊆ n.properDivisors := by
          intro d hd
          obtain ⟨h1, h2⟩ := hDf d hd
          rw [hmf_eq] at h1 h2
          exact Nat.mem_properDivisors.mpr ⟨h1.trans h125u_dvd, lt_of_lt_of_le h2 h125u_le⟩
        -- Show sigma 1 u = (q1+1)*(q2+1)*(q3+1) * (rem.map (sigma 1 (r^f r))).prod
        have hsig_u : sigma 1 u = (q1 + 1) * (q2 + 1) * (q3 + 1) *
            (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
          have hcop_all : ∀ a ∈ tail.toFinset, ∀ b ∈ tail.toFinset, a ≠ b →
              Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b) := by
            intro a ha b hb hab
            exact ((Nat.coprime_primes (htail_pr a (List.mem_toFinset.mp ha)).1
              (htail_pr b (List.mem_toFinset.mp hb)).1).mpr hab).pow _ _
          rw [hu_eq, prod_map_eq_finset_prod_of_nodup htail_nd, sigma_prod_coprime hcop_all,
            ← prod_map_eq_finset_prod_of_nodup htail_nd, (htail_perm.map _).prod_eq]
          simp only [List.map_cons, List.prod_cons, hq1_f, hq2_f, hq3_f,
            sigma_one_prime_pow_one hq1p, sigma_one_prime_pow_one hq2p, sigma_one_prime_pow_one hq3p]
          ring
        have hE_lt_su : E < sigma 1 u := excess_lt_sigma_ordCompl5 hn0 hk hprim
        have hSfinal_ge : 31 * sigma 1 u ≤
            (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod *
              (sigma 1 (r3 ^ n.factorization r3) *
                (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0))) := by
          have h1 : (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod *
              (sigma 1 (r3 ^ n.factorization r3) *
                (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0))) =
              (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 := by
            rw [hrem_eq]; simp only [List.map_cons, List.prod_cons]; ring
          rw [h1, hsig_u]
          calc 31 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod)
              = (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * (31 * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by ring
            _ ≤ (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 :=
                Nat.mul_le_mul_left _ hS0_31
        have hE_le_top : E ≤ (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod *
            (sigma 1 (r3 ^ n.factorization r3) *
              (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0))) - C := by
          omega
        obtain ⟨t, ht, htsum⟩ := hcovf E (by omega) hE_le_top
        exact pseudoperfect_of_excess_subset ha (ht.trans hDf_pdiv) (by rwa [← sigma_one_apply])
  · -- SMALL EXCESS CASE (E < 574)
    have hE_lt574 : E < 574 := by omega
    have hres := dfs4_sound hn_lim ha hk hE_lt574 hE_mod4 dfs4_ok suffixComplete_smallPrimes
      htail_pw htail_pr .nil (by simp) (by simp) rfl rfl (by simp) (by omega) (by simpa using hn_eq)
    rcases hres with hpseud | hspec
    · exact hpseud
    · exfalso
      simp only [List.reverse_nil, List.nil_append] at hspec
      have hndvd : ∀ r, r.Prime → 7 ≤ r → (tail.take 4).reverse.contains r = false →
          r < (tail.take 4).reverse.headD 0 → ¬ r ∣ n :=
        fun r hrp hr7 hnot hlt => not_dvd_of_lt_take4 hn0 hrp hr7 hps_eq htail_pw hnot hlt
      simp only [isSpecialSmallE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_true_eq] at hspec
      rcases hspec with (((((((h2 | h10) | h34) | h46) | ⟨⟨h14, h13n⟩, h13lt⟩) |
          ⟨⟨h22, h17n⟩, h17lt⟩) | ⟨⟨⟨⟨h18, h11n⟩, h13n⟩, h17n⟩, h17lt⟩) |
          ⟨⟨⟨⟨h50, h13n⟩, h17n⟩, h19n⟩, h19lt⟩) | ⟨⟨⟨⟨h98, h11n⟩, h13n⟩, h17n⟩, h17lt⟩
      · exact checkSmallE_sound smallE_all_ok.1 (by omega) (by omega) hn_lim ha hprim
          (h2 ▸ hsig_n_eq) (by simp) hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h10]; exact hsig_n_eq) (by simp) hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h34]; exact hsig_n_eq) (by simp) hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.2.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h46]; exact hsig_n_eq) (by simp) hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h14]; exact hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 13 (by decide) (by decide) h13n h13lt)
          hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h22]; exact hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 17 (by decide) (by decide) h17n h17lt)
          hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h18]; exact hsig_n_eq)
          (by
            intro r hr; simp at hr
            rcases hr with rfl | rfl | rfl
            · exact hndvd 11 (by decide) (by decide) h11n (by omega)
            · exact hndvd 13 (by decide) (by decide) h13n (by omega)
            · exact hndvd 17 (by decide) (by decide) h17n h17lt)
          hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.2.2.2.2.1 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h50]; exact hsig_n_eq)
          (by
            intro r hr; simp at hr
            rcases hr with rfl | rfl | rfl
            · exact hndvd 13 (by decide) (by decide) h13n (by omega)
            · exact hndvd 17 (by decide) (by decide) h17n (by omega)
            · exact hndvd 19 (by decide) (by decide) h19n h19lt)
          hk hk_le6 htail_pw htail_pr htail_len hn_eq
      · exact checkSmallE_sound smallE_all_ok.2.2.2.2.2.2.2.2 (by omega) (by omega) hn_lim ha hprim
          (by rw [← h98]; exact hsig_n_eq)
          (by
            intro r hr; simp at hr
            rcases hr with rfl | rfl | rfl
            · exact hndvd 11 (by decide) (by decide) h11n (by omega)
            · exact hndvd 13 (by decide) (by decide) h13n (by omega)
            · exact hndvd 17 (by decide) (by decide) h17n h17lt)
          hk hk_le6 htail_pw htail_pr htail_len hn_eq

end OddWeird13V5


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 :=
  fun n hn ho ha hp noThree hc he => OddWeird13V5.main_proof n hn ho ha hp noThree hc (by omega)
