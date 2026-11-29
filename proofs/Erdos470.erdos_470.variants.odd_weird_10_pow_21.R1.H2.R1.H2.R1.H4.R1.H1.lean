import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H1:
every odd primitive abundant number below 10^21 coprime to 3 with 12 distinct prime factors
is pseudoperfect. -/

namespace OddWeird12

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


/- Section 2: Covered intervals, multiplicative lifting, mod-p lifting, and base quads -/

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


lemma mod_prime_complete_of_card {p : ℕ} (hp : p.Prime) {A : Finset ℕ}
    (hcard : p - 1 ≤ A.card) (hndvd : ∀ d ∈ A, ¬ p ∣ d) :
    ∀ r < p, ∃ t ⊆ A, (∑ d ∈ t, d) % p = r := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have haux : ∀ S : Finset ℕ, (∀ d ∈ S, ¬ p ∣ d) →
      let R : Finset (ZMod p) := S.powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p))
      min p (S.card + 1) ≤ R.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have h0 : (0 : ZMod p) ∈ (∅ : Finset ℕ).powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p)) := by
        refine Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.Subset.refl _), by simp⟩
      have hpos : 1 ≤ ((∅ : Finset ℕ).powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p))).card :=
        Finset.one_le_card.mpr ⟨0, h0⟩
      exact le_trans (min_le_right _ _) hpos
    | @insert a S ha ih =>
      intro hnd
      have hndS : ∀ d ∈ S, ¬ p ∣ d := fun d hd => hnd d (Finset.mem_insert_of_mem hd)
      have hih := ih hndS
      set R := S.powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p))
      set R' := (insert a S).powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p))
      have hR_sub : R ⊆ R' := by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image.mpr ⟨t, Finset.mem_powerset.mpr
          ((Finset.mem_powerset.mp ht).trans (Finset.subset_insert a S)), rfl⟩
      have hRa_sub : R.image (· + (a : ZMod p)) ⊆ R' := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
        have hat : a ∉ t := fun hmem => ha ((Finset.mem_powerset.mp ht) hmem)
        refine Finset.mem_image.mpr ⟨insert a t, Finset.mem_powerset.mpr
          (Finset.insert_subset_insert a (Finset.mem_powerset.mp ht)), ?_⟩
        rw [Finset.sum_insert hat, Nat.cast_add, add_comm]
      by_cases hfull : R.image (· + (a : ZMod p)) ⊆ R
      · have h0 : (0 : ZMod p) ∈ R := by
          refine Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
        have hstep : ∀ k : ℕ, ((k : ZMod p) * (a : ZMod p)) ∈ R := by
          intro k
          induction k with
          | zero => simpa using h0
          | succ k ihk =>
            have hmem := hfull (Finset.mem_image.mpr ⟨_, ihk, rfl⟩)
            have heq : (k : ZMod p) * (a : ZMod p) + (a : ZMod p) =
                ((k + 1 : ℕ) : ZMod p) * (a : ZMod p) := by
              push_cast; ring
            rwa [heq] at hmem
        have ha_ne : (a : ZMod p) ≠ 0 := by
          intro h0'
          exact hnd a (Finset.mem_insert_self a S) ((ZMod.natCast_eq_zero_iff a p).mp h0')
        have huniv : R = Finset.univ := by
          ext x
          simp only [Finset.mem_univ, iff_true]
          set c : ZMod p := x * (a : ZMod p)⁻¹
          have hc := hstep c.val
          rw [ZMod.natCast_zmod_val c] at hc
          have heq : c * (a : ZMod p) = x := by
            simp only [c, mul_assoc, inv_mul_cancel₀ ha_ne, mul_one]
          rwa [heq] at hc
        have hcardR : R.card = p := by rw [huniv, Finset.card_univ, ZMod.card p]
        have hle : p ≤ R'.card := by have h := Finset.card_le_card hR_sub; omega
        exact le_trans (min_le_left _ _) hle
      · rw [Finset.not_subset] at hfull
        obtain ⟨x, hx_img, hx_not⟩ := hfull
        have hss : R ⊂ R' := Finset.ssubset_iff_of_subset hR_sub |>.mpr ⟨x, hRa_sub hx_img, hx_not⟩
        have hlt : R.card < R'.card := Finset.card_lt_card hss
        rw [Finset.card_insert_of_notMem ha]
        by_cases hmin : p ≤ S.card + 1
        · have : p ≤ R.card := by rwa [min_eq_left hmin] at hih
          exact le_trans (min_le_left _ _) (le_of_lt (lt_of_le_of_lt this hlt))
        · have : S.card + 1 ≤ R.card := by rwa [min_eq_right (by omega)] at hih
          exact le_trans (min_le_right _ _) (by omega)
  have h1 := haux A hndvd
  set R := A.powerset.image (fun t : Finset ℕ => ((∑ d ∈ t, d : ℕ) : ZMod p))
  have hR_le : R.card ≤ p := by
    have := Finset.card_le_univ R
    rwa [ZMod.card p] at this
  have hR_eq : R.card = p := by
    have : p ≤ R.card := by
      have hmin : min p (A.card + 1) = p := min_eq_left (by have := hp.two_le; omega)
      rwa [hmin] at h1
    omega
  have huniv : R = Finset.univ := Finset.eq_univ_of_card R (by rw [ZMod.card p]; exact hR_eq)
  intro r hr
  have hmem : (r : ZMod p) ∈ R := by rw [huniv]; exact Finset.mem_univ _
  obtain ⟨t, ht, hsum⟩ := Finset.mem_image.mp hmem
  refine ⟨t, Finset.mem_powerset.mp ht, ?_⟩
  have hval := congrArg ZMod.val hsum
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hval
  exact hval

lemma lift_by_existing_prime {M p C H B : ℕ} {A : Finset ℕ}
    (hp : p.Prime) (hM_pos : 0 < M)
    (hcov : Covered M.properDivisors C H)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ ¬ p ∣ d)
    (hA_card : p - 1 ≤ A.card)
    (hB : ∑ d ∈ A, d = B)
    (hstep : B + p * C ≤ H) :
    Covered (p * M).properDivisors C (p * H) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  intro x hxlo hxhi
  by_cases hxH : x ≤ H
  · obtain ⟨t, ht, hts⟩ := hcov x hxlo hxH
    refine ⟨t, ?_, hts⟩
    intro d hd
    have hdm := Nat.mem_properDivisors.mp (ht hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdm.1 p,
      lt_of_lt_of_le hdm.2 (Nat.le_mul_of_pos_left M hp_pos)⟩
  · have hH_lt : H < x := by omega
    obtain ⟨t1, ht1, hmod⟩ := mod_prime_complete_of_card hp hA_card
      (fun d hd => (hA_dvd d hd).2) (x % p) (Nat.mod_lt x hp_pos)
    set r := ∑ d ∈ t1, d
    have hr_le : r ≤ B := by
      rw [← hB]
      exact Finset.sum_le_sum_of_subset ht1
    have hrx : r ≤ x := by omega
    have hdiv_p : p ∣ (x - r) := (Nat.modEq_iff_dvd' hrx).mp hmod
    set q := (x - r) / p
    have hpq : p * q = x - r := Nat.mul_div_cancel' hdiv_p
    have hq_lo : C ≤ q := by
      have : p * C < p * q := by omega
      exact le_of_lt ((Nat.mul_lt_mul_left hp_pos).mp this)
    have hq_hi : q ≤ H := by
      have : p * q ≤ p * H := by omega
      exact Nat.le_of_mul_le_mul_left this hp_pos
    obtain ⟨t2, ht2, hts2⟩ := hcov q hq_lo hq_hi
    have hdisj : Disjoint t1 (t2.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd2
      exact (hA_dvd (p * e) (ht1 hd1)).2 (dvd_mul_right p e)
    refine ⟨t1 ∪ t2.image (p * ·), ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hd1 | hd2
      · have ⟨hdM, _⟩ := hA_dvd d (ht1 hd1)
        exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_right hdM p,
          lt_of_le_of_lt (Nat.le_of_dvd hM_pos hdM) (by nlinarith)⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd2
        have hem := Nat.mem_properDivisors.mp (ht2 he)
        exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left p hem.1,
          Nat.mul_lt_mul_of_pos_left hem.2 hp_pos⟩
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hts2]
      change r + p * q = x
      omega

lemma lift_by_existing_prime_pow {M p C H B : ℕ} {A : Finset ℕ}
    (hp : p.Prime) (hM_pos : 0 < M)
    (hcov : Covered M.properDivisors C H)
    (hA_dvd : ∀ d ∈ A, d ∣ M ∧ ¬ p ∣ d)
    (hA_card : p - 1 ≤ A.card)
    (hB : ∑ d ∈ A, d = B)
    (hstep : B + p * C ≤ H) :
    ∀ e : ℕ, Covered (p ^ e * M).properDivisors C (p ^ e * H) := by
  intro e
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hM'_pos : 0 < p ^ e * M := Nat.mul_pos (pow_pos hp.pos e) hM_pos
    have hA'_dvd : ∀ d ∈ A, d ∣ p ^ e * M ∧ ¬ p ∣ d := fun d hd =>
      ⟨dvd_mul_of_dvd_right (hA_dvd d hd).1 _, (hA_dvd d hd).2⟩
    have hstep' : B + p * C ≤ p ^ e * H :=
      le_trans hstep (Nat.le_mul_of_pos_left H (pow_pos hp.pos e))
    have hres := lift_by_existing_prime hp hM'_pos ih hA'_dvd hA_card hB hstep'
    have heq1 : p * (p ^ e * M) = p ^ (e + 1) * M := by rw [pow_succ']; ring
    have heq2 : p * (p ^ e * H) = p ^ (e + 1) * H := by rw [pow_succ']; ring
    rwa [heq1, heq2] at hres

lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))


lemma card_divisors_sqfree_prod : ∀ l : List ℕ,
    l.Nodup → (∀ p ∈ l, p.Prime) → (l.prod).divisors.card = 2 ^ l.length
  | [], _, _ => by simp
  | p :: rest, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have hrest_pr : ∀ q ∈ rest, q.Prime := fun q hq => hpr q (by simp [hq])
    have hcop : Nat.Coprime p rest.prod := by
      apply coprime_list_prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hrest_pr q hq)).mpr (fun heq => hnd.1 (heq ▸ hq))
    rw [List.prod_cons, hcop.card_divisors_mul, hp.divisors, Finset.card_pair hp.ne_one.symm,
      card_divisors_sqfree_prod rest hnd.2 hrest_pr, List.length_cons, pow_succ']

def quadProperDivs (q1 q2 q3 q4 : ℕ) : List ℕ :=
  let all := [1, 5].flatMap (fun a =>
    [1, q1].flatMap (fun b =>
      [1, q2].flatMap (fun c =>
        [1, q3].flatMap (fun d =>
          [1, q4].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· < 5 * q1 * q2 * q3 * q4))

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


def checkQuadBase (q1 q2 q3 q4 prefLen C : ℕ) : Bool :=
  let m := 5 * q1 * q2 * q3 * q4
  let ds := quadProperDivs q1 q2 q3 q4
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let S_pref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  decide (60067 ≤ ds.sum ∧ 55 * m ≤ 100 * ds.sum) &&
  decide (1 ≤ C ∧ C ≤ 194 ∧ 2 * C ≤ S_pref) &&
  checkBitsRange bits C (S_pref - C) &&
  checkGreedy C S_pref rest

lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']


lemma checkQuadBase_sound {q1 q2 q3 q4 prefLen C : ℕ}
    (h : checkQuadBase q1 q2 q3 q4 prefLen C = true) :
    ∃ D : Finset ℕ, ∃ S : ℕ,
      (∀ d ∈ D, d ∣ 5 * q1 * q2 * q3 * q4 ∧ d < 5 * q1 * q2 * q3 * q4) ∧
      ∑ d ∈ D, d = S ∧
      60067 ≤ S ∧
      55 * (5 * q1 * q2 * q3 * q4) ≤ 100 * S ∧
      1 ≤ C ∧ C ≤ 194 ∧
      Covered D C (S - C) := by
  unfold checkQuadBase at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hinc, hall⟩, hSlo, hS55⟩, hC1, hC194, h2C⟩, hbits⟩, hgreedy⟩ := h
  set m := 5 * q1 * q2 * q3 * q4
  set ds := quadProperDivs q1 q2 q3 q4
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_pr : (pref ++ rest).Nodup := hsplit ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_pr).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_pr).2.1
  have hdisj_pr : ∀ x ∈ rest, x ∉ pref.toFinset := by
    intro x hx hxp
    exact (List.nodup_append.mp hnd_pr).2.2 x (List.mem_toFinset.mp hxp) x hx rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all := checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split] at hcov_all
  refine ⟨ds.toFinset, ds.sum, ?_, list_sum_eq_toFinset_sum hnd, hSlo, hS55, hC1, hC194, hcov_all⟩
  intro d hd
  have hmem := List.mem_toFinset.mp hd
  have hd_ok := List.all_eq_true.mp hall d hmem
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd_ok
  exact ⟨Nat.dvd_of_mod_eq_zero hd_ok.1, hd_ok.2⟩

def baseQuads : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11, 13, 17, 9, 51), (11, 13, 19, 9, 58), (11, 13, 23, 9, 58), (11, 13, 29, 9, 58),
  (11, 13, 31, 9, 35), (11, 13, 37, 9, 40), (11, 13, 41, 8, 51), (11, 13, 43, 10, 46),
  (11, 17, 19, 9, 51), (11, 17, 23, 10, 51), (11, 17, 29, 11, 117), (11, 17, 31, 10, 82),
  (11, 17, 37, 10, 88), (11, 17, 41, 11, 123), (11, 17, 43, 10, 88), (11, 19, 23, 10, 100),
  (11, 19, 29, 11, 106), (11, 19, 31, 10, 77), (11, 19, 37, 11, 77), (11, 19, 41, 10, 106),
  (11, 19, 43, 9, 77), (11, 23, 29, 9, 51), (11, 23, 31, 10, 81), (11, 23, 37, 10, 88),
  (11, 23, 41, 8, 51), (11, 23, 43, 10, 93), (13, 17, 19, 10, 82), (13, 17, 23, 9, 75),
  (13, 17, 29, 9, 81), (13, 17, 31, 9, 82), (13, 17, 37, 9, 82), (13, 17, 41, 9, 81),
  (13, 17, 43, 9, 77), (13, 19, 23, 10, 88), (13, 19, 29, 10, 94), (13, 19, 31, 10, 95),
  (13, 19, 37, 10, 95), (13, 19, 41, 10, 94), (13, 19, 43, 10, 95), (13, 23, 29, 11, 82),
  (13, 23, 31, 10, 83), (13, 23, 37, 11, 88), (13, 23, 41, 10, 88), (13, 23, 43, 9, 83),
  (17, 19, 23, 9, 75), (17, 19, 29, 11, 124), (17, 19, 31, 11, 107), (17, 19, 37, 10, 107),
  (17, 19, 41, 10, 124), (17, 19, 43, 11, 124), (17, 23, 29, 10, 136), (17, 23, 31, 11, 136),
  (17, 23, 37, 10, 112), (17, 23, 41, 12, 194), (17, 23, 43, 10, 118)
]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 2000000 in
theorem all_baseQuads_ok :
    baseQuads.all (fun (q2, q3, q4, k, C) => checkQuadBase 7 q2 q3 q4 k C) = true := by
  decide

set_option maxRecDepth 200000 in
theorem no7_baseQuad_ok :
    checkQuadBase 11 13 17 19 10 65 = true := by
  decide

def hasBaseQuad (q2 q3 q4 : ℕ) : Bool :=
  baseQuads.any (fun (a, b, c, _, _) => a == q2 && b == q3 && c == q4)

theorem all_valid_quads_in_baseQuads :
    ([11, 13, 17] : List ℕ).all (fun q2 =>
      ([11, 13, 17, 19, 23] : List ℕ).all (fun q3 =>
        ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q4 =>
          !(decide (q2 < q3) && decide (q3 < q4)) || hasBaseQuad q2 q3 q4))) = true := by
  decide

lemma baseQuad_exists {q2 q3 q4 : ℕ}
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h11 : 11 ≤ q2) (h17 : q2 ≤ 17) (h23' : q2 < q3) (h23 : q3 ≤ 23)
    (h34 : q3 < q4) (h43 : q4 ≤ 43) :
    ∃ k C, (q2, q3, q4, k, C) ∈ baseQuads := by
  have h11_3 : 11 ≤ q3 := by omega
  have h11_4 : 11 ≤ q4 := by omega
  have hmem17 : q2 ∈ ([11, 13, 17] : List ℕ) := by
    interval_cases q2 <;> first | (exfalso; revert hq2; decide) | decide
  have hmem23 : q3 ∈ ([11, 13, 17, 19, 23] : List ℕ) := by
    interval_cases q3 <;> first | (exfalso; revert hq3; decide) | decide
  have hmem43 : q4 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q4 <;> first | (exfalso; revert hq4; decide) | decide
  have h1 := List.all_eq_true.mp all_valid_quads_in_baseQuads q2 hmem17
  have h2 := List.all_eq_true.mp h1 q3 hmem23
  have h3 := List.all_eq_true.mp h2 q4 hmem43
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_lt] at h3
  have hhas : hasBaseQuad q2 q3 q4 = true := by
    rcases h3 with (h | h) | h
    · omega
    · omega
    · exact h
  obtain ⟨⟨a, b, c, k, C⟩, hmem, hcond⟩ := List.any_eq_true.mp hhas
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
  exact ⟨k, C, hmem⟩

def no7SmallDivs : List ℕ :=
  let all := [1, 5, 25].flatMap (fun a =>
    [1, 11].flatMap (fun b =>
      [1, 13].flatMap (fun c =>
        [1, 17].flatMap (fun d =>
          [1, 19].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· ≤ 65))

theorem no7SmallE_ok :
    strictlyInc no7SmallDivs = true ∧
    no7SmallDivs.all (fun d => (25 * 11 * 13 * 17 * 19) % d == 0 && decide (d ≤ 65)) = true ∧
    (List.range 16).all (fun i =>
      let E := 4 * i + 2
      (subsetMask no7SmallDivs).testBit E || E == 2 || E == 10) = true := by
  decide

/- Section 3: smallPrimes, SuffixComplete, dfs4, and checkSmallE -/

def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297]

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


set_option maxRecDepth 200000 in
theorem smallPrimes_props :
    strictlyInc smallPrimes = true ∧
    smallPrimes.all (fun p => decide (7 ≤ p ∧ p ≤ 1297)) = true ∧
    (List.range 646).all (fun k =>
      let p := 2 * k + 7
      !isOddPrimeB p || smallPrimes.contains p) = true := by
  decide

set_option maxRecDepth 200000 in
theorem smallPrimes_len : smallPrimes.length = 208 := by decide

def SuffixComplete (lo : ℕ) (ps : List ℕ) : Prop :=
  7 ≤ lo ∧
  ps.Pairwise (· < ·) ∧
  (∀ x ∈ ps, lo ≤ x ∧ x ≤ 1297) ∧
  (∀ q, q.Prime → Odd q → lo ≤ q → q ≤ 1297 → q ∈ ps)

lemma suffixComplete_smallPrimes : SuffixComplete 7 smallPrimes := by
  refine ⟨le_rfl, strictlyInc_pairwise smallPrimes_props.1, ?_, ?_⟩
  · intro x hx
    have h := List.all_eq_true.mp smallPrimes_props.2.1 x hx
    simpa using h
  · intro q hqp hqo hlo hhi
    obtain ⟨m, hm⟩ := hqo
    have hk : (q - 7) / 2 ∈ List.range 646 := List.mem_range.mpr (by omega)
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

lemma suffixComplete_dropWhile {qmin : ℕ} :
    ∀ {ps : List ℕ} {lo : ℕ},
      SuffixComplete lo ps → SuffixComplete (max lo qmin) (ps.dropWhile (fun x => decide (x < qmin)))
  | [], lo, hs => by
    simp only [List.dropWhile_nil]
    refine ⟨le_trans hs.1 (le_max_left _ _), List.Pairwise.nil, by simp, ?_⟩
    intro q hqp hqo hlo hhi
    exact hs.2.2.2 q hqp hqo (le_trans (le_max_left _ _) hlo) hhi
  | h :: rest, lo, hs => by
    simp only [List.dropWhile_cons]
    by_cases hlt : h < qmin
    · simp only [decide_eq_true hlt]
      have hrec := suffixComplete_dropWhile (qmin := qmin) (suffixComplete_cons hs)
      have hmax : max (h + 1) qmin = max lo qmin := by
        have := (hs.2.2.1 h (by simp)).1; omega
      rwa [hmax] at hrec
    · simp only [decide_eq_false hlt]
      refine ⟨le_trans hs.1 (le_max_left _ _), hs.2.1, ?_, ?_⟩
      · intro x hx
        have h1 := hs.2.2.1 x hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact ⟨by omega, h1.2⟩
        · have := (List.pairwise_cons.mp hs.2.1).1 x hrest
          exact ⟨by omega, h1.2⟩
      · intro q hqp hqo hlo hhi
        exact hs.2.2.2 q hqp hqo (le_trans (le_max_left _ _) hlo) hhi

lemma forall2_drop {R : ℕ → ℕ → Prop} :
    ∀ (n : ℕ) {l1 l2 : List ℕ}, List.Forall₂ R l1 l2 → List.Forall₂ R (l1.drop n) (l2.drop n)
  | 0, _, _, h => by simpa using h
  | _ + 1, [], [], _ => by simp
  | n + 1, _ :: _, _ :: _, h => by
    simp only [List.drop_succ_cons]
    exact forall2_drop n (List.forall₂_cons.mp h).2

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
      by_cases h1297 : q ≤ 1297
      · have hmem := hs.2.2.2 q hqp hqo hqlo h1297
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


lemma cross_succ_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    (qs.map (· + 1)).prod * bs.prod ≤ (bs.map (· + 1)).prod * qs.prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hstep : (q + 1) * b ≤ (b + 1) * q := by nlinarith
    calc (q + 1) * (qs.map (· + 1)).prod * (b * bs.prod)
        = ((q + 1) * b) * ((qs.map (· + 1)).prod * bs.prod) := by ring
      _ ≤ ((b + 1) * q) * ((bs.map (· + 1)).prod * qs.prod) := Nat.mul_le_mul hstep ih
      _ = (b + 1) * (bs.map (· + 1)).prod * (q * qs.prod) := by ring

def listProdNumExp1 : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdNumExp1 ps
    (p * a, (p + 1) * b)

lemma listProdNumExp1_eq (l : List ℕ) : listProdNumExp1 l = (l.prod, (l.map (· + 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdNumExp1, ih]

def quintDivs194 (p2 p3 p4 p5 : ℕ) : List ℕ :=
  let all := [1, 5].flatMap (fun a =>
    [1, 7].flatMap (fun b =>
      [1, p2].flatMap (fun c =>
        [1, p3].flatMap (fun d =>
          [1, p4].flatMap (fun e =>
            [1, p5].map (fun f => a * b * c * d * e * f))))))
  insSort (all.filter (· ≤ 194))

def isSpecialSmallE (E : ℕ) (chosen : List ℕ) : Bool :=
  E == 2 || E == 10 || E == 38 ||
  (E == 34 && ((!chosen.contains 17 && decide (17 < chosen.headD 0)) ||
               (!chosen.contains 11 && decide (11 < chosen.headD 0)))) ||
  (E == 14 && !chosen.contains 13 && decide (13 < chosen.headD 0)) ||
  (E == 22 && !chosen.contains 17 && decide (17 < chosen.headD 0)) ||
  (E == 26 && !chosen.contains 13 && !chosen.contains 19 && decide (19 < chosen.headD 0)) ||
  (E == 30 && !chosen.contains 11 && !chosen.contains 17 && !chosen.contains 23 &&
    !chosen.contains 29 && decide (29 < chosen.headD 0)) ||
  (E == 46 && !chosen.contains 11 && decide (11 < chosen.headD 0)) ||
  (E == 50 && ((!chosen.contains 19 && decide (19 < chosen.headD 0)) ||
               (!chosen.contains 13 && decide (13 < chosen.headD 0)))) ||
  (E == 62 && !chosen.contains 11 && !chosen.contains 19 && decide (19 < chosen.headD 0)) ||
  (E == 74 && !chosen.contains 11 && !chosen.contains 19 && !chosen.contains 29 &&
    !chosen.contains 31 && !chosen.contains 37 && decide (37 < chosen.headD 0))

def checkQuint (chosen : List ℕ) (prod den : ℕ) (ps : List ℕ) : Bool :=
  if ps.length < 6 then false
  else
    let (mp, md) := listProdDen (ps.take 6)
    if 35 * prod * mp ≥ LIMIT then true
    else if 35 * prod * mp ≤ 48 * den * md then true
    else
      match chosen with
      | [p5, p4, p3, p2] =>
        let ds := quintDivs194 p2 p3 p4 p5
        let bits := subsetMask ds
        strictlyInc ds &&
        ds.all (fun d => (35 * prod) % d == 0 && decide (d ≤ 194)) &&
        (List.range 48).all (fun i =>
          let E := 4 * i + 2
          bits.testBit E || isSpecialSmallE E chosen)
      | _ => false

def dfs4 : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | ps, 0, prod, den, chosen => checkQuint chosen prod den ps
  | [], _ + 1, _, _, _ => false
  | q :: rest, r + 1, prod, den, chosen =>
    let need := r + 1 + 6
    if (q :: rest).length < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if 35 * prod * mp ≥ LIMIT then true
      else if 35 * prod * mp ≤ 48 * den * md then true
      else
        dfs4 rest (r + 1) prod den chosen &&
        dfs4 rest r (prod * q) (den * (q - 1)) (q :: chosen)

set_option maxRecDepth 200000 in
theorem dfs4_ok : dfs4 smallPrimes.tail 4 1 1 [] = true := by decide

def checkLastSqExp (E q w s : ℕ) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe ≥ LIMIT then true
    else if s * sp == 2 * w * qe + E then false
    else checkLastSqExp E q w s (qe * q) (sp * q + 1) fuel

def checkLastSq (E : ℕ) (chosenS : List ℕ) (w s : ℕ) : List ℕ → Bool
  | [] => false
  | q :: rest =>
    if w * q * q ≥ LIMIT then true
    else
      let okCur :=
        if E % q != 0 && chosenS.any (fun sg => sg % q == 0) then true
        else checkLastSqExp E q w s (q * q) (q * q + q + 1) 15
      okCur && checkLastSq E chosenS w s rest

def checkLast2Exp1Step (E w s q : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * q * q ≥ LIMIT then true
    else
      let sq1 := s * (q + 1)
      if sq1 * (q + 1) ≤ 2 * w * q * q then true
      else
        let wq2 := 2 * w * q
        let okCur :=
          if sq1 < wq2 then
            let D1 := wq2 - sq1
            if sq1 > E && (sq1 - E) % D1 == 0 then
              let r := (sq1 - E) / D1
              !(decide (r > q) && decide (w * q * r < LIMIT) && isOddPrimeB q)
            else true
          else true
        okCur && checkLast2Exp1Step E w s (q + 2) fuel

def checkLast2Exp1 (E w s : ℕ) (chosenP chosenS : List ℕ) : List ℕ → Bool
  | [] => checkLast2Exp1Step E w s 1299 1500
  | q :: rest =>
    if w * q * q ≥ LIMIT then true
    else
      let sq1 := s * (q + 1)
      if sq1 * (q + 1) ≤ 2 * w * q * q then true
      else
        let okCur :=
          if (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) ||
             chosenP.any (fun r => E % r != 0 && (q + 1) % r == 0) then true
          else
            let wq2 := 2 * w * q
            if sq1 < wq2 then
              let D1 := wq2 - sq1
              if sq1 > E && (sq1 - E) % D1 == 0 then
                let r := (sq1 - E) / D1
                !(decide (r > q) && decide (w * q * r < LIMIT))
              else true
            else true
        okCur && checkLast2Exp1 E w s chosenP chosenS rest

def checkLast2Exp1Wrap (E w s : ℕ) (chosenP chosenS : List ℕ) (ps : List ℕ) : Bool :=
  if s ≥ 2 * w then true
  else
    let A := 2 * w - s
    let qmin := s / A + 1
    if w * qmin * qmin ≥ LIMIT then true
    else if s * (qmin + 1) * (qmin + 1) ≤ 2 * w * qmin * qmin then true
    else checkLast2Exp1 E w s chosenP chosenS (ps.dropWhile (fun x => decide (x < qmin)))

def dfsSmallEExp (E q remMin w s : ℕ)
    (chosenP : List ℕ) (recurse : ℕ → ℕ → ℕ → Bool) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | expFuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let okCur :=
        if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else recurse (w * qe) (s * sp) sp
      okCur && dfsSmallEExp E q remMin w s chosenP recurse (qe * q) (sp * q + 1) expFuel

def hasLenAtLeast : ℕ → List ℕ → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: rest => hasLenAtLeast n rest

lemma hasLenAtLeast_iff : ∀ (n : ℕ) (l : List ℕ), hasLenAtLeast n l = true ↔ n ≤ l.length
  | 0, _ => by simp [hasLenAtLeast]
  | _ + 1, [] => by simp [hasLenAtLeast]
  | n + 1, _ :: rest => by simp [hasLenAtLeast, hasLenAtLeast_iff n rest]

def isLast2Exp1 (left w q : ℕ) (rest : List ℕ) : Bool :=
  left == 0 && (match rest with | r :: _ => decide (w * q * q * r ≥ LIMIT) | [] => false)

def dfsSmallE (E : ℕ) (forb req : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, 0, _, _, _, _ => false
  | [], _, _, _, _, _ => false
  | pmin :: rest, 1, w, s, _, chosenS =>
    if s ≥ 2 * w then true
    else if w * pmin ≥ LIMIT then true
    else if s * pmin ≤ 2 * w * (pmin - 1) then true
    else
      let D := 2 * w - s
      let ok1 :=
        if s > E && (s - E) % D == 0 then
          let q := (s - E) / D
          !(decide (q ≥ pmin) && decide (w * q < LIMIT))
        else true
      ok1 && (if w * pmin * pmin < LIMIT then checkLastSq E chosenS w s (pmin :: rest) else true)
  | q :: rest, left + 2, w, s, chosenP, chosenS =>
    let need := left + 2
    if E % 25 != 0 && w % 25 == 0 && s % 25 == 0 then true
    else if !hasLenAtLeast need (q :: rest) then false
    else if isLast2Exp1 left w q rest then
      checkLast2Exp1Wrap E w s chosenP chosenS (q :: rest)
    else
      let (remMin, remDen) := listProdDen (rest.take (left + 1))
      let mp := q * remMin
      let md := (q - 1) * remDen
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else if w * q * mp ≥ LIMIT && s * (listProdNumExp1 ((q :: rest).take need)).2 ≤ 2 * w * mp then true
      else
        let okSkip :=
          if req.contains q then true
          else dfsSmallE E forb req rest (left + 2) w s chosenP chosenS
        let okTake :=
          if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
          else
            dfsSmallEExp E q remMin w s chosenP
              (fun nw ns sp =>
                dfsSmallE E forb req rest (left + 1) nw ns (q :: chosenP) (sp :: chosenS))
              q (q + 1) 15
        okSkip && okTake

def k5Table : List (ℕ × ℕ) :=
  [(5, 6), (25, 31), (125, 156), (625, 781), (3125, 3906),
   (15625, 19531), (78125, 97656), (390625, 488281), (1953125, 2441406)]

def checkSmallE (E : ℕ) (forb req : List ℕ) : Bool :=
  k5Table.all (fun (w5, s5) =>
    dfsSmallE E forb req smallPrimes 11 w5 s5 [5] [s5])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_fast_ok :
    checkSmallE 2 [] [] = true ∧
    checkSmallE 14 [13] [] = true ∧
    checkSmallE 22 [17] [] = true ∧
    checkSmallE 26 [13, 19] [] = true ∧
    checkSmallE 30 [11, 17, 23, 29] [] = true ∧
    checkSmallE 46 [11] [] = true ∧
    checkSmallE 62 [11, 19] [] = true ∧
    checkSmallE 74 [11, 19, 29, 31, 37] [] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_34_38_ok :
    checkSmallE 34 [17] [] = true ∧
    checkSmallE 34 [11] [] = true ∧
    dfsSmallE 38 [19, 31, 37] [7] smallPrimes 11 5 6 [5] [6] = true ∧
    dfsSmallE 38 [11, 13, 31, 37] [7] smallPrimes 11 5 6 [5] [6] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_50_ok :
    dfsSmallE 50 [19, 29, 37, 43] [7, 13] smallPrimes 11 5 6 [5] [6] = true ∧
    dfsSmallE 50 [13, 37, 43] [7] smallPrimes 11 5 6 [5] [6] = true ∧
    (k5Table.drop 1).all (fun (w5, s5) =>
      dfsSmallE 50 [13, 17, 19] [7] smallPrimes 11 w5 s5 [5] [s5]) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_10_k1_a1_ok :
    dfsSmallE 10 [] [7, 11, 13, 17] smallPrimes 11 5 6 [5] [6] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_10_k1_a2_ok :
    dfsSmallE 10 [17] [7, 11, 13] smallPrimes 11 5 6 [5] [6] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_10_k1_b_ok :
    dfsSmallE 10 [13] [7, 11] smallPrimes 11 5 6 [5] [6] = true ∧
    dfsSmallE 10 [11] [7] smallPrimes 11 5 6 [5] [6] = true ∧
    dfsSmallE 10 [7] [] smallPrimes 11 5 6 [5] [6] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem smallE_10_k2_9_ok :
    (k5Table.drop 1).all (fun (w5, s5) =>
      dfsSmallE 10 [] [] smallPrimes 11 w5 s5 [5] [s5]) = true := by
  decide

/- Section 4: Soundness of dfs4 and checkSmallE -/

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



lemma abundancy_bound_full_5_7 {n : ℕ} {tail' : List ℕ} {k5 k7 : ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant) (hk5 : 1 ≤ k5) (hk7 : 1 ≤ k7)
    (htail'_pw : tail'.Pairwise (· < ·))
    (htail'_pr : ∀ p ∈ tail', p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p)
    (hn_eq : n = 5 ^ k5 * 7 ^ k7 * (tail'.map (fun p => p ^ f p)).prod) :
    48 * (tail'.map (· - 1)).prod < 35 * tail'.prod := by
  have h5p : Nat.Prime 5 := by decide
  have h7p : Nat.Prime 7 := by decide
  have htail'_nd : tail'.Nodup := htail'_pw.imp Nat.ne_of_lt
  have htp_pos : 0 < (tail'.map (fun p => p ^ f p)).prod :=
    List.prod_pos (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact pow_pos (htail'_pr r hr).1.pos _)
  have hn_ge2 : 2 ≤ n := by
    rw [hn_eq]
    have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
    have h71 : 7 ≤ 7 ^ k7 := Nat.le_self_pow (by omega) 7
    have h35 : 35 ≤ 5 ^ k5 * 7 ^ k7 := Nat.mul_le_mul h51 h71
    nlinarith
  have hn_pos : 0 < n := by omega
  have hsig_lt := sigma_mul_prod_pred_lt n hn_ge2
  have hpf_eq : n.primeFactors = (5 :: 7 :: tail').toFinset := by
    ext p
    rw [Nat.mem_primeFactors, List.mem_toFinset]
    constructor
    · rintro ⟨hp, hpdvd, _⟩
      rw [hn_eq] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with h57 | hrest
      · rcases hp.dvd_mul.mp h57 with h5d | h7d
        · have := (Nat.prime_dvd_prime_iff_eq hp h5p).mp (hp.dvd_of_dvd_pow h5d); simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hp h7p).mp (hp.dvd_of_dvd_pow h7d); simp [this]
      · have hp_t := prime_dvd_map_pow_prod hp (fun x hx => (htail'_pr x hx).1) hrest
        simp [hp_t]
    · intro hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | rfl | hp_t
      · exact ⟨h5p, by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _) _, by omega⟩
      · exact ⟨h7p, by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) _) _, by omega⟩
      · refine ⟨(htail'_pr p hp_t).1, ?_, by omega⟩
        rw [hn_eq]
        apply dvd_mul_of_dvd_right
        exact (dvd_pow_self p (by have := (htail'_pr p hp_t).2.2; omega)).trans
          (List.dvd_prod (List.mem_map.mpr ⟨p, hp_t, rfl⟩))
  have hnd57t : (5 :: 7 :: tail').Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, htail'_nd⟩
    · intro hmem; simp only [List.mem_cons] at hmem; rcases hmem with h57 | h5t
      · omega
      · have := (htail'_pr 5 h5t).2.1; omega
    · intro hmem; have := (htail'_pr 7 hmem).2.1; omega
  have hprod_pf : ∏ p ∈ n.primeFactors, p = 35 * tail'.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd57t (g := fun r => r)
    rw [hpf_eq, ← h1]
    simp only [List.map_id_fun', id_eq, List.prod_cons]
    ring
  have hpred_pf : ∏ p ∈ n.primeFactors, (p - 1) = 24 * (tail'.map (· - 1)).prod := by
    rw [hpf_eq, ← prod_map_eq_finset_prod_of_nodup hnd57t]
    simp only [List.map_cons, List.prod_cons]
    ring
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hab : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hden_pos : 0 < (tail'.map (· - 1)).prod :=
    List.prod_pos (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail'_pr r hr).1.two_le; omega)
  have h1 : 48 * (tail'.map (· - 1)).prod * n < 35 * tail'.prod * n := by
    calc 48 * (tail'.map (· - 1)).prod * n
        = (2 * n) * (24 * (tail'.map (· - 1)).prod) := by ring
      _ < sigma 1 n * (24 * (tail'.map (· - 1)).prod) :=
          Nat.mul_lt_mul_of_pos_right hab (by positivity)
      _ < n * (35 * tail'.prod) := hsig_lt
      _ = 35 * tail'.prod * n := by ring
  exact (Nat.mul_lt_mul_right hn_pos).mp h1

lemma dfs4_lim_contra {n k5 k7 lo prod : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (hn_lim : n < LIMIT) (hk5 : 1 ≤ k5) (hk7 : 1 ≤ k7)
    (hsuf : SuffixComplete lo ps)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 1 ≤ f p)
    (hprod_eq : prod = chosen.prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 ^ k5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hlim : 35 * prod * (listProdDen (ps.take rem.length)).1 ≥ LIMIT) :
    False := by
  rw [listProdDen_eq] at hlim
  dsimp only at hlim
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => let h := hrem_pr p hp; ⟨h.1, h.2.1, h.2.2.1⟩) hlen
  have hple := prod_le_of_forall2 hf2
  have hch_le : chosen.prod ≤ (chosen.reverse.map (fun p => p ^ f p)).prod := by
    rw [← List.prod_reverse]
    exact list_prod_le_pow_prod (fun x hx => ⟨(hch_pr x (List.mem_reverse.mp hx)).1.pos,
      (hch_pr x (List.mem_reverse.mp hx)).2⟩)
  have hrem_le : rem.prod ≤ (rem.map (fun p => p ^ f p)).prod :=
    list_prod_le_pow_prod (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩)
  have h57 : 35 ≤ 5 ^ k5 * 7 ^ k7 := by
    have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
    have h71 : 7 ≤ 7 ^ k7 := Nat.le_self_pow (by omega) 7
    nlinarith
  have hge : 35 * prod * (ps.take rem.length).prod ≤ n := by
    rw [hn_eq, List.map_append, List.prod_append, hprod_eq]
    calc 35 * chosen.prod * (ps.take rem.length).prod
        ≤ 35 * chosen.prod * rem.prod := Nat.mul_le_mul_left _ hple
      _ ≤ (5 ^ k5 * 7 ^ k7) * ((chosen.reverse.map (fun p => p ^ f p)).prod *
            (rem.map (fun p => p ^ f p)).prod) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul h57 (Nat.mul_le_mul hch_le hrem_le)
  omega

lemma dfs4_ab_contra {n k5 k7 lo prod den : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (ha : n.Abundant) (hk5 : 1 ≤ k5) (hk7 : 1 ≤ k7)
    (hsuf : SuffixComplete lo ps)
    (hfull_pw : (chosen.reverse ++ rem).Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p)
    (hlo11 : 11 ≤ lo)
    (hprod_eq : prod = chosen.prod)
    (hden_eq : den = (chosen.map (· - 1)).prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 ^ k5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hab_cut : 35 * prod * (listProdDen (ps.take rem.length)).1 ≤
      48 * den * (listProdDen (ps.take rem.length)).2) :
    False := by
  rw [listProdDen_eq] at hab_cut
  have hfull_pr : ∀ p ∈ chosen.reverse ++ rem, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p := by
    intro p hp
    rcases List.mem_append.mp hp with hc | hr
    · exact hch_pr p (List.mem_reverse.mp hc)
    · have h := hrem_pr p hr; exact ⟨h.1, by omega, h.2.2.2⟩
  have hab := abundancy_bound_full_5_7 ha hk5 hk7 hfull_pw hfull_pr hn_eq
  have hrem_pw : rem.Pairwise (· < ·) := (List.pairwise_append.mp hfull_pw).2.1
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => let h := hrem_pr p hp; ⟨h.1, h.2.1, h.2.2.1⟩) hlen
  have hcross := cross_le_of_forall2 hf2 (fun b hb => by
    have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
  have hfull_prod : (chosen.reverse ++ rem).prod = prod * rem.prod := by
    rw [List.prod_append, List.prod_reverse, hprod_eq]
  have hfull_den : ((chosen.reverse ++ rem).map (· - 1)).prod = den * (rem.map (· - 1)).prod := by
    rw [List.map_append, List.prod_append, List.map_reverse, List.prod_reverse, hden_eq]
  rw [hfull_prod, hfull_den] at hab
  have hmd_pos : 0 < ((ps.take rem.length).map (· - 1)).prod :=
    List.prod_pos (fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
  have hrem_den_pos : 0 < (rem.map (· - 1)).prod :=
    List.prod_pos (fun x hx => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (hrem_pr r hr).1.two_le; omega)
  have h1 : 48 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod <
      35 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by
    calc 48 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod
        = (48 * (den * (rem.map (· - 1)).prod)) * ((ps.take rem.length).map (· - 1)).prod := by ring
      _ < (35 * (prod * rem.prod)) * ((ps.take rem.length).map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hmd_pos
      _ = 35 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) := by ring
      _ ≤ 35 * prod * ((ps.take rem.length).prod * (rem.map (· - 1)).prod) :=
          Nat.mul_le_mul_left _ hcross
      _ = 35 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by ring
  have h2 : 35 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod ≤
      48 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod :=
    Nat.mul_le_mul_right _ hab_cut
  omega

lemma dfs4_sound {n k5 k7 : ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant) (hk5 : 1 ≤ k5) (hk7 : 1 ≤ k7)
    (hE_lt : sigma 1 n - 2 * n < 194)
    (hE_mod4 : (sigma 1 n - 2 * n) % 4 = 2) :
    ∀ {ps : List ℕ} {r prod den lo : ℕ} {chosen rem : List ℕ},
      dfs4 ps r prod den chosen = true →
      SuffixComplete lo ps →
      11 ≤ lo →
      (chosen.reverse ++ rem).Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      (∀ p ∈ chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p) →
      prod = chosen.prod →
      den = (chosen.map (· - 1)).prod →
      chosen.length + r = 4 →
      rem.length = r + 6 →
      n = 5 ^ k5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod →
      n.Pseudoperfect ∨ isSpecialSmallE (sigma 1 n - 2 * n) ((chosen.reverse ++ rem).take 4).reverse = true
  | ps, 0, prod, den, lo, chosen, rem, hdfs, hsuf, hlo11, hfull_pw, hrem_pr, hch_pr,
      hprod_eq, hden_eq, hch_len, hrem_len, hn_eq => by
    simp only [dfs4, checkQuint] at hdfs
    by_cases hps_len : ps.length < 6
    · rw [if_pos hps_len] at hdfs; simp at hdfs
    rw [if_neg hps_len] at hdfs
    have hrem6 : rem.length = 6 := by omega
    by_cases hlim : 35 * prod * (listProdDen (ps.take 6)).1 ≥ LIMIT
    · exact False.elim (dfs4_lim_contra hn_lim hk5 hk7 hsuf (List.pairwise_append.mp hfull_pw).2.1
        hrem_pr (fun p hp => ⟨(hch_pr p hp).1, (hch_pr p hp).2.2⟩) hprod_eq (by omega) hn_eq (hrem6 ▸ hlim))
    rw [if_neg hlim] at hdfs
    by_cases hab_cut : 35 * prod * (listProdDen (ps.take 6)).1 ≤ 48 * den * (listProdDen (ps.take 6)).2
    · exact False.elim (dfs4_ab_contra ha hk5 hk7 hsuf hfull_pw hrem_pr hch_pr hlo11
        hprod_eq hden_eq (by omega) hn_eq (hrem6 ▸ hab_cut))
    rw [if_neg hab_cut] at hdfs
    rcases chosen with _ | ⟨p5, _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | _⟩⟩⟩⟩ <;> try (simp at hch_len)
    simp only [Bool.and_eq_true] at hdfs
    obtain ⟨⟨hinc, hdvd⟩, hallE⟩ := hdfs
    set E := sigma 1 n - 2 * n
    have hi_mem : (E - 2) / 4 ∈ List.range 48 := List.mem_range.mpr (by omega)
    have hE_ok := List.all_eq_true.mp hallE ((E - 2) / 4) hi_mem
    have hE_eq : 4 * ((E - 2) / 4) + 2 = E := by omega
    rw [hE_eq] at hE_ok
    rcases Bool.or_eq_true_iff.mp hE_ok with hbit | hspec
    · left
      have hnd_ds : (quintDivs194 p2 p3 p4 p5).Nodup := strictlyInc_nodup hinc
      obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit hnd_ds hbit
      have h35p_dvd_n : 35 * prod ∣ n := by
        rw [hn_eq, List.map_append, List.prod_append, hprod_eq]
        have h57 : 35 ∣ 5 ^ k5 * 7 ^ k7 :=
          mul_dvd_mul (dvd_pow_self 5 (by omega)) (dvd_pow_self 7 (by omega))
        have hch_dvd : [p5, p4, p3, p2].prod ∣ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
          rw [← List.prod_reverse]
          have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ f p) → l.prod ∣ (l.map (fun p => p ^ f p)).prod := by
            intro l hl; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.prod_cons]
              exact mul_dvd_mul (dvd_pow_self a (by have := hl a (by simp); omega))
                (ih (fun x hx => hl x (by simp [hx])))
          exact haux [p5, p4, p3, p2].reverse (fun x hx => (hch_pr x (List.mem_reverse.mp hx)).2.2)
        exact mul_dvd_mul h57 (dvd_mul_of_dvd_left hch_dvd _)
      have h194_lt_n : 194 < n := by
        have h57 : 35 ≤ 5 ^ k5 * 7 ^ k7 := by
          have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
          have h71 : 7 ≤ 7 ^ k7 := Nat.le_self_pow (by omega) 7
          nlinarith
        have hprod_ge : 11 ≤ (([p5, p4, p3, p2].reverse ++ rem).map (fun p => p ^ f p)).prod := by
          rw [List.map_append, List.prod_append]
          have hch_ge : 11 ≤ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
            have hp5_mem : p5 ∈ [p5, p4, p3, p2].reverse := List.mem_reverse.mpr (by simp)
            have hp5_11 := (hch_pr p5 (by simp)).2.1
            have hp5_f := (hch_pr p5 (by simp)).2.2
            have h1 : p5 ≤ p5 ^ f p5 := Nat.le_self_pow (by omega) p5
            have h2 : p5 ^ f p5 ∣ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod :=
              List.dvd_prod (List.mem_map.mpr ⟨p5, hp5_mem, rfl⟩)
            have hpos : 0 < ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod :=
              List.prod_pos (fun x hx => by
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
                exact pow_pos (hch_pr r (List.mem_reverse.mp hr)).1.pos _)
            exact le_trans hp5_11 (le_trans h1 (Nat.le_of_dvd hpos h2))
          have hrem_pos : 0 < (rem.map (fun p => p ^ f p)).prod :=
            List.prod_pos (fun x hx => by
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact pow_pos (hrem_pr r hr).1.pos _)
          nlinarith
        rw [hn_eq]; nlinarith
      refine pseudoperfect_of_excess_subset ha (t := t) ?_ ?_
      · intro d hd
        have hd_ds := List.mem_toFinset.mp (ht hd)
        have hd_ok := List.all_eq_true.mp hdvd d hd_ds
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd_ok
        exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hd_ok.1).trans h35p_dvd_n, by omega⟩
      · rw [hsum, ← sigma_one_apply]
    · right
      have htake4 : (([p5, p4, p3, p2].reverse ++ rem).take 4).reverse = [p5, p4, p3, p2] := by
        simp
      rw [htake4]
      exact hspec
  | [], r + 1, _, _, _, _, _, hdfs, _, _, _, _, _, _, _, _, _, _ => by simp [dfs4] at hdfs
  | q :: rest, r + 1, prod, den, lo, chosen, rem, hdfs, hsuf, hlo11, hfull_pw, hrem_pr, hch_pr,
      hprod_eq, hden_eq, hch_len, hrem_len, hn_eq => by
    simp only [dfs4] at hdfs
    by_cases hlen_lt : (q :: rest).length < r + 1 + 6
    · rw [if_pos hlen_lt] at hdfs; simp at hdfs
    rw [if_neg hlen_lt] at hdfs
    by_cases hlim : 35 * prod * (listProdDen ((q :: rest).take (r + 1 + 6))).1 ≥ LIMIT
    · exact False.elim (dfs4_lim_contra hn_lim hk5 hk7 hsuf (List.pairwise_append.mp hfull_pw).2.1
        hrem_pr (fun p hp => ⟨(hch_pr p hp).1, (hch_pr p hp).2.2⟩) hprod_eq (by omega) hn_eq (hrem_len ▸ hlim))
    rw [if_neg hlim] at hdfs
    by_cases hab_cut : 35 * prod * (listProdDen ((q :: rest).take (r + 1 + 6))).1 ≤
        48 * den * (listProdDen ((q :: rest).take (r + 1 + 6))).2
    · exact False.elim (dfs4_ab_contra ha hk5 hk7 hsuf hfull_pw hrem_pr hch_pr hlo11
        hprod_eq hden_eq (by omega) hn_eq (hrem_len ▸ hab_cut))
    rw [if_neg hab_cut] at hdfs
    obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hdfs
    rcases hrem_c : rem with _ | ⟨h, rem'⟩
    · simp [hrem_c] at hrem_len
    · have hh_pr := hrem_pr h (by rw [hrem_c]; simp)
      have hq_le_h : q ≤ h := by
        by_cases h1297 : h ≤ 1297
        · have hmem := hsuf.2.2.2 h hh_pr.1 hh_pr.2.1 hh_pr.2.2.1 h1297
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsuf.2.1).1 h hrest).le
        · have := (hsuf.2.2.1 q (by simp)).2; omega
      by_cases hqh : q = h
      · subst hqh
        have hfull_eq : (q :: chosen).reverse ++ rem' = chosen.reverse ++ (q :: rem') := by
          simp [List.reverse_cons, List.append_assoc]
        have hrem'_pr : ∀ p ∈ rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          have h1 := hrem_pr p (by rw [hrem_c]; simp [hp])
          have hrem_pw := (List.pairwise_append.mp (hrem_c ▸ hfull_pw)).2.1
          have hqp := (List.pairwise_cons.mp hrem_pw).1 p hp
          exact ⟨h1.1, h1.2.1, by omega, h1.2.2.2⟩
        have hch'_pr : ∀ p ∈ q :: chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact ⟨hh_pr.1, by omega, hh_pr.2.2.2⟩
          · exact hch_pr p hmem
        have hres := dfs4_sound hn_lim ha hk5 hk7 hE_lt hE_mod4 htake (suffixComplete_cons hsuf)
          (by have := (hsuf.2.2.1 q (by simp)).1; omega)
          (hfull_eq.symm ▸ hrem_c ▸ hfull_pw) hrem'_pr hch'_pr
          (by rw [List.prod_cons, hprod_eq, mul_comm])
          (by rw [List.map_cons, List.prod_cons, hden_eq, mul_comm])
          (by simp; omega) (by simp [hrem_c] at hrem_len; omega)
          (by rw [hfull_eq, ← hrem_c]; exact hn_eq)
        simpa [hfull_eq] using hres
      · have hq_lt_h : q + 1 ≤ h := by omega
        have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          have h1 := hrem_pr p (by rw [hrem_c]; exact hp)
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨h1.1, h1.2.1, hq_lt_h, h1.2.2.2⟩
          · have hrem_pw := (List.pairwise_append.mp (hrem_c ▸ hfull_pw)).2.1
            have hhp := (List.pairwise_cons.mp hrem_pw).1 p hp'
            exact ⟨h1.1, h1.2.1, by omega, h1.2.2.2⟩
        exact dfs4_sound hn_lim ha hk5 hk7 hE_lt hE_mod4 hskip (suffixComplete_cons hsuf)
          (by have := (hsuf.2.2.1 q (by simp)).1; omega)
          (hrem_c ▸ hfull_pw) hrem_pr' hch_pr hprod_eq hden_eq hch_len (hrem_c ▸ hrem_len) (hrem_c ▸ hn_eq)

lemma checkLastSqExp_sound {E q w s m : ℕ} :
    ∀ {fuel k qe sp : ℕ},
      checkLastSqExp E q w s qe sp fuel = true →
      q.Prime → 2 ≤ k → k ≤ m →
      qe = q ^ k → sp = sigma 1 (q ^ k) →
      w * q ^ m < LIMIT →
      s * sigma 1 (q ^ m) = 2 * (w * q ^ m) + E →
      False
  | 0, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [checkLastSqExp] at hchk
  | fuel + 1, k, qe, sp, hchk, hq, hk2, hkm, hqe, hsp, hlim, heq => by
    simp only [checkLastSqExp] at hchk
    have hqe_le : qe ≤ q ^ m := by rw [hqe]; exact Nat.pow_le_pow_right hq.pos hkm
    have hlim_cur : w * qe < LIMIT := by
      have : w * qe ≤ w * q ^ m := Nat.mul_le_mul_left w hqe_le
      omega
    rw [if_neg (by omega)] at hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hqe, hsp] at hchk
      have : (s * sigma 1 (q ^ k) == 2 * w * q ^ k + E) = true := by
        rw [beq_iff_eq]; linarith
      rw [if_pos this] at hchk
      simp at hchk
    · by_cases hif : (s * sp == 2 * w * qe + E) = true
      · rw [if_pos hif] at hchk; simp at hchk
      · rw [if_neg hif] at hchk
        exact checkLastSqExp_sound (k := k + 1) hchk hq (by omega) (by omega)
          (by rw [hqe, pow_succ]) (by rw [hsp, sigma_prime_pow_succ hq]) hlim heq

lemma checkLastSq_sound {n E w q m : ℕ} {chosenS : List ℕ}
    (hn_lim : n < LIMIT) (hsig_n : sigma 1 n = 2 * n + E)
    (hq : q.Prime) (hqo : Odd q) (hm : 2 ≤ m)
    (hqw : ¬ q ∣ w) (hn_eq : n = w * q ^ m)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {ps : List ℕ} {lo : ℕ},
      checkLastSq E chosenS w (sigma 1 w) ps = true →
      SuffixComplete lo ps →
      lo ≤ q →
      False
  | [], _, hchk, _, _ => by simp [checkLastSq] at hchk
  | p :: rest, lo, hchk, hsuf, hloq => by
    simp only [checkLastSq] at hchk
    have hp_le_q : p ≤ q := by
      by_cases h1297 : q ≤ 1297
      · have hmem := hsuf.2.2.2 q hq hqo hloq h1297
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
      · have := (hsuf.2.2.1 p (by simp)).2; omega
    have hlim_cur : w * p * p < LIMIT := by
      have hp2 : p * p ≤ q ^ m := by
        calc p * p ≤ q * q := Nat.mul_le_mul hp_le_q hp_le_q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ m := Nat.pow_le_pow_right hq.pos hm
      have : w * p * p ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : p = q
    · subst heq
      have hcop : Nat.Coprime w (p ^ m) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right m
      have hsn : sigma 1 n = sigma 1 w * sigma 1 (p ^ m) := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
      have hsw_dvd : sigma 1 w ∣ sigma 1 n := hsn ▸ dvd_mul_right _ _
      have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) w
      have hnot_chS : (E % p != 0 && chosenS.any (fun sg => sg % p == 0)) = false := by
        rw [Bool.eq_false_iff]; intro hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hc
        obtain ⟨hEp, sg, hsg, hmod⟩ := hc
        have hp_dvd_sn : p ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod).trans ((hchS sg hsg).trans hsw_dvd)
        rw [hsig_n] at hp_dvd_sn
        have hp_dvd_E : p ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp hp_dvd_sn
        exact hEp (Nat.mod_eq_zero_of_dvd hp_dvd_E)
      rw [hnot_chS] at hokCur
      simp only [Bool.false_eq_true, ite_false] at hokCur
      have hs2 : p * p + p + 1 = sigma 1 (p ^ 2) := by
        have h1 : sigma 1 (p ^ 1) = p + 1 := sigma_one_prime_pow_one hq
        rw [sigma_prime_pow_succ hq 1, h1]; ring
      exact checkLastSqExp_sound hokCur hq le_rfl hm (sq p).symm hs2
        (hn_eq ▸ hn_lim) (by rw [← hsn, hsig_n, hn_eq])
    · exact checkLastSq_sound hn_lim hsig_n hq hqo hm hqw hn_eq hchS hnext
        (suffixComplete_cons hsuf) (by omega)


lemma checkLast2Exp1Step_sound {n E w q r : ℕ}
    (hn_lim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) (hE_pos : 0 < E)
    (hw_pos : 0 < w)
    (hq : q.Prime) (hqo : Odd q) (hr : r.Prime) (hqr : q < r)
    (hqw : ¬ q ∣ w) (hrw : ¬ r ∣ w)
    (hn_eq : n = w * (q * r)) :
    ∀ {p fuel : ℕ},
      checkLast2Exp1Step E w (sigma 1 w) p fuel = true →
      Odd p →
      p ≤ q →
      False
  | _, 0, hchk, _, _ => by simp [checkLast2Exp1Step] at hchk
  | p, fuel + 1, hchk, hpo, hp_le_q => by
    simp only [checkLast2Exp1Step] at hchk
    have hlim_cur : w * p * p < LIMIT := by
      have hp2 : p * p ≤ q * r := Nat.mul_le_mul hp_le_q (le_trans hp_le_q hqr.le)
      have : w * p * p ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    rw [if_neg (by omega)] at hchk
    have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (Nat.ne_of_lt hqr)
    have hcop_w : Nat.Coprime w (q * r) :=
      Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr hqw).symm (hr.coprime_iff_not_dvd.mpr hrw).symm
    have hsn : sigma 1 n = sigma 1 w * ((q + 1) * (r + 1)) := by
      have hsq : sigma 1 q = q + 1 := by simpa using sigma_one_prime_pow_one hq
      have hsr : sigma 1 r = r + 1 := by simpa using sigma_one_prime_pow_one hr
      rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_qr, hsq, hsr]
    have hp_pos : 0 < p := by obtain ⟨m, rfl⟩ := hpo; omega
    have hab_cur : 2 * w * p * p < sigma 1 w * (p + 1) * (p + 1) := by
      have hab_qr : 2 * w * (q * r) < sigma 1 w * ((q + 1) * (r + 1)) := by
        rw [← hsn, hsig_n, hn_eq]; linarith
      have h1 : (q + 1) * p ≤ (p + 1) * q := by nlinarith
      have h2 : (r + 1) * p ≤ (p + 1) * r := by nlinarith
      have h3 : (q + 1) * (r + 1) * (p * p) ≤ (p + 1) * (p + 1) * (q * r) := by
        calc (q + 1) * (r + 1) * (p * p) = ((q + 1) * p) * ((r + 1) * p) := by ring
          _ ≤ ((p + 1) * q) * ((p + 1) * r) := Nat.mul_le_mul h1 h2
          _ = (p + 1) * (p + 1) * (q * r) := by ring
      have h4 : 2 * w * p * p * (q * r) < sigma 1 w * (p + 1) * (p + 1) * (q * r) := by
        calc 2 * w * p * p * (q * r) = (2 * w * (q * r)) * (p * p) := by ring
          _ < (sigma 1 w * ((q + 1) * (r + 1))) * (p * p) :=
              Nat.mul_lt_mul_of_pos_right hab_qr (Nat.mul_pos hp_pos hp_pos)
          _ = sigma 1 w * ((q + 1) * (r + 1) * (p * p)) := by ring
          _ ≤ sigma 1 w * ((p + 1) * (p + 1) * (q * r)) := Nat.mul_le_mul_left _ h3
          _ = sigma 1 w * (p + 1) * (p + 1) * (q * r) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hq.pos hr.pos)).mp h4
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : p = q
    · subst heq
      have hwq_pdiv : w * p ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨r, by rw [hn_eq]; ring⟩, ?_⟩
        rw [hn_eq, ← mul_assoc]
        have hr1 : 1 < r := hr.one_lt
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr1 (Nat.mul_pos hw_pos hq.pos)
      have hwq_def : sigma 1 (w * p) < 2 * (w * p) := by
        have hd := hprim (w * p) hwq_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hsig_wp : sigma 1 (w * p) = sigma 1 w * (p + 1) := by
        have hsp : sigma 1 p = p + 1 := by simpa using sigma_one_prime_pow_one hq
        rw [isMultiplicative_sigma.map_mul_of_coprime (hq.coprime_iff_not_dvd.mpr hqw).symm, hsp]
      rw [hsig_wp] at hwq_def
      have hlt : sigma 1 w * (p + 1) < 2 * w * p := by linarith
      rw [if_pos hlt] at hokCur
      set sq1 := sigma 1 w * (p + 1)
      set D1 := 2 * w * p - sq1
      have hD1_pos : 0 < D1 := by omega
      have hD1r : D1 * r + E = sq1 := by
        have heq_n : sq1 * (r + 1) = 2 * w * p * r + E := by
          have : sigma 1 n = sq1 * (r + 1) := by rw [hsn]; dsimp only [sq1]; ring
          rw [this, hn_eq] at hsig_n; linarith
        dsimp only [D1]
        zify [hlt.le] at heq_n ⊢
        nlinarith
      have hsq1_gt_E : E < sq1 := by nlinarith
      have hmod : (sq1 - E) % D1 = 0 := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_mod_left]
      have hdiv : (sq1 - E) / D1 = r := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_div_cancel _ hD1_pos]
      have hcond : (decide (sq1 > E) && ((sq1 - E) % D1 == 0)) = true := by
        simp [hsq1_gt_E, hmod]
      rw [if_pos hcond] at hokCur
      have hwpr : w * p * r < LIMIT := by rw [hn_eq, ← mul_assoc] at hn_lim; exact hn_lim
      have hprb : isOddPrimeB p = true := isOddPrimeB_of_prime hq hqo
      simp [hdiv, hqr, hwpr, hprb] at hokCur
    · have hp2_le : p + 2 ≤ q := by
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb⟩ := hqo
        omega
      have hp2_odd : Odd (p + 2) := by obtain ⟨a, rfl⟩ := hpo; exact ⟨a + 1, by ring⟩
      exact checkLast2Exp1Step_sound hn_lim hprim hsig_n hE_pos hw_pos hq hqo hr hqr hqw hrw hn_eq
        hnext hp2_odd hp2_le

lemma checkLast2Exp1_sound {n E w q r : ℕ} {chosenP chosenS : List ℕ}
    (hn_lim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) (hE_pos : 0 < E)
    (hw_pos : 0 < w)
    (hq : q.Prime) (hqo : Odd q) (hr : r.Prime) (hqr : q < r)
    (hqw : ¬ q ∣ w) (hrw : ¬ r ∣ w)
    (hn_eq : n = w * (q * r))
    (hchP : ∀ x ∈ chosenP, x ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {ps : List ℕ} {lo : ℕ},
      checkLast2Exp1 E w (sigma 1 w) chosenP chosenS ps = true →
      SuffixComplete lo ps →
      lo ≤ q →
      False
  | [], lo, hchk, hsuf, hloq => by
    simp only [checkLast2Exp1] at hchk
    have hq_gt : 1297 < q := by
      by_contra hle
      have := hsuf.2.2.2 q hq hqo hloq (by omega)
      simp at this
    have hq_ge : 1299 ≤ q := by obtain ⟨m, hm⟩ := hqo; omega
    exact checkLast2Exp1Step_sound hn_lim hprim hsig_n hE_pos hw_pos hq hqo hr hqr hqw hrw hn_eq
      hchk ⟨649, by norm_num⟩ hq_ge
  | p :: rest, lo, hchk, hsuf, hloq => by
    simp only [checkLast2Exp1] at hchk
    have hp_le_q : p ≤ q := by
      by_cases h1297 : q ≤ 1297
      · have hmem := hsuf.2.2.2 q hq hqo hloq h1297
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
      · have := (hsuf.2.2.1 p (by simp)).2; omega
    have hlim_cur : w * p * p < LIMIT := by
      have hp2 : p * p ≤ q * r := Nat.mul_le_mul hp_le_q (le_trans hp_le_q hqr.le)
      have : w * p * p ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    rw [if_neg (by omega)] at hchk
    have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (Nat.ne_of_lt hqr)
    have hcop_w : Nat.Coprime w (q * r) :=
      Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr hqw).symm (hr.coprime_iff_not_dvd.mpr hrw).symm
    have hsn : sigma 1 n = sigma 1 w * ((q + 1) * (r + 1)) := by
      have hsq : sigma 1 q = q + 1 := by simpa using sigma_one_prime_pow_one hq
      have hsr : sigma 1 r = r + 1 := by simpa using sigma_one_prime_pow_one hr
      rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_qr, hsq, hsr]
    have hab_cur : 2 * w * p * p < sigma 1 w * (p + 1) * (p + 1) := by
      have hab_qr : 2 * w * (q * r) < sigma 1 w * ((q + 1) * (r + 1)) := by
        rw [← hsn, hsig_n, hn_eq]; linarith
      have h1 : (q + 1) * p ≤ (p + 1) * q := by nlinarith
      have h2 : (r + 1) * p ≤ (p + 1) * r := by nlinarith
      have h3 : (q + 1) * (r + 1) * (p * p) ≤ (p + 1) * (p + 1) * (q * r) := by
        calc (q + 1) * (r + 1) * (p * p) = ((q + 1) * p) * ((r + 1) * p) := by ring
          _ ≤ ((p + 1) * q) * ((p + 1) * r) := Nat.mul_le_mul h1 h2
          _ = (p + 1) * (p + 1) * (q * r) := by ring
      have hp_pos : 0 < p := by have := (hsuf.2.2.1 p (by simp)).1; have := hsuf.1; omega
      have h4 : 2 * w * p * p * (q * r) < sigma 1 w * (p + 1) * (p + 1) * (q * r) := by
        calc 2 * w * p * p * (q * r) = (2 * w * (q * r)) * (p * p) := by ring
          _ < (sigma 1 w * ((q + 1) * (r + 1))) * (p * p) :=
              Nat.mul_lt_mul_of_pos_right hab_qr (Nat.mul_pos hp_pos hp_pos)
          _ = sigma 1 w * ((q + 1) * (r + 1) * (p * p)) := by ring
          _ ≤ sigma 1 w * ((p + 1) * (p + 1) * (q * r)) := Nat.mul_le_mul_left _ h3
          _ = sigma 1 w * (p + 1) * (p + 1) * (q * r) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hq.pos hr.pos)).mp h4
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : p = q
    · subst heq
      have hnot_skip : ((E % p != 0 && chosenS.any (fun sg => sg % p == 0)) ||
          chosenP.any (fun r' => E % r' != 0 && (p + 1) % r' == 0)) = false := by
        rw [Bool.eq_false_iff]; intro hc
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hc
        rcases hc with ⟨hEp, sg, hsg, hmod⟩ | ⟨r', hr', hEr', hmod⟩
        · have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_mul_right p r) w
          have hps : p ∣ sigma 1 n := by
            rw [hsn]; exact dvd_mul_of_dvd_left ((Nat.dvd_of_mod_eq_zero hmod).trans (hchS sg hsg)) _
          rw [hsig_n] at hps
          exact hEp (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp hps))
        · have hrn : r' ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (hchP r' hr') _
          have hrs : r' ∣ sigma 1 n := by
            rw [hsn]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hmod) _) _
          rw [hsig_n] at hrs
          exact hEr' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hrn 2)).mp hrs))
      rw [hnot_skip, if_neg (by decide)] at hokCur
      have hwq_pdiv : w * p ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨r, by rw [hn_eq]; ring⟩, ?_⟩
        rw [hn_eq, ← mul_assoc]
        have hr1 : 1 < r := hr.one_lt
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr1 (Nat.mul_pos hw_pos hq.pos)
      have hwq_def : sigma 1 (w * p) < 2 * (w * p) := by
        have hd := hprim (w * p) hwq_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hsig_wp : sigma 1 (w * p) = sigma 1 w * (p + 1) := by
        have hsp : sigma 1 p = p + 1 := by simpa using sigma_one_prime_pow_one hq
        rw [isMultiplicative_sigma.map_mul_of_coprime (hq.coprime_iff_not_dvd.mpr hqw).symm, hsp]
      rw [hsig_wp] at hwq_def
      have hlt : sigma 1 w * (p + 1) < 2 * w * p := by linarith
      rw [if_pos hlt] at hokCur
      set sq1 := sigma 1 w * (p + 1)
      set D1 := 2 * w * p - sq1
      have hD1_pos : 0 < D1 := by omega
      have hD1r : D1 * r + E = sq1 := by
        have heq_n : sq1 * (r + 1) = 2 * w * p * r + E := by
          have : sigma 1 n = sq1 * (r + 1) := by rw [hsn]; dsimp only [sq1]; ring
          rw [this, hn_eq] at hsig_n; linarith
        dsimp only [D1]
        zify [hlt.le] at heq_n ⊢
        nlinarith
      have hsq1_gt_E : E < sq1 := by nlinarith
      have hmod : (sq1 - E) % D1 = 0 := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_mod_left]
      have hdiv : (sq1 - E) / D1 = r := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_div_cancel _ hD1_pos]
      have hcond : (decide (sq1 > E) && ((sq1 - E) % D1 == 0)) = true := by
        simp [hsq1_gt_E, hmod]
      rw [if_pos hcond] at hokCur
      have hwpr : w * p * r < LIMIT := by rw [hn_eq, ← mul_assoc] at hn_lim; exact hn_lim
      simp [hdiv, hqr, hwpr] at hokCur
    · exact checkLast2Exp1_sound hn_lim hprim hsig_n hE_pos hw_pos hq hqo hr hqr hqw hrw hn_eq
        hchP hchS hnext (suffixComplete_cons hsuf) (by omega)

lemma checkLast2Exp1Wrap_sound {n E w q r : ℕ} {chosenP chosenS : List ℕ}
    (hn_lim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) (hE_pos : 0 < E)
    (hw_pos : 0 < w)
    (hq : q.Prime) (hqo : Odd q) (hr : r.Prime) (hqr : q < r)
    (hqw : ¬ q ∣ w) (hrw : ¬ r ∣ w)
    (hn_eq : n = w * (q * r))
    (hchP : ∀ x ∈ chosenP, x ∣ w)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w)
    {ps : List ℕ} {lo : ℕ}
    (hchk : checkLast2Exp1Wrap E w (sigma 1 w) chosenP chosenS ps = true)
    (hsuf : SuffixComplete lo ps)
    (hloq : lo ≤ q) :
    False := by
  simp only [checkLast2Exp1Wrap] at hchk
  have hw_pdiv : w ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨q * r, hn_eq⟩, ?_⟩
    have hqr1 : 1 < q * r := by have := hq.two_le; have := hr.two_le; nlinarith
    rw [hn_eq]; exact lt_mul_of_one_lt_right hw_pos hqr1
  have hw_def : sigma 1 w < 2 * w := by
    have hd := hprim w hw_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  rw [if_neg (by omega)] at hchk
  set A := 2 * w - sigma 1 w
  set qmin := sigma 1 w / A + 1
  have hA_pos : 0 < A := by omega
  have hwq_pdiv : w * q ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨r, by rw [hn_eq]; ring⟩, ?_⟩
    rw [hn_eq, ← mul_assoc]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr.one_lt (Nat.mul_pos hw_pos hq.pos)
  have hwq_def : sigma 1 (w * q) < 2 * (w * q) := by
    have hd := hprim (w * q) hwq_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_wq : sigma 1 (w * q) = sigma 1 w * (q + 1) := by
    have hsq : sigma 1 q = q + 1 := by simpa using sigma_one_prime_pow_one hq
    rw [isMultiplicative_sigma.map_mul_of_coprime (hq.coprime_iff_not_dvd.mpr hqw).symm, hsq]
  rw [hsig_wq] at hwq_def
  have hAq : sigma 1 w < A * q := by
    dsimp only [A]
    zify [hw_def.le] at hwq_def ⊢
    nlinarith
  have hqmin_le_q : qmin ≤ q := by
    have : sigma 1 w / A < q := (Nat.div_lt_iff_lt_mul hA_pos).mpr (by rw [mul_comm]; exact hAq)
    omega
  have hlim_qmin : w * qmin * qmin < LIMIT := by
    have h1 : qmin * qmin ≤ q * r := Nat.mul_le_mul hqmin_le_q (le_trans hqmin_le_q hqr.le)
    have h2 : w * qmin * qmin ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w h1
    omega
  rw [if_neg (by omega)] at hchk
  have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (Nat.ne_of_lt hqr)
  have hcop_w : Nat.Coprime w (q * r) :=
    Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr hqw).symm (hr.coprime_iff_not_dvd.mpr hrw).symm
  have hsn : sigma 1 n = sigma 1 w * ((q + 1) * (r + 1)) := by
    have hsq : sigma 1 q = q + 1 := by simpa using sigma_one_prime_pow_one hq
    have hsr : sigma 1 r = r + 1 := by simpa using sigma_one_prime_pow_one hr
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
      isMultiplicative_sigma.map_mul_of_coprime hcop_qr, hsq, hsr]
  have hab_qmin : 2 * w * qmin * qmin < sigma 1 w * (qmin + 1) * (qmin + 1) := by
    have hab_qr : 2 * w * (q * r) < sigma 1 w * ((q + 1) * (r + 1)) := by
      rw [← hsn, hsig_n, hn_eq]; linarith
    have h1 : (q + 1) * qmin ≤ (qmin + 1) * q := by nlinarith
    have h2 : (r + 1) * qmin ≤ (qmin + 1) * r := by nlinarith
    have h3 : (q + 1) * (r + 1) * (qmin * qmin) ≤ (qmin + 1) * (qmin + 1) * (q * r) := by
      calc (q + 1) * (r + 1) * (qmin * qmin) = ((q + 1) * qmin) * ((r + 1) * qmin) := by ring
        _ ≤ ((qmin + 1) * q) * ((qmin + 1) * r) := Nat.mul_le_mul h1 h2
        _ = (qmin + 1) * (qmin + 1) * (q * r) := by ring
    have hqmin_pos : 0 < qmin := Nat.succ_pos _
    have h4 : 2 * w * qmin * qmin * (q * r) < sigma 1 w * (qmin + 1) * (qmin + 1) * (q * r) := by
      calc 2 * w * qmin * qmin * (q * r) = (2 * w * (q * r)) * (qmin * qmin) := by ring
        _ < (sigma 1 w * ((q + 1) * (r + 1))) * (qmin * qmin) :=
            Nat.mul_lt_mul_of_pos_right hab_qr (Nat.mul_pos hqmin_pos hqmin_pos)
        _ = sigma 1 w * ((q + 1) * (r + 1) * (qmin * qmin)) := by ring
        _ ≤ sigma 1 w * ((qmin + 1) * (qmin + 1) * (q * r)) := Nat.mul_le_mul_left _ h3
        _ = sigma 1 w * (qmin + 1) * (qmin + 1) * (q * r) := by ring
    exact (Nat.mul_lt_mul_right (Nat.mul_pos hq.pos hr.pos)).mp h4
  rw [if_neg (by omega)] at hchk
  exact checkLast2Exp1_sound hn_lim hprim hsig_n hE_pos hw_pos hq hqo hr hqr hqw hrw hn_eq
    hchP hchS hchk (suffixComplete_dropWhile hsuf) (max_le hloq hqmin_le_q)

lemma dfsSmallEExp_sound {E q remMin w s m : ℕ} {chosenP : List ℕ}
    {recurse : ℕ → ℕ → ℕ → Bool} :
    ∀ {expFuel k qe sp : ℕ},
      dfsSmallEExp E q remMin w s chosenP recurse qe sp expFuel = true →
      q.Prime → 1 ≤ k → k ≤ m →
      qe = q ^ k → sp = sigma 1 (q ^ k) →
      w * q ^ m * remMin < LIMIT →
      (∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ m)) →
      s * sigma 1 (q ^ m) < 2 * (w * q ^ m) →
      (recurse (w * q ^ m) (s * sigma 1 (q ^ m)) (sigma 1 (q ^ m)) = true → False) →
      False
  | 0, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [dfsSmallEExp] at hchk
  | expFuel + 1, k, qe, sp, hchk, hq, hk1, hkm, hqe, hsp, hlim, hforb, hdef, hrec => by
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
      have h2 : (chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ k) % r == 0)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        obtain ⟨r, hr, hcond⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        exact hforb r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
      rw [h2] at hokCur
      simp only [Bool.false_eq_true, ite_false] at hokCur
      rw [if_neg (by linarith)] at hokCur
      exact hrec hokCur
    · have hklt : k + 1 ≤ m := by omega
      have hqe' : qe * q = q ^ (k + 1) := by rw [hqe, pow_succ]
      have hsp' : sp * q + 1 = sigma 1 (q ^ (k + 1)) := by rw [hsp, ← sigma_prime_pow_succ hq]
      exact dfsSmallEExp_sound hnext hq (by omega) hklt hqe' hsp' hlim hforb hdef hrec

lemma sigma_pow_list_exp1_eq {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ p ∈ l, p.Prime ∧ f p = 1) →
      sigma 1 (l.map (fun p => p ^ f p)).prod = (l.map (· + 1)).prod
  | [], _, _ => by simp
  | a :: as, hpw, hpr => by
    obtain ⟨ha_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hap, haf⟩ := hpr a (by simp)
    have hcop : Nat.Coprime (a ^ f a) (as.map (fun p => p ^ f p)).prod := by
      apply coprime_list_prod_right
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hrp := (hpr r (by simp [hr])).1
      exact ((Nat.coprime_primes hap hrp).mpr (Nat.ne_of_lt (ha_lt r hr))).pow _ _
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, haf, sigma_one_prime_pow_one hap,
      sigma_pow_list_exp1_eq hpw' (fun p hp => hpr p (by simp [hp]))]

lemma dfsSmallE_sound {n E : ℕ} {forb req : List ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hE_pos : 0 < E) (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hreq_n : ∀ r ∈ req, r.Prime ∧ r ∣ n) :
    ∀ {ps : List ℕ} {left lo w : ℕ} {chosenP chosenS rem : List ℕ},
      dfsSmallE E forb req ps left w (sigma 1 w) chosenP chosenS = true →
      SuffixComplete lo ps →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      rem.length = left →
      0 < w →
      (∀ p ∈ rem, ¬ p ∣ w) →
      (∀ p, p.Prime → p ∣ w → p < lo) →
      (∀ r ∈ chosenP, r ∣ w) →
      (∀ sg ∈ chosenS, sg ∣ sigma 1 w) →
      n = w * (rem.map (fun p => p ^ f p)).prod →
      False := by
  intro ps
  induction ps with
  | nil =>
    intro left lo w chosenP chosenS rem hchk
    cases left <;> simp [dfsSmallE] at hchk
  | cons q rest ih =>
    intro left
    match left with
    | 0 =>
      intro _ _ _ _ _ hchk _ _ _ _ _ _ _ _ _ _
      simp [dfsSmallE] at hchk
    | 1 =>
      intro lo w chosenP chosenS rem hchk hsuf hrem_pw hrem_pr hrem_len hw_pos hrem_nd _ _ hchS hn_eq
      clear ih
      revert hchk hsuf; generalize q = pmin; generalize rest = ps'; intro hchk hsuf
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
            by_cases h1297 : q ≤ 1297
            · have hmem := hsuf.2.2.2 q hq hqo hqlo h1297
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
          obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hchk
          by_cases he1 : f q = 1
          · have hcop : Nat.Coprime w (q ^ 1) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right 1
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
            rw [if_pos hcond] at hok1
            simp [hdiv, hpmin_le_q, hwq] at hok1
          · have hge2 : 2 ≤ f q := by omega
            have hlim2 : w * pmin * pmin < LIMIT := by
              have hq2 : pmin * pmin ≤ q ^ f q := by
                calc pmin * pmin ≤ q * q := Nat.mul_le_mul hpmin_le_q hpmin_le_q
                  _ = q ^ 2 := (sq q).symm
                  _ ≤ q ^ f q := Nat.pow_le_pow_right hq.pos hge2
              have : w * pmin * pmin ≤ n := by
                rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hq2
              omega
            rw [if_pos hlim2] at hok2
            exact checkLastSq_sound hn_lim hsig_n hq hqo hge2 hqw hn_eq hchS hok2 hsuf hqlo
    | left + 2 =>
      intro lo w chosenP chosenS rem hchk hsuf hrem_pw hrem_pr hrem_len hw_pos hrem_nd hw_lt hchP hchS hn_eq
      simp only [dfsSmallE] at hchk
      have h25_ok : (E % 25 != 0 && w % 25 == 0 && sigma 1 w % 25 == 0) = false := by
        rw [Bool.eq_false_iff]; intro hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
        have hwn : w ∣ n := by rw [hn_eq]; exact dvd_mul_right w _
        have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
          apply coprime_list_prod_right
          intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact ((hrem_pr p hp).1.coprime_iff_not_dvd.mpr (hrem_nd p hp)).symm.pow_right _
        have hsn : sigma 1 w ∣ sigma 1 n := by
          rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w]; exact dvd_mul_right _ _
        have h25n : 25 ∣ n := (Nat.dvd_of_mod_eq_zero hc.1.2).trans hwn
        have h25s : 25 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hc.2).trans hsn
        rw [hsig_n] at h25s
        exact hc.1.1 (Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right (dvd_mul_of_dvd_right h25n 2)).mp h25s))
      rw [h25_ok, if_neg (by decide)] at hchk
      have hlen_ge : ¬ (q :: rest).length < left + 2 := by
        intro hlt
        have hhl : hasLenAtLeast (left + 2) (q :: rest) = false := by
          rw [Bool.eq_false_iff]; intro h; have := (hasLenAtLeast_iff _ _).mp h; omega
        rw [hhl] at hchk; simp at hchk
      have hhl_t : hasLenAtLeast (left + 2) (q :: rest) = true :=
        (hasLenAtLeast_iff _ _).mpr (by omega)
      rw [hhl_t] at hchk
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hchk
      by_cases hlast2 : isLast2Exp1 left w q rest = true
      · rw [if_pos hlast2] at hchk
        simp only [isLast2Exp1, Bool.and_eq_true, beq_iff_eq] at hlast2
        obtain ⟨rfl, hr_cond⟩ := hlast2
        cases rest with
        | nil => simp at hr_cond
        | cons r0 rest0 =>
          simp only [decide_eq_true_eq] at hr_cond
          rcases rem with _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩ <;> try (simp at hrem_len)
          obtain ⟨hq1_lt, hrem2_pw⟩ := List.pairwise_cons.mp hrem_pw
          have hq12 : q1 < q2 := hq1_lt q2 (by simp)
          obtain ⟨hq1p, hq1o, hq1lo, hq1f⟩ := hrem_pr q1 (by simp)
          obtain ⟨hq2p, hq2o, hq2lo, hq2f⟩ := hrem_pr q2 (by simp)
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by simp)
          simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero] at hf2
          have hq_le_q1 : q ≤ q1 := (List.forall₂_cons.mp hf2).1
          have hr0_le_q2 : r0 ≤ q2 := (List.forall₂_cons.mp (List.forall₂_cons.mp hf2).2).1
          have hfq1 : f q1 = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ f q1 := by omega
            have hle1 : q * q ≤ q1 ^ f q1 := by
              calc q * q ≤ q1 * q1 := Nat.mul_le_mul hq_le_q1 hq_le_q1
                _ = q1 ^ 2 := (sq q1).symm
                _ ≤ q1 ^ f q1 := Nat.pow_le_pow_right hq1p.pos hge2
            have hle2 : r0 ≤ q2 ^ f q2 := le_trans hr0_le_q2 (Nat.le_self_pow (by omega) q2)
            have htot : w * q * q * r0 ≤ n := by
              rw [hn_eq]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              calc w * q * q * r0 = w * ((q * q) * r0) := by ring
                _ ≤ w * (q1 ^ f q1 * q2 ^ f q2) := Nat.mul_le_mul_left w (Nat.mul_le_mul hle1 hle2)
            omega
          have hfq2 : f q2 = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ f q2 := by omega
            have hle1 : q ≤ q1 ^ f q1 := le_trans hq_le_q1 (Nat.le_self_pow (by omega) q1)
            have hle2 : q * r0 ≤ q2 ^ f q2 := by
              have hqr0 : q ≤ q2 := le_trans hq_le_q1 hq12.le
              calc q * r0 ≤ q2 * q2 := Nat.mul_le_mul hqr0 hr0_le_q2
                _ = q2 ^ 2 := (sq q2).symm
                _ ≤ q2 ^ f q2 := Nat.pow_le_pow_right hq2p.pos hge2
            have htot : w * q * q * r0 ≤ n := by
              rw [hn_eq]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              calc w * q * q * r0 = w * (q * (q * r0)) := by ring
                _ ≤ w * (q1 ^ f q1 * q2 ^ f q2) := Nat.mul_le_mul_left w (Nat.mul_le_mul hle1 hle2)
            omega
          have hn_eq2 : n = w * (q1 * q2) := by
            simpa [hfq1, hfq2] using hn_eq
          exact checkLast2Exp1Wrap_sound hn_lim hprim hsig_n hE_pos hw_pos hq1p hq1o hq2p hq12
            (hrem_nd q1 (by simp)) (hrem_nd q2 (by simp)) hn_eq2 hchP hchS hchk hsuf hq1lo
      · rw [if_neg hlast2] at hchk
        simp only [listProdDen_eq, listProdNumExp1_eq] at hchk
        have hmp_eq : q * (rest.take (left + 1)).prod = ((q :: rest).take (left + 2)).prod := by simp
        have hmd_eq : (q - 1) * ((rest.take (left + 1)).map (· - 1)).prod =
            (((q :: rest).take (left + 2)).map (· - 1)).prod := by simp
        rw [hmp_eq, hmd_eq] at hchk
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
        have hexp1_not : ¬ (decide (w * q * ((q :: rest).take (left + 2)).prod ≥ LIMIT) &&
            decide (sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod ≤
              2 * w * ((q :: rest).take (left + 2)).prod)) = true := by
          intro hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlim_sq, hab_exp1⟩ := hcond
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
          rw [hrem_len] at hf2
          have hmp_le := prod_le_of_forall2 hf2
          have hall_exp1 : ∀ p ∈ rem, f p = 1 := by
            intro p hp
            by_contra hne1
            have hge2 : 2 ≤ f p := by have := (hrem_pr p hp).2.2.2; omega
            have hq_le_p : q ≤ p := by
              have hqlo : lo ≤ p := (hrem_pr p hp).2.2.1
              by_cases h1297 : p ≤ 1297
              · have hmem := hsuf.2.2.2 p (hrem_pr p hp).1 (hrem_pr p hp).2.1 hqlo h1297
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact le_rfl
                · exact ((List.pairwise_cons.mp hsuf.2.1).1 p hrest).le
              · have := (hsuf.2.2.1 q (by simp)).2; omega
            have hpow_ge : p * rem.prod ≤ (rem.map (fun x => x ^ f x)).prod := by
              have haux : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → p ∈ l → 2 ≤ f p →
                  p * l.prod ≤ (l.map (fun x => x ^ f x)).prod := by
                intro l hl hpl hfp2
                induction l with
                | nil => simp at hpl
                | cons a as ih =>
                  simp only [List.prod_cons, List.map_cons]
                  rcases List.mem_cons.mp hpl with rfl | hmem
                  · have h1 : p * p ≤ p ^ f p := by
                      calc p * p = p ^ 2 := (sq p).symm
                        _ ≤ p ^ f p := Nat.pow_le_pow_right (hl p (by simp)).1 hfp2
                    have h2 := list_prod_le_pow_prod (f := f) (l := as) (fun x hx => hl x (by simp [hx]))
                    calc p * (p * as.prod) = (p * p) * as.prod := by ring
                      _ ≤ p ^ f p * (as.map (fun x => x ^ f x)).prod := Nat.mul_le_mul h1 h2
                  · have h1 : a ≤ a ^ f a := Nat.le_self_pow (by have := (hl a (by simp)).2; omega) a
                    have h2 := ih (fun x hx => hl x (by simp [hx])) hmem
                    calc p * (a * as.prod) = a * (p * as.prod) := by ring
                      _ ≤ a ^ f a * (as.map (fun x => x ^ f x)).prod := Nat.mul_le_mul h1 h2
              exact haux rem (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩) hp hge2
            have htot : w * q * ((q :: rest).take (left + 2)).prod ≤ n := by
              rw [hn_eq]
              calc w * q * ((q :: rest).take (left + 2)).prod
                  = w * (q * ((q :: rest).take (left + 2)).prod) := by ring
                _ ≤ w * (p * rem.prod) := Nat.mul_le_mul_left w (Nat.mul_le_mul hq_le_p hmp_le)
                _ ≤ w * (rem.map (fun x => x ^ f x)).prod := Nat.mul_le_mul_left w hpow_ge
            omega
          have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
            apply coprime_list_prod_right
            intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
          have hrem_eq_prod : (rem.map (fun p => p ^ f p)).prod = rem.prod := by
            have : rem.map (fun p => p ^ f p) = rem.map id :=
              List.map_congr_left (fun p hp => by simp [hall_exp1 p hp])
            rw [this, List.map_id]
          have hsig_rem : sigma 1 (rem.map (fun p => p ^ f p)).prod = (rem.map (· + 1)).prod :=
            sigma_pow_list_exp1_eq hrem_pw (fun p hp => ⟨(hrem_pr p hp).1, hall_exp1 p hp⟩)
          have hab_rem : 2 * w * rem.prod < sigma 1 w * (rem.map (· + 1)).prod := by
            have h1 := Nat.abundant_iff_sum_divisors.mp ha
            rw [← sigma_one_apply, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
              hsig_rem, hrem_eq_prod] at h1
            linarith
          have hcross := cross_succ_le_of_forall2 hf2
          have hmp_pos : 0 < ((q :: rest).take (left + 2)).prod := by
            apply List.prod_pos
            intro b hb
            have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
            have := hsuf.1; omega
          have hrem_pos : 0 < rem.prod := List.prod_pos (fun r hr => (hrem_pr r hr).1.pos)
          have h1 : 2 * w * ((q :: rest).take (left + 2)).prod * rem.prod <
              sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod := by
            calc 2 * w * ((q :: rest).take (left + 2)).prod * rem.prod
                = (2 * w * rem.prod) * ((q :: rest).take (left + 2)).prod := by ring
              _ < (sigma 1 w * (rem.map (· + 1)).prod) * ((q :: rest).take (left + 2)).prod :=
                  Nat.mul_lt_mul_of_pos_right hab_rem hmp_pos
              _ = sigma 1 w * ((rem.map (· + 1)).prod * ((q :: rest).take (left + 2)).prod) := by ring
              _ ≤ sigma 1 w * ((((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod) :=
                  Nat.mul_le_mul_left _ hcross
              _ = sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod := by ring
          have h2 := (Nat.mul_lt_mul_right hrem_pos).mp h1
          omega
        rw [if_neg hexp1_not] at hchk
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hchk
        cases rem with
        | nil => simp at hrem_len
        | cons h rem' =>
          obtain ⟨hh_lt, hrem'_pw⟩ := List.pairwise_cons.mp hrem_pw
          obtain ⟨hhp, hho, hhlo, hhf⟩ := hrem_pr h (by simp)
          have hq_le_h : q ≤ h := by
            by_cases h1297 : h ≤ 1297
            · have hmem := hsuf.2.2.2 h hhp hho hhlo h1297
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
            have hremMin_le : (rest.take (left + 1)).prod ≤
                (rem'.map (fun p => p ^ f p)).prod := by
              have hf2 := forall2_take_of_suffixComplete (suffixComplete_cons hsuf) hrem'_pw
                (fun p hp => ⟨(hrem'_pr p hp).1, (hrem'_pr p hp).2.1, (hrem'_pr p hp).2.2.1⟩)
                (by simp at hlen_ge hrem_len; omega)
              have hlen' : rem'.length = left + 1 := by simp at hrem_len; omega
              rw [hlen'] at hf2
              exact le_trans (prod_le_of_forall2 hf2)
                (list_prod_le_pow_prod (fun x hx => ⟨(hrem'_pr x hx).1.pos, (hrem'_pr x hx).2.2.2⟩))
            have hlim_exp : w * h ^ f h * (rest.take (left + 1)).prod < LIMIT := by
              have h1 : w * h ^ f h * (rest.take (left + 1)).prod ≤ n := by
                rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]
                exact Nat.mul_le_mul_left (w * h ^ f h) hremMin_le
              omega
            have hcop_wh : Nat.Coprime w (h ^ f h) :=
              ((hhp.coprime_iff_not_dvd.mpr (hrem_nd h (by simp))).symm).pow_right _
            have hcop_wh_rem' : Nat.Coprime (w * h ^ f h) (rem'.map (fun p => p ^ f p)).prod := by
              apply coprime_list_prod_right
              intro x hx
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              have hrp := (hrem'_pr r hr).1
              apply Nat.Coprime.mul_left
              · exact (hrp.coprime_iff_not_dvd.mpr (hrem_nd r (by simp [hr]))).symm.pow_right _
              · exact ((Nat.coprime_primes hhp hrp).mpr (Nat.ne_of_lt (hh_lt r hr))).pow _ _
            have hswh : sigma 1 (w * h ^ f h) = sigma 1 w * sigma 1 (h ^ f h) :=
              isMultiplicative_sigma.map_mul_of_coprime hcop_wh
            have hsn_split : sigma 1 n = sigma 1 (w * h ^ f h) * sigma 1 (rem'.map (fun p => p ^ f p)).prod := by
              rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc,
                isMultiplicative_sigma.map_mul_of_coprime hcop_wh_rem']
            have hsp_forb : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (h ^ f h) := by
              intro r hr hEr hdvd
              have hr_dvd_n : r ∣ n := (hchP r hr).trans (hn_eq ▸ dvd_mul_right w _)
              have hr_dvd_sn : r ∣ sigma 1 n :=
                hdvd.trans ((dvd_mul_left _ _).trans (hswh ▸ (hsn_split ▸ dvd_mul_right _ _)))
              rw [hsig_n] at hr_dvd_sn
              have hr_dvd_E : r ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hr_dvd_n 2)).mp hr_dvd_sn
              exact hEr (Nat.mod_eq_zero_of_dvd hr_dvd_E)
            have hdef_wh : sigma 1 w * sigma 1 (h ^ f h) < 2 * (w * h ^ f h) := by
              rw [← hswh]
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
              have hmem : w * h ^ f h ∈ n.properDivisors := by
                refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
                · rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]; exact dvd_mul_right _ _
                · rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]
                  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem'_gt1
                    (Nat.mul_pos hw_pos (pow_pos hhp.pos _))
              have hd := hprim _ hmem
              unfold Nat.Deficient at hd
              rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
              omega
            apply dfsSmallEExp_sound htake hhp le_rfl hhf (pow_one h).symm
              (sigma_one_prime_pow_one hhp).symm hlim_exp hsp_forb hdef_wh
            intro hrec
            rw [← hswh] at hrec
            have hrem'_nd : ∀ p ∈ rem', ¬ p ∣ w * h ^ f h := by
              intro p hp hdiv
              have hpp := (hrem'_pr p hp).1
              rcases hpp.dvd_mul.mp hdiv with h1 | h2
              · exact hrem_nd p (by simp [hp]) h1
              · have heq := (Nat.prime_dvd_prime_iff_eq hpp hhp).mp (hpp.dvd_of_dvd_pow h2)
                have := hh_lt p hp; omega
            have hw_lt' : ∀ p, p.Prime → p ∣ w * h ^ f h → p < h + 1 := by
              intro p hpp hdiv
              rcases hpp.dvd_mul.mp hdiv with h1 | h2
              · have := hw_lt p hpp h1; omega
              · have heq := (Nat.prime_dvd_prime_iff_eq hpp hhp).mp (hpp.dvd_of_dvd_pow h2); omega
            have hchP' : ∀ r ∈ h :: chosenP, r ∣ w * h ^ f h := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) w
              · exact dvd_mul_of_dvd_left (hchP r hr) _
            have hchS' : ∀ sg ∈ sigma 1 (h ^ f h) :: chosenS, sg ∣ sigma 1 (w * h ^ f h) := by
              intro sg hsg
              rw [hswh]
              rcases List.mem_cons.mp hsg with rfl | hsg
              · exact dvd_mul_left _ _
              · exact dvd_mul_of_dvd_left (hchS sg hsg) _
            have hn_eq' : n = (w * h ^ f h) * (rem'.map (fun p => p ^ f p)).prod := by
              rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc]
            exact ih
              hrec (suffixComplete_cons hsuf) hrem'_pw hrem'_pr (by simp at hrem_len; omega)
              (Nat.mul_pos hw_pos (pow_pos hhp.pos _)) hrem'_nd hw_lt' hchP' hchS' hn_eq'
          · have hq_lt_h : q + 1 ≤ h := by omega
            have hnot_req : req.contains q = false := by
              rw [Bool.eq_false_iff]; intro hm
              obtain ⟨hqp, hqn⟩ := hreq_n q (List.contains_iff_mem.mp hm)
              rw [hn_eq] at hqn
              rcases hqp.dvd_mul.mp hqn with h1 | h2
              · have := hw_lt q hqp h1
                have := (hsuf.2.2.1 q (by simp)).1
                omega
              · have hmem := prime_dvd_map_pow_prod hqp (fun x hx => (hrem_pr x hx).1) h2
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · omega
                · have := hh_lt q hmem'; omega
            rw [hnot_req] at hskip
            simp only [Bool.false_eq_true, ite_false] at hskip
            have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨hhp, hho, hq_lt_h, hhf⟩
              · obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
                exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
            have hw_lt' : ∀ p, p.Prime → p ∣ w → p < q + 1 := by
              intro p hpp hdiv
              have := hw_lt p hpp hdiv
              have := (hsuf.2.2.1 q (by simp)).1
              omega
            exact ih
              hskip (suffixComplete_cons hsuf) hrem_pw hrem_pr' hrem_len
              hw_pos hrem_nd hw_lt' hchP hchS hn_eq
  

lemma sigma_five_pow_vals :
    sigma 1 (5 ^ 1) = 6 ∧ sigma 1 (5 ^ 2) = 31 ∧ sigma 1 (5 ^ 3) = 156 ∧
    sigma 1 (5 ^ 4) = 781 ∧ sigma 1 (5 ^ 5) = 3906 ∧ sigma 1 (5 ^ 6) = 19531 ∧
    sigma 1 (5 ^ 7) = 97656 ∧ sigma 1 (5 ^ 8) = 488281 ∧ sigma 1 (5 ^ 9) = 2441406 := by
  have h5p : Nat.Prime 5 := by decide
  have h0 : sigma 1 (5 ^ 0) = 1 := by simp
  have h1 : sigma 1 (5 ^ 1) = 6 := by rw [sigma_prime_pow_succ h5p 0, h0]
  have h2 : sigma 1 (5 ^ 2) = 31 := by rw [sigma_prime_pow_succ h5p 1, h1]
  have h3 : sigma 1 (5 ^ 3) = 156 := by rw [sigma_prime_pow_succ h5p 2, h2]
  have h4 : sigma 1 (5 ^ 4) = 781 := by rw [sigma_prime_pow_succ h5p 3, h3]
  have h5 : sigma 1 (5 ^ 5) = 3906 := by rw [sigma_prime_pow_succ h5p 4, h4]
  have h6 : sigma 1 (5 ^ 6) = 19531 := by rw [sigma_prime_pow_succ h5p 5, h5]
  have h7 : sigma 1 (5 ^ 7) = 97656 := by rw [sigma_prime_pow_succ h5p 6, h6]
  have h8 : sigma 1 (5 ^ 8) = 488281 := by rw [sigma_prime_pow_succ h5p 7, h7]
  have h9 : sigma 1 (5 ^ 9) = 2441406 := by rw [sigma_prime_pow_succ h5p 8, h8]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

lemma run_dfsSmallE_k5 {n k5 E : ℕ} {forb req tail : List ℕ}
    (hchk : dfsSmallE E forb req smallPrimes 11 (5 ^ k5) (sigma 1 (5 ^ k5)) [5] [sigma 1 (5 ^ k5)] = true)
    (hE_pos : 0 < E)
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hreq_n : ∀ r ∈ req, r.Prime ∧ r ∣ n)
    (hk5_lo : 1 ≤ k5)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 11)
    (hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod) :
    False := by
  have h5p : Nat.Prime 5 := by decide
  have hnd5 : ∀ p ∈ tail, ¬ p ∣ 5 ^ k5 := by
    intro p hp hdiv
    have hp' := (htail_pr p hp).1
    have hp7 := (htail_pr p hp).2.2.1
    have := (Nat.prime_dvd_prime_iff_eq hp' h5p).mp (hp'.dvd_of_dvd_pow hdiv)
    omega
  have hw_lt : ∀ p, p.Prime → p ∣ 5 ^ k5 → p < 7 := by
    intro p hp hdiv
    have := (Nat.prime_dvd_prime_iff_eq hp h5p).mp (hp.dvd_of_dvd_pow hdiv)
    omega
  have hchP : ∀ r ∈ ([5] : List ℕ), r ∣ 5 ^ k5 := by
    intro r hr; simp at hr; subst hr; exact dvd_pow_self 5 (by omega)
  have hchS : ∀ sg ∈ ([sigma 1 (5 ^ k5)] : List ℕ), sg ∣ sigma 1 (5 ^ k5) := by
    intro sg hsg; simp at hsg; subst hsg; exact dvd_rfl
  exact dfsSmallE_sound hn_lim ha hprim hsig_n hE_pos hforb_n hreq_n hchk
    suffixComplete_smallPrimes htail_pw htail_pr htail_len (pow_pos (by decide) _)
    hnd5 hw_lt hchP hchS hn_eq

lemma checkSmallE_sound {n k5 E : ℕ} {forb req tail : List ℕ}
    (hchk : checkSmallE E forb req = true)
    (hE_pos : 0 < E)
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hreq_n : ∀ r ∈ req, r.Prime ∧ r ∣ n)
    (hk5_lo : 1 ≤ k5) (hk5_hi : k5 ≤ 9)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 11)
    (hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod) :
    False := by
  simp only [checkSmallE, List.all_eq_true] at hchk
  have hv := sigma_five_pow_vals
  have hrun : ∀ (w5 s5 : ℕ), (w5, s5) ∈ k5Table →
      w5 = 5 ^ k5 → s5 = sigma 1 (5 ^ k5) → False := by
    intro w5 s5 hmem hw5 hs5
    have h := hchk (w5, s5) hmem
    rw [hw5, hs5] at h
    exact run_dfsSmallE_k5 h hE_pos hn_lim ha hprim hsig_n hforb_n hreq_n hk5_lo
      htail_pw htail_pr htail_len hn_eq
  interval_cases k5
  · exact hrun 5 6 (by decide) rfl hv.1.symm
  · exact hrun 25 31 (by decide) rfl hv.2.1.symm
  · exact hrun 125 156 (by decide) rfl hv.2.2.1.symm
  · exact hrun 625 781 (by decide) rfl hv.2.2.2.1.symm
  · exact hrun 3125 3906 (by decide) rfl hv.2.2.2.2.1.symm
  · exact hrun 15625 19531 (by decide) rfl hv.2.2.2.2.2.1.symm
  · exact hrun 78125 97656 (by decide) rfl hv.2.2.2.2.2.2.1.symm
  · exact hrun 390625 488281 (by decide) rfl hv.2.2.2.2.2.2.2.1.symm
  · exact hrun 1953125 2441406 (by decide) rfl hv.2.2.2.2.2.2.2.2.symm

lemma smallE_10_sound {n k5 : ℕ} {tail : List ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + 10)
    (hk5_lo : 1 ≤ k5) (hk5_hi : k5 ≤ 9)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 11)
    (hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod) :
    False := by
  have hv := sigma_five_pow_vals
  have h7p : Nat.Prime 7 := by decide
  have h11p : Nat.Prime 11 := by decide
  have h13p : Nat.Prime 13 := by decide
  by_cases hk1 : k5 = 1
  · subst hk1
    by_cases h7 : 7 ∣ n
    · by_cases h11 : 11 ∣ n
      · by_cases h13 : 13 ∣ n
        · by_cases h17 : 17 ∣ n
          · exact run_dfsSmallE_k5 (forb := []) (req := [7, 11, 13, 17])
              (by rw [hv.1, pow_one]; exact smallE_10_k1_a1_ok)
              (by decide) hn_lim ha hprim hsig_n (by simp)
              (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
              hk5_lo htail_pw htail_pr htail_len hn_eq
          · exact run_dfsSmallE_k5 (forb := [17]) (req := [7, 11, 13])
              (by rw [hv.1, pow_one]; exact smallE_10_k1_a2_ok)
              (by decide) hn_lim ha hprim hsig_n
              (by intro r hr; simp at hr; subst hr; exact h17)
              (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, by assumption⟩)
              hk5_lo htail_pw htail_pr htail_len hn_eq
        · exact run_dfsSmallE_k5 (forb := [13]) (req := [7, 11])
            (by rw [hv.1, pow_one]; exact smallE_10_k1_b_ok.1)
            (by decide) hn_lim ha hprim hsig_n
            (by intro r hr; simp at hr; subst hr; exact h13)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact ⟨by decide, by assumption⟩)
            hk5_lo htail_pw htail_pr htail_len hn_eq
      · exact run_dfsSmallE_k5 (forb := [11]) (req := [7])
          (by rw [hv.1, pow_one]; exact smallE_10_k1_b_ok.2.1)
          (by decide) hn_lim ha hprim hsig_n
          (by intro r hr; simp at hr; subst hr; exact h11)
          (by intro r hr; simp at hr; subst hr; exact ⟨h7p, h7⟩)
          hk5_lo htail_pw htail_pr htail_len hn_eq
    · exact run_dfsSmallE_k5 (forb := [7]) (req := [])
        (by rw [hv.1, pow_one]; exact smallE_10_k1_b_ok.2.2)
        (by decide) hn_lim ha hprim hsig_n
        (by intro r hr; simp at hr; subst hr; exact h7)
        (by simp) hk5_lo htail_pw htail_pr htail_len hn_eq
  · have hchk := List.all_eq_true.mp smallE_10_k2_9_ok
    have hrun : ∀ (w5 s5 : ℕ), (w5, s5) ∈ k5Table.drop 1 →
        w5 = 5 ^ k5 → s5 = sigma 1 (5 ^ k5) → False := by
      intro w5 s5 hmem hw5 hs5
      have h := hchk (w5, s5) hmem
      rw [hw5, hs5] at h
      exact run_dfsSmallE_k5 h (by decide) hn_lim ha hprim hsig_n (by simp) (by simp)
        hk5_lo htail_pw htail_pr htail_len hn_eq
    have hk2 : 2 ≤ k5 := by omega
    interval_cases k5
    · exact hrun 25 31 (by decide) rfl hv.2.1.symm
    · exact hrun 125 156 (by decide) rfl hv.2.2.1.symm
    · exact hrun 625 781 (by decide) rfl hv.2.2.2.1.symm
    · exact hrun 3125 3906 (by decide) rfl hv.2.2.2.2.1.symm
    · exact hrun 15625 19531 (by decide) rfl hv.2.2.2.2.2.1.symm
    · exact hrun 78125 97656 (by decide) rfl hv.2.2.2.2.2.2.1.symm
    · exact hrun 390625 488281 (by decide) rfl hv.2.2.2.2.2.2.2.1.symm
    · exact hrun 1953125 2441406 (by decide) rfl hv.2.2.2.2.2.2.2.2.symm

lemma smallE_38_sound {n k5 : ℕ} {tail : List ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + 38)
    (h7 : 7 ∣ n) (h38_lt : 38 < n)
    (hk5_lo : 1 ≤ k5)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 11)
    (hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod) :
    n.Pseudoperfect := by
  have h5 : 5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
  by_cases h37 : 37 ∣ n
  · refine pseudoperfect_of_excess_subset ha (t := {1, 37}) ?_ ?_
    · intro d hd; simp at hd
      rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h38_lt⟩
    · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
  by_cases h31 : 31 ∣ n
  · refine pseudoperfect_of_excess_subset ha (t := {7, 31}) ?_ ?_
    · intro d hd; simp at hd
      rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by assumption, lt_trans (by decide) h38_lt⟩
    · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
  by_cases hk1 : k5 = 1
  · subst hk1
    by_cases h19 : 19 ∣ n
    · by_cases h11 : 11 ∣ n
      · refine pseudoperfect_of_excess_subset ha (t := {1, 7, 11, 19}) ?_ ?_
        · intro d hd; simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h38_lt⟩
        · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
      by_cases h13 : 13 ∣ n
      · refine pseudoperfect_of_excess_subset ha (t := {1, 5, 13, 19}) ?_ ?_
        · intro d hd; simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h38_lt⟩
        · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
      · exfalso
        have hv := sigma_five_pow_vals
        exact run_dfsSmallE_k5 (forb := [11, 13, 31, 37]) (req := [7])
          (by rw [hv.1, pow_one]; exact smallE_34_38_ok.2.2.2)
          (by decide) hn_lim ha hprim hsig_n
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> assumption)
          (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h7⟩)
          hk5_lo htail_pw htail_pr htail_len hn_eq
    · exfalso
      have hv := sigma_five_pow_vals
      exact run_dfsSmallE_k5 (forb := [19, 31, 37]) (req := [7])
        (by rw [hv.1, pow_one]; exact smallE_34_38_ok.2.2.1)
        (by decide) hn_lim ha hprim hsig_n
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> assumption)
        (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h7⟩)
        hk5_lo htail_pw htail_pr htail_len hn_eq
  · have h25 : 25 ∣ n := by
      rw [hn_eq]
      have h25_5 : 25 ∣ 5 ^ k5 := by
        rw [show (25 : ℕ) = 5 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 5 (by omega)
      exact dvd_mul_of_dvd_left h25_5 _
    refine pseudoperfect_of_excess_subset ha (t := {1, 5, 7, 25}) ?_ ?_
    · intro d hd; simp at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h38_lt⟩
    · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide

lemma smallE_50_sound {n k5 : ℕ} {tail : List ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + 50)
    (h7 : 7 ∣ n) (h50_lt : 50 < n)
    (h19_or_13 : ¬ 19 ∣ n ∨ ¬ 13 ∣ n)
    (hk5_lo : 1 ≤ k5) (hk5_hi : k5 ≤ 9)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p)
    (htail_len : tail.length = 11)
    (hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod) :
    n.Pseudoperfect := by
  have hv := sigma_five_pow_vals
  have h5 : 5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_pow_self 5 (by omega)) _
  by_cases h43 : 43 ∣ n
  · refine pseudoperfect_of_excess_subset ha (t := {7, 43}) ?_ ?_
    · intro d hd; simp at hd
      rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by assumption, lt_trans (by decide) h50_lt⟩
    · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
  by_cases h37 : 37 ∣ n
  · refine pseudoperfect_of_excess_subset ha (t := {1, 5, 7, 37}) ?_ ?_
    · intro d hd; simp at hd
      rcases hd with rfl | rfl | rfl | rfl <;>
        exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h50_lt⟩
    · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
  by_cases hk1 : k5 = 1
  · subst hk1
    by_cases h13 : 13 ∣ n
    · by_cases h29 : 29 ∣ n
      · refine pseudoperfect_of_excess_subset ha (t := {1, 7, 13, 29}) ?_ ?_
        · intro d hd; simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h50_lt⟩
        · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
      · exfalso
        have h19 : ¬ 19 ∣ n := h19_or_13.resolve_right (not_not.mpr h13)
        exact run_dfsSmallE_k5 (forb := [19, 29, 37, 43]) (req := [7, 13])
          (by rw [hv.1, pow_one]; exact smallE_50_ok.1)
          (by decide) hn_lim ha hprim hsig_n
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> assumption)
          (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact ⟨by decide, by assumption⟩)
          hk5_lo htail_pw htail_pr htail_len hn_eq
    · exfalso
      exact run_dfsSmallE_k5 (forb := [13, 37, 43]) (req := [7])
        (by rw [hv.1, pow_one]; exact smallE_50_ok.2.1)
        (by decide) hn_lim ha hprim hsig_n
        (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> assumption)
        (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h7⟩)
        hk5_lo htail_pw htail_pr htail_len hn_eq
  · have h25 : 25 ∣ n := by
      rw [hn_eq]
      have h25_5 : 25 ∣ 5 ^ k5 := by
        rw [show (25 : ℕ) = 5 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 5 (by omega)
      exact dvd_mul_of_dvd_left h25_5 _
    by_cases h13 : 13 ∣ n
    · refine pseudoperfect_of_excess_subset ha (t := {5, 7, 13, 25}) ?_ ?_
      · intro d hd; simp at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact Nat.mem_properDivisors.mpr ⟨by assumption, lt_trans (by decide) h50_lt⟩
      · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
    by_cases h17 : 17 ∣ n
    · refine pseudoperfect_of_excess_subset ha (t := {1, 7, 17, 25}) ?_ ?_
      · intro d hd; simp at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h50_lt⟩
      · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
    by_cases h19 : 19 ∣ n
    · refine pseudoperfect_of_excess_subset ha (t := {1, 5, 19, 25}) ?_ ?_
      · intro d hd; simp at hd
        rcases hd with rfl | rfl | rfl | rfl <;>
          exact Nat.mem_properDivisors.mpr ⟨by first | assumption | exact one_dvd n, lt_trans (by decide) h50_lt⟩
      · rw [← sigma_one_apply, hsig_n, Nat.add_sub_cancel_left]; decide
    · exfalso
      have hchk := List.all_eq_true.mp smallE_50_ok.2.2
      have hrun : ∀ (w5 s5 : ℕ), (w5, s5) ∈ k5Table.drop 1 →
          w5 = 5 ^ k5 → s5 = sigma 1 (5 ^ k5) → False := by
        intro w5 s5 hmem hw5 hs5
        have h := hchk (w5, s5) hmem
        rw [hw5, hs5] at h
        exact run_dfsSmallE_k5 h (by decide) hn_lim ha hprim hsig_n
          (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> assumption)
          (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h7⟩)
          hk5_lo htail_pw htail_pr htail_len hn_eq
      have hk2 : 2 ≤ k5 := by omega
      interval_cases k5
      · exact hrun 25 31 (by decide) rfl hv.2.1.symm
      · exact hrun 125 156 (by decide) rfl hv.2.2.1.symm
      · exact hrun 625 781 (by decide) rfl hv.2.2.2.1.symm
      · exact hrun 3125 3906 (by decide) rfl hv.2.2.2.2.1.symm
      · exact hrun 15625 19531 (by decide) rfl hv.2.2.2.2.2.1.symm
      · exact hrun 78125 97656 (by decide) rfl hv.2.2.2.2.2.2.1.symm
      · exact hrun 390625 488281 (by decide) rfl hv.2.2.2.2.2.2.2.1.symm
      · exact hrun 1953125 2441406 (by decide) rfl hv.2.2.2.2.2.2.2.2.symm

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


lemma not_dvd_of_lt_take4' {n : ℕ} {tail' : List ℕ} {r : ℕ}
    (hn0 : n ≠ 0) (hr_prime : r.Prime) (hr11 : 11 ≤ r)
    (hsort : n.primeFactors.sort (· ≤ ·) = 5 :: 7 :: tail')
    (htail'_pw : tail'.Pairwise (· < ·))
    (hnot : (tail'.take 4).reverse.contains r = false)
    (hlt : r < (tail'.take 4).reverse.headD 0) :
    ¬ r ∣ n := by
  intro hrn
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hrn, hn0⟩
  have hr_sort : r ∈ 5 :: 7 :: tail' := by rw [← hsort, Finset.mem_sort]; exact hr_pf
  have hr_tail' : r ∈ tail' := by
    rcases List.mem_cons.mp hr_sort with rfl | h1
    · omega
    · rcases List.mem_cons.mp h1 with rfl | h2
      · omega
      · exact h2
  have hsplit : tail'.take 4 ++ tail'.drop 4 = tail' := List.take_append_drop 4 tail'
  rw [← hsplit] at hr_tail'
  rcases List.mem_append.mp hr_tail' with h1 | h2
  · have hm : (tail'.take 4).reverse.contains r = true :=
      List.contains_iff_mem.mpr (List.mem_reverse.mpr h1)
    rw [hm] at hnot; simp at hnot
  · cases htk : tail'.take 4 with
    | nil => simp [htk] at hlt
    | cons a as =>
      have hlast_mem : (a :: as).reverse.headD 0 ∈ tail'.take 4 := by
        rw [htk]
        cases hrev : (a :: as).reverse with
        | nil => have := congrArg List.length hrev; simp at this
        | cons x xs =>
          simp only [List.headD_cons]
          exact List.mem_reverse.mp (by rw [hrev]; simp)
      have hpw_app := List.pairwise_append.mp (hsplit ▸ htail'_pw)
      have hlt2 := hpw_app.2.2 _ hlast_mem r h2
      rw [htk] at hlt
      omega

lemma sigma_sqfree_le_two_pow : ∀ l : List ℕ,
    l.Nodup → (∀ p ∈ l, p.Prime) → sigma 1 l.prod ≤ 2 ^ l.length * l.prod
  | [], _, _ => by simp
  | p :: rest, hnd, hpr => by
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hrest_pr : ∀ q ∈ rest, q.Prime := fun q hq => hpr q (by simp [hq])
    have hcop : Nat.Coprime p rest.prod := by
      apply coprime_list_prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hrest_pr q hq)).mpr (fun heq => hnd.1 (heq ▸ hq))
    rw [List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop,
      ← pow_one p, sigma_one_prime_pow_one hp, pow_one, List.length_cons, pow_succ']
    have h1 : p + 1 ≤ 2 * p := by have := hp.two_le; omega
    have h2 := sigma_sqfree_le_two_pow rest hnd.2 hrest_pr
    calc (p + 1) * sigma 1 rest.prod
        ≤ (2 * p) * (2 ^ rest.length * rest.prod) := Nat.mul_le_mul h1 h2
      _ = 2 * 2 ^ rest.length * (p * rest.prod) := by ring

lemma lift_one_base_prime {ps : List ℕ} {p M C H : ℕ}
    (hp : p.Prime) (hp43 : p ≤ 43) (hp_mem : p ∈ ps)
    (hps_len : ps.length = 12) (hps_pw : ps.Pairwise (· < ·))
    (hps_pr : ∀ q ∈ ps, q.Prime ∧ Odd q ∧ 5 ≤ q)
    (hM_pos : 0 < M) (hM_ge : 10 ^ 14 ≤ M)
    (hM_dvd : ps.prod ∣ M)
    (hC194 : C ≤ 194)
    (hH_ge : 54 * M ≤ 100 * H)
    (hcov : Covered M.properDivisors C H)
    (e : ℕ) :
    Covered (p ^ e * M).properDivisors C (p ^ e * H) := by
  set us := ps.erase p
  have hus_sub : us.Sublist ps := List.erase_sublist
  have hus_pw : us.Pairwise (· < ·) := hps_pw.sublist hus_sub
  have hus_nd : us.Nodup := hus_pw.imp Nat.ne_of_lt
  have hus_len : us.length = 11 := by rw [List.length_erase_of_mem hp_mem, hps_len]
  have hus_pr : ∀ q ∈ us, q.Prime ∧ Odd q ∧ 5 ≤ q ∧ q ≠ p := by
    intro q hq
    have hq_ps := hus_sub.subset hq
    have h1 := hps_pr q hq_ps
    have hne : q ≠ p := by
      intro heq
      rw [heq] at hq
      have hnd := hps_pw.imp Nat.ne_of_lt
      have hc := List.nodup_iff_count_le_one.mp hnd p
      have hmem_c : ps.count p = 1 := by
        have hpos : 1 ≤ ps.count p := List.count_pos_iff.mpr hp_mem
        omega
      have hc_er : (ps.erase p).count p = 0 := by
        rw [List.count_erase_self, hmem_c]
      have hpos_er : 1 ≤ (ps.erase p).count p := List.count_pos_iff.mpr hq
      omega
    exact ⟨h1.1, h1.2.1, h1.2.2, hne⟩
  set P6 := (us.take 6).prod
  set Q5 := (us.drop 6).prod
  have hP6Q5 : P6 * Q5 = us.prod := by rw [← List.prod_append, List.take_append_drop]
  have hP6_nd : (us.take 6).Nodup := hus_nd.sublist (List.take_sublist 6 us)
  have hP6_pr : ∀ q ∈ us.take 6, q.Prime := fun q hq => (hus_pr q (List.mem_of_mem_take hq)).1
  have hP6_len : (us.take 6).length = 6 := by rw [List.length_take, hus_len]; rfl
  have hA_card : p - 1 ≤ P6.divisors.card := by
    rw [card_divisors_sqfree_prod (us.take 6) hP6_nd hP6_pr, hP6_len]
    omega
  have hP6_dvd_M : P6 ∣ M := by
    have h1 : us.prod ∣ ps.prod := ⟨p, by linarith [prod_erase_mul hp_mem]⟩
    have h2 : P6 ∣ us.prod := ⟨Q5, hP6Q5.symm⟩
    exact h2.trans (h1.trans hM_dvd)
  have hp_ndvd_P6 : ¬ p ∣ P6 := by
    intro hdiv
    have hcop : Nat.Coprime p P6 := by
      apply coprime_list_prod_right
      intro q hq
      have hq' := hus_pr q (List.mem_of_mem_take hq)
      exact (Nat.coprime_primes hp hq'.1).mpr hq'.2.2.2.symm
    exact hp.not_dvd_one (Nat.dvd_gcd dvd_rfl hdiv |> fun h => by rwa [hcop.gcd_eq_one] at h)
  have hA_dvd : ∀ d ∈ P6.divisors, d ∣ M ∧ ¬ p ∣ d := by
    intro d hd
    have hdP6 := Nat.dvd_of_mem_divisors hd
    exact ⟨hdP6.trans hP6_dvd_M, fun hpd => hp_ndvd_P6 (hpd.trans hdP6)⟩
  -- Bound Q5 >= 23 * 29 * 31 * 37 * 41 = 31367009
  have hQ5_ge : 31367009 ≤ Q5 := by
    have hsuf5 : SuffixComplete 7 smallPrimes := suffixComplete_smallPrimes
    rcases hus_c : us with _ | ⟨u0, us_tl⟩
    · simp [hus_c] at hus_len
    · have hus_tl_len : us_tl.length = 10 := by simp [hus_c] at hus_len; omega
      have hus_tl_pw : us_tl.Pairwise (· < ·) := (List.pairwise_cons.mp (hus_c ▸ hus_pw)).2
      have hu0_ge5 : 5 ≤ u0 := (hus_pr u0 (by rw [hus_c]; simp)).2.2.1
      have hus_tl_pr : ∀ q ∈ us_tl, q.Prime ∧ Odd q ∧ 7 ≤ q := by
        intro q hq
        have h1 := hus_pr q (by rw [hus_c]; simp [hq])
        have hlt := (List.pairwise_cons.mp (hus_c ▸ hus_pw)).1 q hq
        obtain ⟨m, hm⟩ := h1.2.1
        exact ⟨h1.1, ⟨m, hm⟩, by omega⟩
      have hf2 := forall2_take_of_suffixComplete hsuf5 hus_tl_pw hus_tl_pr
        (by rw [hus_tl_len, smallPrimes_len]; omega)
      rw [hus_tl_len] at hf2
      have hdrop_eq : us.drop 6 = us_tl.drop 5 := by simp [hus_c]
      have hf2_drop : List.Forall₂ (· ≤ ·) ((smallPrimes.take 10).drop 5) (us_tl.drop 5) :=
        forall2_drop 5 hf2
      have h1 := prod_le_of_forall2 hf2_drop
      have h2 : ((smallPrimes.take 10).drop 5).prod = 31367009 := by decide
      change 31367009 ≤ (us.drop 6).prod
      rw [hdrop_eq]; omega
  have hB_le : ∑ d ∈ P6.divisors, d ≤ 64 * P6 := by
    rw [← sigma_one_apply]
    have h1 := sigma_sqfree_le_two_pow (us.take 6) hP6_nd hP6_pr
    rw [hP6_len] at h1
    exact h1
  have hP6Q5_le_M : P6 * Q5 ≤ M := by
    have h1 : us.prod ∣ ps.prod := ⟨p, by linarith [prod_erase_mul hp_mem]⟩
    exact Nat.le_of_dvd hM_pos (hP6Q5.symm ▸ h1.trans hM_dvd)
  have hB_bound : 31367009 * (∑ d ∈ P6.divisors, d) ≤ 64 * M := by
    calc 31367009 * (∑ d ∈ P6.divisors, d)
        ≤ 31367009 * (64 * P6) := Nat.mul_le_mul_left _ hB_le
      _ = 64 * (P6 * 31367009) := by ring
      _ ≤ 64 * (P6 * Q5) := Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left P6 hQ5_ge)
      _ ≤ 64 * M := Nat.mul_le_mul_left 64 hP6Q5_le_M
  have hstep : (∑ d ∈ P6.divisors, d) + p * C ≤ H := by
    have hpC : p * C ≤ 43 * 194 := Nat.mul_le_mul hp43 hC194
    omega
  exact lift_by_existing_prime_pow hp hM_pos hcov hA_dvd hA_card rfl hstep e

set_option maxHeartbeats 4000000 in
theorem main_proof :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 12 → n.Pseudoperfect := by
  intro n hn_lim ho ha hprim h3nd hcard
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have h5_prime : Nat.Prime 5 := by decide
  have h7_prime : Nat.Prime 7 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 12 := by rw [Finset.length_sort]; exact hcard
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
  have hpf_eq : n.primeFactors = ps.toFinset := by ext x; rw [← hps_mem, List.mem_toFinset]
  have hn_ge2 : 2 ≤ n := by
    rcases hps_eq0 : ps with _ | ⟨a, _⟩
    · simp [hps_eq0] at hps_len
    · have hap := (hps_ge5 a (by rw [hps_eq0]; simp)).1
      have hadvd := Nat.dvd_of_mem_primeFactors ((hps_mem a).mp (by rw [hps_eq0]; simp))
      exact le_trans hap.two_le (Nat.le_of_dvd hn_pos hadvd)
  -- Step 1: Prove 5 ∣ n, so ps = 5 :: tail
  have h5_pf : 5 ∈ n.primeFactors := by
    by_contra h5_not_pf
    have hps_ge7 : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 7 ≤ p := by
      intro p hp
      obtain ⟨h1, h2, h3, _⟩ := hps_ge5 p hp
      have hne5 : p ≠ 5 := by rintro rfl; exact h5_not_pf ((hps_mem 5).mp hp)
      obtain ⟨m, hm⟩ := h2
      exact ⟨h1, ⟨m, hm⟩, by omega⟩
    have hf2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes hps_pw hps_ge7
      (by rw [hps_len, smallPrimes_len]; omega)
    rw [hps_len] at hf2
    have hcross := cross_le_of_forall2 hf2 (fun b hb => by
      have := (suffixComplete_smallPrimes.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
    have hsig_lt := sigma_mul_prod_pred_lt n hn_ge2
    have hprod_pf : ∏ p ∈ n.primeFactors, p = ps.prod := by
      have h1 := prod_map_eq_finset_prod_of_nodup hps_nd (g := fun r => r)
      simpa [hpf_eq] using h1.symm
    have hpred_pf : ∏ p ∈ n.primeFactors, (p - 1) = (ps.map (· - 1)).prod := by
      rw [hpf_eq, ← prod_map_eq_finset_prod_of_nodup hps_nd]
    rw [hprod_pf, hpred_pf] at hsig_lt
    have hab : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    have hps_den_pos : 0 < (ps.map (· - 1)).prod :=
      List.prod_pos (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (hps_ge5 r hr).1.two_le; omega)
    have h1 : 2 * (ps.map (· - 1)).prod < ps.prod := by
      have : 2 * (ps.map (· - 1)).prod * n < ps.prod * n := by
        calc 2 * (ps.map (· - 1)).prod * n = (2 * n) * (ps.map (· - 1)).prod := by ring
          _ < sigma 1 n * (ps.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hps_den_pos
          _ < n * ps.prod := hsig_lt
          _ = ps.prod * n := by ring
      exact (Nat.mul_lt_mul_right hn_pos).mp this
    have hdec : (smallPrimes.take 12).prod ≤ 2 * ((smallPrimes.take 12).map (· - 1)).prod := by decide
    have hmd_pos : 0 < ((smallPrimes.take 12).map (· - 1)).prod := by decide
    have h2 : 2 * ((smallPrimes.take 12).map (· - 1)).prod * (ps.map (· - 1)).prod <
        (smallPrimes.take 12).prod * (ps.map (· - 1)).prod := by
      calc 2 * ((smallPrimes.take 12).map (· - 1)).prod * (ps.map (· - 1)).prod
          = (2 * (ps.map (· - 1)).prod) * ((smallPrimes.take 12).map (· - 1)).prod := by ring
        _ < ps.prod * ((smallPrimes.take 12).map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right h1 hmd_pos
        _ ≤ (smallPrimes.take 12).prod * (ps.map (· - 1)).prod := hcross
    have := (Nat.mul_lt_mul_right hps_den_pos).mp h2
    omega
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
  have htail_len : tail.length = 11 := by rw [hps_eq] at hps_len; simp at hps_len; exact hps_len
  have htail_pw : tail.Pairwise (· < ·) := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).2
  have h5_lt_tail : ∀ p ∈ tail, 5 < p := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).1
  have htail_nd : tail.Nodup := htail_pw.imp Nat.ne_of_lt
  have htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hps_ge5 p (by rw [hps_eq]; simp [hp])
    have h5p := h5_lt_tail p hp
    obtain ⟨m, hm⟩ := h2
    exact ⟨h1, ⟨m, hm⟩, by omega, h4⟩
  set k5 := n.factorization 5
  have hk5_lo : 1 ≤ k5 := (hps_ge5 5 (by rw [hps_eq]; simp)).2.2.2
  have hn_eq : n = 5 ^ k5 * (tail.map (fun p => p ^ n.factorization p)).prod := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      ← prod_map_eq_finset_prod_of_nodup hps_nd, hps_eq, List.map_cons, List.prod_cons] at hprod
    exact hprod.symm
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
  set extra := (tail.map (fun p => p ^ (n.factorization p - 1))).prod
  have hn_extra : n = 5 ^ k5 * tail.prod * extra := by rw [hn_eq, hpow_split]; ring
  have hextra_pos : 0 < extra := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (htail_pr p hp).1.pos _
  have hf2_11 := forall2_take_of_suffixComplete suffixComplete_smallPrimes htail_pw
    (fun p hp => ⟨(htail_pr p hp).1, (htail_pr p hp).2.1, (htail_pr p hp).2.2.1⟩) (by rw [htail_len, smallPrimes_len]; omega)
  rw [htail_len] at hf2_11
  have htail_prod_ge : 436092044389001 ≤ tail.prod := by
    have h1 := prod_le_of_forall2 hf2_11
    have h2 : (smallPrimes.take 11).prod = 436092044389001 := by decide
    omega
  have hk5_hi : k5 ≤ 9 := by
    by_contra hgt
    have hge10 : 10 ≤ k5 := by omega
    have h510 : 5 ^ 10 ≤ 5 ^ k5 := Nat.pow_le_pow_right (by decide) hge10
    have htot : 5 ^ 10 * 436092044389001 ≤ n := by
      rw [hn_extra]
      calc 5 ^ 10 * 436092044389001 ≤ 5 ^ k5 * tail.prod := Nat.mul_le_mul h510 htail_prod_ge
        _ ≤ 5 ^ k5 * tail.prod * extra := Nat.le_mul_of_pos_right _ hextra_pos
    omega
  have hextra_le : extra ≤ 458618 := by
    have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
    have : 5 * 436092044389001 * extra ≤ n := by
      rw [hn_extra]
      exact Nat.mul_le_mul_right extra (Nat.mul_le_mul h51 htail_prod_ge)
    omega
  -- Step 2: Prove E = sigma 1 n - 2 * n satisfies E % 4 = 2 and 100 * E < 40 * n
  set E := sigma 1 n - 2 * n
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE_pos : 0 < E := by omega
  have hsig_n_eq : sigma 1 n = 2 * n + E := by omega
  have hE_lt_40n : 100 * E < 40 * n := by
    have hsig_lt := sigma_mul_prod_pred_lt n hn_ge2
    have hprod_pf : ∏ p ∈ n.primeFactors, p = 5 * tail.prod := by
      have h1 := prod_map_eq_finset_prod_of_nodup hps_nd (g := fun r => r)
      rw [hpf_eq, ← h1, hps_eq]; simp
    have hpred_pf : ∏ p ∈ n.primeFactors, (p - 1) = 4 * (tail.map (· - 1)).prod := by
      rw [hpf_eq, ← prod_map_eq_finset_prod_of_nodup hps_nd, hps_eq]; simp
    rw [hprod_pf, hpred_pf] at hsig_lt
    have hcross := cross_le_of_forall2 hf2_11 (fun b hb => by
      have := (suffixComplete_smallPrimes.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
    have hdec : 100 * (5 * (smallPrimes.take 11).prod) ≤ 240 * (4 * ((smallPrimes.take 11).map (· - 1)).prod) := by decide
    have hmd_pos : 0 < ((smallPrimes.take 11).map (· - 1)).prod := by decide
    have ht_den_pos : 0 < (tail.map (· - 1)).prod :=
      List.prod_pos (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail_pr r hr).1.two_le; omega)
    have h1 : 100 * sigma 1 n * (4 * (tail.map (· - 1)).prod) * ((smallPrimes.take 11).map (· - 1)).prod <
        240 * n * (4 * (tail.map (· - 1)).prod) * ((smallPrimes.take 11).map (· - 1)).prod := by
      calc 100 * sigma 1 n * (4 * (tail.map (· - 1)).prod) * ((smallPrimes.take 11).map (· - 1)).prod
          = 100 * (sigma 1 n * (4 * (tail.map (· - 1)).prod)) * ((smallPrimes.take 11).map (· - 1)).prod := by ring
        _ < 100 * (n * (5 * tail.prod)) * ((smallPrimes.take 11).map (· - 1)).prod :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsig_lt (by decide)) hmd_pos
        _ = 500 * n * (tail.prod * ((smallPrimes.take 11).map (· - 1)).prod) := by ring
        _ ≤ 500 * n * ((smallPrimes.take 11).prod * (tail.map (· - 1)).prod) :=
            Nat.mul_le_mul_left _ hcross
        _ = (100 * (5 * (smallPrimes.take 11).prod)) * (n * (tail.map (· - 1)).prod) := by ring
        _ ≤ (240 * (4 * ((smallPrimes.take 11).map (· - 1)).prod)) * (n * (tail.map (· - 1)).prod) :=
            Nat.mul_le_mul_right _ hdec
        _ = 240 * n * (4 * (tail.map (· - 1)).prod) * ((smallPrimes.take 11).map (· - 1)).prod := by ring
    have h2 : 100 * sigma 1 n < 240 * n := by
      have h1' : (100 * sigma 1 n) * (4 * (tail.map (· - 1)).prod * ((smallPrimes.take 11).map (· - 1)).prod) <
          (240 * n) * (4 * (tail.map (· - 1)).prod * ((smallPrimes.take 11).map (· - 1)).prod) := by
        linarith
      exact (Nat.mul_lt_mul_right (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) ht_den_pos) hmd_pos)).mp h1'
    omega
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
    exact haux tail (fun p hp => (htail_pr p hp).1.pos)
  have hhi_le5 : hi.length ≤ 5 := by
    by_contra hgt
    have hge6 : 6 ≤ hi.length := by omega
    have hhi_sub : hi.Sublist tail := List.filter_sublist
    have hhi_pw : hi.Pairwise (· < ·) := htail_pw.sublist hhi_sub
    have hhi_pr : ∀ p ∈ hi, p.Prime ∧ Odd p ∧ 7 ≤ p := fun p hp =>
      let h := htail_pr p (hhi_sub.subset hp); ⟨h.1, h.2.1, h.2.2.1⟩
    have hf2_hi := forall2_take_of_suffixComplete suffixComplete_smallPrimes
      (hhi_pw.sublist (List.take_sublist 6 hi))
      (fun p hp => hhi_pr p (List.mem_of_mem_take hp)) (by rw [List.length_take, Nat.min_eq_left hge6, smallPrimes_len]; omega)
    rw [List.length_take, Nat.min_eq_left hge6] at hf2_hi
    have h1 : (smallPrimes.take 6).prod ≤ (hi.take 6).prod := prod_le_of_forall2 hf2_hi
    have h2 : (hi.take 6).prod ≤ hi.prod := by
      have hsplit := List.take_append_drop 6 hi
      nth_rw 2 [← hsplit]
      rw [List.prod_append]
      exact Nat.le_mul_of_pos_right _ (List.prod_pos (fun p hp => (hhi_pr p (List.mem_of_mem_drop hp)).1.pos))
    have h3 : (smallPrimes.take 6).prod = 7436429 := by decide
    omega
  set exp1 := tail.filter (fun p => n.factorization p == 1)
  have hexp1_eq : exp1 = tail.filter (fun p => !decide (2 ≤ n.factorization p)) := by
    apply List.filter_congr
    intro p hp
    have h1 := (htail_pr p hp).2.2.2
    by_cases h2 : 2 ≤ n.factorization p
    · simp [h2, show n.factorization p ≠ 1 by omega]
    · simp [show n.factorization p = 1 by omega]
  have hexp1_len : 6 ≤ exp1.length := by
    have hsum := filter_length_add_not (fun p => decide (2 ≤ n.factorization p)) tail
    rw [← hexp1_eq] at hsum
    change hi.length + exp1.length = tail.length at hsum
    omega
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
      have ha_f : n.factorization a = 1 := by simpa using (List.mem_filter.mp ha_mem).2
      have hb_f : n.factorization b = 1 := by simpa using (List.mem_filter.mp hb_mem).2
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
          have := (hap.pow_dvd_iff_le_factorization hn0).mp ha2; omega
        · apply hbp.coprime_iff_not_dvd.mpr
          intro hdiv
          have hb2 : b ^ 2 ∣ n := by
            rw [sq, ← Nat.mul_div_cancel' hab_dvd]
            calc b * b ∣ b * (n / (a * b)) := mul_dvd_mul_left b hdiv
              _ ∣ (a * b) * (n / (a * b)) := mul_dvd_mul_right (dvd_mul_left b a) _
          have := (hbp.pow_dvd_iff_le_factorization hn0).mp hb2; omega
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
  -- Step 3: Universal product bounds on tail[4], tail[7], and all p in tail
  have hp_le_max : ∀ p ∈ tail, p ≤ 19720607 := by
    intro p hp
    have her_len : (tail.erase p).length = 10 := by
      rw [List.length_erase_of_mem hp, htail_len]
    have her_sub : (tail.erase p).Sublist tail := List.erase_sublist
    have hf2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
      (htail_pw.sublist her_sub)
      (fun q hq => let h := htail_pr q (her_sub.subset hq); ⟨h.1, h.2.1, h.2.2.1⟩)
      (by rw [her_len, smallPrimes_len]; omega)
    rw [her_len] at hf2
    have h1 : 10141675450907 ≤ (tail.erase p).prod := by
      have := prod_le_of_forall2 hf2
      have heq : (smallPrimes.take 10).prod = 10141675450907 := by decide
      omega
    have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
    have h2 : 5 * (p * 10141675450907) ≤ n := by
      rw [hn_extra]
      have hpm := prod_erase_mul hp
      calc 5 * (p * 10141675450907) ≤ 5 * (p * (tail.erase p).prod) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left p h1)
        _ = 5 * tail.prod := by rw [hpm]
        _ ≤ 5 ^ k5 * tail.prod := Nat.mul_le_mul_right _ h51
        _ ≤ 5 ^ k5 * tail.prod * extra := Nat.le_mul_of_pos_right _ hextra_pos
    omega
  have htail_prod_bound : ∀ (k B : ℕ) (hk : k < 11),
      5 * (smallPrimes.take k).prod * B ^ (11 - k) ≥ LIMIT →
      tail[k]'(by omega) < B := by
    intro k B hk hdec
    by_contra hge
    have hB_le : B ≤ tail[k]'(by omega) := by omega
    have htk := forall2_take_of_suffixComplete suffixComplete_smallPrimes
      (htail_pw.sublist (List.take_sublist k tail))
      (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
      (by rw [List.length_take, htail_len, Nat.min_eq_left (by omega), smallPrimes_len]; omega)
    rw [List.length_take, htail_len, Nat.min_eq_left (by omega)] at htk
    have h1 := prod_le_of_forall2 htk
    have h2 : B ^ (11 - k) ≤ (tail.drop k).prod := by
      have hlen_dr : (tail.drop k).length = 11 - k := by rw [List.length_drop, htail_len]
      have hall_ge : ∀ x ∈ tail.drop k, B ≤ x := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.getElem_drop]
        have := pairwise_lt_getElem_le htail_pw (show k ≤ k + i by omega) (by simp at hi; omega)
        omega
      have haux : ∀ l : List ℕ, (∀ x ∈ l, B ≤ x) → B ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.length_cons, pow_succ', List.prod_cons]
          exact Nat.mul_le_mul (hl a (by simp)) (ih (fun x hx => hl x (by simp [hx])))
      rw [← hlen_dr]
      exact haux (tail.drop k) hall_ge
    have hprod_eq : (tail.take k).prod * (tail.drop k).prod = tail.prod := by
      rw [← List.prod_append, List.take_append_drop]
    have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
    have htot : 5 * (smallPrimes.take k).prod * B ^ (11 - k) ≤ n := by
      rw [hn_extra, ← hprod_eq]
      calc 5 * (smallPrimes.take k).prod * B ^ (11 - k)
          ≤ 5 * (tail.take k).prod * (tail.drop k).prod :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 5 h1) h2
        _ = 5 * ((tail.take k).prod * (tail.drop k).prod) := by ring
        _ ≤ 5 ^ k5 * ((tail.take k).prod * (tail.drop k).prod) := Nat.mul_le_mul_right _ h51
        _ ≤ 5 ^ k5 * ((tail.take k).prod * (tail.drop k).prod) * extra :=
            Nat.le_mul_of_pos_right _ hextra_pos
    unfold LIMIT at hdec; omega
  have htail4_lt : tail[4]'(by omega) < 251 := htail_prod_bound 4 251 (by omega) (by decide)
  have htail7_lt : tail[7]'(by omega) < 1001 := htail_prod_bound 7 1001 (by omega) (by decide)
  -- Step 4: Universal large-excess helper using base (5, q1, q2, q3, q4) = (5, tail[0..3])
  have hlarge_from_base : ∀ (q1 q2 q3 q4 k C : ℕ) (rem : List ℕ),
      tail = q1 :: q2 :: q3 :: q4 :: rem →
      q4 ≤ 43 →
      checkQuadBase q1 q2 q3 q4 k C = true →
      C ≤ E →
      n.Pseudoperfect := by
    intro q1 q2 q3 q4 k C rem htail_c hq4_43 hbase hCE
    obtain ⟨D0, S0, hD0_prop, hD0_sum, hS0_ge, hS0_55, hC1, hC194, hD0_cov⟩ :=
      checkQuadBase_sound hbase
    have hrem_len : rem.length = 7 := by rw [htail_c] at htail_len; simp at htail_len; exact htail_len
    have htail_pw' := htail_c ▸ htail_pw
    have hq1_lt : q1 < q2 := (List.pairwise_cons.mp htail_pw').1 q2 (by simp)
    have hq2_lt : q2 < q3 := (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw').2).1 q3 (by simp)
    have hq3_lt : q3 < q4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw').2).2).1 q4 (by simp)
    have hq1_43 : q1 ≤ 43 := by omega
    have hq2_43 : q2 ≤ 43 := by omega
    have hq3_43 : q3 ≤ 43 := by omega
    have hq1_pr := htail_pr q1 (by rw [htail_c]; simp)
    have hq2_pr := htail_pr q2 (by rw [htail_c]; simp)
    have hq3_pr := htail_pr q3 (by rw [htail_c]; simp)
    have hq4_pr := htail_pr q4 (by rw [htail_c]; simp)
    have hrem_pw : rem.Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw').2).2).2).2
    have hq4_lt_rem : ∀ r ∈ rem, q4 < r :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp htail_pw').2).2).2).1
    have hrem_pr : ∀ r ∈ rem, r.Prime ∧ 19 ≤ r ∧ 1 ≤ n.factorization r := by
      intro r hr
      have h1 := htail_pr r (by rw [htail_c]; simp [hr])
      have hq4r := hq4_lt_rem r hr
      have hq4_17 : 17 ≤ q4 := by
        have hq1_7 := hq1_pr.2.2.1
        obtain ⟨a1, ha1⟩ := hq1_pr.2.1
        obtain ⟨a2, ha2⟩ := hq2_pr.2.1
        obtain ⟨a3, ha3⟩ := hq3_pr.2.1
        obtain ⟨a4, ha4⟩ := hq4_pr.2.1
        have hne9_2 : q2 ≠ 9 := by intro h; rw [h] at hq2_pr; exact absurd hq2_pr.1 (by decide)
        have hne9_3 : q3 ≠ 9 := by intro h; rw [h] at hq3_pr; exact absurd hq3_pr.1 (by decide)
        have hne15_3 : q3 ≠ 15 := by intro h; rw [h] at hq3_pr; exact absurd hq3_pr.1 (by decide)
        have hne15_4 : q4 ≠ 15 := by intro h; rw [h] at hq4_pr; exact absurd hq4_pr.1 (by decide)
        omega
      obtain ⟨m, hm⟩ := h1.2.1
      exact ⟨h1.1, by omega, h1.2.2.2⟩
    rcases hrem_c : rem with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, rem4⟩⟩⟩⟩
    · simp [hrem_c] at hrem_len
    · simp [hrem_c] at hrem_len
    · simp [hrem_c] at hrem_len
    · simp [hrem_c] at hrem_len
    · have hr1_le : r1 ≤ 250 := by
        have : tail[4]'(by omega) = r1 := by simp [htail_c, hrem_c]
        omega
      have hr4_le : r4 ≤ 1000 := by
        have : tail[7]'(by omega) = r4 := by simp [htail_c, hrem_c]
        omega
      have hrem_pw' := hrem_c ▸ hrem_pw
      have hr12 : r1 < r2 := (List.pairwise_cons.mp hrem_pw').1 r2 (by simp)
      have hr23 : r2 < r3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).1 r3 (by simp)
      have hr34 : r3 < r4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).1 r4 (by simp)
      have hr2_le : r2 ≤ 1000 := by omega
      have hr3_le : r3 ≤ 1000 := by omega
      set m0 := 5 * q1 * q2 * q3 * q4
      have hndvd_m0 : ∀ r ∈ rem, ¬ r ∣ m0 := by
        intro r hr hdiv
        have hrp := (hrem_pr r hr).1
        have hq4r := hq4_lt_rem r hr
        rcases hrp.dvd_mul.mp hdiv with h1 | h4
        · rcases hrp.dvd_mul.mp h1 with h2 | h3
          · rcases hrp.dvd_mul.mp h2 with h5d | hq1d
            · rcases hrp.dvd_mul.mp h5d with h5' | hq1'
              · have := (Nat.prime_dvd_prime_iff_eq hrp h5_prime).mp h5'; omega
              · have := (Nat.prime_dvd_prime_iff_eq hrp hq1_pr.1).mp hq1'; omega
            · have := (Nat.prime_dvd_prime_iff_eq hrp hq2_pr.1).mp hq1d; omega
          · have := (Nat.prime_dvd_prime_iff_eq hrp hq3_pr.1).mp h3; omega
        · have := (Nat.prime_dvd_prime_iff_eq hrp hq4_pr.1).mp h4; omega
      have hr1p := (hrem_pr r1 (by rw [hrem_c]; simp)).1
      have hr2p := (hrem_pr r2 (by rw [hrem_c]; simp)).1
      have hr3p := (hrem_pr r3 (by rw [hrem_c]; simp)).1
      have hr4p := (hrem_pr r4 (by rw [hrem_c]; simp)).1
      have hr1_19 := (hrem_pr r1 (by rw [hrem_c]; simp)).2.1
      have hr2_19 := (hrem_pr r2 (by rw [hrem_c]; simp)).2.1
      have hr3_19 := (hrem_pr r3 (by rw [hrem_c]; simp)).2.1
      have hr4_19 := (hrem_pr r4 (by rw [hrem_c]; simp)).2.1
      have hr1f := (hrem_pr r1 (by rw [hrem_c]; simp)).2.2
      have hr2f := (hrem_pr r2 (by rw [hrem_c]; simp)).2.2
      have hr3f := (hrem_pr r3 (by rw [hrem_c]; simp)).2.2
      have hr4f := (hrem_pr r4 (by rw [hrem_c]; simp)).2.2
      have hsig_ge : ∀ r, r.Prime → 1 ≤ n.factorization r → r + 1 ≤ sigma 1 (r ^ n.factorization r) := by
        intro r hrp hrf
        rw [sigma_one_apply]
        have h1d : 1 ∈ (r ^ n.factorization r).divisors := Nat.one_mem_divisors.mpr (pow_ne_zero _ hrp.ne_zero)
        have hrd : r ∈ (r ^ n.factorization r).divisors := Nat.mem_divisors.mpr ⟨dvd_pow_self r (by omega), pow_ne_zero _ hrp.ne_zero⟩
        have hsub : ({1, r} : Finset ℕ) ⊆ (r ^ n.factorization r).divisors := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have hsum2 := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
        rw [Finset.sum_pair (by have := hrp.two_le; omega)] at hsum2
        omega
      -- Lift r1
      obtain ⟨D1, hD1_prop, hD1_sum, hD1_cov⟩ := covered_mul_prime_pow hr1p
        (hndvd_m0 r1 (by rw [hrem_c]; simp)) hr1f hC1
        (fun d hd => (hD0_prop d hd).1) (fun d hd => (hD0_prop d hd).2) hD0_sum hD0_cov
        (by nlinarith)
      have hS1_ge : 20 * S0 ≤ sigma 1 (r1 ^ n.factorization r1) * S0 :=
        Nat.mul_le_mul_right S0 (le_trans (by omega) (hsig_ge r1 hr1p hr1f))
      -- Lift r2
      have hr2_ndvd : ¬ r2 ∣ m0 * r1 ^ n.factorization r1 := by
        intro hdiv
        rcases hr2p.dvd_mul.mp hdiv with h1 | h2
        · exact hndvd_m0 r2 (by rw [hrem_c]; simp) h1
        · have := (Nat.prime_dvd_prime_iff_eq hr2p hr1p).mp (hr2p.dvd_of_dvd_pow h2); omega
      obtain ⟨D2, hD2_prop, hD2_sum, hD2_cov⟩ := covered_mul_prime_pow hr2p hr2_ndvd hr2f hC1
        (fun d hd => (hD1_prop d hd).1) (fun d hd => (hD1_prop d hd).2) hD1_sum hD1_cov
        (by nlinarith)
      have hS2_ge : 20 * (20 * S0) ≤ sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0) :=
        Nat.mul_le_mul (le_trans (by omega) (hsig_ge r2 hr2p hr2f)) hS1_ge
      -- Lift r3
      have hr3_ndvd : ¬ r3 ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 := by
        intro hdiv
        rcases hr3p.dvd_mul.mp hdiv with h1 | h2
        · rcases hr3p.dvd_mul.mp h1 with h3 | h4
          · exact hndvd_m0 r3 (by rw [hrem_c]; simp) h3
          · have := (Nat.prime_dvd_prime_iff_eq hr3p hr1p).mp (hr3p.dvd_of_dvd_pow h4); omega
        · have := (Nat.prime_dvd_prime_iff_eq hr3p hr2p).mp (hr3p.dvd_of_dvd_pow h2); omega
      obtain ⟨D3, hD3_prop, hD3_sum, hD3_cov⟩ := covered_mul_prime_pow hr3p hr3_ndvd hr3f hC1
        (fun d hd => (hD2_prop d hd).1) (fun d hd => (hD2_prop d hd).2) hD2_sum hD2_cov
        (by nlinarith)
      have hS3_ge : 20 * (20 * (20 * S0)) ≤
          sigma 1 (r3 ^ n.factorization r3) * (sigma 1 (r2 ^ n.factorization r2) *
            (sigma 1 (r1 ^ n.factorization r1) * S0)) :=
        Nat.mul_le_mul (le_trans (by omega) (hsig_ge r3 hr3p hr3f)) hS2_ge
      -- Lift r4
      have hr4_ndvd : ¬ r4 ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 := by
        intro hdiv
        rcases hr4p.dvd_mul.mp hdiv with h1 | h2
        · rcases hr4p.dvd_mul.mp h1 with h3 | h4
          · rcases hr4p.dvd_mul.mp h3 with h5 | h6
            · exact hndvd_m0 r4 (by rw [hrem_c]; simp) h5
            · have := (Nat.prime_dvd_prime_iff_eq hr4p hr1p).mp (hr4p.dvd_of_dvd_pow h6); omega
          · have := (Nat.prime_dvd_prime_iff_eq hr4p hr2p).mp (hr4p.dvd_of_dvd_pow h4); omega
        · have := (Nat.prime_dvd_prime_iff_eq hr4p hr3p).mp (hr4p.dvd_of_dvd_pow h2); omega
      obtain ⟨D4, hD4_prop, hD4_sum, hD4_cov⟩ := covered_mul_prime_pow hr4p hr4_ndvd hr4f hC1
        (fun d hd => (hD3_prop d hd).1) (fun d hd => (hD3_prop d hd).2) hD3_sum hD3_cov
        (by nlinarith)
      set S4 := sigma 1 (r4 ^ n.factorization r4) * (sigma 1 (r3 ^ n.factorization r3) *
        (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0)))
      have hS4_ge : 20 * (20 * (20 * (20 * S0))) ≤ S4 :=
        Nat.mul_le_mul (le_trans (by omega) (hsig_ge r4 hr4p hr4f)) hS3_ge
      -- Lift rem4 (remaining 3 primes, each <= 19720607)
      set m4 := m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 * r4 ^ n.factorization r4
      have hrem4_pw : rem4.Pairwise (· < ·) :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).2).2
      have hrem4_ndvd : ∀ r ∈ rem4, ¬ r ∣ m4 := by
        intro r hr hdiv
        have hrp := (hrem_pr r (by rw [hrem_c]; simp [hr])).1
        have hr4r : r4 < r :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).2).1 r hr
        rcases hrp.dvd_mul.mp hdiv with h1 | h2
        · rcases hrp.dvd_mul.mp h1 with h3 | h4
          · rcases hrp.dvd_mul.mp h3 with h5 | h6
            · rcases hrp.dvd_mul.mp h5 with h7 | h8
              · exact hndvd_m0 r (by rw [hrem_c]; simp [hr]) h7
              · have := (Nat.prime_dvd_prime_iff_eq hrp hr1p).mp (hrp.dvd_of_dvd_pow h8); omega
            · have := (Nat.prime_dvd_prime_iff_eq hrp hr2p).mp (hrp.dvd_of_dvd_pow h6); omega
          · have := (Nat.prime_dvd_prime_iff_eq hrp hr3p).mp (hrp.dvd_of_dvd_pow h4); omega
        · have := (Nat.prime_dvd_prime_iff_eq hrp hr4p).mp (hrp.dvd_of_dvd_pow h2); omega
      obtain ⟨Df, hDf_prop, hDf_sum, hDf_cov⟩ := covered_mul_list hC1
        hrem4_pw
        (fun r hr => let h := hrem_pr r (by rw [hrem_c]; simp [hr]); ⟨h.1, h.2.2⟩)
        hrem4_ndvd
        hD4_prop
        hD4_sum hD4_cov
        (fun r hr => by
          have hr_max := hp_le_max r (by rw [htail_c, hrem_c]; simp [hr])
          nlinarith)
      -- Now M1 = m4 * prod(rem4) = m0 * prod(rem) has Covered M1.properDivisors C (S_final - C)
      set M1 := m4 * (rem4.map (fun r => r ^ n.factorization r)).prod
      set Sf := (rem4.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S4
      have hM1_eq : M1 = m0 * (rem.map (fun r => r ^ n.factorization r)).prod := by
        simp only [M1, m4, hrem_c, List.map_cons, List.prod_cons]; ring
      have hSf_eq : Sf = (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 := by
        simp only [Sf, S4, hrem_c, List.map_cons, List.prod_cons]; ring
      have hM1_cov : Covered M1.properDivisors C (Sf - C) := by
        intro x hxlo hxhi
        obtain ⟨t, ht, hts⟩ := hDf_cov x hxlo hxhi
        refine ⟨t, ?_, hts⟩
        intro d hd
        have ⟨h1, h2⟩ := hDf_prop d (ht hd)
        exact Nat.mem_properDivisors.mpr ⟨h1, h2⟩
      -- Show 54 * M1 <= 100 * (Sf - C)
      have hrem_pow_le_sig : (rem.map (fun r => r ^ n.factorization r)).prod ≤
          (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
        have haux : ∀ l : List ℕ, (∀ r ∈ l, r.Prime) →
            (l.map (fun r => r ^ n.factorization r)).prod ≤
              (l.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
          intro l hl
          induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.prod_cons]
            have ha := hl a (by simp)
            have h1 : a ^ n.factorization a ≤ sigma 1 (a ^ n.factorization a) := by
              rw [sigma_one_apply]
              exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
                (Nat.mem_divisors.mpr ⟨dvd_rfl, pow_ne_zero _ ha.ne_zero⟩)
            exact Nat.mul_le_mul h1 (ih (fun x hx => hl x (by simp [hx])))
        exact haux rem (fun r hr => (hrem_pr r hr).1)
      have hM1_ge : 10 ^ 14 ≤ M1 := by
        have hps_le_M1 : ps.prod ≤ M1 := by
          rw [hps_eq, htail_c, hM1_eq]
          simp only [List.prod_cons, m0]
          have hrem_le : rem.prod ≤ (rem.map (fun r => r ^ n.factorization r)).prod :=
            list_prod_le_pow_prod (fun r hr => ⟨(hrem_pr r hr).1.pos, (hrem_pr r hr).2.2⟩)
          calc 5 * (q1 * (q2 * (q3 * (q4 * rem.prod))))
              = 5 * q1 * q2 * q3 * q4 * rem.prod := by ring
            _ ≤ 5 * q1 * q2 * q3 * q4 * (rem.map (fun r => r ^ n.factorization r)).prod :=
                Nat.mul_le_mul_left _ hrem_le
        have hps_ge : 5 * 436092044389001 ≤ ps.prod := by
          rw [hps_eq, List.prod_cons]; exact Nat.mul_le_mul_left 5 htail_prod_ge
        omega
      have hH1_ge : 54 * M1 ≤ 100 * (Sf - C) := by
        have h55 : 55 * M1 ≤ 100 * Sf := by
          rw [hM1_eq, hSf_eq]
          calc 55 * (m0 * (rem.map (fun r => r ^ n.factorization r)).prod)
              = (55 * m0) * (rem.map (fun r => r ^ n.factorization r)).prod := by ring
            _ ≤ (100 * S0) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod :=
                Nat.mul_le_mul hS0_55 hrem_pow_le_sig
            _ = 100 * ((rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0) := by ring
        omega
      have hps_dvd_M1 : ps.prod ∣ M1 := by
        rw [hps_eq, htail_c, hM1_eq]
        simp only [List.prod_cons, m0]
        have hrem_dvd : rem.prod ∣ (rem.map (fun r => r ^ n.factorization r)).prod := by
          have haux : ∀ l : List ℕ, (∀ r ∈ l, 1 ≤ n.factorization r) →
              l.prod ∣ (l.map (fun r => r ^ n.factorization r)).prod := by
            intro l hl; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.prod_cons]
              exact mul_dvd_mul (dvd_pow_self a (by have := hl a (by simp); omega))
                (ih (fun x hx => hl x (by simp [hx])))
          exact haux rem (fun r hr => (hrem_pr r hr).2.2)
        have heq : 5 * (q1 * (q2 * (q3 * (q4 * rem.prod)))) = 5 * q1 * q2 * q3 * q4 * rem.prod := by ring
        rw [heq]
        exact mul_dvd_mul_left _ hrem_dvd
      -- Lift by the extra powers of 5, q1, q2, q3, q4!
      have hps_pr3 : ∀ q ∈ ps, q.Prime ∧ Odd q ∧ 5 ≤ q := fun q hq =>
        let h := hps_ge5 q hq; ⟨h.1, h.2.1, h.2.2.1⟩
      set H1 := Sf - C
      have hcov1 := lift_one_base_prime h5_prime (by decide) (by rw [hps_eq]; simp)
        hps_len hps_pw hps_pr3 (by omega) hM1_ge hps_dvd_M1 hC194 hH1_ge hM1_cov (k5 - 1)
      set M2 := 5 ^ (k5 - 1) * M1
      set H2 := 5 ^ (k5 - 1) * H1
      have hM2_ge : 10 ^ 14 ≤ M2 := le_trans hM1_ge (Nat.le_mul_of_pos_left M1 (pow_pos (by decide) _))
      have hH2_ge : 54 * M2 ≤ 100 * H2 := by
        calc 54 * M2 = 5 ^ (k5 - 1) * (54 * M1) := by ring
          _ ≤ 5 ^ (k5 - 1) * (100 * H1) := Nat.mul_le_mul_left _ hH1_ge
          _ = 100 * H2 := by ring
      have hcov2 := lift_one_base_prime hq1_pr.1 hq1_43 (by rw [hps_eq, htail_c]; simp)
        hps_len hps_pw hps_pr3 (by omega) hM2_ge (dvd_mul_of_dvd_right hps_dvd_M1 _)
        hC194 hH2_ge hcov1 (n.factorization q1 - 1)
      set M3 := q1 ^ (n.factorization q1 - 1) * M2
      set H3 := q1 ^ (n.factorization q1 - 1) * H2
      have hM3_ge : 10 ^ 14 ≤ M3 := le_trans hM2_ge (Nat.le_mul_of_pos_left M2 (pow_pos hq1_pr.1.pos _))
      have hH3_ge : 54 * M3 ≤ 100 * H3 := by
        calc 54 * M3 = q1 ^ (n.factorization q1 - 1) * (54 * M2) := by ring
          _ ≤ q1 ^ (n.factorization q1 - 1) * (100 * H2) := Nat.mul_le_mul_left _ hH2_ge
          _ = 100 * H3 := by ring
      have hcov3 := lift_one_base_prime hq2_pr.1 hq2_43 (by rw [hps_eq, htail_c]; simp)
        hps_len hps_pw hps_pr3 (by omega) hM3_ge (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hps_dvd_M1 _) _)
        hC194 hH3_ge hcov2 (n.factorization q2 - 1)
      set M4 := q2 ^ (n.factorization q2 - 1) * M3
      set H4 := q2 ^ (n.factorization q2 - 1) * H3
      have hM4_ge : 10 ^ 14 ≤ M4 := le_trans hM3_ge (Nat.le_mul_of_pos_left M3 (pow_pos hq2_pr.1.pos _))
      have hH4_ge : 54 * M4 ≤ 100 * H4 := by
        calc 54 * M4 = q2 ^ (n.factorization q2 - 1) * (54 * M3) := by ring
          _ ≤ q2 ^ (n.factorization q2 - 1) * (100 * H3) := Nat.mul_le_mul_left _ hH3_ge
          _ = 100 * H4 := by ring
      have hcov4 := lift_one_base_prime hq3_pr.1 hq3_43 (by rw [hps_eq, htail_c]; simp)
        hps_len hps_pw hps_pr3 (by omega) hM4_ge
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hps_dvd_M1 _) _) _)
        hC194 hH4_ge hcov3 (n.factorization q3 - 1)
      set M5 := q3 ^ (n.factorization q3 - 1) * M4
      set H5 := q3 ^ (n.factorization q3 - 1) * H4
      have hM5_ge : 10 ^ 14 ≤ M5 := le_trans hM4_ge (Nat.le_mul_of_pos_left M4 (pow_pos hq3_pr.1.pos _))
      have hH5_ge : 54 * M5 ≤ 100 * H5 := by
        calc 54 * M5 = q3 ^ (n.factorization q3 - 1) * (54 * M4) := by ring
          _ ≤ q3 ^ (n.factorization q3 - 1) * (100 * H4) := Nat.mul_le_mul_left _ hH4_ge
          _ = 100 * H5 := by ring
      have hcov5 := lift_one_base_prime hq4_pr.1 hq4_43 (by rw [hps_eq, htail_c]; simp)
        hps_len hps_pw hps_pr3 (by omega) hM5_ge
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hps_dvd_M1 _) _) _) _)
        hC194 hH5_ge hcov4 (n.factorization q4 - 1)
      set M6 := q4 ^ (n.factorization q4 - 1) * M5
      set H6 := q4 ^ (n.factorization q4 - 1) * H5
      have hH6_ge : 54 * M6 ≤ 100 * H6 := by
        calc 54 * M6 = q4 ^ (n.factorization q4 - 1) * (54 * M5) := by ring
          _ ≤ q4 ^ (n.factorization q4 - 1) * (100 * H5) := Nat.mul_le_mul_left _ hH5_ge
          _ = 100 * H6 := by ring
      have hM6_eq_n : M6 = n := by
        have hp5 : 5 ^ (k5 - 1) * 5 = 5 ^ k5 := by rw [← pow_succ, Nat.sub_add_cancel hk5_lo]
        have hp1 : q1 ^ (n.factorization q1 - 1) * q1 = q1 ^ n.factorization q1 := by
          rw [← pow_succ, Nat.sub_add_cancel hq1_pr.2.2.2]
        have hp2 : q2 ^ (n.factorization q2 - 1) * q2 = q2 ^ n.factorization q2 := by
          rw [← pow_succ, Nat.sub_add_cancel hq2_pr.2.2.2]
        have hp3 : q3 ^ (n.factorization q3 - 1) * q3 = q3 ^ n.factorization q3 := by
          rw [← pow_succ, Nat.sub_add_cancel hq3_pr.2.2.2]
        have hp4 : q4 ^ (n.factorization q4 - 1) * q4 = q4 ^ n.factorization q4 := by
          rw [← pow_succ, Nat.sub_add_cancel hq4_pr.2.2.2]
        rw [hn_eq, htail_c]
        simp only [M6, M5, M4, M3, M2, hM1_eq, m0, List.map_cons, List.prod_cons]
        calc q4 ^ (n.factorization q4 - 1) * (q3 ^ (n.factorization q3 - 1) *
              (q2 ^ (n.factorization q2 - 1) * (q1 ^ (n.factorization q1 - 1) *
                (5 ^ (k5 - 1) * (5 * q1 * q2 * q3 * q4 * (rem.map (fun r => r ^ n.factorization r)).prod)))))
            = (5 ^ (k5 - 1) * 5) * ((q1 ^ (n.factorization q1 - 1) * q1) *
              ((q2 ^ (n.factorization q2 - 1) * q2) * ((q3 ^ (n.factorization q3 - 1) * q3) *
                ((q4 ^ (n.factorization q4 - 1) * q4) * (rem.map (fun r => r ^ n.factorization r)).prod)))) := by ring
          _ = 5 ^ k5 * (q1 ^ n.factorization q1 * (q2 ^ n.factorization q2 *
              (q3 ^ n.factorization q3 * (q4 ^ n.factorization q4 *
                (rem.map (fun r => r ^ n.factorization r)).prod)))) := by rw [hp5, hp1, hp2, hp3, hp4]
      rw [hM6_eq_n] at hcov5 hH6_ge
      have hE_le_H6 : E ≤ H6 := by omega
      obtain ⟨t, ht, hts⟩ := hcov5 E hCE hE_le_H6
      exact pseudoperfect_of_excess_subset ha ht (by rwa [← sigma_one_apply])
  -- Step 5: Split on 7 ∣ n vs ¬ 7 ∣ n
  have hsuf11 : SuffixComplete 11 (smallPrimes.drop 1) := by
    have h := suffixComplete_drop suffixComplete_smallPrimes 1 (by rw [smallPrimes_len]; omega)
    simpa [smallPrimes] using h
  by_cases h7_dvd : 7 ∣ n
  · -- CASE A: 7 ∣ n
    have htail_cons7 : ∃ tail', tail = 7 :: tail' := by
      cases hteq : tail with
      | nil => simp [hteq] at htail_len
      | cons a tail' =>
        have h7_pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h7_prime, h7_dvd, hn0⟩
        have h7_in : 7 ∈ 5 :: a :: tail' := by rw [← hteq, ← hps_eq]; exact (hps_mem 7).mpr h7_pf
        rcases List.mem_cons.mp h7_in with h57 | h1
        · omega
        · rcases List.mem_cons.mp h1 with rfl | hmem
          · exact ⟨tail', rfl⟩
          · have hpw' := hteq ▸ htail_pw
            have := (List.pairwise_cons.mp hpw').1 7 hmem
            have := (htail_pr a (by rw [hteq]; simp)).2.2.1
            omega
    obtain ⟨tail', htail_eq7⟩ := htail_cons7
    have htail'_len : tail'.length = 10 := by rw [htail_eq7] at htail_len; simp at htail_len; exact htail_len
    have htail'_pw : tail'.Pairwise (· < ·) := (List.pairwise_cons.mp (htail_eq7 ▸ htail_pw)).2
    have h7_lt_tail' : ∀ p ∈ tail', 7 < p := (List.pairwise_cons.mp (htail_eq7 ▸ htail_pw)).1
    have htail'_pr : ∀ p ∈ tail', p.Prime ∧ Odd p ∧ 11 ≤ p ∧ 1 ≤ n.factorization p := by
      intro p hp
      obtain ⟨h1, h2, _, h4⟩ := htail_pr p (by rw [htail_eq7]; simp [hp])
      have h7p := h7_lt_tail' p hp
      have hne9 : p ≠ 9 := by intro h; rw [h] at h1; revert h1; decide
      obtain ⟨m, hm⟩ := h2
      exact ⟨h1, ⟨m, hm⟩, by omega, h4⟩
    set k7 := n.factorization 7
    have hk7_lo : 1 ≤ k7 := (htail_pr 7 (by rw [htail_eq7]; simp)).2.2.2
    have hn_eq7 : n = 5 ^ k5 * 7 ^ k7 * (tail'.map (fun p => p ^ n.factorization p)).prod := by
      conv_lhs => rw [hn_eq, htail_eq7, List.map_cons, List.prod_cons, ← mul_assoc]
    by_cases hE_big : 194 ≤ E
    · -- LARGE EXCESS (E >= 194) for 7 ∣ n
      have htail'_ab_bound : ∀ (k idx P : ℕ) (hk : k < 10), idx + 10 ≤ smallPrimes.length →
          smallPrimes[idx]? = some P →
          35 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (10 - k)).prod) ≤
            48 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
              (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod) →
          tail'[k]'(by omega) < P := by
        intro k idx P hk hidx hsp_eq hdec
        by_contra hge
        have hP_le : P ≤ tail'[k]'(by omega) := by omega
        have hidx_lt : idx < smallPrimes.length := by omega
        have hsufP : SuffixComplete P (smallPrimes.drop idx) := by
          have h := suffixComplete_drop suffixComplete_smallPrimes idx hidx_lt
          have hget : smallPrimes[idx] = P := by simpa [List.getElem?_eq_getElem hidx_lt] using hsp_eq
          rwa [hget] at h
        have hsp208 : smallPrimes.length = 208 := smallPrimes_len
        have htk := forall2_take_of_suffixComplete hsuf11
          (htail'_pw.sublist (List.take_sublist k tail'))
          (fun p hp => let h := htail'_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
          (by rw [List.length_take, htail'_len, Nat.min_eq_left (by omega), List.length_drop, hsp208]; omega)
        rw [List.length_take, htail'_len, Nat.min_eq_left (by omega)] at htk
        have hdr_len_le : 10 - k ≤ (smallPrimes.drop idx).length := by
          rw [List.length_drop]; omega
        have hdr := forall2_take_of_suffixComplete hsufP
          (htail'_pw.sublist (List.drop_sublist k tail'))
          (fun p hp => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
            rw [List.getElem_drop] at *
            have h := htail'_pr (tail'[k + i]'(by simp at hi; omega)) (List.getElem_mem _)
            have hle := pairwise_lt_getElem_le htail'_pw (show k ≤ k + i by omega) (by simp at hi; omega)
            exact ⟨h.1, h.2.1, le_trans hP_le hle⟩)
          (by rw [List.length_drop, htail'_len]; exact hdr_len_le)
        rw [List.length_drop, htail'_len] at hdr
        have hab := abundancy_bound_full_5_7 ha hk5_lo hk7_lo htail'_pw
          (fun p hp => let h := htail'_pr p hp; ⟨h.1, h.2.2.1, h.2.2.2⟩) hn_eq7
        have hc1 := cross_le_of_forall2 htk (fun b hb => by
          have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
        have hc2 := cross_le_of_forall2 hdr (fun b hb => by
          have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega)
        have hbs_prod : (tail'.take k).prod * (tail'.drop k).prod = tail'.prod := by
          rw [← List.prod_append, List.take_append_drop]
        have hbs_den : ((tail'.take k).map (· - 1)).prod * ((tail'.drop k).map (· - 1)).prod =
            (tail'.map (· - 1)).prod := by
          rw [← List.prod_append, ← List.map_append, List.take_append_drop]
        have hd_pos1 : 0 < ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
            (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod) := by
          apply Nat.mul_pos
          · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega
          · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega
        have ht_den_pos : 0 < (tail'.map (· - 1)).prod :=
          List.prod_pos (fun x hx => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail'_pr r hr).1.two_le; omega)
        have hmul : 48 * (tail'.map (· - 1)).prod *
              ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod) <
            35 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (10 - k)).prod) *
              (tail'.map (· - 1)).prod := by
          calc 48 * (tail'.map (· - 1)).prod *
                ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                  (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod)
              < 35 * tail'.prod * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                  (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod) :=
                Nat.mul_lt_mul_of_pos_right hab hd_pos1
            _ = 35 * (((tail'.take k).prod * (((smallPrimes.drop 1).take k).map (· - 1)).prod) *
                  ((tail'.drop k).prod * (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod)) := by
                rw [← hbs_prod]; ring
            _ ≤ 35 * ((((smallPrimes.drop 1).take k).prod * ((tail'.take k).map (· - 1)).prod) *
                  (((smallPrimes.drop idx).take (10 - k)).prod * ((tail'.drop k).map (· - 1)).prod)) :=
                Nat.mul_le_mul_left 35 (Nat.mul_le_mul hc1 hc2)
            _ = 35 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (10 - k)).prod) *
                  (tail'.map (· - 1)).prod := by rw [← hbs_den]; ring
        have hmul2 : 35 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (10 - k)).prod) *
              (tail'.map (· - 1)).prod ≤
            48 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
              (((smallPrimes.drop idx).take (10 - k)).map (· - 1)).prod) * (tail'.map (· - 1)).prod :=
          Nat.mul_le_mul_right _ hdec
        linarith
      have ht0_lt : tail'[0]'(by omega) < 19 := htail'_ab_bound 0 4 19 (by omega) (by rw [smallPrimes_len]; omega) (by decide) (by decide)
      have ht1_lt : tail'[1]'(by omega) < 29 := htail'_ab_bound 1 6 29 (by omega) (by rw [smallPrimes_len]; omega) (by decide) (by decide)
      have ht2_lt : tail'[2]'(by omega) < 47 := htail'_ab_bound 2 11 47 (by omega) (by rw [smallPrimes_len]; omega) (by decide) (by decide)
      rcases htail'_c : tail' with _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, rem⟩⟩⟩
      · simp [htail'_c] at htail'_len
      · simp [htail'_c] at htail'_len
      · simp [htail'_c] at htail'_len
      · have hpw' := htail'_c ▸ htail'_pw
        have hq2_pr := htail'_pr q2 (by rw [htail'_c]; simp)
        have hq3_pr := htail'_pr q3 (by rw [htail'_c]; simp)
        have hq4_pr := htail'_pr q4 (by rw [htail'_c]; simp)
        have hq2_17 : q2 ≤ 17 := by
          simp only [htail'_c, List.getElem_cons_zero] at ht0_lt
          obtain ⟨m, hm⟩ := hq2_pr.2.1; omega
        have hq3_23 : q3 ≤ 23 := by
          simp only [htail'_c, List.getElem_cons_succ, List.getElem_cons_zero] at ht1_lt
          have h1 : q3 ≠ 25 := by intro h; rw [h] at hq3_pr; exact absurd hq3_pr.1 (by decide)
          have h2 : q3 ≠ 27 := by intro h; rw [h] at hq3_pr; exact absurd hq3_pr.1 (by decide)
          obtain ⟨m, hm⟩ := hq3_pr.2.1; omega
        have hq4_43 : q4 ≤ 43 := by
          simp only [htail'_c, List.getElem_cons_succ, List.getElem_cons_zero] at ht2_lt
          have h1 : q4 ≠ 45 := by intro h; rw [h] at hq4_pr; exact absurd hq4_pr.1 (by decide)
          obtain ⟨m, hm⟩ := hq4_pr.2.1; omega
        have hq23 : q2 < q3 := (List.pairwise_cons.mp hpw').1 q3 (by simp)
        have hq34 : q3 < q4 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1 q4 (by simp)
        obtain ⟨k, C, hbq_mem⟩ := baseQuad_exists hq2_pr.1 hq3_pr.1 hq4_pr.1
          hq2_pr.2.2.1 hq2_17 hq23 hq3_23 hq34 hq4_43
        have hbase_ok : checkQuadBase 7 q2 q3 q4 k C = true :=
          List.all_eq_true.mp all_baseQuads_ok (q2, q3, q4, k, C) hbq_mem
        have hC_le194 : C ≤ 194 := by
          obtain ⟨_, _, _, _, _, _, _, hC194, _⟩ := checkQuadBase_sound hbase_ok; exact hC194
        exact hlarge_from_base 7 q2 q3 q4 k C rem (by rw [htail_eq7, htail'_c]) hq4_43 hbase_ok (by omega)
    · -- SMALL EXCESS (E < 194) for 7 ∣ n
      have hE_lt194 : E < 194 := by omega
      have hres := dfs4_sound hn_lim ha hk5_lo hk7_lo hE_lt194 hE_mod4 dfs4_ok hsuf11 (by decide)
        (by simpa using htail'_pw) htail'_pr (by simp) rfl rfl (by simp) (by omega) (by simpa using hn_eq7)
      rcases hres with hpseud | hspec
      · exact hpseud
      · simp only [List.reverse_nil, List.nil_append] at hspec
        have hndvd : ∀ r, r.Prime → 11 ≤ r → (tail'.take 4).reverse.contains r = false →
            r < (tail'.take 4).reverse.headD 0 → ¬ r ∣ n :=
          fun r hrp hr11 hnot hlt => not_dvd_of_lt_take4' hn0 hrp hr11
            (by change ps = 5 :: 7 :: tail'; rw [hps_eq, htail_eq7]) htail'_pw hnot hlt
        have hn_gt50 : 50 < n := by
          have h51 : 5 ≤ 5 ^ k5 := Nat.le_self_pow (by omega) 5
          have : 5 * 436092044389001 ≤ n := by
            rw [hn_extra]
            exact le_trans (Nat.mul_le_mul h51 htail_prod_ge) (Nat.le_mul_of_pos_right _ hextra_pos)
          omega
        simp only [isSpecialSmallE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true', decide_eq_true_eq] at hspec
        rcases hspec with ((((((((((h2 | h10) | h38) | ⟨h34, ⟨h17n34, h17lt34⟩ | ⟨h11n34, h11lt34⟩⟩) | ⟨⟨h14, h13n⟩, h13lt⟩) |
            ⟨⟨h22, h17n⟩, h17lt⟩) | ⟨⟨⟨h26, h13n⟩, h19n⟩, h19lt⟩) |
            ⟨⟨⟨⟨⟨h30, h11n⟩, h17n⟩, h23n⟩, h29n⟩, h29lt⟩) |
            ⟨⟨h46, h11n⟩, h11lt⟩) | ⟨h50, ⟨h19n, h19lt⟩ | ⟨h13n, h13lt⟩⟩) |
            ⟨⟨⟨h62, h11n⟩, h19n⟩, h19lt⟩) |
            ⟨⟨⟨⟨⟨⟨h74, h11n⟩, h19n⟩, h29n⟩, h31n⟩, h37n⟩, h37lt⟩
        · exact False.elim (checkSmallE_sound smallE_fast_ok.1 (by omega) hn_lim ha hprim
            (by omega) (by simp) (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (smallE_10_sound hn_lim ha hprim (by omega)
            hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact smallE_38_sound hn_lim ha hprim (by omega) h7_dvd (by omega)
            hk5_lo htail_pw htail_pr htail_len hn_eq
        · exact False.elim (checkSmallE_sound smallE_34_38_ok.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; subst hr; exact hndvd 17 (by decide) (by decide) h17n34 h17lt34)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_34_38_ok.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; subst hr; exact hndvd 11 (by decide) (by decide) h11n34 h11lt34)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; subst hr; exact hndvd 13 (by decide) (by decide) h13n h13lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; subst hr; exact hndvd 17 (by decide) (by decide) h17n h17lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl
                · exact hndvd 13 (by decide) (by decide) h13n (by omega)
                · exact hndvd 19 (by decide) (by decide) h19n h19lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.2.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl
                · exact hndvd 11 (by decide) (by decide) h11n (by omega)
                · exact hndvd 17 (by decide) (by decide) h17n (by omega)
                · exact hndvd 23 (by decide) (by decide) h23n (by omega)
                · exact hndvd 29 (by decide) (by decide) h29n h29lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.2.2.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; subst hr; exact hndvd 11 (by decide) (by decide) h11n h11lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact smallE_50_sound hn_lim ha hprim (by omega) h7_dvd hn_gt50
            (Or.inl (hndvd 19 (by decide) (by decide) h19n h19lt))
            hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq
        · exact smallE_50_sound hn_lim ha hprim (by omega) h7_dvd hn_gt50
            (Or.inr (hndvd 13 (by decide) (by decide) h13n h13lt))
            hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.2.2.2.2.1 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl
                · exact hndvd 11 (by decide) (by decide) h11n (by omega)
                · exact hndvd 19 (by decide) (by decide) h19n h19lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
        · exact False.elim (checkSmallE_sound smallE_fast_ok.2.2.2.2.2.2.2 (by omega) hn_lim ha hprim
            (by omega)
            (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl
                · exact hndvd 11 (by decide) (by decide) h11n (by omega)
                · exact hndvd 19 (by decide) (by decide) h19n (by omega)
                · exact hndvd 29 (by decide) (by decide) h29n (by omega)
                · exact hndvd 31 (by decide) (by decide) h31n (by omega)
                · exact hndvd 37 (by decide) (by decide) h37n h37lt)
            (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq)
  · -- CASE B: ¬ 7 ∣ n
    have htail_ge11 : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 11 ≤ p ∧ 1 ≤ n.factorization p := by
      intro p hp
      have h := htail_pr p hp
      have hne7 : p ≠ 7 := by
        rintro rfl
        exact h7_dvd (Nat.dvd_of_mem_primeFactors ((hps_mem 7).mp (by rw [hps_eq]; simp [hp])))
      have hne9 : p ≠ 9 := by intro h9; rw [h9] at h; exact absurd h.1 (by decide)
      obtain ⟨m, hm⟩ := h.2.1
      exact ⟨h.1, ⟨m, hm⟩, by omega, h.2.2.2⟩
    -- Prove 2 <= k5
    have hk5_ge2 : 2 ≤ k5 := by
      by_contra hlt
      have hk1 : k5 = 1 := by omega
      set u := (tail.map (fun p => p ^ n.factorization p)).prod
      have hcop5u : Nat.Coprime 5 u := by
        apply coprime_list_prod_right
        intro x hx
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        have hr11 := (htail_ge11 r hr).2.2.1
        exact ((Nat.coprime_primes h5_prime (htail_ge11 r hr).1).mpr (by omega)).pow_right _
      have hab_u : 5 * u < 3 * sigma 1 u := by
        have h1 := Nat.abundant_iff_sum_divisors.mp ha
        rw [← sigma_one_apply, hn_eq, hk1, pow_one, isMultiplicative_sigma.map_mul_of_coprime hcop5u,
          ← pow_one 5, sigma_one_prime_pow_one h5_prime] at h1
        omega
      have hu_ge2 : 2 ≤ u := by
        rcases ht0 : tail with _ | ⟨a, _⟩
        · simp [ht0] at htail_len
        · have hap := (htail_ge11 a (by rw [ht0]; simp)).1
          have haf := (htail_ge11 a (by rw [ht0]; simp)).2.2.2
          have hpos : 0 < u := List.prod_pos (fun x hx => by
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact pow_pos (htail_ge11 r hr).1.pos _)
          exact le_trans hap.two_le (le_trans (Nat.le_self_pow (by omega) a)
            (Nat.le_of_dvd hpos (List.dvd_prod (List.mem_map.mpr ⟨a, by rw [ht0]; simp, rfl⟩))))
      have hsig_u := sigma_mul_prod_pred_lt u hu_ge2
      have hu_pf : u.primeFactors = tail.toFinset := by
        ext p
        rw [Nat.mem_primeFactors, List.mem_toFinset]
        constructor
        · rintro ⟨hp, hpdvd, _⟩
          exact prime_dvd_map_pow_prod hp (fun x hx => (htail_ge11 x hx).1) hpdvd
        · intro hp_t
          refine ⟨(htail_ge11 p hp_t).1, ?_, by omega⟩
          exact (dvd_pow_self p (by have := (htail_ge11 p hp_t).2.2.2; omega)).trans
            (List.dvd_prod (List.mem_map.mpr ⟨p, hp_t, rfl⟩))
      have hup : ∏ p ∈ u.primeFactors, p = tail.prod := by
        have h1 := prod_map_eq_finset_prod_of_nodup htail_nd (g := fun r => r)
        simpa [hu_pf] using h1.symm
      have hupd : ∏ p ∈ u.primeFactors, (p - 1) = (tail.map (· - 1)).prod := by
        rw [hu_pf, ← prod_map_eq_finset_prod_of_nodup htail_nd]
      rw [hup, hupd] at hsig_u
      have hf2 := forall2_take_of_suffixComplete hsuf11 htail_pw
        (fun p hp => let h := htail_ge11 p hp; ⟨h.1, h.2.1, h.2.2.1⟩) (by rw [htail_len, List.length_drop, smallPrimes_len]; omega)
      rw [htail_len] at hf2
      have hcross := cross_le_of_forall2 hf2 (fun b hb => by
        have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
      have hdec : 3 * ((smallPrimes.drop 1).take 11).prod ≤ 5 * (((smallPrimes.drop 1).take 11).map (· - 1)).prod := by decide
      have hmd_pos : 0 < (((smallPrimes.drop 1).take 11).map (· - 1)).prod := by decide
      have ht_den_pos : 0 < (tail.map (· - 1)).prod :=
        List.prod_pos (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail_ge11 r hr).1.two_le; omega)
      have h1 : 5 * (tail.map (· - 1)).prod < 3 * tail.prod := by
        have : 5 * (tail.map (· - 1)).prod * u < 3 * tail.prod * u := by
          calc 5 * (tail.map (· - 1)).prod * u = (5 * u) * (tail.map (· - 1)).prod := by ring
            _ < (3 * sigma 1 u) * (tail.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab_u ht_den_pos
            _ = 3 * (sigma 1 u * (tail.map (· - 1)).prod) := by ring
            _ < 3 * (u * tail.prod) := Nat.mul_lt_mul_of_pos_left hsig_u (by decide)
            _ = 3 * tail.prod * u := by ring
        exact (Nat.mul_lt_mul_right (by omega)).mp this
      have h2 : 5 * (((smallPrimes.drop 1).take 11).map (· - 1)).prod * (tail.map (· - 1)).prod <
          3 * ((smallPrimes.drop 1).take 11).prod * (tail.map (· - 1)).prod := by
        calc 5 * (((smallPrimes.drop 1).take 11).map (· - 1)).prod * (tail.map (· - 1)).prod
            = (5 * (tail.map (· - 1)).prod) * (((smallPrimes.drop 1).take 11).map (· - 1)).prod := by ring
          _ < (3 * tail.prod) * (((smallPrimes.drop 1).take 11).map (· - 1)).prod :=
              Nat.mul_lt_mul_of_pos_right h1 hmd_pos
          _ = 3 * (tail.prod * (((smallPrimes.drop 1).take 11).map (· - 1)).prod) := by ring
          _ ≤ 3 * (((smallPrimes.drop 1).take 11).prod * (tail.map (· - 1)).prod) :=
              Nat.mul_le_mul_left 3 hcross
          _ = 3 * ((smallPrimes.drop 1).take 11).prod * (tail.map (· - 1)).prod := by ring
      have := (Nat.mul_lt_mul_right ht_den_pos).mp h2
      omega
    -- Prove tail[0..3] = [11, 13, 17, 19]
    have hno7_ab : 8 * (tail.map (· - 1)).prod < 5 * tail.prod := by
      have hsig_lt := sigma_mul_prod_pred_lt n hn_ge2
      have hprod_pf : ∏ p ∈ n.primeFactors, p = 5 * tail.prod := by
        have h1 := prod_map_eq_finset_prod_of_nodup hps_nd (g := fun r => r)
        rw [hpf_eq, ← h1, hps_eq]; simp
      have hpred_pf : ∏ p ∈ n.primeFactors, (p - 1) = 4 * (tail.map (· - 1)).prod := by
        rw [hpf_eq, ← prod_map_eq_finset_prod_of_nodup hps_nd, hps_eq]; simp
      rw [hprod_pf, hpred_pf] at hsig_lt
      have hab : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
      have ht_den_pos : 0 < (tail.map (· - 1)).prod :=
        List.prod_pos (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail_ge11 r hr).1.two_le; omega)
      have : 8 * (tail.map (· - 1)).prod * n < 5 * tail.prod * n := by
        calc 8 * (tail.map (· - 1)).prod * n = (2 * n) * (4 * (tail.map (· - 1)).prod) := by ring
          _ < sigma 1 n * (4 * (tail.map (· - 1)).prod) :=
              Nat.mul_lt_mul_of_pos_right hab (by positivity)
          _ < n * (5 * tail.prod) := hsig_lt
          _ = 5 * tail.prod * n := by ring
      exact (Nat.mul_lt_mul_right hn_pos).mp this
    have hno7_ab_bound : ∀ (k idx P : ℕ) (hk : k < 11), idx + 11 ≤ smallPrimes.length →
        smallPrimes[idx]? = some P →
        5 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) ≤
          8 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
            (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) →
        tail[k]'(by omega) < P := by
      intro k idx P hk hidx hsp_eq hdec
      by_contra hge
      have hP_le : P ≤ tail[k]'(by omega) := by omega
      have hidx_lt : idx < smallPrimes.length := by omega
      have hsufP : SuffixComplete P (smallPrimes.drop idx) := by
        have h := suffixComplete_drop suffixComplete_smallPrimes idx hidx_lt
        have hget : smallPrimes[idx] = P := by simpa [List.getElem?_eq_getElem hidx_lt] using hsp_eq
        rwa [hget] at h
      have hsp208 : smallPrimes.length = 208 := smallPrimes_len
      have htk := forall2_take_of_suffixComplete hsuf11
        (htail_pw.sublist (List.take_sublist k tail))
        (fun p hp => let h := htail_ge11 p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by rw [List.length_take, htail_len, Nat.min_eq_left (by omega), List.length_drop, hsp208]; omega)
      rw [List.length_take, htail_len, Nat.min_eq_left (by omega)] at htk
      have hdr_len_le : 11 - k ≤ (smallPrimes.drop idx).length := by
        rw [List.length_drop]; omega
      have hdr := forall2_take_of_suffixComplete hsufP
        (htail_pw.sublist (List.drop_sublist k tail))
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_drop] at *
          have h := htail_ge11 (tail[k + i]'(by simp at hi; omega)) (List.getElem_mem _)
          have hle := pairwise_lt_getElem_le htail_pw (show k ≤ k + i by omega) (by simp at hi; omega)
          exact ⟨h.1, h.2.1, le_trans hP_le hle⟩)
        (by rw [List.length_drop, htail_len]; exact hdr_len_le)
      rw [List.length_drop, htail_len] at hdr
      have hc1 := cross_le_of_forall2 htk (fun b hb => by
        have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
      have hc2 := cross_le_of_forall2 hdr (fun b hb => by
        have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega)
      have hbs_prod : (tail.take k).prod * (tail.drop k).prod = tail.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have hbs_den : ((tail.take k).map (· - 1)).prod * ((tail.drop k).map (· - 1)).prod =
          (tail.map (· - 1)).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      have hd_pos1 : 0 < ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
          (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) := by
        apply Nat.mul_pos
        · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega
        · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega
      have hmul : 8 * (tail.map (· - 1)).prod *
            ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
              (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) <
          5 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
            (tail.map (· - 1)).prod := by
        calc 8 * (tail.map (· - 1)).prod *
              ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod)
            < 5 * tail.prod * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) :=
              Nat.mul_lt_mul_of_pos_right hno7_ab hd_pos1
          _ = 5 * (((tail.take k).prod * (((smallPrimes.drop 1).take k).map (· - 1)).prod) *
                ((tail.drop k).prod * (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod)) := by
              rw [← hbs_prod]; ring
          _ ≤ 5 * ((((smallPrimes.drop 1).take k).prod * ((tail.take k).map (· - 1)).prod) *
                (((smallPrimes.drop idx).take (11 - k)).prod * ((tail.drop k).map (· - 1)).prod)) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul hc1 hc2)
          _ = 5 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
                (tail.map (· - 1)).prod := by rw [← hbs_den]; ring
      have hmul2 : 5 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
            (tail.map (· - 1)).prod ≤
          8 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
            (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) * (tail.map (· - 1)).prod :=
        Nat.mul_le_mul_right _ hdec
      linarith
    have ht3_lt : tail[3]'(by omega) < 23 := hno7_ab_bound 3 5 23 (by omega) (by rw [smallPrimes_len]; omega) (by decide) (by decide)
    rcases htail_c : tail with _ | ⟨q1, _ | ⟨q2, _ | ⟨q3, _ | ⟨q4, rem⟩⟩⟩⟩
    · simp [htail_c] at htail_len
    · simp [htail_c] at htail_len
    · simp [htail_c] at htail_len
    · simp [htail_c] at htail_len
    · have hpw' := htail_c ▸ htail_pw
      have hq1_pr := htail_ge11 q1 (by rw [htail_c]; simp)
      have hq2_pr := htail_ge11 q2 (by rw [htail_c]; simp)
      have hq3_pr := htail_ge11 q3 (by rw [htail_c]; simp)
      have hq4_pr := htail_ge11 q4 (by rw [htail_c]; simp)
      have hq12 : q1 < q2 := (List.pairwise_cons.mp hpw').1 q2 (by simp)
      have hq23 : q2 < q3 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1 q3 (by simp)
      have hq34 : q3 < q4 := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).2).1 q4 (by simp)
      have hq4_22 : q4 < 23 := by simpa [htail_c] using ht3_lt
      have hne15_2 : q2 ≠ 15 := by intro h; rw [h] at hq2_pr; exact absurd hq2_pr.1 (by decide)
      have hne15_3 : q3 ≠ 15 := by intro h; rw [h] at hq3_pr; exact absurd hq3_pr.1 (by decide)
      have hne15_4 : q4 ≠ 15 := by intro h; rw [h] at hq4_pr; exact absurd hq4_pr.1 (by decide)
      have hne21_4 : q4 ≠ 21 := by intro h; rw [h] at hq4_pr; exact absurd hq4_pr.1 (by decide)
      obtain ⟨m1, hm1⟩ := hq1_pr.2.1
      obtain ⟨m2, hm2⟩ := hq2_pr.2.1
      obtain ⟨m3, hm3⟩ := hq3_pr.2.1
      obtain ⟨m4, hm4⟩ := hq4_pr.2.1
      have hq1_eq : q1 = 11 := by omega
      have hq2_eq : q2 = 13 := by omega
      have hq3_eq : q3 = 17 := by omega
      have hq4_eq : q4 = 19 := by omega
      subst hq1_eq hq2_eq hq3_eq hq4_eq
      by_cases hE_big : 65 ≤ E
      · exact hlarge_from_base 11 13 17 19 10 65 rem htail_c (by decide) no7_baseQuad_ok hE_big
      · have hE_lt65 : E < 65 := by omega
        have hi_mem : (E - 2) / 4 ∈ List.range 16 := List.mem_range.mpr (by omega)
        have hE_ok := List.all_eq_true.mp no7SmallE_ok.2.2 ((E - 2) / 4) hi_mem
        dsimp only at hE_ok
        have hE_eq : 4 * ((E - 2) / 4) + 2 = E := by omega
        rw [hE_eq] at hE_ok
        simp only [Bool.or_eq_true, beq_iff_eq] at hE_ok
        rcases hE_ok with (hbit | h2) | h10
        · have hnd_ds : no7SmallDivs.Nodup := strictlyInc_nodup no7SmallE_ok.1
          obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit hnd_ds hbit
          have h25_dvd_n : 25 * 11 * 13 * 17 * 19 ∣ n := by
            rw [hn_eq, htail_c]
            simp only [List.map_cons, List.prod_cons]
            have h52 : 25 ∣ 5 ^ k5 := by
              have : (5 : ℕ) ^ 2 = 25 := by norm_num
              rw [← this]; exact Nat.pow_dvd_pow 5 hk5_ge2
            have h11 : 11 ∣ 11 ^ n.factorization 11 := dvd_pow_self 11 (by omega)
            have h13 : 13 ∣ 13 ^ n.factorization 13 := dvd_pow_self 13 (by omega)
            have h17 : 17 ∣ 17 ^ n.factorization 17 := dvd_pow_self 17 (by omega)
            have h19 : 19 ∣ 19 ^ n.factorization 19 := dvd_pow_self 19 (by omega)
            have heq : 25 * 11 * 13 * 17 * 19 = 25 * (11 * (13 * (17 * 19))) := by ring
            rw [heq]
            exact mul_dvd_mul h52 (mul_dvd_mul h11 (mul_dvd_mul h13 (mul_dvd_mul h17 (dvd_mul_of_dvd_left h19 _))))
          have h65_lt_n : 65 < n :=
            lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd hn_pos h25_dvd_n)
          refine pseudoperfect_of_excess_subset ha (t := t) ?_ ?_
          · intro d hd
            have hd_ds := List.mem_toFinset.mp (ht hd)
            have hd_ok := List.all_eq_true.mp no7SmallE_ok.2.1 d hd_ds
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd_ok
            exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hd_ok.1).trans h25_dvd_n,
              lt_of_le_of_lt hd_ok.2 h65_lt_n⟩
          · rw [hsum, ← sigma_one_apply]
        · exfalso
          exact checkSmallE_sound smallE_fast_ok.1 (by decide) hn_lim ha hprim
            (by linarith) (by simp) (by simp) hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq
        · exfalso
          exact smallE_10_sound hn_lim ha hprim (by linarith)
            hk5_lo hk5_hi htail_pw htail_pr htail_len hn_eq

end OddWeird12

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OddWeird12.main_proof
