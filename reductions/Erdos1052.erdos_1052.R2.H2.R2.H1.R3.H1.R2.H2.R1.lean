import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2

/-!
Reduction for Erdos 1052 odd-exponent seed-pair step H2 (where p % 8 = 3 or r % 8 = 3).
Normalizes WLOG p % 8 = 3, proves 3 | c or 3 in S, 3 * p * r | 2 ^ a + 1, exact 2-adic
valuation balance v2(sigma_c) + sum_{x in S} v2(1 + x) = a + 1, v2(1 + p) = 2, and
(p + 1) / 4 | c * prod_{x in S} x with an odd prime factor t | p + 1 satisfying t | c or t in S.
Splits into H1 (r % 8 = 3) and H2 (r % 8 = 1) with strengthened 2-adic and odd-quotient bounds.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H1.R2.H2
-- Credit: @alpofreely

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2 (u_eq_seed_mul_sigma odd_seed_mod_eight)

private lemma three_dvd_two_pow_add_one {a : ℕ} (ha : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  have hodd : Odd a := Nat.odd_iff.mpr ha
  simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1

private lemma three_mul_pair_dvd {a p r : ℕ} (ha : a % 2 = 1)
    (hp : p.Prime) (hr : r.Prime) (hpr : p * r ∣ 2 ^ a + 1)
    (hp3 : 3 < p) (hr3 : 3 < r) : 3 * (p * r) ∣ 2 ^ a + 1 := by
  have h3p : Nat.Coprime 3 p := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro hd
    rcases hp.eq_one_or_self_of_dvd 3 hd with h1 | h3 <;> omega
  have h3r : Nat.Coprime 3 r := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro hd
    rcases hr.eq_one_or_self_of_dvd 3 hd with h1 | h3 <;> omega
  exact (h3p.mul_right h3r).mul_dvd_of_dvd_of_dvd (three_dvd_two_pow_add_one ha) hpr

private lemma prime_dvd_c_or_mem_S {c a u t : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c)
    (hbal : u * (∏ x ∈ S, (1 + x)) = (2 * (2 ^ a * c)) * (∏ x ∈ S, x))
    (ht : t.Prime) (ht2 : t ≠ 2) (hd : t ∣ u * (∏ x ∈ S, (1 + x))) :
    t ∣ c ∨ t ∈ S := by
  rw [hbal] at hd
  rcases ht.dvd_mul.mp hd with hleft | hprod
  · rcases ht.dvd_mul.mp hleft with h2 | h2ac
    · exact absurd ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp h2) ht2
    · rcases ht.dvd_mul.mp h2ac with h2a | hc
      · exact absurd ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow h2a)) ht2
      · exact Or.inl hc
  · obtain ⟨x, hx, htx⟩ := (ht.prime.dvd_finsetProd_iff (fun y => y)).mp hprod
    have hEq : t = x := (Nat.prime_dvd_prime_iff_eq ht (hS x hx).1).mp htx
    exact Or.inr (hEq ▸ hx)

private lemma odd_dvd_c_mul_prod_of_mem_S {c a u d q : ℕ} {S : Finset ℕ}
    (hbal : u * (∏ x ∈ S, (1 + x)) = (2 * (2 ^ a * c)) * (∏ x ∈ S, x))
    (hq : q ∈ S) (hd_odd : d % 2 = 1) (hd : d ∣ 1 + q) :
    d ∣ c * (∏ x ∈ S, x) := by
  have hd_lhs : d ∣ u * (∏ x ∈ S, (1 + x)) :=
    dvd_trans hd (dvd_trans (Finset.dvd_prod_of_mem _ hq) (dvd_mul_left _ _))
  rw [hbal] at hd_lhs
  have hrew : (2 * (2 ^ a * c)) * (∏ x ∈ S, x) = (2 ^ (a + 1)) * (c * (∏ x ∈ S, x)) := by
    rw [pow_succ']
    ring
  rw [hrew] at hd_lhs
  have hcop2 : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    omega
  exact (hcop2.pow_right (a + 1)).dvd_of_dvd_mul_left hd_lhs

private lemma factorization_two_eq_one_of_mod_eight_eq_one {q : ℕ} (hq : q % 8 = 1) :
    (1 + q).factorization 2 = 1 := by
  have h0 : 1 + q ≠ 0 := by omega
  have hge : 1 ≤ (1 + q).factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd h0 (by omega)
  have hlt : (1 + q).factorization 2 < 2 := by
    by_contra h2
    have h4 : 2 ^ 2 ∣ 1 + q := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr (by omega)
    omega
  omega

private lemma factorization_two_eq_two_of_mod_eight_eq_three {q : ℕ} (hq : q % 8 = 3) :
    (1 + q).factorization 2 = 2 := by
  have h0 : 1 + q ≠ 0 := by omega
  have hge : 2 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization h0).mp (by omega)
  have hlt : (1 + q).factorization 2 < 3 := by
    by_contra h3
    have h8 : 2 ^ 3 ∣ 1 + q := (Nat.prime_two.pow_dvd_iff_le_factorization h0).mpr (by omega)
    omega
  omega

private lemma v2_balance {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 5 ≤ a)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 +
      (∑ x ∈ S, (1 + x).factorization 2) = a + 1 := by
  have ha0 : a ≠ 0 := by omega
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hu := u_eq_seed_mul_sigma hc ha0
  dsimp only at hu
  rw [hu] at hbal
  set σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  have hseed0 : 2 ^ a + 1 ≠ 0 := by positivity
  have hσ0 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hprod1_0 : (∏ x ∈ S, (1 + x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => by positivity)
  have hprod_0 : (∏ x ∈ S, x) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x hx => (hS x hx).1.ne_zero)
  have h2a0 : 2 ^ a ≠ 0 := by positivity
  have h2ac0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a0 hc0
  have hfac := congr_arg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_mul (mul_ne_zero hseed0 hσ0) hprod1_0,
    Nat.factorization_mul hseed0 hσ0,
    Nat.factorization_mul (mul_ne_zero (by norm_num) h2ac0) hprod_0,
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) h2ac0,
    Nat.factorization_mul h2a0 hc0,
    Nat.factorization_prod (fun x _ => by positivity : ∀ x ∈ S, 1 + x ≠ 0),
    Nat.factorization_prod (fun x hx => (hS x hx).1.ne_zero)] at hfac
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply] at hfac
  have hseed_v2 : (2 ^ a + 1).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    omega
  have hc_v2 : c.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨k, hk⟩ := hc
    omega
  have h2_v2 : (2 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  have h2a_v2 : (2 ^ a).factorization 2 = a := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
  have hS_v2 : ∑ x ∈ S, x.factorization 2 = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h2x
    have hx2 : x = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS x hx).1).mp h2x |>.symm
    have h2dvd : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha0) c
    exact (hS x hx).2 (hx2 ▸ h2dvd)
  rw [hseed_v2, hc_v2, h2_v2, h2a_v2, hS_v2] at hfac
  omega

private lemma odd_prime_factor_of_quotient {c a u q m k : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c)
    (hbal : u * (∏ x ∈ S, (1 + x)) = (2 * (2 ^ a * c)) * (∏ x ∈ S, x))
    (hq : q ∈ S) (hkm : k * m = q + 1) (hm_odd : m % 2 = 1) (hm3 : 3 ≤ m) :
    ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ q + 1 ∧ k * t ≤ q + 1 ∧ (t ∣ c ∨ t ∈ S) := by
  obtain ⟨t, ht_prime, ht_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have ht2 : t ≠ 2 := by
    rintro rfl
    omega
  have ht_dvd_q1 : t ∣ q + 1 := dvd_trans ht_dvd ⟨k, by linarith⟩
  have htle : t ≤ m := Nat.le_of_dvd (by omega) ht_dvd
  have hkt : k * t ≤ q + 1 := by
    calc
      k * t ≤ k * m := Nat.mul_le_mul_left k htle
      _ = q + 1 := hkm
  have ht_lhs : t ∣ u * (∏ x ∈ S, (1 + x)) := by
    have h1q : t ∣ 1 + q := by rwa [add_comm]
    exact dvd_trans h1q (dvd_trans (Finset.dvd_prod_of_mem _ hq) (dvd_mul_left _ _))
  exact ⟨t, ht_prime, ht2, ht_dvd_q1, hkt, prime_dvd_c_or_mem_S hS hbal ht_prime ht2 ht_lhs⟩

private lemma v2_pos_of_mem_S {c a : ℕ} {S : Finset ℕ} (ha : 5 ≤ a)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2 ^ a * c) {x : ℕ} (hx : x ∈ S) :
    1 ≤ (1 + x).factorization 2 := by
  have hx2 : x ≠ 2 := by
    rintro rfl
    exact (hS 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have hxodd : Odd x := (hS x hx).1.odd_of_ne_two hx2
  obtain ⟨k, hk⟩ := hxodd
  exact Nat.prime_two.factorization_pos_of_dvd (by omega) (by omega)

private lemma bound_normalized {c B1 B2 : ℕ}
    (hc : Odd c)
    (h1 : ∀ a : ℕ, ∀ S : Finset ℕ,
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 8 = 3 → r % 8 = 3 → 11 ≤ p → 11 ≤ r →
      (3 ∣ c ∨ 3 ∈ S) → 3 * (p * r) ∣ 2 ^ a + 1 →
      σ.factorization 2 + (∑ x ∈ S, (1 + x).factorization 2) = a + 1 →
      σ.factorization 2 + S.card + 2 ≤ a + 1 →
      (1 + p).factorization 2 = 2 → (1 + r).factorization 2 = 2 →
      ((p + 1) / 4) % 2 = 1 → (p + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      ((r + 1) / 4) % 2 = 1 → (r + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ p + 1 ∧ 4 * t ≤ p + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 4 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      min p r ≤ B1)
    (h2 : ∀ a : ℕ, ∀ S : Finset ℕ,
      let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 8 = 3 → r % 8 = 1 → 11 ≤ p → 17 ≤ r →
      (3 ∣ c ∨ 3 ∈ S) → 3 * (p * r) ∣ 2 ^ a + 1 →
      σ.factorization 2 + (∑ x ∈ S, (1 + x).factorization 2) = a + 1 →
      σ.factorization 2 + S.card + 1 ≤ a + 1 →
      (1 + p).factorization 2 = 2 → (1 + r).factorization 2 = 1 →
      ((p + 1) / 4) % 2 = 1 → (p + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      ((r + 1) / 2) % 2 = 1 → (r + 1) / 2 ∣ c * (∏ x ∈ S, x) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ p + 1 ∧ 4 * t ≤ p + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 2 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      min p r ≤ B2)
    {a : ℕ} {S : Finset ℕ}
    (ha5 : 5 ≤ a) (hScard : 4 ≤ S.card)
    (hSIcc : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (haodd : a % 2 = 1)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p * r ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hrS : r ∈ S) (hpne : p ≠ r) (hp3 : 3 < p) (hr3 : 3 < r)
    (hp8 : p % 8 = 3) :
    min p r ≤ max B1 B2 := by
  have hp11 : 11 ≤ p := by omega
  have h3_dvd_seed : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one haodd
  have h3_or : 3 ∣ c ∨ 3 ∈ S := by
    have hu := u_eq_seed_mul_sigma hc (by omega : a ≠ 0)
    dsimp only at hu
    have h3_u : 3 ∣ ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) := by
      rw [hu]
      exact dvd_mul_of_dvd_left h3_dvd_seed _
    exact prime_dvd_c_or_mem_S hS hbal Nat.prime_three (by decide) (dvd_mul_of_dvd_left h3_u _)
  have h3pr : 3 * (p * r) ∣ 2 ^ a + 1 := three_mul_pair_dvd haodd hp hr hpr hp3 hr3
  have hv2 := v2_balance hc ha5 hS hbal
  have hpv2 : (1 + p).factorization 2 = 2 := factorization_two_eq_two_of_mod_eight_eq_three hp8
  have hmp_odd : ((p + 1) / 4) % 2 = 1 := by omega
  have hmp_ge3 : 3 ≤ (p + 1) / 4 := by omega
  have hmp_dvd : (p + 1) / 4 ∣ c * (∏ x ∈ S, x) := by
    apply odd_dvd_c_mul_prod_of_mem_S hbal hpS hmp_odd
    exact ⟨4, by omega⟩
  have htp : ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ p + 1 ∧ 4 * t ≤ p + 1 ∧ (t ∣ c ∨ t ∈ S) :=
    odd_prime_factor_of_quotient hS hbal hpS (by omega : 4 * ((p + 1) / 4) = p + 1) hmp_odd hmp_ge3
  have hr8_cases : r % 8 = 1 ∨ r % 8 = 3 :=
    odd_seed_mod_eight hr haodd (dvd_trans (dvd_mul_left r p) hpr)
  rcases hr8_cases with hr8_1 | hr8_3
  · have hr17 : 17 ≤ r := by
      by_contra hlt
      have : r = 1 ∨ r = 9 := by omega
      rcases this with rfl | rfl
      · exact hr.ne_one rfl
      · exact absurd hr (by decide)
    have hrv2 : (1 + r).factorization 2 = 1 := factorization_two_eq_one_of_mod_eight_eq_one hr8_1
    have hsum_ge : S.card + 1 ≤ ∑ x ∈ S, (1 + x).factorization 2 := by
      rw [← Finset.add_sum_erase S (fun x => (1 + x).factorization 2) hpS, hpv2]
      have hrest : (S.erase p).card ≤ ∑ x ∈ S.erase p, (1 + x).factorization 2 := by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.card_nsmul_le_sum (S.erase p) (fun x => (1 + x).factorization 2) 1
            (fun x hx => v2_pos_of_mem_S ha5 hS (Finset.mem_of_mem_erase hx))
      have hcard_er : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hpS
      omega
    have hbound_v2 :
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 + S.card + 1 ≤ a + 1 := by
      omega
    have hmr_odd : ((r + 1) / 2) % 2 = 1 := by omega
    have hmr_ge9 : 9 ≤ (r + 1) / 2 := by omega
    have hmr_dvd : (r + 1) / 2 ∣ c * (∏ x ∈ S, x) := by
      apply odd_dvd_c_mul_prod_of_mem_S hbal hrS hmr_odd
      exact ⟨2, by omega⟩
    have htr : ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 2 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S) :=
      odd_prime_factor_of_quotient hS hbal hrS (by omega : 2 * ((r + 1) / 2) = r + 1) hmr_odd (by omega)
    exact le_trans (h2 a S ha5 hScard hSIcc hS hbal haodd p r hp hr hpr hpS hrS hpne
      hp8 hr8_1 hp11 hr17 h3_or h3pr hv2 hbound_v2 hpv2 hrv2
      hmp_odd hmp_dvd hmr_odd hmr_dvd htp htr) (le_max_right _ _)
  · have hr11 : 11 ≤ r := by omega
    have hrv2 : (1 + r).factorization 2 = 2 := factorization_two_eq_two_of_mod_eight_eq_three hr8_3
    have hsum_ge : S.card + 2 ≤ ∑ x ∈ S, (1 + x).factorization 2 := by
      have hr_er : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hpne.symm, hrS⟩
      rw [← Finset.add_sum_erase S (fun x => (1 + x).factorization 2) hpS, hpv2,
        ← Finset.add_sum_erase (S.erase p) (fun x => (1 + x).factorization 2) hr_er, hrv2]
      have hrest : ((S.erase p).erase r).card ≤ ∑ x ∈ (S.erase p).erase r, (1 + x).factorization 2 := by
        simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
          Finset.card_nsmul_le_sum ((S.erase p).erase r) (fun x => (1 + x).factorization 2) 1
            (fun x hx => v2_pos_of_mem_S ha5 hS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
      have hc1 : (S.erase p).card + 1 = S.card := Finset.card_erase_add_one hpS
      have hc2 : ((S.erase p).erase r).card + 1 = (S.erase p).card := Finset.card_erase_add_one hr_er
      omega
    have hbound_v2 :
        (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)).factorization 2 + S.card + 2 ≤ a + 1 := by
      omega
    have hmr_odd : ((r + 1) / 4) % 2 = 1 := by omega
    have hmr_ge3 : 3 ≤ (r + 1) / 4 := by omega
    have hmr_dvd : (r + 1) / 4 ∣ c * (∏ x ∈ S, x) := by
      apply odd_dvd_c_mul_prod_of_mem_S hbal hrS hmr_odd
      exact ⟨4, by omega⟩
    have htr : ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 4 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S) :=
      odd_prime_factor_of_quotient hS hbal hrS (by omega : 4 * ((r + 1) / 4) = r + 1) hmr_odd hmr_ge3
    exact le_trans (h1 a S ha5 hScard hSIcc hS hbal haodd p r hp hr hpr hpS hrS hpne
      hp8 hr8_3 hp11 hr11 h3_or h3pr hv2 hbound_v2 hpv2 hrv2
      hmp_odd hmp_dvd hmr_odd hmr_dvd htp htr) (le_max_left _ _)

def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 8 = 3 → r % 8 = 3 → 11 ≤ p → 11 ≤ r →
      (3 ∣ c ∨ 3 ∈ S) → 3 * (p * r) ∣ 2 ^ a + 1 →
      σ.factorization 2 + (∑ x ∈ S, (1 + x).factorization 2) = a + 1 →
      σ.factorization 2 + S.card + 2 ≤ a + 1 →
      (1 + p).factorization 2 = 2 → (1 + r).factorization 2 = 2 →
      ((p + 1) / 4) % 2 = 1 → (p + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      ((r + 1) / 4) % 2 = 1 → (r + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ p + 1 ∧ 4 * t ≤ p + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 4 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      min p r ≤ B

def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let σ := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    σ < 2 * c →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      p % 8 = 3 → r % 8 = 1 → 11 ≤ p → 17 ≤ r →
      (3 ∣ c ∨ 3 ∈ S) → 3 * (p * r) ∣ 2 ^ a + 1 →
      σ.factorization 2 + (∑ x ∈ S, (1 + x).factorization 2) = a + 1 →
      σ.factorization 2 + S.card + 1 ≤ a + 1 →
      (1 + p).factorization 2 = 2 → (1 + r).factorization 2 = 1 →
      ((p + 1) / 4) % 2 = 1 → (p + 1) / 4 ∣ c * (∏ x ∈ S, x) →
      ((r + 1) / 2) % 2 = 1 → (r + 1) / 2 ∣ c * (∏ x ∈ S, x) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ p + 1 ∧ 4 * t ≤ p + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      (∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ r + 1 ∧ 2 * t ≤ r + 1 ∧ (t ∣ c ∨ t ∈ S)) →
      min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2.H2 := by
  intro hH1 hH2 c hc hpow hdef
  obtain ⟨B1, hB1⟩ := hH1 c hc hpow hdef
  obtain ⟨B2, hB2⟩ := hH2 c hc hpow hdef
  refine ⟨max B1 B2, ?_⟩
  intro a S
  dsimp only
  intro ha5 hScard hSIcc hS hbal haodd p r hp hr hpr hpS hrS hpne hp3 hr3 hmod8
  rcases hmod8 with hp8 | hr8
  · exact bound_normalized hc hB1 hB2 ha5 hScard hSIcc hS hbal haodd hp hr hpr hpS hrS hpne hp3 hr3 hp8
  · rw [min_comm]
    exact bound_normalized hc hB1 hB2 ha5 hScard hSIcc hS hbal haodd hr hp
      (by rwa [mul_comm]) hrS hpS hpne.symm hr3 hp3 hr8

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R2_H2_R1
