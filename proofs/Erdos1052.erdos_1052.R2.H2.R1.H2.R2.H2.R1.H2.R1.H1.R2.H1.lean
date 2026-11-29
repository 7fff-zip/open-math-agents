import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
import Mathlib

/-!
Proof of `H1` of the reduction `Erdos1052.erdos_1052.R2.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2`
(reduction by mattdorman, PR 72911).

Write `b = 2^a c`, `u` for the product over the prime factors of `b`, and `r + 1 = 2 p t`.
Splitting `1 + r` off the left product and `p` off the right product of the equation and
cancelling `2 p` gives `u * t * ∏_(S - r) (1 + s) = b * ∏_(S - p) s`. The prime `p` divides
neither `b` nor any other element of `S`, so it divides no factor on the left: not `t`, and
not `1 + 2^a` or `1 + c`, which both divide `u` (since `c` is a prime power, the factors of
`u` at `2` and at the prime of `c` are `1 + 2^a` and `1 + c`). `t` is odd because
`r + 1 = 2 mod 4`, and `0 < t < r` with `r` prime, so `t` is coprime to `2^a` and to `r`,
which leaves `t ∣ c * ∏_(S - p - r) s`. When `t = 1`, `r = 2p - 1` and the prime `r` rules out
`p = 2 mod 3` unless `p = 3`.
-/

open scoped BigOperators

theorem desk2_mod12_link (p r : ℕ) (hp43 : p % 4 = 3) (hpr : p < r) (hmul : 2 * p = r + 1)
    (hp3 : p % 3 ≠ 0 ∨ p = 3) (hr3 : r % 3 ≠ 0 ∨ r = 3) :
    p = 3 ∨ (p % 12 = 7 ∧ r % 12 = 1) := by
  have h12 : p % 12 = 3 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases h12 with h | h | h <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro c hc_odd hc_pow hc_card hc_ne9 hc25 a S
  dsimp only
  intro ha5 hS4 hSsub hSprime heq p hp hp43 r hr hpr hr41 h2p
  set t := (r + 1) / (2 * p) with ht_def
  have hp_prime : p.Prime := (hSprime p hp).1
  have hp_nb : ¬ p ∣ 2 ^ a * c := (hSprime p hp).2
  have hr_prime : r.Prime := (hSprime r hr).1
  have hrp : r ≠ p := by omega
  have hmul : 2 * p * t = r + 1 := Nat.mul_div_cancel' h2p
  have hc0 : c ≠ 0 := by omega
  have h2a0 : 2 ^ a ≠ 0 := pow_ne_zero a (by norm_num)
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a0 hc0
  -- product splittings
  have hP1 : ∏ s ∈ S, (1 + s) = (1 + r) * ∏ s ∈ S.erase r, (1 + s) :=
    (Finset.mul_prod_erase S (fun s => 1 + s) hr).symm
  have hP2 : ∏ s ∈ S, s = p * ∏ s ∈ S.erase p, s :=
    (Finset.mul_prod_erase S (fun s => s) hp).symm
  have hrS : r ∈ S.erase p := Finset.mem_erase.2 ⟨hrp, hr⟩
  have hP3 : ∏ s ∈ S.erase p, s = r * ∏ s ∈ (S.erase p).erase r, s :=
    (Finset.mul_prod_erase (S.erase p) (fun s => s) hrS).symm
  set u := ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q) with hu_def
  set P1 := ∏ s ∈ S.erase r, (1 + s) with hP1_def
  set P2 := ∏ s ∈ S.erase p, s with hP2_def
  set Q := ∏ s ∈ (S.erase p).erase r, s with hQ_def
  -- cancel 2p
  have key : u * t * P1 = 2 ^ a * c * P2 := by
    have h := heq
    rw [hP1, hP2, show 1 + r = 2 * p * t by omega] at h
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 * p by have := hp_prime.two_le; omega)
    calc 2 * p * (u * t * P1) = u * (2 * p * t * P1) := by ring
      _ = 2 * (2 ^ a * c) * (p * P2) := h
      _ = 2 * p * (2 ^ a * c * P2) := by ring
  -- p does not divide P2
  have hpP2 : ¬ p ∣ P2 := by
    rw [hP2_def, Prime.dvd_finsetProd_iff hp_prime.prime]
    rintro ⟨s, hs, hps⟩
    have hsp : s ≠ p := (Finset.mem_erase.1 hs).1
    have hs_prime : s.Prime := (hSprime s (Finset.mem_erase.1 hs).2).1
    exact hsp ((Nat.prime_dvd_prime_iff_eq hp_prime hs_prime).1 hps).symm
  have hpX : ¬ p ∣ u * t * P1 := by
    rw [key]
    intro h
    rcases (Nat.Prime.dvd_mul hp_prime).1 h with h | h
    · exact hp_nb h
    · exact hpP2 h
  -- (1 + 2^a) ∣ u
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by
        rintro h; exact (Nat.not_even_iff_odd.2 hc_odd) (even_iff_two_dvd.2 h))]
    simp
  have h2mem : 2 ∈ (2 ^ a * c).primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c, hb0⟩
  have h2u : 1 + 2 ^ a ∣ u := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ (2 ^ a * c).factorization q) h2mem
    simp only [hfac2] at h
    exact h
  -- (1 + c) ∣ u
  obtain ⟨q0, hq0⟩ := Finset.card_eq_one.1 hc_card
  have hq0c : q0 ∈ c.primeFactors := hq0 ▸ Finset.mem_singleton_self q0
  have hq0_prime : q0.Prime := Nat.prime_of_mem_primeFactors hq0c
  have hq0_dvd : q0 ∣ c := Nat.dvd_of_mem_primeFactors hq0c
  have hcq : q0 ^ c.factorization q0 = c := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hc0]
    rw [Finsupp.prod, Nat.support_factorization, hq0, Finset.prod_singleton]
  have hq0_ne2 : ¬ q0 ∣ 2 ^ a := by
    intro h
    have h2 : q0 ∣ 2 := hq0_prime.dvd_of_dvd_pow h
    have : q0 = 2 := (Nat.prime_dvd_prime_iff_eq hq0_prime Nat.prime_two).1 h2
    subst this
    exact (Nat.not_even_iff_odd.2 hc_odd) (even_iff_two_dvd.2 hq0_dvd)
  have hfacq : (2 ^ a * c).factorization q0 = c.factorization q0 := by
    rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq0_ne2, zero_add]
  have hqmem : q0 ∈ (2 ^ a * c).primeFactors := by
    rw [Nat.primeFactors_mul h2a0 hc0]
    exact Finset.mem_union_right _ hq0c
  have hcu : 1 + c ∣ u := by
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ (2 ^ a * c).factorization q) hqmem
    simp only [hfacq, hcq] at h
    exact h
  -- the six claims
  have ht_odd : Odd t := by
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨k, hk⟩ := h
    have h4 : r + 1 = 4 * (p * k) := by rw [← hmul, hk]; ring
    omega
  have hp_t : ¬ p ∣ t := fun h => hpX (dvd_mul_of_dvd_left (Dvd.dvd.mul_left h u) P1)
  refine ⟨ht_odd, fun h => hpX (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h h2u) t) P1),
    fun h => hpX (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_trans h hcu) t) P1), hp_t, ?_, ?_⟩
  · have htX : t ∣ 2 ^ a * (r * (c * Q)) := by
      have : t ∣ u * t * P1 := dvd_mul_of_dvd_left (dvd_mul_left t u) P1
      rw [key, hP3] at this
      have e : 2 ^ a * c * (r * Q) = 2 ^ a * (r * (c * Q)) := by ring
      rw [e] at this
      exact this
    have hcop2 : Nat.Coprime t (2 ^ a) :=
      Nat.Coprime.pow_right a ((Nat.coprime_two_left.2 ht_odd).symm)
    have ht_pos : 0 < t := ht_odd.pos
    have h6 : 6 * t ≤ r + 1 := hmul ▸ Nat.mul_le_mul_right t (by have := hp_prime.two_le; omega)
    have hrt : ¬ r ∣ t := fun h => by
      have := Nat.le_of_dvd ht_pos h
      omega
    have hcopr : Nat.Coprime t r := ((Nat.Prime.coprime_iff_not_dvd hr_prime).2 hrt).symm
    exact Nat.Coprime.dvd_of_dvd_mul_left hcopr (Nat.Coprime.dvd_of_dvd_mul_left hcop2 htX)
  · intro ht1
    rw [ht1, mul_one] at hmul
    have hp3 : p % 3 ≠ 0 ∨ p = 3 := by
      by_cases h : p % 3 = 0
      · exact Or.inr ((Nat.Prime.eq_one_or_self_of_dvd hp_prime 3
          (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
      · exact Or.inl h
    have hr3 : r % 3 ≠ 0 ∨ r = 3 := by
      by_cases h : r % 3 = 0
      · exact Or.inr ((Nat.Prime.eq_one_or_self_of_dvd hr_prime 3
          (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)).symm
      · exact Or.inl h
    exact desk2_mod12_link p r hp43 hpr hmul hp3 hr3
