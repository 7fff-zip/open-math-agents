import OMAReductions.R_oeis_a309581_R1
import Mathlib

/-!
Primes p = 3 (mod 8) have exactly two zeros of the Pell numbers in a fundamental period mod p.
Work in a field K of characteristic p containing w = sqrt 2; with r = 1 + w, s = 1 - w one has
pell n * (r - s) = r^n - s^n, r s = -1 and, since 2 is a non-residue, r^p = s (Frobenius).
Hence r^(p+1) = -1 with p + 1 = 4u, u odd, so 8 divides N = orderOf r. The period is N and
the zeros in [0, N) are exactly 0 and N/2.
-/

open Polynomial

namespace A309581H1

open OMA.S_oeis_a309581

theorem pell_cast {K : Type*} [Field K] (w : K) (hw : w ^ 2 = 2) (n : ℕ) :
    (pell n : K) * (2 * w) = (1 + w) ^ n - (1 - w) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [pell]
    | 1, _ => simp [pell]; ring
    | n + 2, ih =>
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      simp only [pell, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have e1 : (1 + w) ^ (n + 2) = 2 * (1 + w) ^ (n + 1) + (1 + w) ^ n := by
        have : (1 + w) ^ 2 = 2 * (1 + w) + 1 := by linear_combination hw
        calc (1 + w) ^ (n + 2) = (1 + w) ^ n * (1 + w) ^ 2 := by ring
          _ = _ := by rw [this]; ring
      have e2 : (1 - w) ^ (n + 2) = 2 * (1 - w) ^ (n + 1) + (1 - w) ^ n := by
        have : (1 - w) ^ 2 = 2 * (1 - w) + 1 := by linear_combination hw
        calc (1 - w) ^ (n + 2) = (1 - w) ^ n * (1 - w) ^ 2 := by ring
          _ = _ := by rw [this]; ring
      rw [e1, e2]
      linear_combination 2 * h1 + h0


theorem core {K : Type*} [Field K] (p : ℕ) [hpF : Fact p.Prime] [CharP K p] (hp8 : p % 8 = 3)
    (w : K) (hw : w ^ 2 = 2) (h2 : (2 : K) ^ (p / 2) = -1) :
    ((Finset.range (sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p})).filter
      (fun i => p ∣ pell i)).card = 2 := by
  have hp := hpF.out
  set r : K := 1 + w with hr
  set s : K := 1 - w with hs
  have two_ne : (2 : K) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff K p] at this
    have := Nat.le_of_dvd (by norm_num) this
    interval_cases p <;> simp_all
  have w_ne : w ≠ 0 := by
    rintro rfl
    apply two_ne
    rw [← hw]; ring
  have rs_ne : r - s ≠ 0 := by
    have : r - s = 2 * w := by rw [hr, hs]; ring
    rw [this]; exact mul_ne_zero two_ne w_ne
  have hrs : r * s = -1 := by rw [hr, hs]; linear_combination -hw
  have neg_one_ne : (-1 : K) ≠ 1 := by
    intro h
    apply two_ne
    linear_combination -h
  -- Frobenius: r ^ p = s
  have hwp : w ^ p = -w := by
    have : p = 2 * (p / 2) + 1 := by omega
    rw [this, pow_succ, pow_mul, hw, h2]; ring
  have hrp : r ^ p = s := by
    rw [hr, add_pow_char, one_pow, hwp, hs]; ring
  -- u
  set u := (p + 1) / 4 with hu
  have hp1 : p + 1 = 4 * u := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hr4u : r ^ (4 * u) = -1 := by
    rw [← hp1, pow_succ, hrp, mul_comm, hrs]
  have hr8u : r ^ (8 * u) = 1 := by
    rw [show 8 * u = 4 * u * 2 by ring, pow_mul, hr4u]; norm_num
  set N := orderOf r with hN
  have hNpos : 0 < N := by
    rw [hN, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
    exact ⟨8 * u, by omega, hr8u⟩
  have hN8u : N ∣ 8 * u := orderOf_dvd_of_pow_eq_one hr8u
  have hN4u : ¬ N ∣ 4 * u := by
    intro h
    obtain ⟨c, hc⟩ := h
    apply neg_one_ne
    rw [← hr4u, hc, pow_mul, hN, pow_orderOf_eq_one, one_pow]
  have h8N : 8 ∣ N := by
    obtain ⟨c, hc⟩ := hN8u
    rcases Nat.even_or_odd c with ⟨c', hc'⟩ | hco
    · refine absurd ⟨c', ?_⟩ hN4u
      have : N * c = 2 * (N * c') := by rw [hc']; ring
      omega
    · have hcop : Nat.Coprime 8 c := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
        exact Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr hco)
      exact hcop.dvd_of_dvd_mul_right ⟨u, by rw [← hc]⟩
  have hrN : r ^ N = 1 := pow_orderOf_eq_one r
  -- s ^ t * r ^ t = (-1) ^ t
  have hsr : ∀ t : ℕ, r ^ t * s ^ t = (-1) ^ t := by
    intro t; rw [← mul_pow, hrs]
  -- period characterization
  have hperiod : ∀ t : ℕ, (p ∣ pell t ∧ pell (t + 1) % p = 1 % p) ↔ N ∣ t := by
    intro t
    have e0 := pell_cast w hw t
    have e1 := pell_cast w hw (t + 1)
    rw [← hr, ← hs] at e0 e1
    have h2w : (2 : K) * w = r - s := by rw [hr, hs]; ring
    rw [h2w] at e0 e1
    constructor
    · rintro ⟨hd, hm⟩
      have hz : (pell t : K) = 0 := (CharP.cast_eq_zero_iff K p _).mpr hd
      have ho : (pell (t + 1) : K) = 1 := by
        have : ((pell (t + 1) : ℕ) : K) = ((1 : ℕ) : K) := (CharP.natCast_eq_natCast K p).mpr hm
        simpa using this
      rw [hz, zero_mul] at e0
      rw [ho, one_mul] at e1
      have hrt : r ^ t = s ^ t := by linear_combination -e0
      have : r ^ t * (r - s) = 1 * (r - s) := by
        rw [pow_succ, pow_succ] at e1
        linear_combination -e1 + s * e0
      have := mul_right_cancel₀ rs_ne this
      exact orderOf_dvd_of_pow_eq_one this
    · rintro ⟨c, hc⟩
      have hrt : r ^ t = 1 := by rw [hc, pow_mul, hrN, one_pow]
      have hteven : Even t := by
        obtain ⟨d, hd⟩ := h8N
        exact ⟨4 * d * c, by rw [hc, hd]; ring⟩
      have hst : s ^ t = 1 := by
        have := hsr t
        rw [hrt, one_mul, hteven.neg_one_pow] at this
        exact this
      refine ⟨?_, ?_⟩
      · have : (pell t : K) * (r - s) = 0 * (r - s) := by rw [e0, hrt, hst]; ring
        have := mul_right_cancel₀ rs_ne this
        exact (CharP.cast_eq_zero_iff K p _).mp this
      · have : (pell (t + 1) : K) * (r - s) = 1 * (r - s) := by
          rw [e1, pow_succ, pow_succ, hrt, hst]; ring
        have := mul_right_cancel₀ rs_ne this
        have : ((pell (t + 1) : ℕ) : K) = ((1 : ℕ) : K) := by simpa using this
        exact (CharP.natCast_eq_natCast K p).mp this
  have hsInf : sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} = N := by
    have hset : {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} =
        {t : ℕ | 0 < t ∧ N ∣ t} := by
      ext t; simp only [Set.mem_ofPred_eq]; rw [hperiod]
    rw [hset]
    apply le_antisymm
    · exact Nat.sInf_le ⟨hNpos, dvd_rfl⟩
    · have hne : ({t : ℕ | 0 < t ∧ N ∣ t} : Set ℕ).Nonempty := ⟨N, hNpos, dvd_rfl⟩
      obtain ⟨h0, hd⟩ := Nat.sInf_mem hne
      exact Nat.le_of_dvd h0 hd
  rw [hsInf]
  -- zeros characterization
  have hzero : ∀ i : ℕ, p ∣ pell i ↔ r ^ i = s ^ i := by
    intro i
    have e0 := pell_cast w hw i
    rw [← hr, ← hs] at e0
    have h2w : (2 : K) * w = r - s := by rw [hr, hs]; ring
    rw [h2w] at e0
    rw [← CharP.cast_eq_zero_iff K p]
    constructor
    · intro h; rw [h, zero_mul] at e0; linear_combination -e0
    · intro h
      have : (pell i : K) * (r - s) = 0 * (r - s) := by rw [e0, h]; ring
      exact mul_right_cancel₀ rs_ne this
  obtain ⟨d, hd⟩ := h8N
  have hfilter : (Finset.range N).filter (fun i => p ∣ pell i) = {0, 4 * d} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rw [hzero]
    constructor
    · rintro ⟨hi, he⟩
      have h2i : r ^ (2 * i) = (-1) ^ i := by
        rw [← hsr i, ← he, ← pow_add]; ring_nf
      rcases Nat.even_or_odd i with hie | hio
      · rw [hie.neg_one_pow] at h2i
        obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one h2i
        rw [← hN, hd] at hc
        have : c < 2 := by
          by_contra hcc
          push Not at hcc
          have : 8 * d * 2 ≤ 8 * d * c := Nat.mul_le_mul_left _ hcc
          omega
        interval_cases c <;> omega
      · rw [hio.neg_one_pow] at h2i
        have h4i : r ^ (4 * i) = 1 := by
          rw [show 4 * i = 2 * i * 2 by ring, pow_mul, h2i]; norm_num
        obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one h4i
        rw [← hN, hd, mul_assoc] at hc
        obtain ⟨k, hk⟩ := hio
        generalize d * c = m at hc
        omega
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · refine ⟨by omega, ?_⟩
        have hsq : r ^ (4 * d) * r ^ (4 * d) = 1 := by
          rw [← pow_add, show 4 * d + 4 * d = N by omega, hrN]
        have hne1 : r ^ (4 * d) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
        have hm1 : r ^ (4 * d) = -1 := (mul_self_eq_one_iff.mp hsq).resolve_left hne1
        have h1 : (-1 : K) ^ (4 * d) = 1 := by rw [pow_mul]; norm_num
        have := hsr (4 * d)
        rw [hm1, h1] at this
        rw [hm1]
        linear_combination this
  rw [hfilter]
  rw [Finset.card_pair]
  omega


theorem two_pow_half (p : ℕ) [hpF : Fact p.Prime] (hp8 : p % 8 = 3) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hpF.out.two_le
    omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h2ne with h | h
  · exact absurd ((ZMod.euler_criterion p h2ne).mpr h) hns
  · exact h

theorem h1_proof : ∀ p : ℕ, p.Prime → p % 8 = 3 → zeros p = 2 := by
  intro p hp hp8
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X ^ 2 - C 2
  let K := SplittingField f
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have hm2 : algebraMap (ZMod p) K 2 = 2 := map_ofNat _ 2
  have hfm : f.map (algebraMap (ZMod p) K) = X ^ 2 - C 2 := by
    simp only [f, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hm2]
  have hdeg : (f.map (algebraMap (ZMod p) K)).degree ≠ 0 := by
    rw [hfm, Polynomial.degree_X_pow_sub_C (by norm_num)]
    norm_num
  obtain ⟨w, hw⟩ := (SplittingField.splits f).exists_eval_eq_zero hdeg
  have hw2 : w ^ 2 = 2 := by
    have hw' : Polynomial.eval w (X ^ 2 - C 2 : K[X]) = 0 := by rw [← hfm]; exact hw
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hw'
    linear_combination hw'
  have h2K : (2 : K) ^ (p / 2) = -1 := by
    have := congrArg (algebraMap (ZMod p) K) (two_pow_half p hp8)
    rw [map_pow, map_neg, map_one, hm2] at this
    exact this
  unfold zeros period
  exact core p hp8 w hw2 h2K

end A309581H1

theorem OMA.solution : OMA.R_oeis_a309581_R1.H1 := A309581H1.h1_proof
