import OMAReductions.R_oeis_a309581_R1
import Mathlib

/-!
A prime with exactly two zeros of the Pell numbers in a fundamental period is 1 or 3 (mod 8).
With w ^ 2 = 2 in a field K of characteristic p, r = 1 + w, s = 1 - w one has
pell n * (2 w) = r ^ n - s ^ n and r s = -1, so p divides pell i iff r ^ i = s ^ i, and every
period t has r ^ t = 1.
* p = 2: the period is at most 2 and only index 0 is a zero.
* p = 7 (mod 8): w lies in ZMod p and -1 is not a square there; a zero i > 0 below the period
  would give (r ^ i) ^ 2 = (-1) ^ i, forcing r ^ i = 1 with i even, i.e. a shorter period.
  So there is at most one zero.
* p = 5 (mod 8): 2 is a non-residue, so r ^ p = s (Frobenius) and r ^ (p + 1) = -1; the order
  of r is 4 d with d odd, the period is at least 4 d, and 0, d, 2 d are zeros: at least three.
-/

open Polynomial

namespace A309581H2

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

/-- In characteristic `p` with `w ^ 2 = 2 ≠ 0`: `p ∣ pell i` iff `(1 + w) ^ i = (1 - w) ^ i`. -/
theorem dvd_iff {K : Type*} [Field K] (p : ℕ) [CharP K p] (w : K) (hw : w ^ 2 = 2)
    (two_ne : (2 : K) ≠ 0) (i : ℕ) : p ∣ pell i ↔ (1 + w) ^ i = (1 - w) ^ i := by
  have w_ne : w ≠ 0 := by
    rintro rfl
    apply two_ne
    rw [← hw]; ring
  have h2w : (2 : K) * w ≠ 0 := mul_ne_zero two_ne w_ne
  have e0 := pell_cast w hw i
  rw [← CharP.cast_eq_zero_iff K p]
  constructor
  · intro h; rw [h, zero_mul] at e0; linear_combination -e0
  · intro h
    have : (pell i : K) * (2 * w) = 0 * (2 * w) := by rw [e0, h]; ring
    exact mul_right_cancel₀ h2w this

/-- A period `t` satisfies `(1 + w) ^ t = 1`. -/
theorem pow_eq_one_of_mem {K : Type*} [Field K] (p : ℕ) [CharP K p] (w : K) (hw : w ^ 2 = 2)
    (two_ne : (2 : K) ≠ 0) (t : ℕ) (hd : p ∣ pell t) (hm : pell (t + 1) % p = 1 % p) :
    (1 + w) ^ t = 1 := by
  have w_ne : w ≠ 0 := by
    rintro rfl
    apply two_ne
    rw [← hw]; ring
  have h2w : (2 : K) * w ≠ 0 := mul_ne_zero two_ne w_ne
  have hrt : (1 + w) ^ t = (1 - w) ^ t := (dvd_iff p w hw two_ne t).mp hd
  have e1 := pell_cast w hw (t + 1)
  have ho : (pell (t + 1) : K) = 1 := by
    have : ((pell (t + 1) : ℕ) : K) = ((1 : ℕ) : K) := (CharP.natCast_eq_natCast K p).mpr hm
    simpa using this
  rw [ho, one_mul, pow_succ, pow_succ, ← hrt] at e1
  have : (1 + w) ^ t * (2 * w) = 1 * (2 * w) := by linear_combination -e1
  exact mul_right_cancel₀ h2w this


/-- In a field where `-1` is not a square, at most one zero (namely `0`) lies in a period. -/
theorem card_le_one {K : Type*} [Field K] (p : ℕ) [CharP K p] (w : K) (hw : w ^ 2 = 2)
    (two_ne : (2 : K) ≠ 0) (hns : ¬ IsSquare (-1 : K)) :
    ((Finset.range (sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p})).filter
      (fun i => p ∣ pell i)).card ≤ 1 := by
  set T := sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} with hT
  have w_ne : w ≠ 0 := by
    rintro rfl
    apply two_ne
    rw [← hw]; ring
  have h2w : (2 : K) * w ≠ 0 := mul_ne_zero two_ne w_ne
  have hrs : (1 + w) * (1 - w) = -1 := by linear_combination -hw
  have hsub : (Finset.range T).filter (fun i => p ∣ pell i) ⊆ {0} := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiT, hd⟩ := hi
    rw [Finset.mem_singleton]
    by_contra hi0
    have he : (1 + w) ^ i = (1 - w) ^ i := (dvd_iff p w hw two_ne i).mp hd
    have hsq : (1 + w) ^ i * (1 + w) ^ i = (-1) ^ i := by
      rw [← hrs, mul_pow]; nth_rewrite 2 [he]; ring
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | hio
    · rw [show (-1 : K) ^ i = 1 by rw [hj]; exact Even.neg_one_pow ⟨j, rfl⟩] at hsq
      rcases mul_self_eq_one_iff.mp hsq with h1 | h1
      · -- `i` is itself a period
        have hs1 : (1 - w) ^ i = 1 := by rw [← he, h1]
        have hmem : i ∈ {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} := by
          refine ⟨Nat.pos_of_ne_zero hi0, hd, ?_⟩
          have e1 := pell_cast w hw (i + 1)
          rw [pow_succ, pow_succ, h1, hs1] at e1
          have : (pell (i + 1) : K) * (2 * w) = 1 * (2 * w) := by rw [e1]; ring
          have := mul_right_cancel₀ h2w this
          have : ((pell (i + 1) : ℕ) : K) = ((1 : ℕ) : K) := by simpa using this
          exact (CharP.natCast_eq_natCast K p).mp this
        have := Nat.sInf_le hmem
        omega
      · apply hns
        refine ⟨(1 + w) ^ j, ?_⟩
        rw [← h1, hj, pow_add]
    · rw [hio.neg_one_pow] at hsq
      exact hns ⟨(1 + w) ^ i, hsq.symm⟩
  calc _ ≤ ({0} : Finset ℕ).card := Finset.card_le_card hsub
    _ = 1 := rfl

/-- If `r ^ p = s` (Frobenius, `2` a non-residue) and `p ≡ 1 (mod 4)`, there are at least three
zeros in a period (in fact four). -/
theorem three_le_card {K : Type*} [Field K] (p : ℕ) [CharP K p] (hp4 : p % 4 = 1) (w : K)
    (hw : w ^ 2 = 2) (two_ne : (2 : K) ≠ 0) (hrp : (1 + w) ^ p = 1 - w)
    (hT0 : sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} ≠ 0) :
    3 ≤ ((Finset.range (sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p})).filter
      (fun i => p ∣ pell i)).card := by
  set S := {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} with hS
  set T := sInf S with hT
  set r : K := 1 + w with hr
  set s : K := 1 - w with hs
  have neg_one_ne : (-1 : K) ≠ 1 := by
    intro h
    apply two_ne
    linear_combination -h
  have hrs : r * s = -1 := by rw [hr, hs]; linear_combination -hw
  have r_ne : r ≠ 0 := by
    intro h; rw [h, zero_mul] at hrs
    have h10 : (1 : K) = 0 := by linear_combination hrs
    exact one_ne_zero h10
  set u := (p + 1) / 2 with hu
  have hp1 : p + 1 = 2 * u := by omega
  have hu_odd : u % 2 = 1 := by omega
  have hr2u : r ^ (2 * u) = -1 := by
    rw [← hp1, pow_succ, hrp, mul_comm, hrs]
  have hr4u : r ^ (4 * u) = 1 := by
    rw [show 4 * u = 2 * u * 2 by ring, pow_mul, hr2u]; norm_num
  set N := orderOf r with hN
  have hNpos : 0 < N := by
    rw [hN, orderOf_pos_iff, isOfFinOrder_iff_pow_eq_one]
    exact ⟨4 * u, by omega, hr4u⟩
  have hN4u : N ∣ 4 * u := orderOf_dvd_of_pow_eq_one hr4u
  have hN2u : ¬ N ∣ 2 * u := by
    intro h
    obtain ⟨c, hc⟩ := h
    apply neg_one_ne
    rw [← hr2u, hc, pow_mul, hN, pow_orderOf_eq_one, one_pow]
  obtain ⟨c, hc⟩ := hN4u
  have hco : c % 2 = 1 := by
    by_contra hce
    apply hN2u
    refine ⟨c / 2, ?_⟩
    have : c = 2 * (c / 2) := by omega
    rw [this] at hc
    linarith
  have h4N : 4 ∣ N := by
    have hcop : Nat.Coprime 4 c := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.Coprime.pow_left 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hco))
    exact hcop.dvd_of_dvd_mul_right ⟨u, by rw [← hc]⟩
  obtain ⟨d, hd⟩ := h4N
  have hdpos : 0 < d := by omega
  have hd_odd : d % 2 = 1 := by
    have h1 : 4 * u = 4 * (d * c) := by rw [hc, hd]; ring
    have h2 : u = d * c := by omega
    rw [h2] at hu_odd
    by_contra hne
    have hd0 : d % 2 = 0 := by omega
    have : d * c % 2 = 0 := by rw [Nat.mul_mod, hd0, zero_mul, Nat.zero_mod]
    omega
  have hrN : r ^ N = 1 := pow_orderOf_eq_one r
  have hr2d : r ^ (2 * d) = -1 := by
    have hsq : r ^ (2 * d) * r ^ (2 * d) = 1 := by
      rw [← pow_add, show 2 * d + 2 * d = N by omega, hrN]
    have hne1 : r ^ (2 * d) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
    exact (mul_self_eq_one_iff.mp hsq).resolve_left hne1
  have hsr : ∀ t : ℕ, r ^ t * s ^ t = (-1) ^ t := by
    intro t; rw [← mul_pow, hrs]
  -- the three zeros
  have z0 : p ∣ pell 0 := by simp [pell]
  have zd : p ∣ pell d := by
    rw [dvd_iff p w hw two_ne d, ← hr, ← hs]
    have h := hsr d
    rw [(Nat.odd_iff.mpr hd_odd).neg_one_pow] at h
    have h2 : r ^ d * r ^ d = r ^ d * s ^ d := by
      rw [h, ← pow_add, ← two_mul, hr2d]
    exact (mul_left_cancel₀ (pow_ne_zero d r_ne) h2)
  have z2d : p ∣ pell (2 * d) := by
    rw [dvd_iff p w hw two_ne (2 * d), ← hr, ← hs]
    have h := hsr (2 * d)
    rw [(even_two_mul d).neg_one_pow, hr2d] at h
    rw [hr2d]
    linear_combination h
  -- the period is at least N
  have hTmem : T ∈ S := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr (by
    intro hE; apply hT0; rw [hT, hE]; exact Nat.sInf_empty))
  obtain ⟨hTpos, hTd, hTm⟩ := hTmem
  have hrT : r ^ T = 1 := pow_eq_one_of_mem p w hw two_ne T hTd hTm
  have hNT : N ∣ T := orderOf_dvd_of_pow_eq_one hrT
  have hNleT : N ≤ T := Nat.le_of_dvd hTpos hNT
  have hsub : ({0, d, 2 * d} : Finset ℕ) ⊆ (Finset.range T).filter (fun i => p ∣ pell i) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hi with rfl | rfl | rfl
    · exact ⟨by omega, z0⟩
    · exact ⟨by omega, zd⟩
    · exact ⟨by omega, z2d⟩
  have hcard : ({0, d, 2 * d} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  calc 3 = ({0, d, 2 * d} : Finset ℕ).card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub


theorem two_ne_zero' (p : ℕ) [hpF : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  have := hpF.out.two_le
  omega

theorem two_pow_half (p : ℕ) [hpF : Fact p.Prime] (hp8 : p % 8 = 5) :
    (2 : ZMod p) ^ (p / 2) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2ne := two_ne_zero' p hp2
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  rcases ZMod.pow_div_two_eq_neg_one_or_one p h2ne with h | h
  · exact absurd ((ZMod.euler_criterion p h2ne).mpr h) hns
  · exact h

theorem zeros_two : zeros 2 ≤ 1 := by
  unfold zeros period
  have hT : sInf {t : ℕ | 0 < t ∧ 2 ∣ pell t ∧ pell (t + 1) % 2 = 1 % 2} ≤ 2 := by
    apply Nat.sInf_le
    refine ⟨by norm_num, ?_, ?_⟩ <;> decide
  calc _ ≤ ((Finset.range 2).filter (fun i => 2 ∣ pell i)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hT))
    _ = 1 := by decide

theorem zeros_seven (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) : zeros p ≤ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨w, hw⟩ : IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have hw2 : w ^ 2 = 2 := by rw [hw]; ring
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  unfold zeros period
  exact card_le_one p w hw2 (two_ne_zero' p hp2) hns

theorem zeros_five (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 5) : zeros p ≠ 2 := by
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
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hw'
    linear_combination hw'
  have h2K : (2 : K) ^ (p / 2) = -1 := by
    have := congrArg (algebraMap (ZMod p) K) (two_pow_half p hp8)
    rw [map_pow, map_neg, map_one, hm2] at this
    exact this
  have two_ne : (2 : K) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at h2K
    have h10 : (1 : K) = 0 := by linear_combination h2K
    exact one_ne_zero h10
  have hwp : w ^ p = -w := by
    have key : ∀ n : ℕ, n = 2 * (p / 2) + 1 → w ^ n = -w := by
      intro n hn; rw [hn, pow_succ, pow_mul, hw2, h2K]; ring
    exact key p (by omega)
  have hrp : (1 + w) ^ p = 1 - w := by
    rw [add_pow_char, one_pow, hwp]; ring
  unfold zeros period
  intro h2
  by_cases hT0 : sInf {t : ℕ | 0 < t ∧ p ∣ pell t ∧ pell (t + 1) % p = 1 % p} = 0
  · rw [hT0] at h2; simp at h2
  · have := three_le_card p (by omega) w hw2 two_ne hrp hT0
    omega

theorem h2_proof : ∀ p : ℕ, p.Prime → zeros p = 2 → p % 8 = 1 ∨ p % 8 = 3 := by
  intro p hp hz
  by_contra hne
  have h8 : p % 8 = 5 ∨ p % 8 = 7 ∨ p = 2 := by
    rcases hp.eq_two_or_odd with h | h
    · exact Or.inr (Or.inr h)
    · omega
  rcases h8 with h | h | rfl
  · exact zeros_five p hp h hz
  · have := zeros_seven p hp h; omega
  · have := zeros_two; omega

end A309581H2

theorem OMA.solution : OMA.R_oeis_a309581_R1.H2 := A309581H2.h2_proof
