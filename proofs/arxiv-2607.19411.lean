import OMAStatements.S_arxiv_2607_19411
import Mathlib

namespace OMA.Proof_2607_19411

open Polynomial BigOperators
open OMA.S_arxiv_2607_19411

/-! ### Section 1: Hook Character Formulas and Positivity -/

private def P1 (a b : ℤ) : ℤ := (a + b) * (a + b - 1) * (a + b - 2)
private def P2 (a b : ℤ) : ℤ := (a - b) * (a + b - 1) * (a + b - 2)
private def P3 (a b : ℤ) : ℤ := (a * (a - 1) - a * b + b * (b - 1)) * (a + b - 2)
private def P4 (a b : ℤ) : ℤ :=
  a * (a - 1) * (a - 2) - a * (a - 1) * b + a * b * (b - 1) - b * (b - 1) * (b - 2)

private lemma falling3_nonneg {x : ℤ} (hx : 0 ≤ x) : 0 ≤ x * (x - 1) * (x - 2) := by
  by_cases hx2 : x ≤ 2
  · interval_cases x <;> norm_num
  · exact mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)

private lemma falling3_pos {x : ℤ} (hx : 3 ≤ x) : 0 < x * (x - 1) * (x - 2) :=
  mul_pos (mul_pos (by omega) (by omega)) (by omega)

private lemma P1_pos {a b : ℤ} (hab : 7 ≤ a + b) : 0 < P1 a b := by
  unfold P1
  exact falling3_pos (by omega)

private lemma P3_pos {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 7 ≤ a + b) : 0 < P3 a b := by
  have hsq : P3 a b = a * (a - 1) * (a - 2) + b * (b - 1) * (b - 2) := by unfold P3; ring
  rw [hsq]
  by_cases ha4 : 4 ≤ a
  · linarith [falling3_pos (x := a) (by omega), falling3_nonneg hb]
  · linarith [falling3_pos (x := b) (by omega), falling3_nonneg ha]

private lemma P1_sub_P3 (a b : ℤ) : P1 a b - P3 a b = 3 * a * b * (a + b - 2) := by
  unfold P1 P3; ring

private lemma P2_add_4P3_add_2P4_pos {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 7 ≤ a + b) :
    0 < P2 a b + 4 * P3 a b + 2 * P4 a b := by
  have hid : P2 a b + 4 * P3 a b + 2 * P4 a b =
      7 * (a * (a - 1) * (a - 2)) + b * (b - 1) * (b - 2) + a * b * (b - a) := by
    unfold P2 P3 P4; ring
  rw [hid]
  by_cases hba : a ≤ b
  · have hpos : 0 < b * (b - 1) * (b - 2) := falling3_pos (by omega)
    have hmul : 0 ≤ a * b * (b - a) := mul_nonneg (mul_nonneg ha hb) (by omega)
    linarith [falling3_nonneg ha]
  · have ha4 : 4 ≤ a := by omega
    have hquad : 0 < 4 * (7 * (a - 1) * (a - 2) - b * (a - b)) := by
      have hsq : 0 ≤ (2 * b - a) ^ 2 := sq_nonneg _
      nlinarith
    have hinner : 0 < 7 * (a - 1) * (a - 2) - b * (a - b) := by omega
    have hterm : 0 < a * (7 * (a - 1) * (a - 2) - b * (a - b)) := mul_pos (by omega) hinner
    have hbn : 0 ≤ b * (b - 1) * (b - 2) := falling3_nonneg hb
    linarith

private lemma P2_add_4P3_pos {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 7 ≤ a + b) :
    0 < P2 a b + 4 * P3 a b := by
  have hid : P2 a b + 4 * P3 a b =
      5 * (a * (a - 1) * (a - 2)) + 3 * (b * (b - 1) * (b - 2)) + a * b * (a - b) := by
    unfold P2 P3; ring
  rw [hid]
  by_cases hab' : b ≤ a
  · have hpos : 0 < a * (a - 1) * (a - 2) := falling3_pos (by omega)
    have hmul : 0 ≤ a * b * (a - b) := mul_nonneg (mul_nonneg ha hb) (by omega)
    linarith [falling3_nonneg hb]
  · have hb4 : 4 ≤ b := by omega
    have hquad : 0 < 4 * (3 * (b - 1) * (b - 2) - a * (b - a)) := by
      have hsq : 0 ≤ (2 * a - b) ^ 2 := sq_nonneg _
      nlinarith
    have hinner : 0 < 3 * (b - 1) * (b - 2) - a * (b - a) := by omega
    have hterm : 0 < b * (3 * (b - 1) * (b - 2) - a * (b - a)) := mul_pos (by omega) hinner
    have han : 0 ≤ a * (a - 1) * (a - 2) := falling3_nonneg ha
    linarith

private def cbin (m j r : ℕ) : ℤ :=
  if r ≤ j then (Nat.choose m (j - r) : ℤ) else 0

private lemma coeff_X_add_one_pow (m j : ℕ) :
    ((X + 1 : ℤ[X]) ^ m).coeff j = (Nat.choose m j : ℤ) := by
  induction m generalizing j with
  | zero =>
    simp only [pow_zero, coeff_one]
    cases j <;> simp
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, coeff_add]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add]

private lemma coeff_X_add_one_pow_mul_X_pow (m j r : ℕ) :
    ((X + 1 : ℤ[X]) ^ m * X ^ r).coeff j = cbin m j r := by
  rw [coeff_mul_X_pow']
  unfold cbin
  split_ifs with h
  · exact coeff_X_add_one_pow m (j - r)
  · rfl

private lemma mul_cbin_same (m j r : ℕ) :
    ((m + 1 : ℤ)) * cbin m j r = ((m + 1 : ℤ) + (r : ℤ) - (j : ℤ)) * cbin (m + 1) j r := by
  unfold cbin
  split_ifs with hr
  · set t := j - r with ht
    by_cases htm : t ≤ m + 1
    · have hnat : Nat.choose m t * (m + 1) = Nat.choose (m + 1) t * (m + 1 - t) :=
        Nat.choose_mul_succ_eq m t
      have hint : (Nat.choose m t : ℤ) * ((m + 1 : ℤ)) =
          (Nat.choose (m + 1) t : ℤ) * (((m + 1 - t : ℕ) : ℤ)) := by exact_mod_cast hnat
      have hsubz : ((m + 1 - t : ℕ) : ℤ) = (m + 1 : ℤ) + (r : ℤ) - (j : ℤ) := by omega
      rw [hsubz] at hint
      linarith
    · have hc1 : Nat.choose m t = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose (m + 1) t = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hc1, hc2]
  · ring

private lemma mul_cbin_succ (m j r : ℕ) :
    ((m + 1 : ℤ)) * cbin m j (r + 1) = ((j : ℤ) - (r : ℤ)) * cbin (m + 1) j r := by
  unfold cbin
  by_cases h1 : r + 1 ≤ j
  · have h2 : r ≤ j := by omega
    simp only [h1, h2, ↓reduceIte]
    set t := j - (r + 1) with ht
    have hsub : j - r = t + 1 := by omega
    rw [hsub]
    have hnat := Nat.add_one_mul_choose_eq m t
    have hint : ((m + 1 : ℤ)) * (Nat.choose m t : ℤ) =
        (Nat.choose (m + 1) (t + 1) : ℤ) * ((t + 1 : ℤ)) := by exact_mod_cast hnat
    have htz : ((t + 1 : ℤ)) = (j : ℤ) - (r : ℤ) := by omega
    rw [htz] at hint
    linarith
  · simp only [h1, ↓reduceIte, mul_zero]
    split_ifs with h2
    · have hje : (j : ℤ) - (r : ℤ) = 0 := by omega
      rw [hje, zero_mul]
    · simp

private lemma hookChar_eq_of_cycleType_eq {n : ℕ} {j : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h : σ.cycleType = τ.cycleType) : hookChar j σ = hookChar j τ := by
  unfold hookChar
  rw [h]

private lemma hookChar_one {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    hookChar j (1 : Equiv.Perm (Fin r)) = (Nat.choose (r - 1) j : ℤ) := by
  unfold hookChar
  simp only [Equiv.Perm.cycleType_one, Multiset.sum_zero, Fintype.card_fin, Nat.sub_zero,
    Multiset.map_zero, Multiset.prod_zero, mul_one]
  have hpow : (X + 1 : ℤ[X]) ^ r = (X + 1 : ℤ[X]) * (X + 1 : ℤ[X]) ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  rw [hpow, Polynomial.mul_divByMonic_cancel_left _ (by simpa using Polynomial.monic_X_add_C (1 : ℤ))]
  exact coeff_X_add_one_pow (r - 1) j

private lemma hookChar_ct0_mul {n j : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hct : σ.cycleType = 0) :
    ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) * hookChar j σ =
      (Nat.choose (n - 1) j : ℤ) * P1 ((n - 1 : ℤ) - j) j := by
  have h1 : σ = 1 := Equiv.Perm.cycleType_eq_zero.mp hct
  subst h1
  rw [hookChar_one (by omega)]
  unfold P1
  ring

private lemma hookChar_ct2_mul {n j : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hct : σ.cycleType = {2}) :
    ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) * hookChar j σ =
      (Nat.choose (n - 1) j : ℤ) * P2 ((n - 1 : ℤ) - j) j := by
  unfold hookChar
  rw [hct]
  simp only [Multiset.sum_singleton, Fintype.card_fin, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 2) * (1 - (-X) ^ 2) =
      (X + 1 : ℤ[X]) * ((X + 1 : ℤ[X]) ^ (n - 2) * (1 - X)) := by ring
  rw [hfac, Polynomial.mul_divByMonic_cancel_left _ (by simpa using Polynomial.monic_X_add_C (1 : ℤ))]
  have hcoeff : ((X + 1 : ℤ[X]) ^ (n - 2) * (1 - X)).coeff j =
      cbin (n - 2) j 0 - cbin (n - 2) j 1 := by
    have hsplit : (X + 1 : ℤ[X]) ^ (n - 2) * (1 - X) =
        (X + 1 : ℤ[X]) ^ (n - 2) * X ^ 0 - (X + 1 : ℤ[X]) ^ (n - 2) * X ^ 1 := by ring
    rw [hsplit, coeff_sub, coeff_X_add_one_pow_mul_X_pow, coeff_X_add_one_pow_mul_X_pow]
  rw [hcoeff]
  have h1 := mul_cbin_same (n - 2) j 0
  have h2 := mul_cbin_succ (n - 2) j 0
  have hn1 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hsub1 : n - 2 + 1 = n - 1 := by omega
  rw [hsub1, hn1] at h1 h2
  have hc0 : cbin (n - 1) j 0 = (Nat.choose (n - 1) j : ℤ) := by simp [cbin]
  rw [hc0] at h1 h2
  unfold P2
  calc ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) * (cbin (n - 2) j 0 - cbin (n - 2) j 1)
      = (n - 2 : ℤ) * (n - 3 : ℤ) * (((n : ℤ) - 1) * cbin (n - 2) j 0 - ((n : ℤ) - 1) * cbin (n - 2) j 1) := by ring
    _ = (n - 2 : ℤ) * (n - 3 : ℤ) * ((((n : ℤ) - 1) + (0 : ℕ) - j) * (Nat.choose (n - 1) j : ℤ) -
          ((j : ℤ) - (0 : ℕ)) * (Nat.choose (n - 1) j : ℤ)) := by rw [h1, h2]
    _ = (Nat.choose (n - 1) j : ℤ) * (((n - 1 : ℤ) - j - j) * ((n - 1 : ℤ) - j + j - 1) * ((n - 1 : ℤ) - j + j - 2)) := by
        simp; ring

private lemma hookChar_ct3_mul {n j : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hct : σ.cycleType = {3}) :
    ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) * hookChar j σ =
      (Nat.choose (n - 1) j : ℤ) * P3 ((n - 1 : ℤ) - j) j := by
  unfold hookChar
  rw [hct]
  simp only [Multiset.sum_singleton, Fintype.card_fin, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 3) * (1 - (-X) ^ 3) =
      (X + 1 : ℤ[X]) * ((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2)) := by ring
  rw [hfac, Polynomial.mul_divByMonic_cancel_left _ (by simpa using Polynomial.monic_X_add_C (1 : ℤ))]
  have hcoeff : ((X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2)).coeff j =
      cbin (n - 3) j 0 - cbin (n - 3) j 1 + cbin (n - 3) j 2 := by
    have hsplit : (X + 1 : ℤ[X]) ^ (n - 3) * (1 - X + X ^ 2) =
        (X + 1 : ℤ[X]) ^ (n - 3) * X ^ 0 - (X + 1 : ℤ[X]) ^ (n - 3) * X ^ 1 +
        (X + 1 : ℤ[X]) ^ (n - 3) * X ^ 2 := by ring
    rw [hsplit, coeff_add, coeff_sub,
      coeff_X_add_one_pow_mul_X_pow, coeff_X_add_one_pow_mul_X_pow, coeff_X_add_one_pow_mul_X_pow]
  rw [hcoeff]
  have ha0 := mul_cbin_same (n - 3) j 0
  have ha1 := mul_cbin_succ (n - 3) j 0
  have ha2 := mul_cbin_succ (n - 3) j 1
  have hb0 := mul_cbin_same (n - 2) j 0
  have hb1 := mul_cbin_succ (n - 2) j 0
  have hn2 : ((n - 3 : ℕ) : ℤ) + 1 = (n : ℤ) - 2 := by omega
  have hn1 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hs2 : n - 3 + 1 = n - 2 := by omega
  have hs1 : n - 2 + 1 = n - 1 := by omega
  rw [hs2, hn2] at ha0 ha1 ha2
  rw [hs1, hn1] at hb0 hb1
  have hc0 : cbin (n - 1) j 0 = (Nat.choose (n - 1) j : ℤ) := by simp [cbin]
  rw [hc0] at hb0 hb1
  unfold P3
  have step1 : ((n : ℤ) - 2) * (cbin (n - 3) j 0 - cbin (n - 3) j 1 + cbin (n - 3) j 2) =
      (((n : ℤ) - 2 - j) - j) * cbin (n - 2) j 0 + ((j : ℤ) - 1) * cbin (n - 2) j 1 := by
    have : ((n : ℤ) - 2) * (cbin (n - 3) j 0 - cbin (n - 3) j 1 + cbin (n - 3) j 2) =
        ((n : ℤ) - 2) * cbin (n - 3) j 0 - ((n : ℤ) - 2) * cbin (n - 3) j 1 +
        ((n : ℤ) - 2) * cbin (n - 3) j 2 := by ring
    rw [this, ha0, ha1, ha2]
    push_cast; ring
  calc ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) *
        (cbin (n - 3) j 0 - cbin (n - 3) j 1 + cbin (n - 3) j 2)
      = (n - 3 : ℤ) * ((n - 1 : ℤ) * (((n : ℤ) - 2) *
          (cbin (n - 3) j 0 - cbin (n - 3) j 1 + cbin (n - 3) j 2))) := by ring
    _ = (n - 3 : ℤ) * ((((n : ℤ) - 2 - j) - j) * (((n : ℤ) - 1) * cbin (n - 2) j 0) +
          ((j : ℤ) - 1) * (((n : ℤ) - 1) * cbin (n - 2) j 1)) := by rw [step1]; ring
    _ = (n - 3 : ℤ) * ((((n : ℤ) - 2 - j) - j) * ((((n : ℤ) - 1) + (0 : ℕ) - j) * (Nat.choose (n - 1) j : ℤ)) +
          ((j : ℤ) - 1) * (((j : ℤ) - (0 : ℕ)) * (Nat.choose (n - 1) j : ℤ))) := by rw [hb0, hb1]
    _ = (Nat.choose (n - 1) j : ℤ) *
          ((((n - 1 : ℤ) - j) * ((n - 1 : ℤ) - j - 1) - ((n - 1 : ℤ) - j) * j + j * (j - 1)) *
          ((n - 1 : ℤ) - j + j - 2)) := by push_cast; ring

private lemma hookChar_ct4_mul {n j : ℕ} (hn : 5 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hct : σ.cycleType = {4}) :
    ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) * hookChar j σ =
      (Nat.choose (n - 1) j : ℤ) * P4 ((n - 1 : ℤ) - j) j := by
  unfold hookChar
  rw [hct]
  simp only [Multiset.sum_singleton, Fintype.card_fin, Multiset.map_singleton,
    Multiset.prod_singleton]
  have hfac : (X + 1 : ℤ[X]) ^ (n - 4) * (1 - (-X) ^ 4) =
      (X + 1 : ℤ[X]) * ((X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3)) := by ring
  rw [hfac, Polynomial.mul_divByMonic_cancel_left _ (by simpa using Polynomial.monic_X_add_C (1 : ℤ))]
  have hcoeff : ((X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3)).coeff j =
      cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3 := by
    have hsplit : (X + 1 : ℤ[X]) ^ (n - 4) * (1 - X + X ^ 2 - X ^ 3) =
        (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 0 - (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 1 +
        (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 2 - (X + 1 : ℤ[X]) ^ (n - 4) * X ^ 3 := by ring
    rw [hsplit, coeff_sub, coeff_add, coeff_sub,
      coeff_X_add_one_pow_mul_X_pow, coeff_X_add_one_pow_mul_X_pow,
      coeff_X_add_one_pow_mul_X_pow, coeff_X_add_one_pow_mul_X_pow]
  rw [hcoeff]
  have h40 := mul_cbin_same (n - 4) j 0
  have h41 := mul_cbin_succ (n - 4) j 0
  have h42 := mul_cbin_succ (n - 4) j 1
  have h43 := mul_cbin_succ (n - 4) j 2
  have h30 := mul_cbin_same (n - 3) j 0
  have h31 := mul_cbin_succ (n - 3) j 0
  have h32 := mul_cbin_succ (n - 3) j 1
  have h20 := mul_cbin_same (n - 2) j 0
  have h21 := mul_cbin_succ (n - 2) j 0
  have hn3 : ((n - 4 : ℕ) : ℤ) + 1 = (n : ℤ) - 3 := by omega
  have hn2 : ((n - 3 : ℕ) : ℤ) + 1 = (n : ℤ) - 2 := by omega
  have hn1 : ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1 := by omega
  have hs3 : n - 4 + 1 = n - 3 := by omega
  have hs2 : n - 3 + 1 = n - 2 := by omega
  have hs1 : n - 2 + 1 = n - 1 := by omega
  rw [hs3, hn3] at h40 h41 h42 h43
  rw [hs2, hn2] at h30 h31 h32
  rw [hs1, hn1] at h20 h21
  have hc0 : cbin (n - 1) j 0 = (Nat.choose (n - 1) j : ℤ) := by simp [cbin]
  rw [hc0] at h20 h21
  have step1 : ((n : ℤ) - 3) *
      (cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3) =
      (((n : ℤ) - 3 - j) - j) * cbin (n - 3) j 0 + ((j : ℤ) - 1) * cbin (n - 3) j 1 -
      ((j : ℤ) - 2) * cbin (n - 3) j 2 := by
    have : ((n : ℤ) - 3) * (cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3) =
        ((n : ℤ) - 3) * cbin (n - 4) j 0 - ((n : ℤ) - 3) * cbin (n - 4) j 1 +
        ((n : ℤ) - 3) * cbin (n - 4) j 2 - ((n : ℤ) - 3) * cbin (n - 4) j 3 := by ring
    rw [this, h40, h41, h42, h43]
    push_cast; ring
  have step2 : ((n : ℤ) - 2) * (((n : ℤ) - 3) *
      (cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3)) =
      ((((n : ℤ) - 3 - j) - j) * ((n : ℤ) - 2 - j) + ((j : ℤ) - 1) * (j : ℤ)) * cbin (n - 2) j 0 -
      ((j : ℤ) - 2) * ((j : ℤ) - 1) * cbin (n - 2) j 1 := by
    rw [step1]
    have : ((n : ℤ) - 2) * ((((n : ℤ) - 3 - j) - j) * cbin (n - 3) j 0 +
        ((j : ℤ) - 1) * cbin (n - 3) j 1 - ((j : ℤ) - 2) * cbin (n - 3) j 2) =
        (((n : ℤ) - 3 - j) - j) * (((n : ℤ) - 2) * cbin (n - 3) j 0) +
        ((j : ℤ) - 1) * (((n : ℤ) - 2) * cbin (n - 3) j 1) -
        ((j : ℤ) - 2) * (((n : ℤ) - 2) * cbin (n - 3) j 2) := by ring
    rw [this, h30, h31, h32]
    push_cast; ring
  unfold P4
  calc ((n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)) *
        (cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3)
      = ((n : ℤ) - 1) * (((n : ℤ) - 2) * (((n : ℤ) - 3) *
          (cbin (n - 4) j 0 - cbin (n - 4) j 1 + cbin (n - 4) j 2 - cbin (n - 4) j 3))) := by ring
    _ = ((((n : ℤ) - 3 - j) - j) * ((n : ℤ) - 2 - j) + ((j : ℤ) - 1) * (j : ℤ)) *
          (((n : ℤ) - 1) * cbin (n - 2) j 0) -
        ((j : ℤ) - 2) * ((j : ℤ) - 1) * (((n : ℤ) - 1) * cbin (n - 2) j 1) := by rw [step2]; ring
    _ = ((((n : ℤ) - 3 - j) - j) * ((n : ℤ) - 2 - j) + ((j : ℤ) - 1) * (j : ℤ)) *
          ((((n : ℤ) - 1) + (0 : ℕ) - j) * (Nat.choose (n - 1) j : ℤ)) -
        ((j : ℤ) - 2) * ((j : ℤ) - 1) * (((j : ℤ) - (0 : ℕ)) * (Nat.choose (n - 1) j : ℤ)) := by
          rw [h20, h21]
    _ = (Nat.choose (n - 1) j : ℤ) *
          (((n - 1 : ℤ) - j) * ((n - 1 : ℤ) - j - 1) * ((n - 1 : ℤ) - j - 2) -
           ((n - 1 : ℤ) - j) * ((n - 1 : ℤ) - j - 1) * j +
           ((n - 1 : ℤ) - j) * j * (j - 1) - j * (j - 1) * (j - 2)) := by push_cast; ring

/-! ### Section 2: Linear Product Coefficients and Order Recovery (m = n) -/

private noncomputable def linProd {α : Type*} (S : Finset α) (f : α → ℤ) : ℤ[X] :=
  ∏ i ∈ S, (X - C (f i))

private lemma coeff_X_sub_C_mul (c : ℤ) (p : ℤ[X]) (d : ℕ) :
    ((X - C c) * p).coeff d = (if d = 0 then 0 else p.coeff (d - 1)) - c * p.coeff d := by
  rw [sub_mul, coeff_sub, coeff_C_mul]
  cases d with
  | zero => simp
  | succ d => simp [coeff_X_mul]

private lemma linProd_coeff_gt {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ) :
    ∀ d, S.card < d → (linProd S f).coeff d = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    intro d hd
    simp only [linProd, Finset.prod_empty, coeff_one]
    have : d ≠ 0 := by omega
    simp [this]
  | insert a S ha ih =>
    intro d hd
    simp only [Finset.card_insert_of_notMem ha] at hd
    unfold linProd
    rw [Finset.prod_insert ha]
    change ((X - C (f a)) * linProd S f).coeff d = 0
    rw [coeff_X_sub_C_mul]
    have hd0 : d ≠ 0 := by omega
    simp only [hd0, ↓reduceIte]
    rw [ih (d - 1) (by omega), ih d (by omega)]
    ring

private lemma linProd_coeff_self {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ) :
    (linProd S f).coeff S.card = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [linProd]
  | insert a S ha ih =>
    unfold linProd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    change ((X - C (f a)) * linProd S f).coeff (S.card + 1) = 1
    rw [coeff_X_sub_C_mul]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [ih, linProd_coeff_gt S f (S.card + 1) (by omega)]
    ring

private lemma linProd_coeff_sub_one {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (h : 1 ≤ S.card) : (linProd S f).coeff (S.card - 1) = - ∑ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a S ha ih =>
    unfold linProd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
    change ((X - C (f a)) * linProd S f).coeff (S.card + 1 - 1) = -(f a + ∑ i ∈ S, f i)
    rw [Nat.add_sub_cancel, coeff_X_sub_C_mul, linProd_coeff_self]
    by_cases hS : S.card = 0
    · rw [hS]
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      subst hSe
      simp
    · simp only [hS, ↓reduceIte]
      rw [ih (by omega)]
      ring

private lemma linProd_coeff_sub_two {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (h : 2 ≤ S.card) :
    2 * (linProd S f).coeff (S.card - 2) = (∑ i ∈ S, f i) ^ 2 - ∑ i ∈ S, (f i) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a S ha ih =>
    unfold linProd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hS1 : 1 ≤ S.card := by
      rw [Finset.card_insert_of_notMem ha] at h; omega
    have hsub : S.card + 1 - 2 = S.card - 1 := by omega
    rw [hsub]
    change 2 * ((X - C (f a)) * linProd S f).coeff (S.card - 1) = _
    rw [coeff_X_sub_C_mul, linProd_coeff_sub_one S f hS1]
    by_cases hS2 : S.card = 1
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hS2
      simp only [Finset.card_singleton, Nat.sub_self, ↓reduceIte, Finset.sum_singleton]
      ring
    · have hne : S.card - 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsub2 : S.card - 1 - 1 = S.card - 2 := by omega
      rw [hsub2]
      have ih' := ih (by omega)
      linarith

private lemma linProd_coeff_sub_three {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (h : 3 ≤ S.card) :
    6 * (linProd S f).coeff (S.card - 3) =
      -((∑ i ∈ S, f i) ^ 3 - 3 * (∑ i ∈ S, f i) * (∑ i ∈ S, (f i) ^ 2) +
        2 * ∑ i ∈ S, (f i) ^ 3) := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a S ha ih =>
    unfold linProd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hS2 : 2 ≤ S.card := by
      rw [Finset.card_insert_of_notMem ha] at h; omega
    have hsub : S.card + 1 - 3 = S.card - 2 := by omega
    rw [hsub]
    change 6 * ((X - C (f a)) * linProd S f).coeff (S.card - 2) = _
    rw [coeff_X_sub_C_mul]
    have h2 := linProd_coeff_sub_two S f hS2
    by_cases hS3 : S.card = 2
    · obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hS3
      have hcard : ({b, c} : Finset α).card = 2 := Finset.card_pair hbc
      rw [hcard]
      simp only [Nat.sub_self, ↓reduceIte]
      have hsum1 : ∑ i ∈ ({b, c} : Finset α), f i = f b + f c := Finset.sum_pair hbc
      have hsum2 : ∑ i ∈ ({b, c} : Finset α), (f i) ^ 2 = (f b) ^ 2 + (f c) ^ 2 := Finset.sum_pair hbc
      have hsum3 : ∑ i ∈ ({b, c} : Finset α), (f i) ^ 3 = (f b) ^ 3 + (f c) ^ 3 := Finset.sum_pair hbc
      rw [hcard, Nat.sub_self, hsum1, hsum2] at h2
      rw [hsum1, hsum2, hsum3]
      calc 6 * (0 - f a * (linProd {b, c} f).coeff 0)
          = -3 * f a * (2 * (linProd {b, c} f).coeff 0) := by ring
        _ = -3 * f a * ((f b + f c) ^ 2 - (f b ^ 2 + f c ^ 2)) := by rw [h2]
        _ = _ := by ring
    · have hne : S.card - 2 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsub3 : S.card - 2 - 1 = S.card - 3 := by omega
      rw [hsub3]
      have ih' := ih (by omega)
      calc 6 * ((linProd S f).coeff (S.card - 3) - f a * (linProd S f).coeff (S.card - 2))
          = 6 * (linProd S f).coeff (S.card - 3) - 3 * f a * (2 * (linProd S f).coeff (S.card - 2)) := by ring
        _ = _ := by rw [ih', h2]; ring

private lemma linProd_coeff_sub_four {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℤ)
    (h : 4 ≤ S.card) :
    24 * (linProd S f).coeff (S.card - 4) =
      (∑ i ∈ S, f i) ^ 4 - 6 * (∑ i ∈ S, f i) ^ 2 * (∑ i ∈ S, (f i) ^ 2) +
      8 * (∑ i ∈ S, f i) * (∑ i ∈ S, (f i) ^ 3) + 3 * (∑ i ∈ S, (f i) ^ 2) ^ 2 -
      6 * ∑ i ∈ S, (f i) ^ 4 := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | insert a S ha ih =>
    unfold linProd
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hS3 : 3 ≤ S.card := by
      rw [Finset.card_insert_of_notMem ha] at h; omega
    have hsub : S.card + 1 - 4 = S.card - 3 := by omega
    rw [hsub]
    change 24 * ((X - C (f a)) * linProd S f).coeff (S.card - 3) = _
    rw [coeff_X_sub_C_mul]
    have h3 := linProd_coeff_sub_three S f hS3
    by_cases hS4 : S.card = 3
    · obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hS4
      have hcard : ({b, c, d} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      rw [hcard]
      simp only [Nat.sub_self, ↓reduceIte]
      have hsum : ∀ g : α → ℤ, ∑ i ∈ ({b, c, d} : Finset α), g i = g b + g c + g d := by
        intro g
        rw [Finset.sum_insert (by simp [hbc, hbd]), Finset.sum_pair hcd]; ring
      rw [hcard, Nat.sub_self, hsum f, hsum (fun i => (f i) ^ 2), hsum (fun i => (f i) ^ 3)] at h3
      rw [hsum f, hsum (fun i => (f i) ^ 2), hsum (fun i => (f i) ^ 3), hsum (fun i => (f i) ^ 4)]
      calc 24 * (0 - f a * (linProd {b, c, d} f).coeff 0)
          = -4 * f a * (6 * (linProd {b, c, d} f).coeff 0) := by ring
        _ = _ := by rw [h3]; ring
    · have hne : S.card - 3 ≠ 0 := by omega
      simp only [hne, ↓reduceIte]
      have hsub4 : S.card - 3 - 1 = S.card - 4 := by omega
      rw [hsub4]
      have ih' := ih (by omega)
      calc 24 * ((linProd S f).coeff (S.card - 4) - f a * (linProd S f).coeff (S.card - 3))
          = 24 * (linProd S f).coeff (S.card - 4) - 4 * f a * (6 * (linProd S f).coeff (S.card - 3)) := by ring
        _ = _ := by rw [ih', h3]; ring

open Classical in
private def fixedSet {r : ℕ} (σ : Equiv.Perm (Fin r)) : Finset (Fin r) :=
  Finset.univ.filter (fun i => σ i = i)

private lemma card_fixedSet {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (fixedSet σ).card + σ.support.card = r := by
  have hdisj : Disjoint (fixedSet σ) σ.support := by
    rw [Finset.disjoint_left]
    intro i hi hs
    simp only [fixedSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact (Equiv.Perm.mem_support.mp hs) hi
  have hunion : fixedSet σ ∪ σ.support = Finset.univ := by
    ext i
    simp only [Finset.mem_union, fixedSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.Perm.mem_support, iff_true]
    exact eq_or_ne (σ i) i
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private lemma two_le_card_support_of_ne_one {r : ℕ} {σ : Equiv.Perm (Fin r)} (h : σ ≠ 1) :
    2 ≤ σ.support.card := by
  have hne : σ.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Equiv.Perm.support_eq_empty_iff] at hempty
    exact h hempty
  obtain ⟨u, hu⟩ := hne
  have huv : σ u ≠ u := Equiv.Perm.mem_support.mp hu
  have hv : σ u ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => huv (σ.injective heq))
  have hsub : ({u, σ u} : Finset (Fin r)) ⊆ σ.support := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({u, σ u} : Finset (Fin r)).card := (Finset.card_pair huv.symm).symm
    _ ≤ σ.support.card := Finset.card_le_card hsub

private def validPerm {r : ℕ} (G : SimpleGraph (Fin r)) (σ : Equiv.Perm (Fin r)) : Prop :=
  ∀ i : Fin r, σ i ≠ i → G.Adj i (σ i)

open Classical in
private lemma hookPoly_term_eq {r : ℕ} (G : SimpleGraph (Fin r)) (σ : Equiv.Perm (Fin r)) :
    (∏ i : Fin r, ((X : ℤ[X]) • (1 : Matrix (Fin r) (Fin r) ℤ[X]) -
      (G.lapMatrix ℤ).map C) i (σ i)) =
    if validPerm G σ then linProd (fixedSet σ) (fun i => (G.degree i : ℤ)) else 0 := by
  have hentry : ∀ i : Fin r,
      ((X : ℤ[X]) • (1 : Matrix (Fin r) (Fin r) ℤ[X]) - (G.lapMatrix ℤ).map C) i (σ i) =
      if σ i = i then X - C (G.degree i : ℤ) else if G.Adj i (σ i) then 1 else 0 := by
    intro i
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply,
      SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply, smul_eq_mul]
    by_cases h : σ i = i
    · rw [h]
      simp
    · have hi : i ≠ σ i := fun heq => h heq.symm
      simp only [h, hi, ↓reduceIte, mul_zero, zero_sub]
      split_ifs <;> simp
  simp_rw [hentry]
  split_ifs with hv
  · unfold linProd fixedSet
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = i)]
    have h1 : ∏ x ∈ Finset.univ.filter (fun i => σ i = i),
        (if σ x = x then X - C (G.degree x : ℤ) else if G.Adj x (σ x) then 1 else 0) =
        ∏ x ∈ Finset.univ.filter (fun i => σ i = i), (X - C (G.degree x : ℤ)) := by
      apply Finset.prod_congr rfl
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [hx]
    have h2 : ∏ x ∈ Finset.univ.filter (fun i => ¬ σ i = i),
        (if σ x = x then X - C (G.degree x : ℤ) else if G.Adj x (σ x) then 1 else 0) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [hx, ↓reduceIte, hv x hx]
    rw [h1, h2, mul_one]
  · unfold validPerm at hv
    push Not at hv
    obtain ⟨i, hne, hnadj⟩ := hv
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hne, hnadj]

open Classical in
private lemma hookPoly_coeff_eq_sum {r : ℕ} (G : SimpleGraph (Fin r)) (j d : ℕ) :
    (hookPoly G j).coeff d =
      ∑ σ : Equiv.Perm (Fin r),
        hookChar j σ *
          (if validPerm G σ then (linProd (fixedSet σ) (fun i => (G.degree i : ℤ))).coeff d else 0) := by
  unfold hookPoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [hookPoly_term_eq G σ, coeff_C_mul]
  split_ifs <;> simp

private lemma hookPoly_coeff_gt {r : ℕ} (G : SimpleGraph (Fin r)) (j d : ℕ) (hd : r < d) :
    (hookPoly G j).coeff d = 0 := by
  rw [hookPoly_coeff_eq_sum]
  apply Finset.sum_eq_zero
  intro σ _
  split_ifs
  · have hle : (fixedSet σ).card ≤ r := by have := card_fixedSet σ; omega
    rw [linProd_coeff_gt _ _ d (by omega), mul_zero]
  · simp

open Classical in
private lemma hookPoly_coeff_top {r : ℕ} (G : SimpleGraph (Fin r)) (j : ℕ) :
    (hookPoly G j).coeff r = hookChar j (1 : Equiv.Perm (Fin r)) := by
  rw [hookPoly_coeff_eq_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · have hv : validPerm G 1 := fun i hi => absurd rfl hi
    have hfix : fixedSet (1 : Equiv.Perm (Fin r)) = Finset.univ := by
      ext i; simp [fixedSet]
    have hcard : (fixedSet (1 : Equiv.Perm (Fin r))).card = r := by
      rw [hfix, Finset.card_univ, Fintype.card_fin]
    have hcoeff : (linProd (fixedSet (1 : Equiv.Perm (Fin r))) (fun i => (G.degree i : ℤ))).coeff r = 1 :=
      (congrArg (linProd (fixedSet (1 : Equiv.Perm (Fin r))) (fun i => (G.degree i : ℤ))).coeff hcard.symm).trans
        (linProd_coeff_self _ _)
    simp only [hv, ↓reduceIte, hcoeff, mul_one]
  · intro σ _ hne
    have h2 := two_le_card_support_of_ne_one hne
    have hlt : (fixedSet σ).card < r := by have := card_fixedSet σ; omega
    split_ifs
    · rw [linProd_coeff_gt _ _ r hlt, mul_zero]
    · simp
  · intro h; exact absurd (Finset.mem_univ 1) h

private lemma eq_card_of_hookPoly_eq {n k m : ℕ} (hn : 7 < n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m))
    (hpoly : hookPoly H (n - k) = hookPoly G (n - k)) : m = n := by
  have hjle : n - k ≤ n - 1 := by omega
  have hGtop : 0 < (hookPoly G (n - k)).coeff n := by
    rw [hookPoly_coeff_top, hookChar_one (by omega)]
    exact Nat.cast_pos.mpr (Nat.choose_pos hjle)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hH : (hookPoly H (n - k)).coeff n = 0 := hookPoly_coeff_gt H (n - k) n hlt
    rw [hpoly] at hH
    omega
  · have hHtop : 0 < (hookPoly H (n - k)).coeff m := by
      rw [hookPoly_coeff_top, hookChar_one (by omega)]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hG0 : (hookPoly G (n - k)).coeff m = 0 := hookPoly_coeff_gt G (n - k) m hgt
    rw [hpoly, hG0] at hHtop
    omega

/-! ### Section 3: Permutations of Support ≤ 4 and Top 4 Coefficients of hookPoly -/

private def cycle3 {n : ℕ} (u v w : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap u v * Equiv.swap v w

private def pairSwap {n : ℕ} (u v w z : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap u v * Equiv.swap w z

private def cycle4 {n : ℕ} (u v w z : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap u v * Equiv.swap v w * Equiv.swap w z

private abbrev distinct3 {n : ℕ} (u v w : Fin n) : Prop :=
  u ≠ v ∧ v ≠ w ∧ w ≠ u

private abbrev distinct4 {n : ℕ} (u v w z : Fin n) : Prop :=
  u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ v ≠ w ∧ v ≠ z ∧ w ≠ z

private lemma swap_support_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Equiv.swap u v).support = {u, v} :=
  Equiv.Perm.support_swap huv

private lemma swap_card_support {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Equiv.swap u v).support.card = 2 := by
  rw [swap_support_eq huv, Finset.card_pair huv]

private lemma swap_cycleType {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Equiv.swap u v).cycleType = {2} :=
  Equiv.Perm.isSwap_iff_cycleType.mp ⟨u, v, huv, rfl⟩

private lemma validPerm_swap_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    validPerm G (Equiv.swap u v) ↔ G.Adj u v := by
  constructor
  · intro h
    have h1 := h u (by simp [huv.symm])
    simpa [Equiv.swap_apply_left] using h1
  · intro hadj i hi
    by_cases hiu : i = u
    · subst hiu; simpa [Equiv.swap_apply_left] using hadj
    · by_cases hiv : i = v
      · subst hiv; simpa [Equiv.swap_apply_right] using hadj.symm
      · exact absurd (Equiv.swap_apply_of_ne_of_ne hiu hiv) hi

private lemma cycle3_apply_1 {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    cycle3 u v w u = v := by
  rcases h with ⟨huv, hvw, hwu⟩
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne huv hwu.symm]

private lemma cycle3_apply_2 {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    cycle3 u v w v = w := by
  rcases h with ⟨huv, hvw, hwu⟩
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne hwu hvw.symm]

private lemma cycle3_apply_3 {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    cycle3 u v w w = u := by
  rcases h with ⟨huv, hvw, hwu⟩
  simp [cycle3]

private lemma cycle3_apply_other {n : ℕ} {u v w x : Fin n} (hu : x ≠ u) (hv : x ≠ v) (hw : x ≠ w) :
    cycle3 u v w x = x := by
  simp [cycle3, Equiv.swap_apply_of_ne_of_ne hv hw, Equiv.swap_apply_of_ne_of_ne hu hv]

private lemma cycle3_support_eq {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    (cycle3 u v w).support = {u, v, w} := by
  rcases h with ⟨huv, hvw, hwu⟩
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hnot
    push Not at hnot
    exact hx (cycle3_apply_other hnot.1 hnot.2.1 hnot.2.2)
  · rintro (rfl | rfl | rfl)
    · rw [cycle3_apply_1 ⟨huv, hvw, hwu⟩]; exact huv.symm
    · rw [cycle3_apply_2 ⟨huv, hvw, hwu⟩]; exact hvw.symm
    · rw [cycle3_apply_3 ⟨huv, hvw, hwu⟩]; exact hwu.symm

private lemma cycle3_card_support {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    (cycle3 u v w).support.card = 3 := by
  rw [cycle3_support_eq h]
  rcases h with ⟨huv, hvw, hwu⟩
  rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]

private lemma cycle3_isCycle {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    (cycle3 u v w).IsCycle := by
  have hsupp := cycle3_support_eq h
  refine ⟨u, by rw [cycle3_apply_1 h]; exact h.1.symm, fun x hx => ?_⟩
  have hxm : x ∈ (cycle3 u v w).support := Equiv.Perm.mem_support.mpr hx
  rw [hsupp] at hxm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with hx1 | hx2 | hx3
  · subst hx1; exact ⟨0, rfl⟩
  · subst hx2; exact ⟨1, by simpa using cycle3_apply_1 h⟩
  · subst hx3
    refine ⟨(2 : ℕ), ?_⟩
    rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, cycle3_apply_1 h, cycle3_apply_2 h]

private lemma cycle3_cycleType {n : ℕ} {u v w : Fin n} (h : distinct3 u v w) :
    (cycle3 u v w).cycleType = {3} := by
  rw [(cycle3_isCycle h).cycleType, cycle3_card_support h]

private lemma validPerm_cycle3_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (h : distinct3 u v w) :
    validPerm G (cycle3 u v w) ↔ G.Adj u v ∧ G.Adj v w ∧ G.Adj w u := by
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_⟩
    · have := hv u (by rw [cycle3_apply_1 h]; exact h.1.symm)
      rwa [cycle3_apply_1 h] at this
    · have := hv v (by rw [cycle3_apply_2 h]; exact h.2.1.symm)
      rwa [cycle3_apply_2 h] at this
    · have := hv w (by rw [cycle3_apply_3 h]; exact h.2.2.symm)
      rwa [cycle3_apply_3 h] at this
  · rintro ⟨h1, h2, h3⟩ x hx
    have hxm : x ∈ (cycle3 u v w).support := Equiv.Perm.mem_support.mpr hx
    rw [cycle3_support_eq h] at hxm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
    rcases hxm with rfl | rfl | rfl
    · rwa [cycle3_apply_1 h]
    · rwa [cycle3_apply_2 h]
    · rwa [cycle3_apply_3 h]

private lemma pairSwap_apply_1 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    pairSwap u v w z u = v := by
  rcases h with ⟨_, huw, huz, _, _, _⟩
  simp [pairSwap, Equiv.swap_apply_of_ne_of_ne huw huz]

private lemma pairSwap_apply_2 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    pairSwap u v w z v = u := by
  rcases h with ⟨_, _, _, hvw, hvz, _⟩
  simp [pairSwap, Equiv.swap_apply_of_ne_of_ne hvw hvz]

private lemma pairSwap_apply_3 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    pairSwap u v w z w = z := by
  rcases h with ⟨_, _, huz, _, hvz, _⟩
  simp [pairSwap, Equiv.swap_apply_of_ne_of_ne huz.symm hvz.symm]

private lemma pairSwap_apply_4 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    pairSwap u v w z z = w := by
  rcases h with ⟨_, huw, _, hvw, _, _⟩
  simp [pairSwap, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]

private lemma pairSwap_apply_other {n : ℕ} {u v w z x : Fin n}
    (hu : x ≠ u) (hv : x ≠ v) (hw : x ≠ w) (hz : x ≠ z) :
    pairSwap u v w z x = x := by
  simp [pairSwap, Equiv.swap_apply_of_ne_of_ne hw hz, Equiv.swap_apply_of_ne_of_ne hu hv]

private lemma pairSwap_support_eq {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (pairSwap u v w z).support = {u, v, w, z} := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hnot; push Not at hnot
    exact hx (pairSwap_apply_other hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [pairSwap_apply_1 h]; exact h.1.symm
    · rw [pairSwap_apply_2 h]; exact h.1
    · rw [pairSwap_apply_3 h]; exact h.2.2.2.2.2.symm
    · rw [pairSwap_apply_4 h]; exact h.2.2.2.2.2

private lemma pairSwap_cycleType {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (pairSwap u v w z).cycleType = {2, 2} := by
  unfold pairSwap
  apply Equiv.Perm.cycleType_swap_mul_swap_of_nodup
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  simp [huv, huw, huz, hvw, hvz, hwz]

private lemma validPerm_pairSwap_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v w z : Fin n}
    (h : distinct4 u v w z) :
    validPerm G (pairSwap u v w z) ↔ G.Adj u v ∧ G.Adj w z := by
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · have := hv u (by rw [pairSwap_apply_1 h]; exact h.1.symm)
      rwa [pairSwap_apply_1 h] at this
    · have := hv w (by rw [pairSwap_apply_3 h]; exact h.2.2.2.2.2.symm)
      rwa [pairSwap_apply_3 h] at this
  · rintro ⟨h1, h2⟩ x hx
    have hxm : x ∈ (pairSwap u v w z).support := Equiv.Perm.mem_support.mpr hx
    rw [pairSwap_support_eq h] at hxm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
    rcases hxm with rfl | rfl | rfl | rfl
    · rwa [pairSwap_apply_1 h]
    · rw [pairSwap_apply_2 h]; exact h1.symm
    · rwa [pairSwap_apply_3 h]
    · rw [pairSwap_apply_4 h]; exact h2.symm

private lemma cycle4_apply_1 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    cycle4 u v w z u = v := by
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne huw huz, Equiv.swap_apply_of_ne_of_ne huv huw]

private lemma cycle4_apply_2 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    cycle4 u v w z v = w := by
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne hvw hvz, Equiv.swap_apply_of_ne_of_ne huw.symm hvw.symm]

private lemma cycle4_apply_3 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    cycle4 u v w z w = z := by
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne hvz.symm hwz.symm, Equiv.swap_apply_of_ne_of_ne huz.symm hvz.symm]

private lemma cycle4_apply_4 {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    cycle4 u v w z z = u := by
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  simp [cycle4]

private lemma cycle4_apply_other {n : ℕ} {u v w z x : Fin n}
    (hu : x ≠ u) (hv : x ≠ v) (hw : x ≠ w) (hz : x ≠ z) :
    cycle4 u v w z x = x := by
  simp [cycle4, Equiv.swap_apply_of_ne_of_ne hw hz, Equiv.swap_apply_of_ne_of_ne hv hw,
    Equiv.swap_apply_of_ne_of_ne hu hv]

private lemma cycle4_support_eq {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (cycle4 u v w z).support = {u, v, w, z} := by
  ext x
  simp only [Equiv.Perm.mem_support, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hnot; push Not at hnot
    exact hx (cycle4_apply_other hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2)
  · rintro (rfl | rfl | rfl | rfl)
    · rw [cycle4_apply_1 h]; exact h.1.symm
    · rw [cycle4_apply_2 h]; exact h.2.2.2.1.symm
    · rw [cycle4_apply_3 h]; exact h.2.2.2.2.2.symm
    · rw [cycle4_apply_4 h]; exact h.2.2.1

private lemma cycle4_card_support {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (cycle4 u v w z).support.card = 4 := by
  rw [cycle4_support_eq h]
  rcases h with ⟨huv, huw, huz, hvw, hvz, hwz⟩
  rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
    Finset.card_insert_of_notMem (by simp [hvw, hvz]), Finset.card_pair hwz]

private lemma cycle4_isCycle {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (cycle4 u v w z).IsCycle := by
  have hsupp := cycle4_support_eq h
  refine ⟨u, by rw [cycle4_apply_1 h]; exact h.1.symm, fun x hx => ?_⟩
  have hxm : x ∈ (cycle4 u v w z).support := Equiv.Perm.mem_support.mpr hx
  rw [hsupp] at hxm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with hx1 | hx2 | hx3 | hx4
  · subst hx1; exact ⟨0, rfl⟩
  · subst hx2; exact ⟨1, by simpa using cycle4_apply_1 h⟩
  · subst hx3
    refine ⟨(2 : ℕ), ?_⟩
    rw [zpow_natCast, pow_two, Equiv.Perm.mul_apply, cycle4_apply_1 h, cycle4_apply_2 h]
  · subst hx4
    refine ⟨(3 : ℕ), ?_⟩
    rw [zpow_natCast, show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply,
      pow_two, Equiv.Perm.mul_apply, cycle4_apply_1 h, cycle4_apply_2 h, cycle4_apply_3 h]

private lemma cycle4_cycleType {n : ℕ} {u v w z : Fin n} (h : distinct4 u v w z) :
    (cycle4 u v w z).cycleType = {4} := by
  rw [(cycle4_isCycle h).cycleType, cycle4_card_support h]

private lemma validPerm_cycle4_iff {n : ℕ} (G : SimpleGraph (Fin n)) {u v w z : Fin n}
    (h : distinct4 u v w z) :
    validPerm G (cycle4 u v w z) ↔ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u := by
  constructor
  · intro hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hv u (by rw [cycle4_apply_1 h]; exact h.1.symm)
      rwa [cycle4_apply_1 h] at this
    · have := hv v (by rw [cycle4_apply_2 h]; exact h.2.2.2.1.symm)
      rwa [cycle4_apply_2 h] at this
    · have := hv w (by rw [cycle4_apply_3 h]; exact h.2.2.2.2.2.symm)
      rwa [cycle4_apply_3 h] at this
    · have := hv z (by rw [cycle4_apply_4 h]; exact h.2.2.1)
      rwa [cycle4_apply_4 h] at this
  · rintro ⟨h1, h2, h3, h4⟩ x hx
    have hxm : x ∈ (cycle4 u v w z).support := Equiv.Perm.mem_support.mpr hx
    rw [cycle4_support_eq h] at hxm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
    rcases hxm with rfl | rfl | rfl | rfl
    · rwa [cycle4_apply_1 h]
    · rwa [cycle4_apply_2 h]
    · rwa [cycle4_apply_3 h]
    · rwa [cycle4_apply_4 h]

-- Classification of permutations with support card 2, 3, 4
private lemma perm_support_card_two {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ.support.card = 2) :
    ∃ u v : Fin n, u ≠ v ∧ σ = Equiv.swap u v := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < σ.support.card by omega)
  have huv : σ u ≠ u := Equiv.Perm.mem_support.mp hu
  have hv : σ u ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => huv (σ.injective heq))
  have hsub : ({u, σ u} : Finset (Fin n)) ⊆ σ.support := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have heq_supp : σ.support = {u, σ u} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [h, Finset.card_pair huv.symm])).symm
  have hsu : σ (σ u) = u := by
    have hm : σ (σ u) ∈ σ.support :=
      Equiv.Perm.mem_support.mpr (fun heq => (Equiv.Perm.mem_support.mp hv) (σ.injective heq))
    rw [heq_supp] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact h1
    · exact absurd (σ.injective h2) huv
  refine ⟨u, σ u, huv.symm, ?_⟩
  ext x
  by_cases hxu : x = u
  · subst hxu; simp
  · by_cases hxv : x = σ u
    · subst hxv; simp [hsu]
    · have hnot : x ∉ σ.support := by rw [heq_supp]; simp [hxu, hxv]
      rw [Equiv.Perm.notMem_support.mp hnot, Equiv.swap_apply_of_ne_of_ne hxu hxv]

private lemma perm_support_card_three {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ.support.card = 3) :
    ∃ u v w : Fin n, distinct3 u v w ∧ σ = cycle3 u v w := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < σ.support.card by omega)
  set v := σ u with hv_def
  have huv : u ≠ v := (Equiv.Perm.mem_support.mp hu).symm
  have hv : v ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => huv.symm (σ.injective heq))
  set w := σ v with hw_def
  have hvw : v ≠ w := (Equiv.Perm.mem_support.mp hv).symm
  have hwu : w ≠ u := by
    intro heq
    have hsub2 : ({u, v} : Finset (Fin n)) ⊂ σ.support := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, ?_⟩
      intro heqs
      have := congrArg Finset.card heqs
      rw [Finset.card_pair huv, h] at this; omega
    obtain ⟨z, hz, hzn⟩ := Finset.exists_of_ssubset hsub2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hzn
    have hsz_in : σ z ∈ σ.support :=
      Equiv.Perm.mem_support.mpr (fun heq2 => (Equiv.Perm.mem_support.mp hz) (σ.injective heq2))
    have hcard3 : ({u, v, z} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm hzn.1]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hzn.2]), Finset.card_singleton]
    have hsupp3 : σ.support = {u, v, z} :=
      (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) (by rw [h, hcard3])).symm
    rw [hsupp3] at hsz_in
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsz_in
    rcases hsz_in with h1 | h2 | h3
    · exact hzn.2 (σ.injective (h1.trans heq.symm))
    · exact hzn.1 (σ.injective (h2.trans hv_def))
    · exact Equiv.Perm.mem_support.mp hz h3
  have hd : distinct3 u v w := ⟨huv, hvw, hwu⟩
  have hw : w ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => hvw.symm (σ.injective heq))
  have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]
  have heq_supp : σ.support = {u, v, w} :=
    (Finset.eq_of_subset_of_card_le (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) (by rw [h, hcard3])).symm
  have hsw : σ w = u := by
    have hm : σ w ∈ σ.support :=
      Equiv.Perm.mem_support.mpr (fun heq => (Equiv.Perm.mem_support.mp hw) (σ.injective heq))
    rw [heq_supp] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    · exact h1
    · exact absurd (σ.injective (h2.trans hv_def)) hwu
    · exact absurd (σ.injective (h3.trans hw_def)) hvw.symm
  refine ⟨u, v, w, hd, ?_⟩
  ext x
  by_cases hxu : x = u
  · subst hxu; rw [cycle3_apply_1 hd]
  · by_cases hxv : x = v
    · subst hxv; rw [cycle3_apply_2 hd]
    · by_cases hxw : x = w
      · subst hxw; rw [cycle3_apply_3 hd, hsw]
      · have hnot : x ∉ σ.support := by rw [heq_supp]; simp [hxu, hxv, hxw]
        rw [Equiv.Perm.notMem_support.mp hnot, cycle3_apply_other hxu hxv hxw]

private lemma perm_support_card_four {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : σ.support.card = 4) :
    (∃ u v w z : Fin n, distinct4 u v w z ∧ σ = pairSwap u v w z) ∨
    (∃ u v w z : Fin n, distinct4 u v w z ∧ σ = cycle4 u v w z) := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < σ.support.card by omega)
  set v := σ u with hv_def
  have huv : u ≠ v := (Equiv.Perm.mem_support.mp hu).symm
  have hv : v ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => huv.symm (σ.injective heq))
  by_cases hvu : σ v = u
  · left
    have hrem : (σ.support \ {u, v}).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption), h, Finset.card_pair huv]
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (σ.support \ {u, v}).card by omega)
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rcases hw with ⟨hws, hwu, hwv⟩
    set z := σ w with hz_def
    have hwz : w ≠ z := (Equiv.Perm.mem_support.mp hws).symm
    have hzs : z ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => hwz.symm (σ.injective heq))
    have hzu : z ≠ u := fun heq => hwv (σ.injective (heq.trans hvu.symm))
    have hzv : z ≠ v := fun heq => hwu (σ.injective (heq.trans hv_def))
    have hd : distinct4 u v w z := ⟨huv, Ne.symm hwu, hzu.symm, Ne.symm hwv, hzv.symm, hwz⟩
    have hcard4 : ({u, v, w, z} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm hwu, hzu.symm]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hwv, hzv.symm]), Finset.card_pair hwz]
    have heq_supp : σ.support = {u, v, w, z} :=
      (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [h, hcard4])).symm
    have hsz : σ z = w := by
      have hm : σ z ∈ σ.support :=
        Equiv.Perm.mem_support.mpr (fun heq => (Equiv.Perm.mem_support.mp hzs) (σ.injective heq))
      rw [heq_supp] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4
      · exact absurd (σ.injective (h1.trans hvu.symm)) hzv
      · exact absurd (σ.injective (h2.trans hv_def)) hzu
      · exact h3
      · exact absurd (σ.injective (h4.trans hz_def)) hwz.symm
    refine ⟨u, v, w, z, hd, ?_⟩
    ext x
    by_cases hxu : x = u
    · subst hxu; rw [pairSwap_apply_1 hd]
    · by_cases hxv : x = v
      · subst hxv; rw [pairSwap_apply_2 hd, hvu]
      · by_cases hxw : x = w
        · subst hxw; rw [pairSwap_apply_3 hd]
        · by_cases hxz : x = z
          · subst hxz; rw [pairSwap_apply_4 hd, hsz]
          · have hnot : x ∉ σ.support := by rw [heq_supp]; simp [hxu, hxv, hxw, hxz]
            rw [Equiv.Perm.notMem_support.mp hnot, pairSwap_apply_other hxu hxv hxw hxz]
  · right
    set w := σ v with hw_def
    have hvw : v ≠ w := (Equiv.Perm.mem_support.mp hv).symm
    have huw : u ≠ w := fun heq => hvu heq.symm
    have hws : w ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => hvw.symm (σ.injective heq))
    set z := σ w with hz_def
    have hwz : w ≠ z := (Equiv.Perm.mem_support.mp hws).symm
    have hzv : z ≠ v := fun heq => huw (σ.injective (heq.trans hv_def)).symm
    have hzu : z ≠ u := by
      intro heq
      have hcard3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
      have hsub3 : ({u, v, w} : Finset (Fin n)) ⊂ σ.support := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun x hx => by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption, ?_⟩
        intro heqs
        have := congrArg Finset.card heqs
        rw [hcard3, h] at this; omega
      obtain ⟨t, hts, htn⟩ := Finset.exists_of_ssubset hsub3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
      have hst : σ t ∈ σ.support :=
        Equiv.Perm.mem_support.mpr (fun heq2 => (Equiv.Perm.mem_support.mp hts) (σ.injective heq2))
      have hcard4 : ({u, v, w, t} : Finset (Fin n)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, huw, Ne.symm htn.1]),
          Finset.card_insert_of_notMem (by simp [hvw, Ne.symm htn.2.1]), Finset.card_pair (Ne.symm htn.2.2)]
      have heq_supp : σ.support = {u, v, w, t} :=
        (Finset.eq_of_subset_of_card_le (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [h, hcard4])).symm
      rw [heq_supp] at hst
      simp only [Finset.mem_insert, Finset.mem_singleton] at hst
      rcases hst with h1 | h2 | h3 | h4
      · exact htn.2.2 (σ.injective (h1.trans heq.symm))
      · exact htn.1 (σ.injective (h2.trans hv_def))
      · exact htn.2.1 (σ.injective (h3.trans hw_def))
      · exact Equiv.Perm.mem_support.mp hts h4
    have hzs : z ∈ σ.support := Equiv.Perm.mem_support.mpr (fun heq => hwz.symm (σ.injective heq))
    have hd : distinct4 u v w z := ⟨huv, huw, hzu.symm, hvw, hzv.symm, hwz⟩
    have hcard4 : ({u, v, w, z} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw, hzu.symm]),
        Finset.card_insert_of_notMem (by simp [hvw, hzv.symm]), Finset.card_pair hwz]
    have heq_supp : σ.support = {u, v, w, z} :=
      (Finset.eq_of_subset_of_card_le (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption) (by rw [h, hcard4])).symm
    have hsz : σ z = u := by
      have hm : σ z ∈ σ.support :=
        Equiv.Perm.mem_support.mpr (fun heq => (Equiv.Perm.mem_support.mp hzs) (σ.injective heq))
      rw [heq_supp] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2 | h3 | h4
      · exact h1
      · exact absurd (σ.injective (h2.trans hv_def)) hzu
      · exact absurd (σ.injective (h3.trans hw_def)) hzv
      · exact absurd (σ.injective (h4.trans hz_def)) hwz.symm
    refine ⟨u, v, w, z, hd, ?_⟩
    ext x
    by_cases hxu : x = u
    · subst hxu; rw [cycle4_apply_1 hd]
    · by_cases hxv : x = v
      · subst hxv; rw [cycle4_apply_2 hd]
      · by_cases hxw : x = w
        · subst hxw; rw [cycle4_apply_3 hd]
        · by_cases hxz : x = z
          · subst hxz; rw [cycle4_apply_4 hd, hsz]
          · have hnot : x ∉ σ.support := by rw [heq_supp]; simp [hxu, hxv, hxw, hxz]
            rw [Equiv.Perm.notMem_support.mp hnot, cycle4_apply_other hxu hxv hxw hxz]

private lemma mul_sum_of_fiber_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (f : α → β) (g : β → ℤ) (k : ℕ)
    (hmaps : ∀ x ∈ s, f x ∈ t)
    (hfiber : ∀ y ∈ t, (s.filter (fun x => f x = y)).card = k) :
    (k : ℤ) * ∑ y ∈ t, g y = ∑ x ∈ s, g (f x) := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => g (f x))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  have hcongr : ∑ x ∈ s.filter (fun x => f x = y), g (f x) =
      ∑ _x ∈ s.filter (fun x => f x = y), g y := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, hfiber y hy, nsmul_eq_mul]

private lemma sum_support_two {n : ℕ} (g : Equiv.Perm (Fin n) → ℤ) :
    2 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2), g σ =
    ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then g (Equiv.swap u v) else 0 := by
  let s : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let t : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => σ.support.card = 2)
  have hmain := mul_sum_of_fiber_card s t (fun p => Equiv.swap p.1 p.2) g 2
    (by
      intro p hp
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact swap_card_support hp)
    (by
      intro σ hσ
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨u, v, huv, rfl⟩ := perm_support_card_two hσ
      have hfib : s.filter (fun p => Equiv.swap p.1 p.2 = Equiv.swap u v) = {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have hsupp : ({a, b} : Finset (Fin n)) = {u, v} := by
            rw [← swap_support_eq hab, ← swap_support_eq huv, heq]
          have ha : a ∈ ({u, v} : Finset (Fin n)) := hsupp ▸ Finset.mem_insert_self a {b}
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · left
            have hb : b = v := by
              have h1 := Equiv.congr_fun heq a
              simpa [Equiv.swap_apply_left] using h1
            exact ⟨rfl, hb⟩
          · right
            have hb : b = u := by
              have h1 := Equiv.congr_fun heq a
              simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using h1
            exact ⟨rfl, hb⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rw [h1, h2]; exact ⟨huv, rfl⟩
          · rw [h1, h2]; exact ⟨huv.symm, Equiv.swap_comm v u⟩
      rw [hfib, Finset.card_pair (by simp [huv])])
  have hrhs : ∑ p ∈ s, g (Equiv.swap p.1 p.2) =
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then g (Equiv.swap u v) else 0 := by
    simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  simpa [hrhs] using hmain

private lemma sum_support_three {n : ℕ} (g : Equiv.Perm (Fin n) → ℤ) :
    3 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3), g σ =
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then g (cycle3 u v w) else 0 := by
  let s : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun p => distinct3 p.1 p.2.1 p.2.2)
  let t : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => σ.support.card = 3)
  have hmain := mul_sum_of_fiber_card s t (fun p => cycle3 p.1 p.2.1 p.2.2) g 3
    (by
      intro p hp
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact cycle3_card_support hp)
    (by
      intro σ hσ
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨u, v, w, hd, rfl⟩ := perm_support_card_three hσ
      have hcyc1 : cycle3 v w u = cycle3 u v w := by
        have hd' : distinct3 v w u := ⟨hd.2.1, hd.2.2, hd.1⟩
        ext x
        by_cases h1 : x = u
        · subst h1; rw [cycle3_apply_3 hd', cycle3_apply_1 hd]
        · by_cases h2 : x = v
          · subst h2; rw [cycle3_apply_1 hd', cycle3_apply_2 hd]
          · by_cases h3 : x = w
            · subst h3; rw [cycle3_apply_2 hd', cycle3_apply_3 hd]
            · rw [cycle3_apply_other h2 h3 h1, cycle3_apply_other h1 h2 h3]
      have hcyc2 : cycle3 w u v = cycle3 u v w := by
        have hd' : distinct3 w u v := ⟨hd.2.2, hd.1, hd.2.1⟩
        ext x
        by_cases h1 : x = u
        · subst h1; rw [cycle3_apply_2 hd', cycle3_apply_1 hd]
        · by_cases h2 : x = v
          · subst h2; rw [cycle3_apply_3 hd', cycle3_apply_2 hd]
          · by_cases h3 : x = w
            · subst h3; rw [cycle3_apply_1 hd', cycle3_apply_3 hd]
            · rw [cycle3_apply_other h3 h1 h2, cycle3_apply_other h1 h2 h3]
      have hfib : s.filter (fun p => cycle3 p.1 p.2.1 p.2.2 = cycle3 u v w) =
          {(u, v, w), (v, w, u), (w, u, v)} := by
        ext ⟨a, b, c⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hda, heq⟩
          have hsupp : ({a, b, c} : Finset (Fin n)) = {u, v, w} := by
            rw [← cycle3_support_eq hda, ← cycle3_support_eq hd, heq]
          have ha : a ∈ ({u, v, w} : Finset (Fin n)) := hsupp ▸ Finset.mem_insert_self a {b, c}
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha
          have hb_eq : b = cycle3 u v w a := by
            rw [← cycle3_apply_1 hda]; exact Equiv.congr_fun heq a
          have hc_eq : c = cycle3 u v w b := by
            rw [← cycle3_apply_2 hda]; exact Equiv.congr_fun heq b
          rcases ha with rfl | rfl | rfl
          · left
            rw [cycle3_apply_1 hd] at hb_eq
            rw [hb_eq, cycle3_apply_2 hd] at hc_eq
            exact ⟨rfl, hb_eq, hc_eq⟩
          · right; left
            rw [cycle3_apply_2 hd] at hb_eq
            rw [hb_eq, cycle3_apply_3 hd] at hc_eq
            exact ⟨rfl, hb_eq, hc_eq⟩
          · right; right
            rw [cycle3_apply_3 hd] at hb_eq
            rw [hb_eq, cycle3_apply_1 hd] at hc_eq
            exact ⟨rfl, hb_eq, hc_eq⟩
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨hd, rfl⟩
          · exact ⟨⟨hd.2.1, hd.2.2, hd.1⟩, hcyc1⟩
          · exact ⟨⟨hd.2.2, hd.1, hd.2.1⟩, hcyc2⟩
      rw [hfib]
      rcases hd with ⟨huv, hvw, hwu⟩
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair (by simp [hvw])])
  have hrhs : ∑ p ∈ s, g (cycle3 p.1 p.2.1 p.2.2) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if distinct3 u v w then g (cycle3 u v w) else 0 := by
    simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  simpa [hrhs] using hmain

private lemma sum_cycleType_two_two {n : ℕ} (g : Equiv.Perm (Fin n) → ℤ) :
    8 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}), g σ =
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then g (pairSwap u v w z) else 0 := by
  let s : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun p => distinct4 p.1 p.2.1 p.2.2.1 p.2.2.2)
  let t : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => σ.cycleType = {2, 2})
  have hmain := mul_sum_of_fiber_card s t (fun p => pairSwap p.1 p.2.1 p.2.2.1 p.2.2.2) g 8
    (by
      intro p hp
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact pairSwap_cycleType hp)
    (by
      intro σ hσ
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hcard4 : σ.support.card = 4 := by
        rw [← Equiv.Perm.sum_cycleType, hσ]; decide
      rcases perm_support_card_four hcard4 with ⟨u, v, w, z, hd, rfl⟩ | ⟨u, v, w, z, hd, rfl⟩
      · have hcomm : ∀ a b c d : Fin n, distinct4 a b c d →
            (pairSwap b a c d = pairSwap a b c d) ∧
            (pairSwap a b d c = pairSwap a b c d) ∧
            (pairSwap c d a b = pairSwap a b c d) := by
          intro a b c d h
          refine ⟨by simp [pairSwap, Equiv.swap_comm], by simp [pairSwap, Equiv.swap_comm], ?_⟩
          have hdisj : Equiv.Perm.Disjoint (Equiv.swap a b) (Equiv.swap c d) := by
            apply Equiv.Perm.disjoint_swap_swap
            rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
            simp [h1, h2, h3, h4, h5, h6]
          exact hdisj.commute.eq.symm
        have hfib : s.filter (fun p => pairSwap p.1 p.2.1 p.2.2.1 p.2.2.2 = pairSwap u v w z) =
            {(u, v, w, z), (v, u, w, z), (u, v, z, w), (v, u, z, w),
             (w, z, u, v), (z, w, u, v), (w, z, v, u), (z, w, v, u)} := by
          ext ⟨a, b, c, d⟩
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hda, heq⟩
            have hsupp : ({a, b, c, d} : Finset (Fin n)) = {u, v, w, z} := by
              rw [← pairSwap_support_eq hda, ← pairSwap_support_eq hd, heq]
            have ha : a ∈ ({u, v, w, z} : Finset (Fin n)) := hsupp ▸ Finset.mem_insert_self a {b, c, d}
            have hc : c ∈ ({u, v, w, z} : Finset (Fin n)) :=
              hsupp ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self c {d}))
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
            have hb_eq : b = pairSwap u v w z a := by
              rw [← pairSwap_apply_1 hda]; exact Equiv.congr_fun heq a
            have hd_eq : d = pairSwap u v w z c := by
              rw [← pairSwap_apply_3 hda]; exact Equiv.congr_fun heq c
            rcases hda with ⟨hab, hac, had, hbc, hbd, hcd⟩
            rcases ha with rfl | rfl | rfl | rfl
            · rw [pairSwap_apply_1 hd] at hb_eq
              rcases hc with rfl | rfl | rfl | rfl
              · exact absurd rfl hac
              · exact absurd hb_eq hbc
              · rw [pairSwap_apply_3 hd] at hd_eq; exact Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩
              · rw [pairSwap_apply_4 hd] at hd_eq; exact Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩))
            · rw [pairSwap_apply_2 hd] at hb_eq
              rcases hc with rfl | rfl | rfl | rfl
              · exact absurd hb_eq hbc
              · exact absurd rfl hac
              · rw [pairSwap_apply_3 hd] at hd_eq; exact Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩)
              · rw [pairSwap_apply_4 hd] at hd_eq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩)))
            · rw [pairSwap_apply_3 hd] at hb_eq
              rcases hc with rfl | rfl | rfl | rfl
              · rw [pairSwap_apply_1 hd] at hd_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩))))
              · rw [pairSwap_apply_2 hd] at hd_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩))))))
              · exact absurd rfl hac
              · exact absurd hb_eq hbc
            · rw [pairSwap_apply_4 hd] at hb_eq
              rcases hc with rfl | rfl | rfl | rfl
              · rw [pairSwap_apply_1 hd] at hd_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, rfl, hd_eq⟩)))))
              · rw [pairSwap_apply_2 hd] at hd_eq; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hb_eq, rfl, hd_eq⟩))))))
              · exact absurd hb_eq hbc
              · exact absurd rfl hac
          · have ⟨hc1, hc2, hc3⟩ := hcomm u v w z hd
            rcases hd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
            rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
                    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
                    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;> rw [h1, h2, h3, h4]
            · exact ⟨⟨huv, huw, huz, hvw, hvz, hwz⟩, rfl⟩
            · exact ⟨⟨huv.symm, hvw, hvz, huw, huz, hwz⟩, hc1⟩
            · exact ⟨⟨huv, huz, huw, hvz, hvw, hwz.symm⟩, hc2⟩
            · refine ⟨⟨huv.symm, hvz, hvw, huz, huw, hwz.symm⟩, ?_⟩
              rw [(hcomm v u w z ⟨huv.symm, hvw, hvz, huw, huz, hwz⟩).2.1, hc1]
            · exact ⟨⟨hwz, huw.symm, hvw.symm, huz.symm, hvz.symm, huv⟩, hc3⟩
            · refine ⟨⟨hwz.symm, huz.symm, hvz.symm, huw.symm, hvw.symm, huv⟩, ?_⟩
              rw [(hcomm w z u v ⟨hwz, huw.symm, hvw.symm, huz.symm, hvz.symm, huv⟩).1, hc3]
            · refine ⟨⟨hwz, hvw.symm, huw.symm, hvz.symm, huz.symm, huv.symm⟩, ?_⟩
              rw [(hcomm w z u v ⟨hwz, huw.symm, hvw.symm, huz.symm, hvz.symm, huv⟩).2.1, hc3]
            · refine ⟨⟨hwz.symm, hvz.symm, huz.symm, hvw.symm, huw.symm, huv.symm⟩, ?_⟩
              rw [(hcomm z w u v ⟨hwz.symm, huz.symm, hvz.symm, huw.symm, hvw.symm, huv⟩).2.1,
                (hcomm w z u v ⟨hwz, huw.symm, hvw.symm, huz.symm, hvz.symm, huv⟩).1, hc3]
        rw [hfib]
        rcases hd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
        rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz, hwz]),
          Finset.card_insert_of_notMem (by simp [huv, hvw, hvz, hwz]),
          Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
          Finset.card_insert_of_notMem (by simp [hvw, hvz]),
          Finset.card_insert_of_notMem (by simp [huv, hwz]),
          Finset.card_insert_of_notMem (by simp [huv, hwz]),
          Finset.card_pair (by simp [hwz])]
      · rw [cycle4_cycleType hd] at hσ
        exact absurd hσ (by decide))
  have hrhs : ∑ p ∈ s, g (pairSwap p.1 p.2.1 p.2.2.1 p.2.2.2) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        if distinct4 u v w z then g (pairSwap u v w z) else 0 := by
    simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  simpa [t, hrhs] using hmain

private lemma sum_cycleType_four {n : ℕ} (g : Equiv.Perm (Fin n) → ℤ) :
    4 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}), g σ =
    ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then g (cycle4 u v w z) else 0 := by
  let s : Finset (Fin n × Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun p => distinct4 p.1 p.2.1 p.2.2.1 p.2.2.2)
  let t : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => σ.cycleType = {4})
  have hmain := mul_sum_of_fiber_card s t (fun p => cycle4 p.1 p.2.1 p.2.2.1 p.2.2.2) g 4
    (by
      intro p hp
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact cycle4_cycleType hp)
    (by
      intro σ hσ
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hcard4 : σ.support.card = 4 := by
        rw [← Equiv.Perm.sum_cycleType, hσ]; decide
      rcases perm_support_card_four hcard4 with ⟨u, v, w, z, hd, rfl⟩ | ⟨u, v, w, z, hd, rfl⟩
      · rw [pairSwap_cycleType hd] at hσ
        exact absurd hσ (by decide)
      · have hrot : ∀ a b c d : Fin n, distinct4 a b c d → cycle4 b c d a = cycle4 a b c d := by
          intro a b c d h
          have h' : distinct4 b c d a :=
            ⟨h.2.2.2.1, h.2.2.2.2.1, h.1.symm, h.2.2.2.2.2, h.2.1.symm, h.2.2.1.symm⟩
          ext x
          by_cases h1 : x = a
          · subst h1; rw [cycle4_apply_4 h', cycle4_apply_1 h]
          · by_cases h2 : x = b
            · subst h2; rw [cycle4_apply_1 h', cycle4_apply_2 h]
            · by_cases h3 : x = c
              · subst h3; rw [cycle4_apply_2 h', cycle4_apply_3 h]
              · by_cases h4 : x = d
                · subst h4; rw [cycle4_apply_3 h', cycle4_apply_4 h]
                · rw [cycle4_apply_other h2 h3 h4 h1, cycle4_apply_other h1 h2 h3 h4]
        have hd1 : distinct4 v w z u :=
          ⟨hd.2.2.2.1, hd.2.2.2.2.1, hd.1.symm, hd.2.2.2.2.2, hd.2.1.symm, hd.2.2.1.symm⟩
        have hd2 : distinct4 w z u v :=
          ⟨hd1.2.2.2.1, hd1.2.2.2.2.1, hd1.1.symm, hd1.2.2.2.2.2, hd1.2.1.symm, hd1.2.2.1.symm⟩
        have hd3 : distinct4 z u v w :=
          ⟨hd2.2.2.2.1, hd2.2.2.2.2.1, hd2.1.symm, hd2.2.2.2.2.2, hd2.2.1.symm, hd2.2.2.1.symm⟩
        have hfib : s.filter (fun p => cycle4 p.1 p.2.1 p.2.2.1 p.2.2.2 = cycle4 u v w z) =
            {(u, v, w, z), (v, w, z, u), (w, z, u, v), (z, u, v, w)} := by
          ext ⟨a, b, c, d⟩
          simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨hda, heq⟩
            have hsupp : ({a, b, c, d} : Finset (Fin n)) = {u, v, w, z} := by
              rw [← cycle4_support_eq hda, ← cycle4_support_eq hd, heq]
            have ha : a ∈ ({u, v, w, z} : Finset (Fin n)) := hsupp ▸ Finset.mem_insert_self a {b, c, d}
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            have hb_eq : b = cycle4 u v w z a := by
              rw [← cycle4_apply_1 hda]; exact Equiv.congr_fun heq a
            have hc_eq : c = cycle4 u v w z b := by
              rw [← cycle4_apply_2 hda]; exact Equiv.congr_fun heq b
            have hd_eq : d = cycle4 u v w z c := by
              rw [← cycle4_apply_3 hda]; exact Equiv.congr_fun heq c
            rcases ha with rfl | rfl | rfl | rfl
            · rw [cycle4_apply_1 hd] at hb_eq
              rw [hb_eq, cycle4_apply_2 hd] at hc_eq
              rw [hc_eq, cycle4_apply_3 hd] at hd_eq
              exact Or.inl ⟨rfl, hb_eq, hc_eq, hd_eq⟩
            · rw [cycle4_apply_2 hd] at hb_eq
              rw [hb_eq, cycle4_apply_3 hd] at hc_eq
              rw [hc_eq, cycle4_apply_4 hd] at hd_eq
              exact Or.inr (Or.inl ⟨rfl, hb_eq, hc_eq, hd_eq⟩)
            · rw [cycle4_apply_3 hd] at hb_eq
              rw [hb_eq, cycle4_apply_4 hd] at hc_eq
              rw [hc_eq, cycle4_apply_1 hd] at hd_eq
              exact Or.inr (Or.inr (Or.inl ⟨rfl, hb_eq, hc_eq, hd_eq⟩))
            · rw [cycle4_apply_4 hd] at hb_eq
              rw [hb_eq, cycle4_apply_1 hd] at hc_eq
              rw [hc_eq, cycle4_apply_2 hd] at hd_eq
              exact Or.inr (Or.inr (Or.inr ⟨rfl, hb_eq, hc_eq, hd_eq⟩))
          · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩) <;>
              rw [h1, h2, h3, h4]
            · exact ⟨hd, rfl⟩
            · exact ⟨hd1, hrot u v w z hd⟩
            · exact ⟨hd2, (hrot v w z u hd1).trans (hrot u v w z hd)⟩
            · exact ⟨hd3, (hrot w z u v hd2).trans ((hrot v w z u hd1).trans (hrot u v w z hd))⟩
        rw [hfib]
        rcases hd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
        rw [Finset.card_insert_of_notMem (by simp [huv, huw, huz]),
          Finset.card_insert_of_notMem (by simp [hvw, hvz]), Finset.card_pair (by simp [hwz])])
  have hrhs : ∑ p ∈ s, g (cycle4 p.1 p.2.1 p.2.2.1 p.2.2.2) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        if distinct4 u v w z then g (cycle4 u v w z) else 0 := by
    simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  simpa [hrhs] using hmain

/-! ### Section 3b: Exact Formulas for coeff (n-1), coeff (n-2), coeff (n-3), coeff (n-4) -/

open Classical in
private noncomputable def gDeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℤ :=
  (G.degree u : ℤ)

private noncomputable def gS1 {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := ∑ u : Fin n, gDeg G u
private noncomputable def gS2 {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := ∑ u : Fin n, (gDeg G u) ^ 2
private noncomputable def gS3 {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := ∑ u : Fin n, (gDeg G u) ^ 3
private noncomputable def gS4 {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ := ∑ u : Fin n, (gDeg G u) ^ 4

open Classical in
private noncomputable def gEDP {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then gDeg G u * gDeg G v else 0

open Classical in
private noncomputable def gTord {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℤ) else 0

open Classical in
private noncomputable def gTDord {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
    if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G u else 0

open Classical in
private noncomputable def gQord {n : ℕ} (G : SimpleGraph (Fin n)) : ℤ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
    if u ≠ w ∧ v ≠ z ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u then (1 : ℤ) else 0

open Classical in
private lemma gDeg_eq_sum_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    gDeg G u = ∑ v : Fin n, if G.Adj u v then (1 : ℤ) else 0 := by
  unfold gDeg
  exact SimpleGraph.degree_eq_sum_if_adj G u

open Classical in
private lemma gS1_eq_two_mul_card_edges {n : ℕ} (G : SimpleGraph (Fin n)) :
    gS1 G = 2 * (G.edgeFinset.card : ℤ) := by
  unfold gS1 gDeg
  have h := G.sum_degrees_eq_twice_card_edges
  exact_mod_cast h

open Classical in
private lemma sum_adj_mul_left {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) :
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f u else 0) = ∑ u : Fin n, f u * gDeg G u := by
  apply Finset.sum_congr rfl
  intro u _
  rw [gDeg_eq_sum_adj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> ring

open Classical in
private lemma sum_adj_mul_right {n : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → ℤ) :
    (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then f v else 0) = ∑ v : Fin n, f v * gDeg G v := by
  rw [Finset.sum_comm]
  have : ∀ v u : Fin n, (if G.Adj u v then f v else 0) = (if G.Adj v u then f v else 0) := by
    intro v u; by_cases h : G.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
      simp [h, h']
  simp_rw [this]
  exact sum_adj_mul_left G f

private noncomputable def χ0 (n j : ℕ) : ℤ := hookChar j (1 : Equiv.Perm (Fin n))

private noncomputable def χ2 {n : ℕ} (hn : 5 ≤ n) (j : ℕ) : ℤ :=
  hookChar j (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)

private noncomputable def χ3 {n : ℕ} (hn : 5 ≤ n) (j : ℕ) : ℤ :=
  hookChar j (cycle3 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩)

private noncomputable def χ22 {n : ℕ} (hn : 5 ≤ n) (j : ℕ) : ℤ :=
  hookChar j (pairSwap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)

private noncomputable def χ4 {n : ℕ} (hn : 5 ≤ n) (j : ℕ) : ℤ :=
  hookChar j (cycle4 (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩)

private lemma χ2_eq {n : ℕ} (hn : 5 ≤ n) (j : ℕ) {σ : Equiv.Perm (Fin n)} (h : σ.cycleType = {2}) :
    hookChar j σ = χ2 hn j := by
  apply hookChar_eq_of_cycleType_eq
  rw [h, swap_cycleType (by simp [Fin.ext_iff])]

private lemma χ3_eq {n : ℕ} (hn : 5 ≤ n) (j : ℕ) {σ : Equiv.Perm (Fin n)} (h : σ.cycleType = {3}) :
    hookChar j σ = χ3 hn j := by
  apply hookChar_eq_of_cycleType_eq
  rw [h, cycle3_cycleType (by simp [distinct3, Fin.ext_iff])]

private lemma χ22_eq {n : ℕ} (hn : 5 ≤ n) (j : ℕ) {σ : Equiv.Perm (Fin n)} (h : σ.cycleType = {2, 2}) :
    hookChar j σ = χ22 hn j := by
  apply hookChar_eq_of_cycleType_eq
  rw [h, pairSwap_cycleType (by simp [distinct4, Fin.ext_iff])]

private lemma χ4_eq {n : ℕ} (hn : 5 ≤ n) (j : ℕ) {σ : Equiv.Perm (Fin n)} (h : σ.cycleType = {4}) :
    hookChar j σ = χ4 hn j := by
  apply hookChar_eq_of_cycleType_eq
  rw [h, cycle4_cycleType (by simp [distinct4, Fin.ext_iff])]

private lemma sum_fixedSet_swap {n : ℕ} {u v : Fin n} (huv : u ≠ v) (f : Fin n → ℤ) :
    ∑ i ∈ fixedSet (Equiv.swap u v), f i = (∑ i : Fin n, f i) - f u - f v := by
  have hfix : fixedSet (Equiv.swap u v) = Finset.univ \ {u, v} := by
    ext i
    simp only [fixedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [← Equiv.Perm.notMem_support, swap_support_eq huv]
    simp
  rw [hfix]
  have hsub : ({u, v} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hadd := Finset.sum_sdiff hsub (f := f)
  rw [Finset.sum_pair huv] at hadd
  linarith

private lemma sum_fixedSet_cycle3 {n : ℕ} {u v w : Fin n} (hd : distinct3 u v w) (f : Fin n → ℤ) :
    ∑ i ∈ fixedSet (cycle3 u v w), f i = (∑ i : Fin n, f i) - f u - f v - f w := by
  have hfix : fixedSet (cycle3 u v w) = Finset.univ \ {u, v, w} := by
    ext i
    simp only [fixedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    rw [← Equiv.Perm.notMem_support, cycle3_support_eq hd]
    simp
  rw [hfix]
  have hsub : ({u, v, w} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hadd := Finset.sum_sdiff hsub (f := f)
  rcases hd with ⟨huv, hvw, hwu⟩
  rw [Finset.sum_insert (by simp [huv, hwu.symm]), Finset.sum_pair hvw] at hadd
  linarith

open Classical in
private lemma hookPoly_coeff_split {n : ℕ} (G : SimpleGraph (Fin n)) (j r : ℕ) (hr : r ≤ 4) :
    (hookPoly G j).coeff (n - r) =
      (hookChar j (1 : Equiv.Perm (Fin n)) *
        (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - r)) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
        hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - r) else 0)) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3),
        hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - r) else 0)) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}),
        hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - r) else 0)) +
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}),
        hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - r) else 0)) := by
  let F : Equiv.Perm (Fin n) → ℤ := fun σ =>
    hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - r) else 0)
  rw [hookPoly_coeff_eq_sum]
  change ∑ σ : Equiv.Perm (Fin n), F σ = _
  let S0 : Finset (Equiv.Perm (Fin n)) := {1}
  let S2 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2)
  let S3 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3)
  let S22 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2})
  let S4 := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4})
  have hzero : ∀ σ : Equiv.Perm (Fin n), σ ∉ S0 ∪ S2 ∪ S3 ∪ S22 ∪ S4 → F σ = 0 := by
    intro σ hσ
    simp only [Finset.mem_union, S0, S2, S3, S22, S4, Finset.mem_singleton, Finset.mem_filter,
      Finset.mem_univ, true_and, not_or] at hσ
    rcases hσ with ⟨⟨⟨⟨hne1, hne2⟩, hne3⟩, hne22⟩, hne4⟩
    have hge2 : 2 ≤ σ.support.card := two_le_card_support_of_ne_one hne1
    have hne4card : σ.support.card ≠ 4 := by
      intro hc4
      rcases perm_support_card_four hc4 with ⟨u, v, w, z, hd, rfl⟩ | ⟨u, v, w, z, hd, rfl⟩
      · exact hne22 (pairSwap_cycleType hd)
      · exact hne4 (cycle4_cycleType hd)
    have hgt4 : 4 < σ.support.card := by omega
    have hlt : (fixedSet σ).card < n - r := by have := card_fixedSet σ; omega
    simp only [F]
    split_ifs
    · rw [linProd_coeff_gt _ _ (n - r) hlt, mul_zero]
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ (S0 ∪ S2 ∪ S3 ∪ S22 ∪ S4)) (fun σ _ h => hzero σ h)]
  have hcard22 : ∀ σ ∈ S22, σ.support.card = 4 := by
    intro σ hσ
    simp only [S22, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [← Equiv.Perm.sum_cycleType, hσ]; decide
  have hcard4 : ∀ σ ∈ S4, σ.support.card = 4 := by
    intro σ hσ
    simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [← Equiv.Perm.sum_cycleType, hσ]; decide
  have hd02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [S0, Finset.mem_singleton] at h1; subst h1
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.support_one,
      Finset.card_empty] at h2
    omega
  have hd02_3 : Disjoint (S0 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    simp only [Finset.mem_union, S0, S2, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h1 with rfl | h1
    · simp only [Equiv.Perm.support_one, Finset.card_empty] at h2; omega
    · omega
  have hd023_22 : Disjoint (S0 ∪ S2 ∪ S3) S22 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    have hc := hcard22 σ h2
    simp only [Finset.mem_union, S0, S2, S3, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h1 with (rfl | h1) | h1
    · simp only [Equiv.Perm.support_one, Finset.card_empty] at hc; omega
    · omega
    · omega
  have hd02322_4 : Disjoint (S0 ∪ S2 ∪ S3 ∪ S22) S4 := by
    rw [Finset.disjoint_left]; intro σ h1 h2
    have hc := hcard4 σ h2
    simp only [S4, Finset.mem_filter, Finset.mem_univ, true_and] at h2
    simp only [Finset.mem_union, S0, S2, S3, S22, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    rcases h1 with ((rfl | h1) | h1) | h1
    · simp at hc
    · omega
    · omega
    · rw [h1] at h2; exact absurd h2 (by decide)
  rw [Finset.sum_union hd02322_4, Finset.sum_union hd023_22, Finset.sum_union hd02_3, Finset.sum_union hd02]
  have hS0 : ∑ σ ∈ S0, F σ = hookChar j (1 : Equiv.Perm (Fin n)) *
      (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - r) := by
    simp only [S0, Finset.sum_singleton, F]
    have hv : validPerm G 1 := fun i hi => absurd rfl hi
    have hfix : fixedSet (1 : Equiv.Perm (Fin n)) = Finset.univ := by ext i; simp [fixedSet]
    simp [hv, hfix]
  rw [hS0]

open Classical in
private lemma hookPoly_coeff_sub_one {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    (hookPoly G j).coeff (n - 1) = - χ0 n j * gS1 G := by
  rw [hookPoly_coeff_split G j 1 (by omega)]
  have h0 : (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - 1) = - gS1 G := by
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    simpa [hc, gS1] using linProd_coeff_sub_one (Finset.univ : Finset (Fin n)) (gDeg G) (by omega)
  have hgt : ∀ σ : Equiv.Perm (Fin n), 2 ≤ σ.support.card →
      (linProd (fixedSet σ) (gDeg G)).coeff (n - 1) = 0 := fun σ hs =>
    linProd_coeff_gt _ _ (n - 1) (by have := card_fixedSet σ; omega)
  have hS2 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hgt σ (by omega)]; simp
  have hS3 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hgt σ (by omega)]; simp
  have hS22 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  have hS4 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  rw [h0, hS2, hS3, hS22, hS4]; unfold χ0; ring

open Classical in
private lemma hookPoly_coeff_sub_two {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    2 * (hookPoly G j).coeff (n - 2) =
      χ0 n j * (gS1 G ^ 2 - gS2 G) + χ2 hn j * gS1 G := by
  rw [hookPoly_coeff_split G j 2 (by omega)]
  have h0 : 2 * (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - 2) =
      gS1 G ^ 2 - gS2 G := by
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    simpa [hc, gS1, gS2] using linProd_coeff_sub_two (Finset.univ : Finset (Fin n)) (gDeg G) (by omega)
  have hgt : ∀ σ : Equiv.Perm (Fin n), 3 ≤ σ.support.card →
      (linProd (fixedSet σ) (gDeg G)).coeff (n - 2) = 0 := fun σ hs =>
    linProd_coeff_gt _ _ (n - 2) (by have := card_fixedSet σ; omega)
  have hS3 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 2) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rw [hgt σ (by omega)]; simp
  have hS22 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 2) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  have hS4 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 2) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  have hS2 : 2 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 2) else 0) =
      χ2 hn j * gS1 G := by
    rw [sum_support_two]
    have hterm : ∀ u v : Fin n,
        (if u ≠ v then hookChar j (Equiv.swap u v) *
          (if validPerm G (Equiv.swap u v) then
            (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 2) else 0) else 0) =
        if G.Adj u v then χ2 hn j else 0 := by
      intro u v
      by_cases huv : u ≠ v
      · have hfixc : (fixedSet (Equiv.swap u v)).card = n - 2 := by
          have := card_fixedSet (Equiv.swap u v); rw [swap_card_support huv] at this; omega
        have hself : (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 2) = 1 :=
          (congrArg (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff hfixc.symm).trans
            (linProd_coeff_self _ _)
        rw [if_pos huv, χ2_eq hn j (swap_cycleType huv), validPerm_swap_iff G huv, hself]
        split_ifs <;> ring
      · have heq : u = v := not_ne_iff.mp huv
        subst heq
        simp
    simp_rw [hterm]
    rw [sum_adj_mul_left G (fun _ => χ2 hn j), ← Finset.mul_sum]
    rfl
  rw [hS3, hS22, hS4]
  unfold χ0
  have h0' := congrArg (hookChar j (1 : Equiv.Perm (Fin n)) * ·) h0
  linarith

open Classical in
private lemma hookPoly_coeff_sub_three {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    6 * (hookPoly G j).coeff (n - 3) =
      - χ0 n j * (gS1 G ^ 3 - 3 * gS1 G * gS2 G + 2 * gS3 G) +
      3 * χ2 hn j * (-(gS1 G ^ 2) + 2 * gS2 G) +
      2 * χ3 hn j * gTord G := by
  rw [hookPoly_coeff_split G j 3 (by omega)]
  have h0 : 6 * (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - 3) =
      -(gS1 G ^ 3 - 3 * gS1 G * gS2 G + 2 * gS3 G) := by
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    simpa [hc, gS1, gS2, gS3] using linProd_coeff_sub_three (Finset.univ : Finset (Fin n)) (gDeg G) (by omega)
  have hgt : ∀ σ : Equiv.Perm (Fin n), 4 ≤ σ.support.card →
      (linProd (fixedSet σ) (gDeg G)).coeff (n - 3) = 0 := fun σ hs =>
    linProd_coeff_gt _ _ (n - 3) (by have := card_fixedSet σ; omega)
  have hS22 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 3) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  have hS4 : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 3) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hc : σ.support.card = 4 := by rw [← Equiv.Perm.sum_cycleType, hσ]; decide
    rw [hgt σ (by omega)]; simp
  have hS2 : 2 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 3) else 0) =
      χ2 hn j * (-(gS1 G ^ 2) + 2 * gS2 G) := by
    rw [sum_support_two]
    have hterm : ∀ u v : Fin n,
        (if u ≠ v then hookChar j (Equiv.swap u v) *
          (if validPerm G (Equiv.swap u v) then
            (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 3) else 0) else 0) =
        χ2 hn j * (-(if G.Adj u v then gS1 G else 0) +
          (if G.Adj u v then gDeg G u else 0) + (if G.Adj u v then gDeg G v else 0)) := by
      intro u v
      by_cases huv : u ≠ v
      · have hfixc : (fixedSet (Equiv.swap u v)).card = n - 2 := by
          have := card_fixedSet (Equiv.swap u v); rw [swap_card_support huv] at this; omega
        have hsub : (fixedSet (Equiv.swap u v)).card - 1 = n - 3 := by omega
        have hc1 : (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 3) =
            -(gS1 G - gDeg G u - gDeg G v) := by
          rw [← hsub, linProd_coeff_sub_one _ _ (by omega), sum_fixedSet_swap huv]
          rfl
        rw [if_pos huv, χ2_eq hn j (swap_cycleType huv), validPerm_swap_iff G huv, hc1]
        split_ifs <;> ring
      · have heq : u = v := not_ne_iff.mp huv
        subst heq
        simp
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have h1 := sum_adj_mul_left G (fun _ => gS1 G)
    have h2 := sum_adj_mul_left G (gDeg G)
    have h3 := sum_adj_mul_right G (gDeg G)
    rw [h1, h2, h3]
    have hs1 : ∑ u : Fin n, gS1 G * gDeg G u = gS1 G ^ 2 := by
      rw [← Finset.mul_sum]; unfold gS1; ring
    have hs2 : ∑ u : Fin n, gDeg G u * gDeg G u = gS2 G := by
      unfold gS2; apply Finset.sum_congr rfl; intro u _; ring
    rw [hs1, hs2]; ring
  have hS3 : 3 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 3) else 0) =
      χ3 hn j * gTord G := by
    rw [sum_support_three]
    have hterm : ∀ u v w : Fin n,
        (if distinct3 u v w then hookChar j (cycle3 u v w) *
          (if validPerm G (cycle3 u v w) then
            (linProd (fixedSet (cycle3 u v w)) (gDeg G)).coeff (n - 3) else 0) else 0) =
        χ3 hn j * (if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℤ) else 0) := by
      intro u v w
      by_cases hd : distinct3 u v w
      · have hfixc : (fixedSet (cycle3 u v w)).card = n - 3 := by
          have := card_fixedSet (cycle3 u v w); rw [cycle3_card_support hd] at this; omega
        have hself : (linProd (fixedSet (cycle3 u v w)) (gDeg G)).coeff (n - 3) = 1 :=
          (congrArg (linProd (fixedSet (cycle3 u v w)) (gDeg G)).coeff hfixc.symm).trans
            (linProd_coeff_self _ _)
        rw [if_pos hd, χ3_eq hn j (cycle3_cycleType hd), validPerm_cycle3_iff G hd, hself]
        split_ifs <;> ring
      · rw [if_neg hd]
        have hnot : ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) := by
          rintro ⟨h1, h2, h3⟩
          exact hd ⟨G.ne_of_adj h1, G.ne_of_adj h2, G.ne_of_adj h3⟩
        simp [hnot]
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  rw [hS22, hS4]
  unfold χ0
  have h0' := congrArg (hookChar j (1 : Equiv.Perm (Fin n)) * ·) h0
  linarith

open Classical in
private lemma sum_distinct4_pairAdj {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z ∧ G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0) =
    gS1 G ^ 2 + 2 * gS1 G - 4 * gS2 G := by
  have hall : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0) = gS1 G ^ 2 := by
    have hsplit : ∀ u v w z : Fin n,
        (if G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0) =
        (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj w z then (1 : ℤ) else 0) := by
      intro u v w z; split_ifs <;> simp_all
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (1 : ℤ) else 0) = gS1 G := by
      unfold gS1; apply Finset.sum_congr rfl; intro u _; exact (gDeg_eq_sum_adj G u).symm
    rw [h1]; ring
  -- Subtract overlapping cases: when G.Adj u v ∧ G.Adj w z, we already have u ≠ v and w ≠ z!
  -- Overlap means (u = w ∧ v = z) ∨ (u = z ∧ v = w) ∨ (u = w ∧ v ≠ z) ∨ (u = z ∧ v ≠ w) ∨ (v = w ∧ u ≠ z) ∨ (v = z ∧ u ≠ w)
  have hdecomp : ∀ u v w z : Fin n,
      (if distinct4 u v w z ∧ G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0) =
      (if G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ u = w ∧ v = z then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ u = z ∧ v = w then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ G.Adj u z ∧ u = w ∧ v ≠ z then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ G.Adj w u ∧ u = z ∧ v ≠ w then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ G.Adj v z ∧ v = w ∧ u ≠ z then (1 : ℤ) else 0)
      - (if G.Adj u v ∧ G.Adj w v ∧ v = z ∧ u ≠ w then (1 : ℤ) else 0) := by
    intro u v w z
    by_cases huv : G.Adj u v
    · have hne_uv : u ≠ v := G.ne_of_adj huv
      by_cases hwz : G.Adj w z
      · have hne_wz : w ≠ z := G.ne_of_adj hwz
        by_cases huw : u = w
        · subst huw
          by_cases hvz : v = z
          · subst hvz; simp [distinct4, huv, hne_uv, hne_uv.symm]
          · simp [distinct4, huv, hwz, hne_uv, hne_uv.symm, hne_wz, hvz]
        · by_cases huz : u = z
          · subst huz
            by_cases hvw : v = w
            · subst hvw; simp [distinct4, huv, hwz, hne_uv, hne_uv.symm]
            · simp [distinct4, huv, hwz, hne_uv, hne_uv.symm, hne_wz, hne_wz.symm, hvw]
          · by_cases hvw : v = w
            · subst hvw
              have hvz : v ≠ z := hne_wz
              simp [distinct4, huv, hwz, hne_uv, huz, hvz]
            · by_cases hvz : v = z
              · subst hvz
                simp [distinct4, huv, hwz, hne_uv, huw, hvw]
              · simp [distinct4, huv, hwz, hne_uv, huw, huz, hvw, hvz, hne_wz]
      · have hn1 : ¬ (G.Adj u v ∧ u = w ∧ v = z) := fun ⟨h, h1, h2⟩ => hwz (h1 ▸ h2 ▸ h)
        have hn2 : ¬ (G.Adj u v ∧ u = z ∧ v = w) := fun ⟨h, h1, h2⟩ => hwz (h1 ▸ h2 ▸ h.symm)
        have hn3 : ¬ (G.Adj u v ∧ G.Adj u z ∧ u = w ∧ v ≠ z) := fun ⟨_, h, h1, _⟩ => hwz (h1 ▸ h)
        have hn4 : ¬ (G.Adj u v ∧ G.Adj w u ∧ u = z ∧ v ≠ w) := fun ⟨_, h, h1, _⟩ => hwz (h1 ▸ h)
        have hn5 : ¬ (G.Adj u v ∧ G.Adj v z ∧ v = w ∧ u ≠ z) := fun ⟨_, h, h1, _⟩ => hwz (h1 ▸ h)
        have hn6 : ¬ (G.Adj u v ∧ G.Adj w v ∧ v = z ∧ u ≠ w) := fun ⟨_, h, h1, _⟩ => hwz (h1 ▸ h)
        simp [hwz, hn1, hn2, hn3, hn4, hn5, hn6]
    · simp [huv]
  simp_rw [hdecomp, Finset.sum_sub_distrib]
  rw [hall]
  have he1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ u = w ∧ v = z then (1 : ℤ) else 0) = gS1 G := by
    have : ∀ u v : Fin n, (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ u = w ∧ v = z then (1 : ℤ) else 0) =
        if G.Adj u v then 1 else 0 := by
      intro u v
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single v]
        · simp
        · intro z _ hzv; simp [Ne.symm hzv]
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro w _ hwu; apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hwu]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp_rw [this]
    unfold gS1; apply Finset.sum_congr rfl; intro u _; exact (gDeg_eq_sum_adj G u).symm
  have he2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ u = z ∧ v = w then (1 : ℤ) else 0) = gS1 G := by
    have : ∀ u v : Fin n, (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ u = z ∧ v = w then (1 : ℤ) else 0) =
        if G.Adj u v then 1 else 0 := by
      intro u v
      rw [Finset.sum_eq_single v]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro z _ hzu; simp [Ne.symm hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
      · intro w _ hwv; apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    simp_rw [this]
    unfold gS1; apply Finset.sum_congr rfl; intro u _; exact (gDeg_eq_sum_adj G u).symm
  have hwedge : ∀ u : Fin n,
      (∑ v : Fin n, ∑ z : Fin n, if G.Adj u v ∧ G.Adj u z ∧ v ≠ z then (1 : ℤ) else 0) =
      gDeg G u ^ 2 - gDeg G u := by
    intro u
    have hsplit : ∀ v z : Fin n,
        (if G.Adj u v ∧ G.Adj u z ∧ v ≠ z then (1 : ℤ) else 0) =
        (if G.Adj u v then (1 : ℤ) else 0) * (if G.Adj u z then (1 : ℤ) else 0) -
        (if G.Adj u v ∧ v = z then (1 : ℤ) else 0) := by
      intro v z
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj u z <;> by_cases hvz : v = z <;>
        simp_all
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← gDeg_eq_sum_adj G u]
    have hdiag : (∑ v : Fin n, ∑ z : Fin n, if G.Adj u v ∧ v = z then (1 : ℤ) else 0) = gDeg G u := by
      have : ∀ v : Fin n, (∑ z : Fin n, if G.Adj u v ∧ v = z then (1 : ℤ) else 0) =
          if G.Adj u v then 1 else 0 := by
        intro v
        rw [Finset.sum_eq_single v]
        · simp
        · intro z _ hzv; simp [Ne.symm hzv]
        · intro h; exact absurd (Finset.mem_univ v) h
      simp_rw [this]
      exact (gDeg_eq_sum_adj G u).symm
    rw [hdiag]; ring
  have hw1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ G.Adj u z ∧ u = w ∧ v ≠ z then (1 : ℤ) else 0) = gS2 G - gS1 G := by
    have : ∀ u v : Fin n,
        (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ G.Adj u z ∧ u = w ∧ v ≠ z then (1 : ℤ) else 0) =
        ∑ z : Fin n, if G.Adj u v ∧ G.Adj u z ∧ v ≠ z then (1 : ℤ) else 0 := by
      intro u v
      rw [Finset.sum_eq_single u]
      · apply Finset.sum_congr rfl; intro z _; simp
      · intro w _ hwu; apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hwu]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp_rw [this, hwedge, Finset.sum_sub_distrib]; rfl
  have hw2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ G.Adj w u ∧ u = z ∧ v ≠ w then (1 : ℤ) else 0) = gS2 G - gS1 G := by
    have : ∀ u v : Fin n,
        (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ G.Adj w u ∧ u = z ∧ v ≠ w then (1 : ℤ) else 0) =
        ∑ w : Fin n, if G.Adj u v ∧ G.Adj u w ∧ v ≠ w then (1 : ℤ) else 0 := by
      intro u v
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_eq_single u]
      · by_cases h : G.Adj w u
        · simp [h, h.symm]
        · have h' : ¬ G.Adj u w := fun huw => h huw.symm
          simp [h, h']
      · intro z _ hzu; simp [Ne.symm hzu]
      · intro h; exact absurd (Finset.mem_univ u) h
    simp_rw [this, hwedge, Finset.sum_sub_distrib]; rfl
  have hw3 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ G.Adj v z ∧ v = w ∧ u ≠ z then (1 : ℤ) else 0) = gS2 G - gS1 G := by
    rw [Finset.sum_comm]
    have : ∀ v u : Fin n,
        (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ G.Adj v z ∧ v = w ∧ u ≠ z then (1 : ℤ) else 0) =
        ∑ z : Fin n, if G.Adj v u ∧ G.Adj v z ∧ u ≠ z then (1 : ℤ) else 0 := by
      intro v u
      rw [Finset.sum_eq_single v]
      · apply Finset.sum_congr rfl; intro z _
        by_cases h : G.Adj u v
        · simp [h, h.symm]
        · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
          simp [h, h']
      · intro w _ hwv; apply Finset.sum_eq_zero; intro z _; simp [Ne.symm hwv]
      · intro h; exact absurd (Finset.mem_univ v) h
    simp_rw [this, hwedge, Finset.sum_sub_distrib]; rfl
  have hw4 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if G.Adj u v ∧ G.Adj w v ∧ v = z ∧ u ≠ w then (1 : ℤ) else 0) = gS2 G - gS1 G := by
    rw [Finset.sum_comm]
    have : ∀ v u : Fin n,
        (∑ w : Fin n, ∑ z : Fin n, if G.Adj u v ∧ G.Adj w v ∧ v = z ∧ u ≠ w then (1 : ℤ) else 0) =
        ∑ w : Fin n, if G.Adj v u ∧ G.Adj v w ∧ u ≠ w then (1 : ℤ) else 0 := by
      intro v u
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_eq_single v]
      · by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj w v
        · simp [h1, h1.symm, h2, h2.symm]
        · have h2' : ¬ G.Adj v w := fun h => h2 h.symm
          simp [h1, h2, h2']
        · have h1' : ¬ G.Adj v u := fun h => h1 h.symm
          simp [h1, h1', h2]
        · have h1' : ¬ G.Adj v u := fun h => h1 h.symm
          simp [h1, h1', h2]
      · intro z _ hzv; simp [Ne.symm hzv]
      · intro h; exact absurd (Finset.mem_univ v) h
    simp_rw [this, hwedge, Finset.sum_sub_distrib]; rfl
  rw [he1, he2, hw1, hw2, hw3, hw4]
  ring

open Classical in
private lemma hookPoly_coeff_sub_four {n : ℕ} (hn : 5 ≤ n) (G : SimpleGraph (Fin n)) (j : ℕ) :
    24 * (hookPoly G j).coeff (n - 4) =
      χ0 n j * (gS1 G ^ 4 - 6 * gS1 G ^ 2 * gS2 G + 8 * gS1 G * gS3 G + 3 * gS2 G ^ 2 - 6 * gS4 G) +
      6 * χ2 hn j * (gS1 G * (gS1 G ^ 2 - gS2 G) - 4 * gS1 G * gS2 G + 4 * gS3 G + 2 * gEDP G) +
      8 * χ3 hn j * (-(gS1 G) * gTord G + 3 * gTDord G) +
      3 * χ22 hn j * (gS1 G ^ 2 + 2 * gS1 G - 4 * gS2 G) +
      6 * χ4 hn j * gQord G := by
  rw [hookPoly_coeff_split G j 4 (by omega)]
  have h0 : 24 * (linProd (Finset.univ : Finset (Fin n)) (gDeg G)).coeff (n - 4) =
      gS1 G ^ 4 - 6 * gS1 G ^ 2 * gS2 G + 8 * gS1 G * gS3 G + 3 * gS2 G ^ 2 - 6 * gS4 G := by
    have hc : (Finset.univ : Finset (Fin n)).card = n := by simp
    simpa [hc, gS1, gS2, gS3, gS4] using
      linProd_coeff_sub_four (Finset.univ : Finset (Fin n)) (gDeg G) (by omega)
  have hS2 : 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0) =
      χ2 hn j * (gS1 G * (gS1 G ^ 2 - gS2 G) - 4 * gS1 G * gS2 G + 4 * gS3 G + 2 * gEDP G) := by
    have h2 := sum_support_two (n := n) (fun σ =>
      2 * (hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0)))
    have hlhs : 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
        hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0) =
        2 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 2),
        2 * (hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0)) := by
      rw [← Finset.mul_sum]; ring
    rw [hlhs, h2]
    have hterm : ∀ u v : Fin n,
        (if u ≠ v then 2 * (hookChar j (Equiv.swap u v) *
          (if validPerm G (Equiv.swap u v) then
            (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 4) else 0)) else 0) =
        χ2 hn j * ((if G.Adj u v then gS1 G ^ 2 - gS2 G else 0)
          - 2 * gS1 G * (if G.Adj u v then gDeg G u else 0)
          - 2 * gS1 G * (if G.Adj u v then gDeg G v else 0)
          + 2 * (if G.Adj u v then gDeg G u ^ 2 else 0)
          + 2 * (if G.Adj u v then gDeg G v ^ 2 else 0)
          + 2 * (if G.Adj u v then gDeg G u * gDeg G v else 0)) := by
      intro u v
      by_cases huv : u ≠ v
      · have hfixc : (fixedSet (Equiv.swap u v)).card = n - 2 := by
          have := card_fixedSet (Equiv.swap u v); rw [swap_card_support huv] at this; omega
        have hsub : (fixedSet (Equiv.swap u v)).card - 2 = n - 4 := by omega
        have hc2 : 2 * (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 4) =
            (gS1 G - gDeg G u - gDeg G v) ^ 2 - (gS2 G - gDeg G u ^ 2 - gDeg G v ^ 2) := by
          rw [← hsub, linProd_coeff_sub_two _ _ (by omega),
            sum_fixedSet_swap huv (gDeg G), sum_fixedSet_swap huv (fun i => gDeg G i ^ 2)]
          rfl
        rw [if_pos huv, χ2_eq hn j (swap_cycleType huv), validPerm_swap_iff G huv]
        by_cases hadj : G.Adj u v
        · simp only [hadj, ↓reduceIte]
          calc 2 * (χ2 hn j * (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 4))
              = χ2 hn j * (2 * (linProd (fixedSet (Equiv.swap u v)) (gDeg G)).coeff (n - 4)) := by ring
            _ = χ2 hn j * ((gS1 G - gDeg G u - gDeg G v) ^ 2 - (gS2 G - gDeg G u ^ 2 - gDeg G v ^ 2)) := by rw [hc2]
            _ = _ := by ring
        · simp [hadj]
      · have heq : u = v := not_ne_iff.mp huv
        subst heq; simp
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_adj_mul_left G (fun _ => gS1 G ^ 2 - gS2 G),
      sum_adj_mul_left G (gDeg G), sum_adj_mul_right G (gDeg G),
      sum_adj_mul_left G (fun i => gDeg G i ^ 2), sum_adj_mul_right G (fun i => gDeg G i ^ 2)]
    have ha : ∑ u : Fin n, (gS1 G ^ 2 - gS2 G) * gDeg G u = (gS1 G ^ 2 - gS2 G) * gS1 G := by
      rw [← Finset.mul_sum]; rfl
    have hb : ∑ u : Fin n, gDeg G u * gDeg G u = gS2 G := by
      unfold gS2; apply Finset.sum_congr rfl; intro u _; ring
    have hc : ∑ u : Fin n, gDeg G u ^ 2 * gDeg G u = gS3 G := by
      unfold gS3; apply Finset.sum_congr rfl; intro u _; ring
    rw [ha, hb, hc]; unfold gEDP; ring
  have hS3 : 3 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.support.card = 3),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0) =
      χ3 hn j * (-(gS1 G) * gTord G + 3 * gTDord G) := by
    rw [sum_support_three]
    have hterm : ∀ u v w : Fin n,
        (if distinct3 u v w then hookChar j (cycle3 u v w) *
          (if validPerm G (cycle3 u v w) then
            (linProd (fixedSet (cycle3 u v w)) (gDeg G)).coeff (n - 4) else 0) else 0) =
        χ3 hn j * (-(gS1 G * (if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then (1 : ℤ) else 0))
          + (if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G u else 0)
          + (if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G v else 0)
          + (if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G w else 0)) := by
      intro u v w
      by_cases hd : distinct3 u v w
      · have hfixc : (fixedSet (cycle3 u v w)).card = n - 3 := by
          have := card_fixedSet (cycle3 u v w); rw [cycle3_card_support hd] at this; omega
        have hsub : (fixedSet (cycle3 u v w)).card - 1 = n - 4 := by omega
        have hc1 : (linProd (fixedSet (cycle3 u v w)) (gDeg G)).coeff (n - 4) =
            -(gS1 G - gDeg G u - gDeg G v - gDeg G w) := by
          rw [← hsub, linProd_coeff_sub_one _ _ (by omega), sum_fixedSet_cycle3 hd]
          rfl
        rw [if_pos hd, χ3_eq hn j (cycle3_cycleType hd), validPerm_cycle3_iff G hd, hc1]
        split_ifs <;> ring
      · rw [if_neg hd]
        have hnot : ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) := by
          rintro ⟨h1, h2, h3⟩
          exact hd ⟨G.ne_of_adj h1, G.ne_of_adj h2, G.ne_of_adj h3⟩
        simp [hnot]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hrot1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G v else 0) = gTDord G := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.sum_congr rfl; intro u _
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj w u <;> simp [h1, h2, h3]
    have hrot2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G w else 0) = gTDord G := by
      trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
        if G.Adj u v ∧ G.Adj v w ∧ G.Adj w u then gDeg G w else 0)
      · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro w _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases h1 : G.Adj u v <;> by_cases h2 : G.Adj v w <;> by_cases h3 : G.Adj w u <;> simp [h1, h2, h3]
    rw [hrot1, hrot2]; unfold gTord gTDord; ring
  have hS22 : 8 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {2, 2}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0) =
      χ22 hn j * (gS1 G ^ 2 + 2 * gS1 G - 4 * gS2 G) := by
    rw [sum_cycleType_two_two]
    have hterm : ∀ u v w z : Fin n,
        (if distinct4 u v w z then hookChar j (pairSwap u v w z) *
          (if validPerm G (pairSwap u v w z) then
            (linProd (fixedSet (pairSwap u v w z)) (gDeg G)).coeff (n - 4) else 0) else 0) =
        χ22 hn j * (if distinct4 u v w z ∧ G.Adj u v ∧ G.Adj w z then (1 : ℤ) else 0) := by
      intro u v w z
      by_cases hd : distinct4 u v w z
      · have hfixc : (fixedSet (pairSwap u v w z)).card = n - 4 := by
          have := card_fixedSet (pairSwap u v w z)
          have hsc : (pairSwap u v w z).support.card = 4 := by
            rw [← Equiv.Perm.sum_cycleType, pairSwap_cycleType hd]; decide
          omega
        have hself : (linProd (fixedSet (pairSwap u v w z)) (gDeg G)).coeff (n - 4) = 1 :=
          (congrArg (linProd (fixedSet (pairSwap u v w z)) (gDeg G)).coeff hfixc.symm).trans
            (linProd_coeff_self _ _)
        rw [if_pos hd, χ22_eq hn j (pairSwap_cycleType hd), validPerm_pairSwap_iff G hd, hself]
        by_cases h1 : G.Adj u v ∧ G.Adj w z
        · simp [hd, h1]
        · simp [h1]
      · simp [hd]
    simp_rw [hterm, ← Finset.mul_sum, sum_distinct4_pairAdj]
  have hS4 : 4 * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.cycleType = {4}),
      hookChar j σ * (if validPerm G σ then (linProd (fixedSet σ) (gDeg G)).coeff (n - 4) else 0) =
      χ4 hn j * gQord G := by
    rw [sum_cycleType_four]
    have hterm : ∀ u v w z : Fin n,
        (if distinct4 u v w z then hookChar j (cycle4 u v w z) *
          (if validPerm G (cycle4 u v w z) then
            (linProd (fixedSet (cycle4 u v w z)) (gDeg G)).coeff (n - 4) else 0) else 0) =
        χ4 hn j * (if u ≠ w ∧ v ≠ z ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u then (1 : ℤ) else 0) := by
      intro u v w z
      by_cases hd : distinct4 u v w z
      · have hfixc : (fixedSet (cycle4 u v w z)).card = n - 4 := by
          have := card_fixedSet (cycle4 u v w z); rw [cycle4_card_support hd] at this; omega
        have hself : (linProd (fixedSet (cycle4 u v w z)) (gDeg G)).coeff (n - 4) = 1 :=
          (congrArg (linProd (fixedSet (cycle4 u v w z)) (gDeg G)).coeff hfixc.symm).trans
            (linProd_coeff_self _ _)
        rw [if_pos hd, χ4_eq hn j (cycle4_cycleType hd), validPerm_cycle4_iff G hd, hself]
        by_cases h1 : G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u
        · simp [hd.2.1, hd.2.2.2.2.1, h1]
        · simp [h1]
      · rw [if_neg hd]
        have hnot : ¬ (u ≠ w ∧ v ≠ z ∧ G.Adj u v ∧ G.Adj v w ∧ G.Adj w z ∧ G.Adj z u) := by
          rintro ⟨huw, hvz, h1, h2, h3, h4⟩
          exact hd ⟨G.ne_of_adj h1, huw, (G.ne_of_adj h4).symm, G.ne_of_adj h2, hvz, G.ne_of_adj h3⟩
        simp [hnot]
    simp_rw [hterm, ← Finset.mul_sum]
    rfl
  unfold χ0
  have h0' := congrArg (hookChar j (1 : Equiv.Perm (Fin n)) * ·) h0
  linarith

/-! ### Section 4: Inclusion-Exclusion from G = Fᶜ to F -/

section Sec4
open Classical

private lemma gDeg_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) (u : Fin n) :
    gDeg Fᶜ u = (n : ℤ) - 1 - gDeg F u := by
  unfold gDeg
  rw [F.degree_compl, Fintype.card_fin]
  have hle : F.degree u ≤ n - 1 := by
    have hsub : F.neighborFinset u ⊆ Finset.univ.erase u := by
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv
      exact Finset.mem_erase.mpr ⟨(F.ne_of_adj hv).symm, Finset.mem_univ v⟩
    calc F.degree u = (F.neighborFinset u).card := rfl
      _ ≤ (Finset.univ.erase u).card := Finset.card_le_card hsub
      _ = n - 1 := by simp
  omega

private lemma gS1_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) :
    gS1 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) - gS1 F := by
  unfold gS1
  simp_rw [gDeg_compl hn F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma gS2_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) :
    gS2 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * gS1 F + gS2 F := by
  unfold gS2
  have hterm : ∀ u : Fin n, gDeg Fᶜ u ^ 2 =
      ((n : ℤ) - 1) ^ 2 - 2 * ((n : ℤ) - 1) * gDeg F u + gDeg F u ^ 2 := by
    intro u; rw [gDeg_compl hn F]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

private lemma gS3_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) :
    gS3 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) ^ 3 - 3 * ((n : ℤ) - 1) ^ 2 * gS1 F +
      3 * ((n : ℤ) - 1) * gS2 F - gS3 F := by
  unfold gS3
  have hterm : ∀ u : Fin n, gDeg Fᶜ u ^ 3 =
      ((n : ℤ) - 1) ^ 3 - 3 * ((n : ℤ) - 1) ^ 2 * gDeg F u +
      3 * ((n : ℤ) - 1) * gDeg F u ^ 2 - gDeg F u ^ 3 := by
    intro u; rw [gDeg_compl hn F]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rfl

private lemma gS4_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) :
    gS4 Fᶜ = (n : ℤ) * ((n : ℤ) - 1) ^ 4 - 4 * ((n : ℤ) - 1) ^ 3 * gS1 F +
      6 * ((n : ℤ) - 1) ^ 2 * gS2 F - 4 * ((n : ℤ) - 1) * gS3 F + gS4 F := by
  unfold gS4
  have hterm : ∀ u : Fin n, gDeg Fᶜ u ^ 4 =
      ((n : ℤ) - 1) ^ 4 - 4 * ((n : ℤ) - 1) ^ 3 * gDeg F u +
      6 * ((n : ℤ) - 1) ^ 2 * gDeg F u ^ 2 - 4 * ((n : ℤ) - 1) * gDeg F u ^ 3 + gDeg F u ^ 4 := by
    intro u; rw [gDeg_compl hn F]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  rfl

open Classical in
private lemma gEDP_compl {n : ℕ} (hn : 1 ≤ n) (F : SimpleGraph (Fin n)) :
    gEDP Fᶜ = gS1 Fᶜ ^ 2 - gS2 Fᶜ - ((n : ℤ) - 1) ^ 2 * gS1 F + 2 * ((n : ℤ) - 1) * gS2 F - gEDP F := by
  have hall : (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
      gS1 Fᶜ ^ 2 - gS2 Fᶜ := by
    have hsplit : ∀ u v : Fin n,
        (if u ≠ v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
        gDeg Fᶜ u * gDeg Fᶜ v - (if u = v then gDeg Fᶜ u * gDeg Fᶜ v else 0) := by
      intro u v; split_ifs <;> simp_all
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hdiag : (∑ u : Fin n, ∑ v : Fin n, if u = v then gDeg Fᶜ u * gDeg Fᶜ v else 0) = gS2 Fᶜ := by
      unfold gS2
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_eq_single u]
      · simp [sq]
      · intro v _ hvu; simp [Ne.symm hvu]
      · intro h; exact absurd (Finset.mem_univ u) h
    rw [hdiag]; unfold gS1; ring
  have hpart : ∀ u v : Fin n,
      (if Fᶜ.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
      (if u ≠ v then gDeg Fᶜ u * gDeg Fᶜ v else 0) -
      (if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [SimpleGraph.compl_adj, huv, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      split_ifs <;> ring
  have hrew : gEDP Fᶜ =
      (∑ u : Fin n, ∑ v : Fin n, if u ≠ v then gDeg Fᶜ u * gDeg Fᶜ v else 0) -
      (∑ u : Fin n, ∑ v : Fin n, if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) := by
    unfold gEDP
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _
    convert hpart u v using 2
  rw [hrew, hall]
  have hFpart : (∑ u : Fin n, ∑ v : Fin n, if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
      ((n : ℤ) - 1) ^ 2 * gS1 F - 2 * ((n : ℤ) - 1) * gS2 F + gEDP F := by
    have hexp : ∀ u v : Fin n,
        (if F.Adj u v then gDeg Fᶜ u * gDeg Fᶜ v else 0) =
        (if F.Adj u v then ((n : ℤ) - 1) ^ 2 else 0) -
        ((n : ℤ) - 1) * (if F.Adj u v then gDeg F u else 0) -
        ((n : ℤ) - 1) * (if F.Adj u v then gDeg F v else 0) +
        (if F.Adj u v then gDeg F u * gDeg F v else 0) := by
      intro u v
      by_cases h : F.Adj u v
      · simp only [h, ↓reduceIte, gDeg_compl hn F]; ring
      · simp [h]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_adj_mul_left F (fun _ => ((n : ℤ) - 1) ^ 2),
      sum_adj_mul_left F (gDeg F), sum_adj_mul_right F (gDeg F)]
    have h1 : ∑ u : Fin n, ((n : ℤ) - 1) ^ 2 * gDeg F u = ((n : ℤ) - 1) ^ 2 * gS1 F := by
      rw [← Finset.mul_sum]; rfl
    have h2 : ∑ u : Fin n, gDeg F u * gDeg F u = gS2 F := by
      unfold gS2; apply Finset.sum_congr rfl; intro u _; ring
    rw [h1, h2]; unfold gEDP; ring
  rw [hFpart]; ring

open Classical in
private noncomputable def aF {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) : ℤ :=
  if F.Adj u v then 1 else 0

private lemma aF_symm {n : ℕ} (F : SimpleGraph (Fin n)) (u v : Fin n) :
    aF F u v = aF F v u := by
  unfold aF
  by_cases h : F.Adj u v
  · simp [h, h.symm]
  · have h' : ¬ F.Adj v u := fun hvu => h hvu.symm
    simp [h, h']

private lemma aF_self {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) : aF F u u = 0 := by
  simp [aF]

private lemma sum_aF_right {n : ℕ} (F : SimpleGraph (Fin n)) (u : Fin n) :
    ∑ v : Fin n, aF F u v = gDeg F u :=
  (gDeg_eq_sum_adj F u).symm

private lemma sum_aF_left {n : ℕ} (F : SimpleGraph (Fin n)) (v : Fin n) :
    ∑ u : Fin n, aF F u v = gDeg F v := by
  simp_rw [aF_symm F _ v]; exact sum_aF_right F v

private lemma sum_ne_two_const {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    (∑ w : Fin n, if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) = (n : ℤ) - 2 := by
  have h : (∑ w : Fin n, if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) =
      ((Finset.univ \ ({u, v} : Finset (Fin n))).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v) = Finset.univ \ ({u, v} : Finset (Fin n)) := by
      ext w; simp
    rw [hfilt]; simp
  rw [h, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.card_pair huv]
  have hge : 2 ≤ n := by
    have : ({u, v} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair huv, Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

private lemma sum_ne_three_const {n : ℕ} (u v w : Fin n) (hd : distinct3 u v w) :
    (∑ z : Fin n, if z ≠ u ∧ z ≠ v ∧ z ≠ w then (1 : ℤ) else 0) = (n : ℤ) - 3 := by
  have h : (∑ z : Fin n, if z ≠ u ∧ z ≠ v ∧ z ≠ w then (1 : ℤ) else 0) =
      ((Finset.univ \ ({u, v, w} : Finset (Fin n))).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z => z ≠ u ∧ z ≠ v ∧ z ≠ w) =
        Finset.univ \ ({u, v, w} : Finset (Fin n)) := by
      ext z; simp
    rw [hfilt]; simp
  rcases hd with ⟨huv, hvw, hwu⟩
  have hc3 : ({u, v, w} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]), Finset.card_pair hvw]
  rw [h, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, hc3]
  have hge : 3 ≤ n := by
    have : ({u, v, w} : Finset (Fin n)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [hc3, Finset.card_univ, Fintype.card_fin] at this
    exact this
  omega

private lemma sum_ne_one_const {n : ℕ} (u : Fin n) :
    (∑ v : Fin n, if v ≠ u then (1 : ℤ) else 0) = (n : ℤ) - 1 := by
  have h : (∑ v : Fin n, if v ≠ u then (1 : ℤ) else 0) =
      ((Finset.univ.erase u).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v => v ≠ u) = Finset.univ.erase u := by
      ext v; simp
    rw [hfilt]; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
  have hge : 1 ≤ n := Nat.pos_of_ne_zero (by intro h0; subst h0; exact Fin.elim0 u)
  omega

private lemma sum_distinct3_const {n : ℕ} (_hn : 3 ≤ n) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then (1 : ℤ) else 0) =
    (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  have hw : ∀ u v : Fin n,
      (∑ w : Fin n, if distinct3 u v w then (1 : ℤ) else 0) =
      if v ≠ u then (n : ℤ) - 2 else 0 := by
    intro u v
    by_cases huv : v ≠ u
    · have h : ∀ w : Fin n, (if distinct3 u v w then (1 : ℤ) else 0) =
          (if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) := by
        intro w
        by_cases hw1 : w ≠ u ∧ w ≠ v
        · simp [distinct3, huv.symm, hw1.1, hw1.2, Ne.symm hw1.2]
        · have : ¬ distinct3 u v w := fun hd => hw1 ⟨hd.2.2, hd.2.1.symm⟩
          simp [hw1, this]
      simp_rw [h]
      rw [if_pos huv, sum_ne_two_const u v huv.symm]
    · have heq : v = u := not_ne_iff.mp huv
      subst heq; simp [distinct3]
  simp_rw [hw]
  have hv : ∀ u : Fin n, (∑ v : Fin n, if v ≠ u then ((n : ℤ) - 2) else 0) =
      ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    intro u
    have h : ∀ v : Fin n, (if v ≠ u then ((n : ℤ) - 2) else 0) =
        (if v ≠ u then (1 : ℤ) else 0) * ((n : ℤ) - 2) := by
      intro v; split_ifs <;> ring
    simp_rw [h, ← Finset.sum_mul, sum_ne_one_const u]
  simp_rw [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma sum_distinct3_aF_uv {n : ℕ} (F : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v else 0) =
    ((n : ℤ) - 2) * gS1 F := by
  have hw : ∀ u v : Fin n,
      (∑ w : Fin n, if distinct3 u v w then aF F u v else 0) =
      ((n : ℤ) - 2) * aF F u v := by
    intro u v
    by_cases huv : u ≠ v
    · have h : ∀ w : Fin n, (if distinct3 u v w then aF F u v else 0) =
          (if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) * aF F u v := by
        intro w
        by_cases hw1 : w ≠ u ∧ w ≠ v
        · simp [distinct3, huv, hw1.1, hw1.2, Ne.symm hw1.2]
        · have : ¬ distinct3 u v w := fun hd => hw1 ⟨hd.2.2, hd.2.1.symm⟩
          simp [hw1, this]
      simp_rw [h, ← Finset.sum_mul, sum_ne_two_const u v huv]
    · have heq : u = v := not_ne_iff.mp huv
      subst heq; simp [distinct3, aF_self]
  simp_rw [hw, ← Finset.mul_sum]
  congr 1
  unfold gS1
  apply Finset.sum_congr rfl; intro u _; exact sum_aF_right F u

private lemma sum_distinct3_aF_uv_vw {n : ℕ} (F : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v * aF F v w else 0) =
    gS2 F - gS1 F := by
  rw [Finset.sum_comm]
  have hv : ∀ v : Fin n,
      (∑ u : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v * aF F v w else 0) =
      gDeg F v ^ 2 - gDeg F v := by
    intro v
    have hsplit : ∀ u w : Fin n,
        (if distinct3 u v w then aF F u v * aF F v w else 0) =
        aF F u v * aF F v w - (if u = w then aF F u v * aF F v w else 0) := by
      intro u w
      by_cases huw : u = w
      · subst huw; simp [distinct3]
      · by_cases huv : u = v
        · subst huv; simp [distinct3, aF_self]
        · by_cases hvw : v = w
          · subst hvw; simp [distinct3, aF_self]
          · simp [distinct3, huv, hvw, Ne.symm huw, huw]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_aF_right F v, sum_aF_left F v]
    have hdiag : (∑ u : Fin n, ∑ w : Fin n, if u = w then aF F u v * aF F v w else 0) = gDeg F v := by
      have : ∀ u : Fin n, (∑ w : Fin n, if u = w then aF F u v * aF F v w else 0) = aF F u v := by
        intro u
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, aF_symm F v u]
          unfold aF; split_ifs <;> ring
        · intro w _ hwu; simp [Ne.symm hwu]
        · intro h; exact absurd (Finset.mem_univ u) h
      simp_rw [this]
      exact sum_aF_left F v
    rw [hdiag]; ring
  simp_rw [hv, Finset.sum_sub_distrib]; rfl

private lemma gTord_compl {n : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin n)) :
    gTord Fᶜ = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) - 3 * ((n : ℤ) - 2) * gS1 F +
      3 * (gS2 F - gS1 F) - gTord F := by
  have hterm : ∀ u v w : Fin n,
      (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then (1 : ℤ) else 0) =
      (if distinct3 u v w then (1 : ℤ) else 0)
      - (if distinct3 u v w then aF F u v else 0)
      - (if distinct3 u v w then aF F v w else 0)
      - (if distinct3 u v w then aF F w u else 0)
      + (if distinct3 u v w then aF F u v * aF F v w else 0)
      + (if distinct3 u v w then aF F v w * aF F w u else 0)
      + (if distinct3 u v w then aF F w u * aF F u v else 0)
      - (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0) := by
    intro u v w
    by_cases hd : distinct3 u v w
    · simp only [if_pos hd]
      rcases hd with ⟨huv, hvw, hwu⟩
      by_cases h1 : F.Adj u v <;> by_cases h2 : F.Adj v w <;> by_cases h3 : F.Adj w u <;>
        simp [SimpleGraph.compl_adj, huv, hvw, hwu, aF, h1, h2, h3]
    · have hn1 : ¬ (Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u) := fun ⟨h1, h2, h3⟩ =>
        hd ⟨Fᶜ.ne_of_adj h1, Fᶜ.ne_of_adj h2, Fᶜ.ne_of_adj h3⟩
      have hn2 : ¬ (F.Adj u v ∧ F.Adj v w ∧ F.Adj w u) := fun ⟨h1, h2, h3⟩ =>
        hd ⟨F.ne_of_adj h1, F.ne_of_adj h2, F.ne_of_adj h3⟩
      simp only [if_neg hd, if_neg hn1, if_neg hn2]; ring
  have hrew : gTord Fᶜ =
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then (1 : ℤ) else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F v w else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F w u else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v * aF F v w else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F v w * aF F w u else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F w u * aF F u v else 0)
      - gTord F := by
    unfold gTord
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    convert hterm u v w using 2
  rw [hrew]
  have h1 := sum_distinct3_const hn
  have h2 := sum_distinct3_aF_uv F
  have h2_vw : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F v w else 0) =
      ((n : ℤ) - 2) * gS1 F := by
    rw [← h2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _
    have : distinct3 u v w ↔ distinct3 v w u := by unfold distinct3; tauto
    simp [this]
  have h2_wu : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F w u else 0) =
      ((n : ℤ) - 2) * gS1 F := by
    rw [← h2]
    trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, if distinct3 u v w then aF F w u else 0)
    · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    have : distinct3 u v w ↔ distinct3 w u v := by unfold distinct3; tauto
    simp [this]
  have h3 := sum_distinct3_aF_uv_vw F
  have h3_vw_wu : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then aF F v w * aF F w u else 0) = gS2 F - gS1 F := by
    rw [← h3, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _
    have : distinct3 u v w ↔ distinct3 v w u := by unfold distinct3; tauto
    simp [this]
  have h3_wu_uv : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then aF F w u * aF F u v else 0) = gS2 F - gS1 F := by
    rw [← h3]
    trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n, if distinct3 u v w then aF F w u * aF F u v else 0)
    · apply Finset.sum_congr rfl; intro u _; exact Finset.sum_comm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    have : distinct3 u v w ↔ distinct3 w u v := by unfold distinct3; tauto
    simp [this]
  rw [h1, h2, h2_vw, h2_wu, h3, h3_vw_wu, h3_wu_uv]
  ring

private lemma gTDord_compl {n : ℕ} (hn : 3 ≤ n) (F : SimpleGraph (Fin n)) :
    gTDord Fᶜ = ((n : ℤ) - 1) * gTord Fᶜ -
      (((n : ℤ) - 1) * ((n : ℤ) - 2) * gS1 F - 2 * ((n : ℤ) - 2) * gS2 F -
        (gS1 F ^ 2 - 2 * gS2 F) + (gS3 F - gS2 F) + 2 * (gEDP F - gS2 F) - gTDord F) := by
  have hsplit : gTDord Fᶜ = ((n : ℤ) - 1) * gTord Fᶜ -
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then gDeg F u else 0 := by
    unfold gTDord gTord
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro v _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro w _
    split_ifs
    · rw [gDeg_compl (by omega) F u]; ring
    · ring
  rw [hsplit]
  congr 1
  have hterm : ∀ u v w : Fin n,
      (if Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u then gDeg F u else 0) =
      (if distinct3 u v w then gDeg F u else 0)
      - (if distinct3 u v w then aF F u v * gDeg F u else 0)
      - (if distinct3 u v w then aF F w u * gDeg F u else 0)
      - (if distinct3 u v w then aF F v w * gDeg F u else 0)
      + (if distinct3 u v w then aF F u v * aF F w u * gDeg F u else 0)
      + (if distinct3 u v w then aF F u v * aF F v w * gDeg F u else 0)
      + (if distinct3 u v w then aF F w u * aF F v w * gDeg F u else 0)
      - (if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then gDeg F u else 0) := by
    intro u v w
    by_cases hd : distinct3 u v w
    · simp only [if_pos hd]
      rcases hd with ⟨huv, hvw, hwu⟩
      by_cases h1 : F.Adj u v <;> by_cases h2 : F.Adj v w <;> by_cases h3 : F.Adj w u <;>
        simp [SimpleGraph.compl_adj, huv, hvw, hwu, aF, h1, h2, h3]
    · have hn1 : ¬ (Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w u) := fun ⟨h1, h2, h3⟩ =>
        hd ⟨Fᶜ.ne_of_adj h1, Fᶜ.ne_of_adj h2, Fᶜ.ne_of_adj h3⟩
      have hn2 : ¬ (F.Adj u v ∧ F.Adj v w ∧ F.Adj w u) := fun ⟨h1, h2, h3⟩ =>
        hd ⟨F.ne_of_adj h1, F.ne_of_adj h2, F.ne_of_adj h3⟩
      simp only [if_neg hd, if_neg hn1, if_neg hn2]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Evaluate each of the 7 terms!
  have t1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then gDeg F u else 0) =
      ((n : ℤ) - 1) * ((n : ℤ) - 2) * gS1 F := by
    have hinner : ∀ u : Fin n,
        (∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then gDeg F u else 0) =
        ((n : ℤ) - 1) * ((n : ℤ) - 2) * gDeg F u := by
      intro u
      have hw : ∀ v : Fin n, (∑ w : Fin n, if distinct3 u v w then gDeg F u else 0) =
          if v ≠ u then ((n : ℤ) - 2) * gDeg F u else 0 := by
        intro v
        by_cases hvu : v ≠ u
        · have : ∀ w : Fin n, (if distinct3 u v w then gDeg F u else 0) =
              (if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) * gDeg F u := by
            intro w; by_cases h : w ≠ u ∧ w ≠ v
            · simp [distinct3, hvu.symm, h.1, h.2, Ne.symm h.2]
            · have : ¬ distinct3 u v w := fun hd => h ⟨hd.2.2, hd.2.1.symm⟩
              simp [h, this]
          simp_rw [this, ← Finset.sum_mul, sum_ne_two_const u v hvu.symm, if_pos hvu]
        · have heq : v = u := not_ne_iff.mp hvu; subst heq; simp [distinct3]
      simp_rw [hw]
      have : ∀ v : Fin n, (if v ≠ u then ((n : ℤ) - 2) * gDeg F u else 0) =
          (if v ≠ u then (1 : ℤ) else 0) * (((n : ℤ) - 2) * gDeg F u) := by
        intro v; split_ifs <;> ring
      simp_rw [this, ← Finset.sum_mul, sum_ne_one_const u]; ring
    simp_rw [hinner, ← Finset.mul_sum]; rfl
  have t2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v * gDeg F u else 0) =
      ((n : ℤ) - 2) * gS2 F := by
    have hw : ∀ u v : Fin n,
        (∑ w : Fin n, if distinct3 u v w then aF F u v * gDeg F u else 0) =
        ((n : ℤ) - 2) * (aF F u v * gDeg F u) := by
      intro u v
      by_cases huv : u ≠ v
      · have : ∀ w : Fin n, (if distinct3 u v w then aF F u v * gDeg F u else 0) =
            (if w ≠ u ∧ w ≠ v then (1 : ℤ) else 0) * (aF F u v * gDeg F u) := by
          intro w; by_cases h : w ≠ u ∧ w ≠ v
          · simp [distinct3, huv, h.1, h.2, Ne.symm h.2]
          · have : ¬ distinct3 u v w := fun hd => h ⟨hd.2.2, hd.2.1.symm⟩
            simp [h, this]
        simp_rw [this, ← Finset.sum_mul, sum_ne_two_const u v huv]
      · have heq : u = v := not_ne_iff.mp huv; subst heq; simp [distinct3, aF_self]
    simp_rw [hw, ← Finset.mul_sum, ← Finset.sum_mul, sum_aF_right]
    congr 1; unfold gS2; apply Finset.sum_congr rfl; intro u _; ring
  have t3 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F w u * gDeg F u else 0) =
      ((n : ℤ) - 2) * gS2 F := by
    rw [← t2]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro v _
    have hd : distinct3 u v w ↔ distinct3 u w v := by unfold distinct3; tauto
    rw [aF_symm F w u]; simp [hd]
  have t4 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F v w * gDeg F u else 0) =
      gS1 F ^ 2 - 2 * gS2 F := by
    rw [Finset.sum_comm]
    trans (∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, if distinct3 u v w then aF F v w * gDeg F u else 0)
    · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
    have hu : ∀ v w : Fin n,
        (∑ u : Fin n, if distinct3 u v w then aF F v w * gDeg F u else 0) =
        aF F v w * (gS1 F - gDeg F v - gDeg F w) := by
      intro v w
      by_cases hvw : v ≠ w
      · have hsplit : ∀ u : Fin n,
            (if distinct3 u v w then aF F v w * gDeg F u else 0) =
            aF F v w * gDeg F u - (if u = v then aF F v w * gDeg F u else 0) -
            (if u = w then aF F v w * gDeg F u else 0) := by
          intro u
          by_cases huv : u = v
          · subst huv; simp [distinct3, hvw]
          · by_cases huw : u = w
            · subst huw; simp [distinct3, huv]
            · simp [distinct3, huv, hvw, Ne.symm huw, huw]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hdv : (∑ u : Fin n, if u = v then aF F v w * gDeg F u else 0) = aF F v w * gDeg F v := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro u _ huv; simp [huv]
          · intro h; exact absurd (Finset.mem_univ v) h
        have hdw : (∑ u : Fin n, if u = w then aF F v w * gDeg F u else 0) = aF F v w * gDeg F w := by
          rw [Finset.sum_eq_single w]
          · simp
          · intro u _ huw; simp [huw]
          · intro h; exact absurd (Finset.mem_univ w) h
        rw [hdv, hdw]; unfold gS1; ring
      · have heq : v = w := not_ne_iff.mp hvw; subst heq; simp [distinct3, aF_self]
    simp_rw [hu]
    have hexp : ∀ v w : Fin n, aF F v w * (gS1 F - gDeg F v - gDeg F w) =
        (if F.Adj v w then gS1 F else 0) - (if F.Adj v w then gDeg F v else 0) -
        (if F.Adj v w then gDeg F w else 0) := by
      intro v w; unfold aF; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib]
    rw [sum_adj_mul_left F (fun _ => gS1 F), sum_adj_mul_left F (gDeg F), sum_adj_mul_right F (gDeg F)]
    have h1 : ∑ v : Fin n, gS1 F * gDeg F v = gS1 F ^ 2 := by rw [← Finset.mul_sum]; unfold gS1; ring
    have h2 : ∑ v : Fin n, gDeg F v * gDeg F v = gS2 F := by
      unfold gS2; apply Finset.sum_congr rfl; intro v _; ring
    rw [h1, h2]; ring
  have t5 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then aF F u v * aF F w u * gDeg F u else 0) = gS3 F - gS2 F := by
    have hinner : ∀ u : Fin n,
        (∑ v : Fin n, ∑ w : Fin n, if distinct3 u v w then aF F u v * aF F w u * gDeg F u else 0) =
        (gDeg F u ^ 2 - gDeg F u) * gDeg F u := by
      intro u
      have hsplit : ∀ v w : Fin n,
          (if distinct3 u v w then aF F u v * aF F w u * gDeg F u else 0) =
          aF F u v * aF F w u * gDeg F u - (if v = w then aF F u v * aF F w u * gDeg F u else 0) := by
        intro v w
        by_cases hvw : v = w
        · subst hvw; simp [distinct3]
        · by_cases huv : u = v
          · subst huv; simp [distinct3, aF_self]
          · by_cases hwu : w = u
            · subst hwu; simp [distinct3, aF_self]
            · simp [distinct3, huv, hvw, hwu]
      simp_rw [hsplit, Finset.sum_sub_distrib]
      have hprod : (∑ v : Fin n, ∑ w : Fin n, aF F u v * aF F w u * gDeg F u) =
          gDeg F u ^ 2 * gDeg F u := by
        have : ∀ v w : Fin n, aF F u v * aF F w u * gDeg F u = aF F u v * (aF F w u * gDeg F u) := by
          intro v w; ring
        simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul, sum_aF_left, sum_aF_right]; ring
      have hdiag : (∑ v : Fin n, ∑ w : Fin n, if v = w then aF F u v * aF F w u * gDeg F u else 0) =
          gDeg F u * gDeg F u := by
        have : ∀ v : Fin n, (∑ w : Fin n, if v = w then aF F u v * aF F w u * gDeg F u else 0) =
            aF F u v * gDeg F u := by
          intro v
          rw [Finset.sum_eq_single v]
          · simp only [↓reduceIte, aF_symm F v u]
            unfold aF; split_ifs <;> ring
          · intro w _ hwv; simp [Ne.symm hwv]
          · intro h; exact absurd (Finset.mem_univ v) h
        simp_rw [this, ← Finset.sum_mul, sum_aF_right]
      rw [hprod, hdiag]; ring
    simp_rw [hinner]
    unfold gS3 gS2
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro u _; ring
  have t6 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then aF F u v * aF F v w * gDeg F u else 0) = gEDP F - gS2 F := by
    have hw : ∀ u v : Fin n,
        (∑ w : Fin n, if distinct3 u v w then aF F u v * aF F v w * gDeg F u else 0) =
        aF F u v * gDeg F u * (gDeg F v - 1) := by
      intro u v
      by_cases hadj : F.Adj u v
      · have huv : u ≠ v := F.ne_of_adj hadj
        have hsplit : ∀ w : Fin n,
            (if distinct3 u v w then aF F u v * aF F v w * gDeg F u else 0) =
            aF F v w * gDeg F u - (if w = u then aF F v w * gDeg F u else 0) := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp [distinct3]
          · by_cases hvw : v = w
            · subst hvw; simp [distinct3, aF_self]
            · simp [distinct3, huv, hvw, hwu, aF, hadj]
        simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_aF_right]
        have hdiag : (∑ w : Fin n, if w = u then aF F v w * gDeg F u else 0) = gDeg F u := by
          rw [Finset.sum_eq_single u]
          · simp [aF, hadj.symm]
          · intro w _ hwu; simp [hwu]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hdiag]; simp only [aF, hadj, ↓reduceIte]; ring
      · have h0 : aF F u v = 0 := by simp [aF, hadj]
        simp [h0]
    simp_rw [hw]
    have hexp : ∀ u v : Fin n, aF F u v * gDeg F u * (gDeg F v - 1) =
        (if F.Adj u v then gDeg F u * gDeg F v else 0) - (if F.Adj u v then gDeg F u else 0) := by
      intro u v; unfold aF; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_sub_distrib, sum_adj_mul_left F (gDeg F)]
    have hs2 : ∑ u : Fin n, gDeg F u * gDeg F u = gS2 F := by
      unfold gS2; apply Finset.sum_congr rfl; intro u _; ring
    rw [hs2]; rfl
  have t7 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if distinct3 u v w then aF F w u * aF F v w * gDeg F u else 0) = gEDP F - gS2 F := by
    rw [← t6]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro v _
    have hd : distinct3 u v w ↔ distinct3 u w v := by unfold distinct3; tauto
    rw [aF_symm F w u, aF_symm F v w]; simp [hd]
  rw [t1, t2, t3, t4, t5, t6, t7]
  unfold gTDord
  ring

private lemma sum_distinct4_const {n : ℕ} (hn : 4 ≤ n) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then (1 : ℤ) else 0) =
    (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) := by
  have hz : ∀ u v w : Fin n,
      (∑ z : Fin n, if distinct4 u v w z then (1 : ℤ) else 0) =
      if distinct3 u v w then (n : ℤ) - 3 else 0 := by
    intro u v w
    by_cases hd : distinct3 u v w
    · have : ∀ z : Fin n, (if distinct4 u v w z then (1 : ℤ) else 0) =
          (if z ≠ u ∧ z ≠ v ∧ z ≠ w then (1 : ℤ) else 0) := by
        intro z; rcases hd with ⟨huv, hvw, hwu⟩
        by_cases h : z ≠ u ∧ z ≠ v ∧ z ≠ w
        · simp [distinct4, huv, hwu.symm, h.1, h.1.symm, hvw, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm]
        · have : ¬ distinct4 u v w z := fun h4 => h ⟨h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.2.2.2.2.2.symm⟩
          simp [h, this]
      simp_rw [this, if_pos hd, sum_ne_three_const u v w hd]
    · have : ∀ z : Fin n, ¬ distinct4 u v w z := fun z h4 => hd ⟨h4.1, h4.2.2.2.1, h4.2.1.symm⟩
      simp [hd, this]
  simp_rw [hz]
  have hmul : ∀ u v w : Fin n, (if distinct3 u v w then ((n : ℤ) - 3) else 0) =
      (if distinct3 u v w then (1 : ℤ) else 0) * ((n : ℤ) - 3) := by
    intro u v w; split_ifs <;> ring
  simp_rw [hmul, ← Finset.sum_mul]
  rw [sum_distinct3_const (show 3 ≤ n by omega)]

private lemma sum_distinct4_aF_uv {n : ℕ} (F : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F u v else 0) =
    ((n : ℤ) - 2) * ((n : ℤ) - 3) * gS1 F := by
  have hz : ∀ u v w : Fin n,
      (∑ z : Fin n, if distinct4 u v w z then aF F u v else 0) =
      (if distinct3 u v w then aF F u v else 0) * ((n : ℤ) - 3) := by
    intro u v w
    by_cases hd : distinct3 u v w
    · have : ∀ z : Fin n, (if distinct4 u v w z then aF F u v else 0) =
          (if z ≠ u ∧ z ≠ v ∧ z ≠ w then (1 : ℤ) else 0) * aF F u v := by
        intro z; rcases hd with ⟨huv, hvw, hwu⟩
        by_cases h : z ≠ u ∧ z ≠ v ∧ z ≠ w
        · simp [distinct4, huv, hwu.symm, h.1, h.1.symm, hvw, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm]
        · have : ¬ distinct4 u v w z := fun h4 => h ⟨h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.2.2.2.2.2.symm⟩
          simp [h, this]
      simp_rw [this, ← Finset.sum_mul, sum_ne_three_const u v w hd, if_pos hd]; ring
    · have : ∀ z : Fin n, ¬ distinct4 u v w z := fun z h4 => hd ⟨h4.1, h4.2.2.2.1, h4.2.1.symm⟩
      simp [hd, this]
  simp_rw [hz, ← Finset.sum_mul, sum_distinct3_aF_uv F]; ring

private lemma sum_distinct4_aF_uv_vw {n : ℕ} (F : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F u v * aF F v w else 0) =
    ((n : ℤ) - 3) * (gS2 F - gS1 F) := by
  have hz : ∀ u v w : Fin n,
      (∑ z : Fin n, if distinct4 u v w z then aF F u v * aF F v w else 0) =
      (if distinct3 u v w then aF F u v * aF F v w else 0) * ((n : ℤ) - 3) := by
    intro u v w
    by_cases hd : distinct3 u v w
    · have : ∀ z : Fin n, (if distinct4 u v w z then aF F u v * aF F v w else 0) =
          (if z ≠ u ∧ z ≠ v ∧ z ≠ w then (1 : ℤ) else 0) * (aF F u v * aF F v w) := by
        intro z; rcases hd with ⟨huv, hvw, hwu⟩
        by_cases h : z ≠ u ∧ z ≠ v ∧ z ≠ w
        · simp [distinct4, huv, hwu.symm, h.1, h.1.symm, hvw, h.2.1, h.2.1.symm, h.2.2, h.2.2.symm]
        · have : ¬ distinct4 u v w z := fun h4 => h ⟨h4.2.2.1.symm, h4.2.2.2.2.1.symm, h4.2.2.2.2.2.symm⟩
          simp [h, this]
      simp_rw [this, ← Finset.sum_mul, sum_ne_three_const u v w hd, if_pos hd]; ring
    · have : ∀ z : Fin n, ¬ distinct4 u v w z := fun z h4 => hd ⟨h4.1, h4.2.2.2.1, h4.2.1.symm⟩
      simp [hd, this]
  simp_rw [hz, ← Finset.sum_mul, sum_distinct3_aF_uv_vw F]; ring

private lemma sum_distinct4_aF_p4 {n : ℕ} (F : SimpleGraph (Fin n)) :
    (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0) =
    gEDP F - 2 * gS2 F + gS1 F - gTord F := by
  -- Reorder sum to v, w, u, z!
  rw [Finset.sum_comm]
  trans (∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0)
  · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
  have hinner : ∀ v w : Fin n,
      (∑ u : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0) =
      (if F.Adj v w then (gDeg F v - 1) * (gDeg F w - 1) else 0) -
      ∑ u : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0 := by
    intro v w
    by_cases hvw : F.Adj v w
    · have hne : v ≠ w := F.ne_of_adj hvw
      have hsplit : ∀ u z : Fin n,
          (if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0) =
          (if u ≠ w then aF F u v else 0) * (if z ≠ v then aF F w z else 0) -
          (if u = z ∧ F.Adj u v ∧ F.Adj w u then (1 : ℤ) else 0) := by
        intro u z
        by_cases huv : F.Adj u v
        · have hne_uv : u ≠ v := F.ne_of_adj huv
          by_cases hwz : F.Adj w z
          · have hne_wz : w ≠ z := F.ne_of_adj hwz
            by_cases huw : u = w
            · subst huw; simp [distinct4, hne_uv, hvw.symm]
            · by_cases hvz : v = z
              · subst hvz; simp [distinct4, hne_wz.symm, hne_uv]
              · by_cases huz : u = z
                · subst huz; simp [distinct4, huw, Ne.symm hvz, aF, huv, hwz]
                · simp [distinct4, hne_uv, huw, huz, hne, hvz, hne_wz, Ne.symm hvz, aF, huv, hvw, hwz]
          · have h0 : aF F w z = 0 := by simp [aF, hwz]
            have hnot : ¬ (u = z ∧ F.Adj u v ∧ F.Adj w u) := fun ⟨h1, _, h2⟩ => hwz (h1 ▸ h2)
            simp [h0, hnot]
        · have h0 : aF F u v = 0 := by simp [aF, huv]
          simp [h0, huv]
      simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hlu : (∑ u : Fin n, if u ≠ w then aF F u v else 0) = gDeg F v - 1 := by
        have h1 : ∀ u : Fin n, (if u ≠ w then aF F u v else 0) =
            aF F u v - (if u = w then aF F u v else 0) := by intro u; split_ifs <;> simp_all
        simp_rw [h1, Finset.sum_sub_distrib, sum_aF_left]
        have h2 : (∑ u : Fin n, if u = w then aF F u v else 0) = 1 := by
          rw [Finset.sum_eq_single w]
          · simp [aF, hvw.symm]
          · intro u _ huw; simp [huw]
          · intro h; exact absurd (Finset.mem_univ w) h
        rw [h2]
      have hrz : (∑ z : Fin n, if z ≠ v then aF F w z else 0) = gDeg F w - 1 := by
        have h1 : ∀ z : Fin n, (if z ≠ v then aF F w z else 0) =
            aF F w z - (if z = v then aF F w z else 0) := by intro z; split_ifs <;> simp_all
        simp_rw [h1, Finset.sum_sub_distrib, sum_aF_right]
        have h2 : (∑ z : Fin n, if z = v then aF F w z else 0) = 1 := by
          rw [Finset.sum_eq_single v]
          · simp [aF, hvw.symm]
          · intro z _ hzv; simp [hzv]
          · intro h; exact absurd (Finset.mem_univ v) h
        rw [h2]
      have htri : (∑ u : Fin n, ∑ z : Fin n, if u = z ∧ F.Adj u v ∧ F.Adj w u then (1 : ℤ) else 0) =
          ∑ u : Fin n, if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_eq_single u]
        · simp [hvw]
        · intro z _ hzu; simp [Ne.symm hzu]
        · intro h; exact absurd (Finset.mem_univ u) h
      rw [hlu, hrz, htri, if_pos hvw]
    · have h0 : aF F v w = 0 := by simp [aF, hvw]
      simp [h0, hvw]
  simp_rw [hinner, Finset.sum_sub_distrib]
  have h1 : (∑ v : Fin n, ∑ w : Fin n, if F.Adj v w then (gDeg F v - 1) * (gDeg F w - 1) else 0) =
      gEDP F - 2 * gS2 F + gS1 F := by
    have hexp : ∀ v w : Fin n,
        (if F.Adj v w then (gDeg F v - 1) * (gDeg F w - 1) else 0) =
        (if F.Adj v w then gDeg F v * gDeg F w else 0) -
        (if F.Adj v w then gDeg F v else 0) - (if F.Adj v w then gDeg F w else 0) +
        (if F.Adj v w then (1 : ℤ) else 0) := by
      intro v w; split_ifs <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_adj_mul_left F (gDeg F), sum_adj_mul_right F (gDeg F), sum_adj_mul_left F (fun _ => 1)]
    have hs1 : ∑ v : Fin n, 1 * gDeg F v = gS1 F := by simp [gS1]
    have hs2 : ∑ v : Fin n, gDeg F v * gDeg F v = gS2 F := by
      unfold gS2; apply Finset.sum_congr rfl; intro v _; ring
    rw [hs1, hs2]; unfold gEDP; ring
  have h2 : (∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n,
      if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0) = gTord F := by
    trans (∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n,
      if F.Adj u v ∧ F.Adj v w ∧ F.Adj w u then (1 : ℤ) else 0)
    · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
    rw [Finset.sum_comm]; rfl
  rw [h1, h2]

private lemma gQord_compl {n : ℕ} (hn : 4 ≤ n) (F : SimpleGraph (Fin n)) :
    gQord Fᶜ = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)
      - 4 * ((n : ℤ) - 2) * ((n : ℤ) - 3) * gS1 F
      + 4 * ((n : ℤ) - 3) * (gS2 F - gS1 F)
      + 2 * (gS1 F ^ 2 + 2 * gS1 F - 4 * gS2 F)
      - 4 * (gEDP F - 2 * gS2 F + gS1 F - gTord F)
      + gQord F := by
  have hrot_sum : ∀ f : Fin n → Fin n → Fin n → Fin n → ℤ,
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        if distinct4 u v w z then f v w z u else 0) =
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        if distinct4 u v w z then f u v w z else 0) := by
    intro f
    rw [Finset.sum_comm]
    trans (∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then f v w z u else 0)
    · apply Finset.sum_congr rfl; intro v _; exact Finset.sum_comm
    trans (∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, ∑ u : Fin n,
      if distinct4 u v w z then f v w z u else 0)
    · apply Finset.sum_congr rfl; intro v _; apply Finset.sum_congr rfl; intro w _; exact Finset.sum_comm
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro z _
    apply Finset.sum_congr rfl; intro u _
    have hd : distinct4 u v w z ↔ distinct4 v w z u := by unfold distinct4; tauto
    simp [hd]
  have hterm : ∀ u v w z : Fin n,
      (if u ≠ w ∧ v ≠ z ∧ Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w z ∧ Fᶜ.Adj z u then (1 : ℤ) else 0) =
      (if distinct4 u v w z then (1 : ℤ) else 0)
      - (if distinct4 u v w z then aF F u v else 0)
      - (if distinct4 u v w z then aF F v w else 0)
      - (if distinct4 u v w z then aF F w z else 0)
      - (if distinct4 u v w z then aF F z u else 0)
      + (if distinct4 u v w z then aF F u v * aF F v w else 0)
      + (if distinct4 u v w z then aF F v w * aF F w z else 0)
      + (if distinct4 u v w z then aF F w z * aF F z u else 0)
      + (if distinct4 u v w z then aF F z u * aF F u v else 0)
      + (if distinct4 u v w z then aF F u v * aF F w z else 0)
      + (if distinct4 u v w z then aF F v w * aF F z u else 0)
      - (if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0)
      - (if distinct4 u v w z then aF F v w * aF F w z * aF F z u else 0)
      - (if distinct4 u v w z then aF F w z * aF F z u * aF F u v else 0)
      - (if distinct4 u v w z then aF F z u * aF F u v * aF F v w else 0)
      + (if u ≠ w ∧ v ≠ z ∧ F.Adj u v ∧ F.Adj v w ∧ F.Adj w z ∧ F.Adj z u then (1 : ℤ) else 0) := by
    intro u v w z
    by_cases hd : distinct4 u v w z
    · simp only [if_pos hd]
      rcases hd with ⟨huv, huw, huz, hvw, hvz, hwz⟩
      by_cases h1 : F.Adj u v <;> by_cases h2 : F.Adj v w <;>
        by_cases h3 : F.Adj w z <;> by_cases h4 : F.Adj z u <;>
        simp [SimpleGraph.compl_adj, huv, huw, huz.symm, hvw, hvz, hwz, aF, h1, h2, h3, h4]
    · have hn1 : ¬ (u ≠ w ∧ v ≠ z ∧ Fᶜ.Adj u v ∧ Fᶜ.Adj v w ∧ Fᶜ.Adj w z ∧ Fᶜ.Adj z u) := by
        rintro ⟨huw, hvz, h1, h2, h3, h4⟩
        exact hd ⟨Fᶜ.ne_of_adj h1, huw, (Fᶜ.ne_of_adj h4).symm, Fᶜ.ne_of_adj h2, hvz, Fᶜ.ne_of_adj h3⟩
      have hn2 : ¬ (u ≠ w ∧ v ≠ z ∧ F.Adj u v ∧ F.Adj v w ∧ F.Adj w z ∧ F.Adj z u) := by
        rintro ⟨huw, hvz, h1, h2, h3, h4⟩
        exact hd ⟨F.ne_of_adj h1, huw, (F.ne_of_adj h4).symm, F.ne_of_adj h2, hvz, F.ne_of_adj h3⟩
      simp only [if_neg hd, if_neg hn1, if_neg hn2]; ring
  have hrew : gQord Fᶜ =
      (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then (1 : ℤ) else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F u v else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F v w else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F w z else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F z u else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F u v * aF F v w else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F v w * aF F w z else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F w z * aF F z u else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F z u * aF F u v else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F u v * aF F w z else 0)
      + (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F v w * aF F z u else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F u v * aF F v w * aF F w z else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F v w * aF F w z * aF F z u else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F w z * aF F z u * aF F u v else 0)
      - (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F z u * aF F u v * aF F v w else 0)
      + gQord F := by
    unfold gQord
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro z _
    convert hterm u v w z using 2
  rw [hrew]
  have s0 := sum_distinct4_const hn
  have s1_a := sum_distinct4_aF_uv F
  have s1_b : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F v w else 0) =
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * gS1 F :=
    (hrot_sum (fun u v _ _ => aF F u v)).trans s1_a
  have s1_c : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F w z else 0) =
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * gS1 F :=
    (hrot_sum (fun _ v w _ => aF F v w)).trans s1_b
  have s1_d : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n, if distinct4 u v w z then aF F z u else 0) =
      ((n : ℤ) - 2) * ((n : ℤ) - 3) * gS1 F :=
    (hrot_sum (fun _ _ w z => aF F w z)).trans s1_c
  have s2_a := sum_distinct4_aF_uv_vw F
  have s2_b : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F v w * aF F w z else 0) = ((n : ℤ) - 3) * (gS2 F - gS1 F) :=
    (hrot_sum (fun u v w _ => aF F u v * aF F v w)).trans s2_a
  have s2_c : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F w z * aF F z u else 0) = ((n : ℤ) - 3) * (gS2 F - gS1 F) :=
    (hrot_sum (fun _ v w z => aF F v w * aF F w z)).trans s2_b
  have s2_d : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F z u * aF F u v else 0) = ((n : ℤ) - 3) * (gS2 F - gS1 F) :=
    (hrot_sum (fun u _ w z => aF F w z * aF F z u)).trans s2_c
  have sm_a : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F u v * aF F w z else 0) = gS1 F ^ 2 + 2 * gS1 F - 4 * gS2 F := by
    rw [← sum_distinct4_pairAdj F]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro w _
    apply Finset.sum_congr rfl; intro z _
    unfold aF
    by_cases hd : distinct4 u v w z <;> by_cases h1 : F.Adj u v <;> by_cases h2 : F.Adj w z <;>
      simp [hd, h1, h2]
  have sm_b : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F v w * aF F z u else 0) = gS1 F ^ 2 + 2 * gS1 F - 4 * gS2 F :=
    (hrot_sum (fun u v w z => aF F u v * aF F w z)).trans sm_a
  have s3_a := sum_distinct4_aF_p4 F
  have s3_b : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F v w * aF F w z * aF F z u else 0) =
      gEDP F - 2 * gS2 F + gS1 F - gTord F :=
    (hrot_sum (fun u v w z => aF F u v * aF F v w * aF F w z)).trans s3_a
  have s3_c : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F w z * aF F z u * aF F u v else 0) =
      gEDP F - 2 * gS2 F + gS1 F - gTord F :=
    (hrot_sum (fun u v w z => aF F v w * aF F w z * aF F z u)).trans s3_b
  have s3_d : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
      if distinct4 u v w z then aF F z u * aF F u v * aF F v w else 0) =
      gEDP F - 2 * gS2 F + gS1 F - gTord F :=
    (hrot_sum (fun u v w z => aF F w z * aF F z u * aF F u v)).trans s3_c
  rw [s0, s1_a, s1_b, s1_c, s1_d, s2_a, s2_b, s2_c, s2_d, sm_a, sm_b, s3_a, s3_b, s3_c, s3_d]
  ring

-- Master equations comparing F₁ᶜ and F₂ᶜ when hookPoly F₁ᶜ j = hookPoly F₂ᶜ j
private lemma compl_invariants_rel {n j : ℕ} (hn : 7 < n) (hj : j ≤ n - 1)
    (F₁ F₂ : SimpleGraph (Fin n)) (hpoly : hookPoly F₁ᶜ j = hookPoly F₂ᶜ j) :
    gS1 F₁ = gS1 F₂ ∧
    gS2 F₁ = gS2 F₂ ∧
    (P1 ((n - 1 : ℤ) - j) j * (gS3 F₁ - gS3 F₂) -
      P3 ((n - 1 : ℤ) - j) j * (gTord F₁ - gTord F₂) = 0) ∧
    (P1 ((n - 1 : ℤ) - j) j *
        ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
          6 * (gS4 F₁ - gS4 F₂)) +
      P2 ((n - 1 : ℤ) - j) j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
      P3 ((n - 1 : ℤ) - j) j *
        ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
          24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
      P4 ((n - 1 : ℤ) - j) j *
        (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂)) = 0) := by
  have hn5 : 5 ≤ n := by omega
  have hBpos : (0 : ℤ) < (Nat.choose (n - 1) j : ℤ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have hBne : (Nat.choose (n - 1) j : ℤ) ≠ 0 := ne_of_gt hBpos
  have hχ0 : χ0 n j = (Nat.choose (n - 1) j : ℤ) := hookChar_one (by omega) j
  -- Step 1: gS1 F₁ = gS1 F₂
  have hc1 := congrArg (fun p => p.coeff (n - 1)) hpoly
  rw [hookPoly_coeff_sub_one hn5 F₁ᶜ j, hookPoly_coeff_sub_one hn5 F₂ᶜ j, hχ0] at hc1
  have hS1c : gS1 F₁ᶜ = gS1 F₂ᶜ := by
    have : (Nat.choose (n - 1) j : ℤ) * (gS1 F₁ᶜ - gS1 F₂ᶜ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hBne
    · linarith
  have hS1 : gS1 F₁ = gS1 F₂ := by
    rw [gS1_compl (by omega) F₁, gS1_compl (by omega) F₂] at hS1c; linarith
  -- Step 2: gS2 F₁ = gS2 F₂
  have hc2 := congrArg (fun p => 2 * p.coeff (n - 2)) hpoly
  rw [hookPoly_coeff_sub_two hn5 F₁ᶜ j, hookPoly_coeff_sub_two hn5 F₂ᶜ j, hχ0, hS1c] at hc2
  have hS2c : gS2 F₁ᶜ = gS2 F₂ᶜ := by
    have : (Nat.choose (n - 1) j : ℤ) * (gS2 F₁ᶜ - gS2 F₂ᶜ) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hBne
    · linarith
  have hS2 : gS2 F₁ = gS2 F₂ := by
    rw [gS2_compl (by omega) F₁, gS2_compl (by omega) F₂, hS1] at hS2c; linarith
  -- Now hookChar multiplied by D = (n-1)(n-2)(n-3)
  set D : ℤ := (n - 1 : ℤ) * (n - 2 : ℤ) * (n - 3 : ℤ)
  have hD0 : D * χ0 n j = (Nat.choose (n - 1) j : ℤ) * P1 ((n - 1 : ℤ) - j) j :=
    hookChar_ct0_mul hn5 Equiv.Perm.cycleType_one
  have hD2 : D * χ2 hn5 j = (Nat.choose (n - 1) j : ℤ) * P2 ((n - 1 : ℤ) - j) j :=
    hookChar_ct2_mul hn5 (swap_cycleType (by simp [Fin.ext_iff]))
  have hD3 : D * χ3 hn5 j = (Nat.choose (n - 1) j : ℤ) * P3 ((n - 1 : ℤ) - j) j :=
    hookChar_ct3_mul hn5 (cycle3_cycleType (by simp [distinct3, Fin.ext_iff]))
  have hD4 : D * χ4 hn5 j = (Nat.choose (n - 1) j : ℤ) * P4 ((n - 1 : ℤ) - j) j :=
    hookChar_ct4_mul hn5 (cycle4_cycleType (by simp [distinct4, Fin.ext_iff]))
  -- Step 3: coeff (n - 3)
  have hc3 := congrArg (fun p => 6 * p.coeff (n - 3)) hpoly
  rw [hookPoly_coeff_sub_three hn5 F₁ᶜ j, hookPoly_coeff_sub_three hn5 F₂ᶜ j, hS1c, hS2c] at hc3
  have hc3_diff : χ0 n j * (gS3 F₁ - gS3 F₂) - χ3 hn5 j * (gTord F₁ - gTord F₂) = 0 := by
    have hS3_1 := gS3_compl (by omega) F₁
    have hS3_2 := gS3_compl (by omega) F₂
    have hT_1 := gTord_compl (by omega) F₁
    have hT_2 := gTord_compl (by omega) F₂
    have hdiff_S3 : gS3 F₁ᶜ - gS3 F₂ᶜ = -(gS3 F₁ - gS3 F₂) := by rw [hS3_1, hS3_2, hS1, hS2]; ring
    have hdiff_T : gTord F₁ᶜ - gTord F₂ᶜ = -(gTord F₁ - gTord F₂) := by rw [hT_1, hT_2, hS1, hS2]; ring
    have hraw : 2 * (χ0 n j * (gS3 F₁ᶜ - gS3 F₂ᶜ) - χ3 hn5 j * (gTord F₁ᶜ - gTord F₂ᶜ)) = 0 := by linarith
    rw [hdiff_S3, hdiff_T] at hraw
    linarith
  have hc3_P : P1 ((n - 1 : ℤ) - j) j * (gS3 F₁ - gS3 F₂) -
      P3 ((n - 1 : ℤ) - j) j * (gTord F₁ - gTord F₂) = 0 := by
    have hmul : (Nat.choose (n - 1) j : ℤ) *
        (P1 ((n - 1 : ℤ) - j) j * (gS3 F₁ - gS3 F₂) -
          P3 ((n - 1 : ℤ) - j) j * (gTord F₁ - gTord F₂)) = 0 := by
      calc (Nat.choose (n - 1) j : ℤ) *
            (P1 ((n - 1 : ℤ) - j) j * (gS3 F₁ - gS3 F₂) -
              P3 ((n - 1 : ℤ) - j) j * (gTord F₁ - gTord F₂))
          = (D * χ0 n j) * (gS3 F₁ - gS3 F₂) - (D * χ3 hn5 j) * (gTord F₁ - gTord F₂) := by
            rw [hD0, hD3]; ring
        _ = D * (χ0 n j * (gS3 F₁ - gS3 F₂) - χ3 hn5 j * (gTord F₁ - gTord F₂)) := by ring
        _ = 0 := by rw [hc3_diff, mul_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hBne
    · exact h0
  -- Step 4: coeff (n - 4)
  have hc4 := congrArg (fun p => 24 * p.coeff (n - 4)) hpoly
  rw [hookPoly_coeff_sub_four hn5 F₁ᶜ j, hookPoly_coeff_sub_four hn5 F₂ᶜ j, hS1c, hS2c] at hc4
  have hS3_d : gS3 F₁ᶜ - gS3 F₂ᶜ = -(gS3 F₁ - gS3 F₂) := by
    rw [gS3_compl (by omega) F₁, gS3_compl (by omega) F₂, hS1, hS2]; ring
  have hS4_d : gS4 F₁ᶜ - gS4 F₂ᶜ = -4 * ((n : ℤ) - 1) * (gS3 F₁ - gS3 F₂) + (gS4 F₁ - gS4 F₂) := by
    rw [gS4_compl (by omega) F₁, gS4_compl (by omega) F₂, hS1, hS2]; ring
  have hEDP_d : gEDP F₁ᶜ - gEDP F₂ᶜ = -(gEDP F₁ - gEDP F₂) := by
    rw [gEDP_compl (by omega) F₁, gEDP_compl (by omega) F₂, hS1c, hS2c, hS1, hS2]; ring
  have hT_d : gTord F₁ᶜ - gTord F₂ᶜ = -(gTord F₁ - gTord F₂) := by
    rw [gTord_compl (by omega) F₁, gTord_compl (by omega) F₂, hS1, hS2]; ring
  have hTD_d : gTDord F₁ᶜ - gTDord F₂ᶜ =
      -((n : ℤ) - 1) * (gTord F₁ - gTord F₂) - (gS3 F₁ - gS3 F₂) - 2 * (gEDP F₁ - gEDP F₂) +
      (gTDord F₁ - gTDord F₂) := by
    rw [gTDord_compl (by omega) F₁, gTDord_compl (by omega) F₂, hS1, hS2]
    have hT_dm := congrArg (((n : ℤ) - 1) * ·) hT_d
    linarith
  have hQ_d : gQord F₁ᶜ - gQord F₂ᶜ =
      -4 * (gEDP F₁ - gEDP F₂) + 4 * (gTord F₁ - gTord F₂) + (gQord F₁ - gQord F₂) := by
    rw [gQord_compl (by omega) F₁, gQord_compl (by omega) F₂, hS1, hS2]; ring
  have hS1c_val : gS1 F₂ᶜ = (n : ℤ) * ((n : ℤ) - 1) - gS1 F₁ := by
    rw [← hS1c, gS1_compl (by omega) F₁]
  have hc4_diff :
      χ0 n j * ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
          6 * (gS4 F₁ - gS4 F₂)) +
      χ2 hn5 j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
      χ3 hn5 j * ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
          24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
      χ4 hn5 j * (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂)) = 0 := by
    have hraw :
        χ0 n j * (8 * gS1 F₂ᶜ * (gS3 F₁ᶜ - gS3 F₂ᶜ) - 6 * (gS4 F₁ᶜ - gS4 F₂ᶜ)) +
        χ2 hn5 j * (24 * (gS3 F₁ᶜ - gS3 F₂ᶜ) + 12 * (gEDP F₁ᶜ - gEDP F₂ᶜ)) +
        χ3 hn5 j * (-8 * gS1 F₂ᶜ * (gTord F₁ᶜ - gTord F₂ᶜ) + 24 * (gTDord F₁ᶜ - gTDord F₂ᶜ)) +
        χ4 hn5 j * (6 * (gQord F₁ᶜ - gQord F₂ᶜ)) = 0 := by linarith
    rw [hS3_d, hS4_d, hEDP_d, hT_d, hTD_d, hQ_d, hS1c_val] at hraw
    linarith
  have hc4_P :
      P1 ((n - 1 : ℤ) - j) j *
        ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
          6 * (gS4 F₁ - gS4 F₂)) +
      P2 ((n - 1 : ℤ) - j) j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
      P3 ((n - 1 : ℤ) - j) j *
        ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
          24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
      P4 ((n - 1 : ℤ) - j) j *
        (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂)) = 0 := by
    have hmul : (Nat.choose (n - 1) j : ℤ) *
        (P1 ((n - 1 : ℤ) - j) j *
          ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
            6 * (gS4 F₁ - gS4 F₂)) +
        P2 ((n - 1 : ℤ) - j) j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
        P3 ((n - 1 : ℤ) - j) j *
          ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
            24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
        P4 ((n - 1 : ℤ) - j) j *
          (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂))) = 0 := by
      have hrw : (Nat.choose (n - 1) j : ℤ) *
          (P1 ((n - 1 : ℤ) - j) j *
            ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
              6 * (gS4 F₁ - gS4 F₂)) +
          P2 ((n - 1 : ℤ) - j) j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
          P3 ((n - 1 : ℤ) - j) j *
            ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
              24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
          P4 ((n - 1 : ℤ) - j) j *
            (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂))) =
          D * (χ0 n j * ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
              6 * (gS4 F₁ - gS4 F₂)) +
          χ2 hn5 j * (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
          χ3 hn5 j * ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
              24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
          χ4 hn5 j * (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂))) := by
        calc _ = (Nat.choose (n - 1) j : ℤ) * P1 ((n - 1 : ℤ) - j) j *
                ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * gS1 F₁) * (gS3 F₁ - gS3 F₂) -
                  6 * (gS4 F₁ - gS4 F₂)) +
              (Nat.choose (n - 1) j : ℤ) * P2 ((n - 1 : ℤ) - j) j *
                (-24 * (gS3 F₁ - gS3 F₂) - 12 * (gEDP F₁ - gEDP F₂)) +
              (Nat.choose (n - 1) j : ℤ) * P3 ((n - 1 : ℤ) - j) j *
                ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * gS1 F₁) * (gTord F₁ - gTord F₂) -
                  24 * (gS3 F₁ - gS3 F₂) - 48 * (gEDP F₁ - gEDP F₂) + 24 * (gTDord F₁ - gTDord F₂)) +
              (Nat.choose (n - 1) j : ℤ) * P4 ((n - 1 : ℤ) - j) j *
                (-24 * (gEDP F₁ - gEDP F₂) + 24 * (gTord F₁ - gTord F₂) + 6 * (gQord F₁ - gQord F₂)) := by ring
          _ = _ := by rw [← hD0, ← hD2, ← hD3, ← hD4]; ring
      rw [hrw, hc4_diff, mul_zero]
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hBne
    · exact h0
  exact ⟨hS1, hS2, hc3_P, hc4_P⟩

end Sec4

/-! ### Section 5a: Finite Canonical Graphs, Transitions & Invariant Tables -/

-- === Finite Core: 46 Canonical Graphs on Fin 10 ===

private def allFinAux : ∀ (k : ℕ) {n : ℕ}, k ≤ n → (Fin n → Bool) → Bool
  | 0, _, _, _ => true
  | k + 1, _, hk, f => f ⟨k, hk⟩ && allFinAux k (Nat.le_of_succ_le hk) f

private def allFin (n : ℕ) (f : Fin n → Bool) : Bool := allFinAux n (Nat.le_refl n) f

private theorem allFinAux_eq_true : ∀ (k : ℕ) {n : ℕ} (hk : k ≤ n) (f : Fin n → Bool),
    allFinAux k hk f = true → ∀ i : Fin n, i.val < k → f i = true
  | 0, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, _, hk, f, h, i, hi => by
    simp only [allFinAux, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact allFinAux_eq_true k (Nat.le_of_succ_le hk) f h.2 i hlt
    · have : i = ⟨k, hk⟩ := Fin.ext heq
      rw [this]; exact h.1

private theorem allFin_eq_true {n : ℕ} {f : Fin n → Bool} (h : allFin n f = true) :
    ∀ i : Fin n, f i = true := fun i => allFinAux_eq_true n (Nat.le_refl n) f h i i.isLt

private structure Perm10 where
  p0 : Fin 10
  p1 : Fin 10
  p2 : Fin 10
  p3 : Fin 10
  p4 : Fin 10
  p5 : Fin 10
  p6 : Fin 10
  p7 : Fin 10
  p8 : Fin 10
  p9 : Fin 10

private def Perm10.apply (p : Perm10) (x : Fin 10) : Fin 10 :=
  match x.val with
  | 0 => p.p0 | 1 => p.p1 | 2 => p.p2 | 3 => p.p3 | 4 => p.p4
  | 5 => p.p5 | 6 => p.p6 | 7 => p.p7 | 8 => p.p8 | _ => p.p9

private def Perm10.id : Perm10 := ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩

private def canonEdgesList (i : Fin 46) : List (Fin 10 × Fin 10) :=
  match i.val with
  | 0 => []
  | 1 => [(0, 1)]
  | 2 => [(0, 1), (2, 3)]
  | 3 => [(0, 1), (0, 2)]
  | 4 => [(0, 1), (2, 3), (4, 5)]
  | 5 => [(0, 1), (2, 3), (2, 4)]
  | 6 => [(0, 1), (0, 2), (1, 2)]
  | 7 => [(0, 1), (0, 2), (0, 3)]
  | 8 => [(0, 1), (0, 2), (1, 3)]
  | 9 => [(0, 1), (2, 3), (4, 5), (6, 7)]
  | 10 => [(0, 1), (2, 3), (4, 5), (4, 6)]
  | 11 => [(0, 1), (2, 3), (2, 4), (3, 4)]
  | 12 => [(0, 1), (2, 3), (2, 4), (2, 5)]
  | 13 => [(0, 1), (2, 3), (2, 4), (3, 5)]
  | 14 => [(0, 1), (0, 2), (3, 4), (3, 5)]
  | 15 => [(0, 1), (0, 2), (0, 3), (1, 2)]
  | 16 => [(0, 1), (0, 2), (1, 3), (2, 3)]
  | 17 => [(0, 1), (0, 2), (0, 3), (0, 4)]
  | 18 => [(0, 1), (0, 2), (0, 3), (1, 4)]
  | 19 => [(0, 1), (0, 2), (1, 3), (2, 4)]
  | 20 => [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9)]
  | 21 => [(0, 1), (2, 3), (4, 5), (6, 7), (6, 8)]
  | 22 => [(0, 1), (2, 3), (4, 5), (4, 6), (5, 6)]
  | 23 => [(0, 1), (2, 3), (4, 5), (4, 6), (4, 7)]
  | 24 => [(0, 1), (2, 3), (4, 5), (4, 6), (5, 7)]
  | 25 => [(0, 1), (2, 3), (2, 4), (5, 6), (5, 7)]
  | 26 => [(0, 1), (2, 3), (2, 4), (2, 5), (3, 4)]
  | 27 => [(0, 1), (2, 3), (2, 4), (3, 5), (4, 5)]
  | 28 => [(0, 1), (2, 3), (2, 4), (2, 5), (2, 6)]
  | 29 => [(0, 1), (2, 3), (2, 4), (2, 5), (3, 6)]
  | 30 => [(0, 1), (2, 3), (2, 4), (3, 5), (4, 6)]
  | 31 => [(0, 1), (0, 2), (3, 4), (3, 5), (4, 5)]
  | 32 => [(0, 1), (0, 2), (3, 4), (3, 5), (3, 6)]
  | 33 => [(0, 1), (0, 2), (3, 4), (3, 5), (4, 6)]
  | 34 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
  | 35 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2)]
  | 36 => [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]
  | 37 => [(0, 1), (0, 2), (0, 3), (1, 2), (3, 4)]
  | 38 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4)]
  | 39 => [(0, 1), (0, 2), (1, 3), (2, 4), (3, 4)]
  | 40 => [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]
  | 41 => [(0, 1), (0, 2), (0, 3), (0, 4), (1, 5)]
  | 42 => [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
  | 43 => [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5)]
  | 44 => [(0, 1), (0, 2), (0, 3), (1, 4), (4, 5)]
  | _ => [(0, 1), (0, 2), (1, 3), (2, 4), (3, 5)]

private def canonVMax (i : Fin 46) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 3
  | 4 => 6
  | 5 => 5
  | 6 => 3
  | 7 => 4
  | 8 => 4
  | 9 => 8
  | 10 => 7
  | 11 => 5
  | 12 => 6
  | 13 => 6
  | 14 => 6
  | 15 => 4
  | 16 => 4
  | 17 => 5
  | 18 => 5
  | 19 => 5
  | 20 => 10
  | 21 => 9
  | 22 => 7
  | 23 => 8
  | 24 => 8
  | 25 => 8
  | 26 => 6
  | 27 => 6
  | 28 => 7
  | 29 => 7
  | 30 => 7
  | 31 => 6
  | 32 => 7
  | 33 => 7
  | 34 => 4
  | 35 => 5
  | 36 => 5
  | 37 => 5
  | 38 => 5
  | 39 => 5
  | 40 => 6
  | 41 => 6
  | 42 => 6
  | 43 => 6
  | 44 => 6
  | _ => 6

private def canonEdgeCount (i : Fin 46) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | 7 => 3
  | 8 => 3
  | 9 => 4
  | 10 => 4
  | 11 => 4
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 4
  | 16 => 4
  | 17 => 4
  | 18 => 4
  | 19 => 4
  | 20 => 5
  | 21 => 5
  | 22 => 5
  | 23 => 5
  | 24 => 5
  | 25 => 5
  | 26 => 5
  | 27 => 5
  | 28 => 5
  | 29 => 5
  | 30 => 5
  | 31 => 5
  | 32 => 5
  | 33 => 5
  | 34 => 5
  | 35 => 5
  | 36 => 5
  | 37 => 5
  | 38 => 5
  | 39 => 5
  | 40 => 5
  | 41 => 5
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | _ => 5

private def canonAdj (i : Fin 46) (x y : Fin 10) : Bool :=
  (canonEdgesList i).any (fun e => (e.1 == x && e.2 == y) || (e.1 == y && e.2 == x))

private def trans_0 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 1 => (⟨1, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_1 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨3, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨3, by decide⟩, ⟨1, 0, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨2, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_2 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨8, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨8, by decide⟩, ⟨0, 2, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨5, by decide⟩, ⟨2, 3, 0, 1, 4, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨8, by decide⟩, ⟨2, 0, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨8, by decide⟩, ⟨2, 0, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨5, by decide⟩, ⟨3, 2, 0, 1, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨5, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨5, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨4, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_3 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨7, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨6, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨8, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨8, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨5, by decide⟩, ⟨2, 3, 4, 0, 1, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_4 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨13, by decide⟩, ⟨2, 4, 3, 5, 0, 1, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨13, by decide⟩, ⟨2, 4, 5, 3, 0, 1, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨13, by decide⟩, ⟨2, 4, 0, 1, 3, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨13, by decide⟩, ⟨2, 4, 0, 1, 5, 3, 6, 7, 8, 9⟩)
  | 0, 6 => (⟨10, by decide⟩, ⟨4, 5, 0, 1, 2, 3, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨13, by decide⟩, ⟨4, 2, 3, 5, 0, 1, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨13, by decide⟩, ⟨4, 2, 5, 3, 0, 1, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨13, by decide⟩, ⟨4, 2, 0, 1, 3, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨13, by decide⟩, ⟨4, 2, 0, 1, 5, 3, 6, 7, 8, 9⟩)
  | 1, 6 => (⟨10, by decide⟩, ⟨5, 4, 0, 1, 2, 3, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨13, by decide⟩, ⟨0, 1, 2, 4, 3, 5, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨13, by decide⟩, ⟨0, 1, 2, 4, 5, 3, 6, 7, 8, 9⟩)
  | 2, 6 => (⟨10, by decide⟩, ⟨0, 1, 4, 5, 2, 3, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨13, by decide⟩, ⟨0, 1, 4, 2, 3, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨13, by decide⟩, ⟨0, 1, 4, 2, 5, 3, 6, 7, 8, 9⟩)
  | 3, 6 => (⟨10, by decide⟩, ⟨0, 1, 5, 4, 2, 3, 6, 7, 8, 9⟩)
  | 4, 6 => (⟨10, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨10, by decide⟩, ⟨0, 1, 2, 3, 5, 4, 6, 7, 8, 9⟩)
  | 6, 7 => (⟨9, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_5 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨18, by decide⟩, ⟨1, 4, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨19, by decide⟩, ⟨1, 3, 2, 0, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨19, by decide⟩, ⟨1, 3, 2, 4, 0, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨14, by decide⟩, ⟨0, 1, 3, 4, 5, 2, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨18, by decide⟩, ⟨4, 1, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨19, by decide⟩, ⟨3, 1, 2, 0, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨19, by decide⟩, ⟨3, 1, 2, 4, 0, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨14, by decide⟩, ⟨1, 0, 3, 4, 5, 2, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨12, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨11, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨13, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨13, by decide⟩, ⟨0, 1, 2, 4, 3, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨10, by decide⟩, ⟨0, 1, 4, 5, 6, 2, 3, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_6 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨15, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨15, by decide⟩, ⟨1, 0, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨15, by decide⟩, ⟨1, 2, 0, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨11, by decide⟩, ⟨2, 3, 4, 0, 1, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_7 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 4 => (⟨17, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨15, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨15, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨18, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨15, by decide⟩, ⟨0, 3, 1, 2, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨18, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨18, by decide⟩, ⟨0, 2, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨12, by decide⟩, ⟨2, 3, 4, 5, 0, 1, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_8 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨15, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨18, by decide⟩, ⟨0, 1, 2, 4, 3, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨15, by decide⟩, ⟨1, 0, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨18, by decide⟩, ⟨1, 0, 4, 2, 3, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨16, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨19, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨19, by decide⟩, ⟨1, 0, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨13, by decide⟩, ⟨2, 3, 4, 5, 0, 1, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_9 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨24, by decide⟩, ⟨4, 6, 5, 7, 0, 1, 2, 3, 8, 9⟩)
  | 0, 3 => (⟨24, by decide⟩, ⟨4, 6, 7, 5, 0, 1, 2, 3, 8, 9⟩)
  | 0, 4 => (⟨24, by decide⟩, ⟨4, 6, 0, 1, 5, 7, 2, 3, 8, 9⟩)
  | 0, 5 => (⟨24, by decide⟩, ⟨4, 6, 0, 1, 7, 5, 2, 3, 8, 9⟩)
  | 0, 6 => (⟨24, by decide⟩, ⟨4, 6, 0, 1, 2, 3, 5, 7, 8, 9⟩)
  | 0, 7 => (⟨24, by decide⟩, ⟨4, 6, 0, 1, 2, 3, 7, 5, 8, 9⟩)
  | 0, 8 => (⟨21, by decide⟩, ⟨6, 7, 0, 1, 2, 3, 4, 5, 8, 9⟩)
  | 1, 2 => (⟨24, by decide⟩, ⟨6, 4, 5, 7, 0, 1, 2, 3, 8, 9⟩)
  | 1, 3 => (⟨24, by decide⟩, ⟨6, 4, 7, 5, 0, 1, 2, 3, 8, 9⟩)
  | 1, 4 => (⟨24, by decide⟩, ⟨6, 4, 0, 1, 5, 7, 2, 3, 8, 9⟩)
  | 1, 5 => (⟨24, by decide⟩, ⟨6, 4, 0, 1, 7, 5, 2, 3, 8, 9⟩)
  | 1, 6 => (⟨24, by decide⟩, ⟨6, 4, 0, 1, 2, 3, 5, 7, 8, 9⟩)
  | 1, 7 => (⟨24, by decide⟩, ⟨6, 4, 0, 1, 2, 3, 7, 5, 8, 9⟩)
  | 1, 8 => (⟨21, by decide⟩, ⟨7, 6, 0, 1, 2, 3, 4, 5, 8, 9⟩)
  | 2, 4 => (⟨24, by decide⟩, ⟨0, 1, 4, 6, 5, 7, 2, 3, 8, 9⟩)
  | 2, 5 => (⟨24, by decide⟩, ⟨0, 1, 4, 6, 7, 5, 2, 3, 8, 9⟩)
  | 2, 6 => (⟨24, by decide⟩, ⟨0, 1, 4, 6, 2, 3, 5, 7, 8, 9⟩)
  | 2, 7 => (⟨24, by decide⟩, ⟨0, 1, 4, 6, 2, 3, 7, 5, 8, 9⟩)
  | 2, 8 => (⟨21, by decide⟩, ⟨0, 1, 6, 7, 2, 3, 4, 5, 8, 9⟩)
  | 3, 4 => (⟨24, by decide⟩, ⟨0, 1, 6, 4, 5, 7, 2, 3, 8, 9⟩)
  | 3, 5 => (⟨24, by decide⟩, ⟨0, 1, 6, 4, 7, 5, 2, 3, 8, 9⟩)
  | 3, 6 => (⟨24, by decide⟩, ⟨0, 1, 6, 4, 2, 3, 5, 7, 8, 9⟩)
  | 3, 7 => (⟨24, by decide⟩, ⟨0, 1, 6, 4, 2, 3, 7, 5, 8, 9⟩)
  | 3, 8 => (⟨21, by decide⟩, ⟨0, 1, 7, 6, 2, 3, 4, 5, 8, 9⟩)
  | 4, 6 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 4, 6, 5, 7, 8, 9⟩)
  | 4, 7 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 4, 6, 7, 5, 8, 9⟩)
  | 4, 8 => (⟨21, by decide⟩, ⟨0, 1, 2, 3, 6, 7, 4, 5, 8, 9⟩)
  | 5, 6 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 6, 4, 5, 7, 8, 9⟩)
  | 5, 7 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 6, 4, 7, 5, 8, 9⟩)
  | 5, 8 => (⟨21, by decide⟩, ⟨0, 1, 2, 3, 7, 6, 4, 5, 8, 9⟩)
  | 6, 8 => (⟨21, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 7, 8 => (⟨21, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 7, 6, 8, 9⟩)
  | 8, 9 => (⟨20, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_10 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨33, by decide⟩, ⟨3, 5, 4, 6, 0, 1, 2, 7, 8, 9⟩)
  | 0, 3 => (⟨33, by decide⟩, ⟨3, 5, 6, 4, 0, 1, 2, 7, 8, 9⟩)
  | 0, 4 => (⟨29, by decide⟩, ⟨3, 6, 0, 1, 2, 4, 5, 7, 8, 9⟩)
  | 0, 5 => (⟨30, by decide⟩, ⟨3, 5, 0, 1, 4, 2, 6, 7, 8, 9⟩)
  | 0, 6 => (⟨30, by decide⟩, ⟨3, 5, 0, 1, 4, 6, 2, 7, 8, 9⟩)
  | 0, 7 => (⟨25, by decide⟩, ⟨2, 3, 0, 1, 5, 6, 7, 4, 8, 9⟩)
  | 1, 2 => (⟨33, by decide⟩, ⟨5, 3, 4, 6, 0, 1, 2, 7, 8, 9⟩)
  | 1, 3 => (⟨33, by decide⟩, ⟨5, 3, 6, 4, 0, 1, 2, 7, 8, 9⟩)
  | 1, 4 => (⟨29, by decide⟩, ⟨6, 3, 0, 1, 2, 4, 5, 7, 8, 9⟩)
  | 1, 5 => (⟨30, by decide⟩, ⟨5, 3, 0, 1, 4, 2, 6, 7, 8, 9⟩)
  | 1, 6 => (⟨30, by decide⟩, ⟨5, 3, 0, 1, 4, 6, 2, 7, 8, 9⟩)
  | 1, 7 => (⟨25, by decide⟩, ⟨3, 2, 0, 1, 5, 6, 7, 4, 8, 9⟩)
  | 2, 4 => (⟨29, by decide⟩, ⟨0, 1, 3, 6, 2, 4, 5, 7, 8, 9⟩)
  | 2, 5 => (⟨30, by decide⟩, ⟨0, 1, 3, 5, 4, 2, 6, 7, 8, 9⟩)
  | 2, 6 => (⟨30, by decide⟩, ⟨0, 1, 3, 5, 4, 6, 2, 7, 8, 9⟩)
  | 2, 7 => (⟨25, by decide⟩, ⟨0, 1, 2, 3, 5, 6, 7, 4, 8, 9⟩)
  | 3, 4 => (⟨29, by decide⟩, ⟨0, 1, 6, 3, 2, 4, 5, 7, 8, 9⟩)
  | 3, 5 => (⟨30, by decide⟩, ⟨0, 1, 5, 3, 4, 2, 6, 7, 8, 9⟩)
  | 3, 6 => (⟨30, by decide⟩, ⟨0, 1, 5, 3, 4, 6, 2, 7, 8, 9⟩)
  | 3, 7 => (⟨25, by decide⟩, ⟨0, 1, 3, 2, 5, 6, 7, 4, 8, 9⟩)
  | 4, 7 => (⟨23, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨22, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 7 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 6, 7 => (⟨24, by decide⟩, ⟨0, 1, 2, 3, 4, 6, 5, 7, 8, 9⟩)
  | 7, 8 => (⟨21, by decide⟩, ⟨0, 1, 2, 3, 6, 7, 8, 4, 5, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_11 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨37, by decide⟩, ⟨3, 4, 0, 1, 2, 5, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨37, by decide⟩, ⟨3, 4, 1, 0, 2, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨37, by decide⟩, ⟨3, 4, 1, 2, 0, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨31, by decide⟩, ⟨0, 1, 3, 4, 5, 2, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨37, by decide⟩, ⟨4, 3, 0, 1, 2, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨37, by decide⟩, ⟨4, 3, 1, 0, 2, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨37, by decide⟩, ⟨4, 3, 1, 2, 0, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨31, by decide⟩, ⟨1, 0, 3, 4, 5, 2, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨26, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨26, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨26, by decide⟩, ⟨0, 1, 3, 4, 2, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨22, by decide⟩, ⟨0, 1, 4, 5, 6, 2, 3, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_12 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨41, by decide⟩, ⟨1, 5, 0, 2, 3, 4, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨44, by decide⟩, ⟨4, 5, 0, 1, 2, 3, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨44, by decide⟩, ⟨4, 5, 0, 2, 1, 3, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨44, by decide⟩, ⟨4, 5, 0, 2, 3, 1, 6, 7, 8, 9⟩)
  | 0, 6 => (⟨32, by decide⟩, ⟨0, 1, 3, 4, 5, 6, 2, 7, 8, 9⟩)
  | 1, 2 => (⟨41, by decide⟩, ⟨5, 1, 0, 2, 3, 4, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨44, by decide⟩, ⟨5, 4, 0, 1, 2, 3, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨44, by decide⟩, ⟨5, 4, 0, 2, 1, 3, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨44, by decide⟩, ⟨5, 4, 0, 2, 3, 1, 6, 7, 8, 9⟩)
  | 1, 6 => (⟨32, by decide⟩, ⟨1, 0, 3, 4, 5, 6, 2, 7, 8, 9⟩)
  | 2, 6 => (⟨28, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨26, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨26, by decide⟩, ⟨0, 1, 2, 3, 5, 4, 6, 7, 8, 9⟩)
  | 3, 6 => (⟨29, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨26, by decide⟩, ⟨0, 1, 2, 5, 3, 4, 6, 7, 8, 9⟩)
  | 4, 6 => (⟨29, by decide⟩, ⟨0, 1, 2, 4, 3, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨29, by decide⟩, ⟨0, 1, 2, 4, 5, 3, 6, 7, 8, 9⟩)
  | 6, 7 => (⟨23, by decide⟩, ⟨0, 1, 4, 5, 6, 7, 2, 3, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_13 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 2 => (⟨43, by decide⟩, ⟨1, 4, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 0, 3 => (⟨43, by decide⟩, ⟨1, 4, 2, 0, 5, 3, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨45, by decide⟩, ⟨2, 4, 1, 3, 0, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨45, by decide⟩, ⟨2, 4, 3, 1, 5, 0, 6, 7, 8, 9⟩)
  | 0, 6 => (⟨33, by decide⟩, ⟨0, 1, 3, 4, 5, 6, 2, 7, 8, 9⟩)
  | 1, 2 => (⟨43, by decide⟩, ⟨4, 1, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨43, by decide⟩, ⟨4, 1, 2, 0, 5, 3, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨45, by decide⟩, ⟨4, 2, 1, 3, 0, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨45, by decide⟩, ⟨4, 2, 3, 1, 5, 0, 6, 7, 8, 9⟩)
  | 1, 6 => (⟨33, by decide⟩, ⟨1, 0, 3, 4, 5, 6, 2, 7, 8, 9⟩)
  | 2, 5 => (⟨26, by decide⟩, ⟨0, 1, 2, 3, 5, 4, 6, 7, 8, 9⟩)
  | 2, 6 => (⟨29, by decide⟩, ⟨0, 1, 2, 3, 4, 6, 5, 7, 8, 9⟩)
  | 3, 4 => (⟨26, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 3, 6 => (⟨29, by decide⟩, ⟨0, 1, 3, 2, 6, 4, 5, 7, 8, 9⟩)
  | 4, 5 => (⟨27, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 6 => (⟨30, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨30, by decide⟩, ⟨0, 1, 3, 2, 5, 4, 6, 7, 8, 9⟩)
  | 6, 7 => (⟨24, by decide⟩, ⟨0, 1, 4, 5, 6, 7, 2, 3, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_14 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨42, by decide⟩, ⟨0, 2, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨44, by decide⟩, ⟨0, 2, 3, 4, 1, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨44, by decide⟩, ⟨0, 2, 3, 4, 5, 1, 6, 7, 8, 9⟩)
  | 0, 6 => (⟨32, by decide⟩, ⟨3, 4, 5, 0, 1, 2, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨31, by decide⟩, ⟨3, 4, 5, 0, 1, 2, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨44, by decide⟩, ⟨4, 1, 5, 0, 2, 3, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨45, by decide⟩, ⟨2, 0, 4, 3, 1, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨45, by decide⟩, ⟨2, 0, 4, 3, 5, 1, 6, 7, 8, 9⟩)
  | 1, 6 => (⟨33, by decide⟩, ⟨3, 4, 5, 0, 1, 2, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨44, by decide⟩, ⟨4, 5, 1, 0, 2, 3, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨45, by decide⟩, ⟨2, 4, 0, 3, 1, 5, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨45, by decide⟩, ⟨2, 4, 0, 3, 5, 1, 6, 7, 8, 9⟩)
  | 2, 6 => (⟨33, by decide⟩, ⟨3, 5, 4, 0, 1, 2, 6, 7, 8, 9⟩)
  | 3, 6 => (⟨32, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨31, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 6 => (⟨33, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨33, by decide⟩, ⟨0, 1, 2, 3, 5, 4, 6, 7, 8, 9⟩)
  | 6, 7 => (⟨25, by decide⟩, ⟨2, 3, 4, 5, 6, 7, 0, 1, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_15 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 4 => (⟨35, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨34, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨36, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨34, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨36, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨37, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨26, by decide⟩, ⟨2, 3, 4, 5, 0, 1, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_16 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨34, by decide⟩, ⟨0, 2, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨38, by decide⟩, ⟨0, 1, 2, 4, 3, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨34, by decide⟩, ⟨2, 0, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨38, by decide⟩, ⟨1, 0, 4, 2, 3, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨38, by decide⟩, ⟨1, 4, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨38, by decide⟩, ⟨4, 1, 2, 0, 3, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨27, by decide⟩, ⟨2, 3, 4, 5, 0, 1, 6, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_17 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 5 => (⟨40, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨35, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨35, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨35, by decide⟩, ⟨0, 1, 3, 4, 2, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨41, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨35, by decide⟩, ⟨0, 3, 1, 2, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨35, by decide⟩, ⟨0, 3, 1, 4, 2, 5, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨41, by decide⟩, ⟨0, 2, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨35, by decide⟩, ⟨0, 3, 4, 1, 2, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨41, by decide⟩, ⟨0, 2, 3, 1, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨41, by decide⟩, ⟨0, 2, 3, 4, 1, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨28, by decide⟩, ⟨2, 3, 4, 5, 6, 0, 1, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_18 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 4 => (⟨35, by decide⟩, ⟨0, 1, 3, 4, 2, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨41, by decide⟩, ⟨0, 1, 2, 3, 5, 4, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨36, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 3 => (⟨36, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨42, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨37, by decide⟩, ⟨0, 3, 1, 2, 4, 5, 6, 7, 8, 9⟩)
  | 2, 4 => (⟨38, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨43, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨38, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨43, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨44, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨29, by decide⟩, ⟨2, 3, 4, 5, 6, 0, 1, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def trans_19 (a b : Fin 10) : Fin 46 × Perm10 :=
  match a.val, b.val with
  | 0, 3 => (⟨37, by decide⟩, ⟨0, 1, 3, 2, 4, 5, 6, 7, 8, 9⟩)
  | 0, 4 => (⟨37, by decide⟩, ⟨0, 3, 1, 4, 2, 5, 6, 7, 8, 9⟩)
  | 0, 5 => (⟨43, by decide⟩, ⟨0, 1, 2, 4, 5, 3, 6, 7, 8, 9⟩)
  | 1, 2 => (⟨36, by decide⟩, ⟨2, 0, 1, 3, 4, 5, 6, 7, 8, 9⟩)
  | 1, 4 => (⟨38, by decide⟩, ⟨1, 0, 4, 3, 2, 5, 6, 7, 8, 9⟩)
  | 1, 5 => (⟨44, by decide⟩, ⟨1, 0, 4, 2, 5, 3, 6, 7, 8, 9⟩)
  | 2, 3 => (⟨38, by decide⟩, ⟨1, 4, 0, 2, 3, 5, 6, 7, 8, 9⟩)
  | 2, 5 => (⟨44, by decide⟩, ⟨1, 4, 0, 5, 2, 3, 6, 7, 8, 9⟩)
  | 3, 4 => (⟨39, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 3, 5 => (⟨45, by decide⟩, ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9⟩)
  | 4, 5 => (⟨45, by decide⟩, ⟨0, 2, 1, 4, 3, 5, 6, 7, 8, 9⟩)
  | 5, 6 => (⟨30, by decide⟩, ⟨2, 3, 4, 5, 6, 0, 1, 7, 8, 9⟩)
  | _, _ => (⟨0, by decide⟩, Perm10.id)

private def transTable (i : Fin 20) (a b : Fin 10) : Fin 46 × Perm10 :=
  match i.val with
  | 0 => trans_0 a b
  | 1 => trans_1 a b
  | 2 => trans_2 a b
  | 3 => trans_3 a b
  | 4 => trans_4 a b
  | 5 => trans_5 a b
  | 6 => trans_6 a b
  | 7 => trans_7 a b
  | 8 => trans_8 a b
  | 9 => trans_9 a b
  | 10 => trans_10 a b
  | 11 => trans_11 a b
  | 12 => trans_12 a b
  | 13 => trans_13 a b
  | 14 => trans_14 a b
  | 15 => trans_15 a b
  | 16 => trans_16 a b
  | 17 => trans_17 a b
  | 18 => trans_18 a b
  | _ => trans_19 a b

private def validAddPair (i : Fin 20) (a b : Fin 10) : Bool :=
  let i46 : Fin 46 := ⟨i.val, by omega⟩
  let v := canonVMax i46
  (decide (a.val < b.val) && decide (b.val < v) && !canonAdj i46 a b) ||
  (decide (a.val < v) && decide (b.val = v)) ||
  (decide (a.val = v) && decide (b.val = v + 1))

private def addEdgeBool (i : Fin 20) (a b x y : Fin 10) : Bool :=
  canonAdj ⟨i.val, by omega⟩ x y || (x == a && y == b) || (x == b && y == a)

private def checkTransEntry (i : Fin 20) (a b : Fin 10) : Bool :=
  if !validAddPair i a b then true else
  let res := transTable i a b
  allFin 10 (fun x => allFin 10 (fun y =>
    (!(res.2.apply x == res.2.apply y) || (x == y)) &&
    (addEdgeBool i a b x y == canonAdj res.1 (res.2.apply x) (res.2.apply y))))

private theorem checkAllTrans_ok :
    allFin 20 (fun i => allFin 10 (fun a => allFin 10 (fun b => checkTransEntry i a b))) = true := by
  decide +kernel

private theorem checkCanonBasic_ok :
    allFin 46 (fun i =>
      allFin 10 (fun x => !canonAdj i x x &&
        allFin 10 (fun y => (canonAdj i x y == canonAdj i y x) &&
          (!canonAdj i x y || (decide (x.val < canonVMax i) && decide (y.val < canonVMax i))))) &&
      decide (canonVMax i ≤ 2 * canonEdgeCount i) &&
      decide (canonEdgeCount i ≤ 4 → i.val < 20)) = true := by
  decide +kernel

private structure Inv8 where
  e : ℤ
  D2 : ℤ
  D3 : ℤ
  D4 : ℤ
  EDP : ℤ
  Tord : ℤ
  TDord : ℤ
  Qord : ℤ
  deriving DecidableEq

private def canonInv (i : Fin 46) : Inv8 :=
  match i.val with
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨1, 2, 2, 2, 2, 0, 0, 0⟩
  | 2 => ⟨2, 4, 4, 4, 4, 0, 0, 0⟩
  | 3 => ⟨2, 6, 10, 18, 8, 0, 0, 0⟩
  | 4 => ⟨3, 6, 6, 6, 6, 0, 0, 0⟩
  | 5 => ⟨3, 8, 12, 20, 10, 0, 0, 0⟩
  | 6 => ⟨3, 12, 24, 48, 24, 6, 12, 0⟩
  | 7 => ⟨3, 12, 30, 84, 18, 0, 0, 0⟩
  | 8 => ⟨3, 10, 18, 34, 16, 0, 0, 0⟩
  | 9 => ⟨4, 8, 8, 8, 8, 0, 0, 0⟩
  | 10 => ⟨4, 10, 14, 22, 12, 0, 0, 0⟩
  | 11 => ⟨4, 14, 26, 50, 26, 6, 12, 0⟩
  | 12 => ⟨4, 14, 32, 86, 20, 0, 0, 0⟩
  | 13 => ⟨4, 12, 20, 36, 18, 0, 0, 0⟩
  | 14 => ⟨4, 12, 20, 36, 16, 0, 0, 0⟩
  | 15 => ⟨4, 18, 44, 114, 38, 6, 14, 0⟩
  | 16 => ⟨4, 16, 32, 64, 32, 0, 0, 8⟩
  | 17 => ⟨4, 20, 68, 260, 32, 0, 0, 0⟩
  | 18 => ⟨4, 16, 38, 100, 28, 0, 0, 0⟩
  | 19 => ⟨4, 14, 26, 50, 24, 0, 0, 0⟩
  | 20 => ⟨5, 10, 10, 10, 10, 0, 0, 0⟩
  | 21 => ⟨5, 12, 16, 24, 14, 0, 0, 0⟩
  | 22 => ⟨5, 16, 28, 52, 28, 6, 12, 0⟩
  | 23 => ⟨5, 16, 34, 88, 22, 0, 0, 0⟩
  | 24 => ⟨5, 14, 22, 38, 20, 0, 0, 0⟩
  | 25 => ⟨5, 14, 22, 38, 18, 0, 0, 0⟩
  | 26 => ⟨5, 20, 46, 116, 40, 6, 14, 0⟩
  | 27 => ⟨5, 18, 34, 66, 34, 0, 0, 8⟩
  | 28 => ⟨5, 22, 70, 262, 34, 0, 0, 0⟩
  | 29 => ⟨5, 18, 40, 102, 30, 0, 0, 0⟩
  | 30 => ⟨5, 16, 28, 52, 26, 0, 0, 0⟩
  | 31 => ⟨5, 18, 34, 66, 32, 6, 12, 0⟩
  | 32 => ⟨5, 18, 40, 102, 26, 0, 0, 0⟩
  | 33 => ⟨5, 16, 28, 52, 24, 0, 0, 0⟩
  | 34 => ⟨5, 26, 70, 194, 66, 12, 32, 8⟩
  | 35 => ⟨5, 26, 82, 290, 56, 6, 16, 0⟩
  | 36 => ⟨5, 24, 64, 180, 54, 6, 16, 0⟩
  | 37 => ⟨5, 22, 52, 130, 48, 6, 14, 0⟩
  | 38 => ⟨5, 22, 52, 130, 46, 0, 0, 8⟩
  | 39 => ⟨5, 20, 40, 80, 40, 0, 0, 0⟩
  | 40 => ⟨5, 30, 130, 630, 50, 0, 0, 0⟩
  | 41 => ⟨5, 24, 76, 276, 44, 0, 0, 0⟩
  | 42 => ⟨5, 22, 58, 166, 42, 0, 0, 0⟩
  | 43 => ⟨5, 20, 46, 116, 38, 0, 0, 0⟩
  | 44 => ⟨5, 20, 46, 116, 36, 0, 0, 0⟩
  | _ => ⟨5, 18, 34, 66, 32, 0, 0, 0⟩

private def sumFinAux : ∀ (k : ℕ) {n : ℕ}, k ≤ n → (Fin n → ℤ) → ℤ
  | 0, _, _, _ => 0
  | k + 1, _, hk, f => f ⟨k, hk⟩ + sumFinAux k (Nat.le_of_succ_le hk) f

private def sumFin (n : ℕ) (f : Fin n → ℤ) : ℤ := sumFinAux n (Nat.le_refl n) f

private def canonDeg (i : Fin 46) (u : Fin 10) : ℤ :=
  sumFin 10 (fun v => if canonAdj i u v then 1 else 0)

private def computeInv8 (i : Fin 46) : Inv8 :=
  let e2 := sumFin 10 (fun u => canonDeg i u)
  let d2 := sumFin 10 (fun u => (canonDeg i u) ^ 2)
  let d3 := sumFin 10 (fun u => (canonDeg i u) ^ 3)
  let d4 := sumFin 10 (fun u => (canonDeg i u) ^ 4)
  let edp := sumFin 10 (fun u => sumFin 10 (fun v =>
    if canonAdj i u v then canonDeg i u * canonDeg i v else 0))
  let tord := sumFin 10 (fun u => sumFin 10 (fun v =>
    if canonAdj i u v then sumFin 10 (fun w =>
      if canonAdj i v w && canonAdj i w u then 1 else 0) else 0))
  let tdord := sumFin 10 (fun u => sumFin 10 (fun v =>
    if canonAdj i u v then sumFin 10 (fun w =>
      if canonAdj i v w && canonAdj i w u then canonDeg i u else 0) else 0))
  let qord := sumFin 10 (fun u => sumFin 10 (fun v =>
    if canonAdj i u v then sumFin 10 (fun w =>
      if !(u == w) && canonAdj i v w then sumFin 10 (fun z =>
        if !(v == z) && canonAdj i w z && canonAdj i z u then 1 else 0) else 0) else 0))
  ⟨e2 / 2, d2, d3, d4, edp, tord, tdord, qord⟩

private theorem computeInv8_ok :
    allFin 46 (fun i => decide (computeInv8 i = canonInv i) && decide ((canonInv i).e = (canonEdgeCount i : ℤ))) = true := by
  decide +kernel

private def pairsSeparated (x y : Inv8) : Bool :=
  let dD3 := x.D3 - y.D3
  let dD4 := x.D4 - y.D4
  let dT := x.Tord - y.Tord
  let dEDP := x.EDP - y.EDP
  let dTD := x.TDord - y.TDord
  let dQ := x.Qord - y.Qord
  let v0 := -6 * dD4 - 48 * dD3 - 84 * dEDP + 24 * dTD + 24 * dT + 6 * dQ
  let v1 := -6 * dD4 - 12 * dEDP + 24 * dTD - 24 * dT - 6 * dQ
  decide (x.e ≠ y.e) ||
  decide (x.D2 ≠ y.D2) ||
  (decide (dD3 * dT ≤ 0) && (decide (dD3 ≠ 0) || decide (dT ≠ 0))) ||
  (decide (dD3 = 0) && decide (dT = 0) && decide (dD4 = 0) && decide (dTD = 0) && decide (dEDP ≠ 0) &&
    (decide (dQ = 0) || decide (4 * dEDP = dQ))) ||
  (decide (dD3 = dT) && decide (dD3 ≠ 0) && decide (v0 ≠ 0) && decide (v1 ≠ 0))

private theorem allPairsSeparated_ok :
    allFin 46 (fun i => allFin 46 (fun j => (i == j) || pairsSeparated (canonInv i) (canonInv j))) = true := by
  decide +kernel

/-! ### Section 5b: Canonical Graphs, Inductive Fin 10 Classification & Compression -/

section Sec5b
open Classical

private lemma canonAdj_irrefl (i : Fin 46) (x : Fin 10) : canonAdj i x x = false := by
  have h := allFin_eq_true checkCanonBasic_ok i
  simp only [Bool.and_eq_true] at h
  have hx := allFin_eq_true h.1.1 x
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact hx.1

private lemma canonAdj_symm (i : Fin 46) (x y : Fin 10) : canonAdj i x y = canonAdj i y x := by
  have h := allFin_eq_true checkCanonBasic_ok i
  simp only [Bool.and_eq_true] at h
  have hx := allFin_eq_true h.1.1 x
  simp only [Bool.and_eq_true] at hx
  have hy := allFin_eq_true hx.2 y
  simp only [Bool.and_eq_true, beq_iff_eq] at hy
  exact hy.1

private lemma canonAdj_lt_vMax (i : Fin 46) (x y : Fin 10) (hadj : canonAdj i x y = true) :
    x.val < canonVMax i ∧ y.val < canonVMax i := by
  have h := allFin_eq_true checkCanonBasic_ok i
  simp only [Bool.and_eq_true] at h
  have hx := allFin_eq_true h.1.1 x
  simp only [Bool.and_eq_true] at hx
  have hy := allFin_eq_true hx.2 y
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hy
  rcases hy.2 with hfalse | hlt
  · rw [hadj] at hfalse; exact absurd hfalse (by decide)
  · exact hlt

private lemma canonVMax_le (i : Fin 46) : canonVMax i ≤ 2 * canonEdgeCount i := by
  have h := allFin_eq_true checkCanonBasic_ok i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

private lemma canonIdx_lt_20 (i : Fin 46) (he : canonEdgeCount i ≤ 4) : i.val < 20 := by
  have h := allFin_eq_true checkCanonBasic_ok i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2 he

private def canonGraph (i : Fin 46) : SimpleGraph (Fin 10) where
  Adj x y := canonAdj i x y = true
  symm := ⟨fun x y h => by rw [canonAdj_symm]; exact h⟩
  loopless := ⟨fun x h => by rw [canonAdj_irrefl] at h; exact absurd h (by decide)⟩

private lemma sumFinAux_eq_sum : ∀ (k : ℕ) {m : ℕ} (hk : k ≤ m) (f : Fin m → ℤ),
    sumFinAux k hk f = ∑ x ∈ Finset.univ.filter (fun x : Fin m => x.val < k), f x
  | 0, _, _, _ => by simp [sumFinAux]
  | k + 1, m, hk, f => by
    simp only [sumFinAux]
    rw [sumFinAux_eq_sum k (Nat.le_of_succ_le hk) f]
    have hset : Finset.univ.filter (fun x : Fin m => x.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun x : Fin m => x.val < k)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun x : Fin m => x.val < k) := by
      simp
    rw [hset, Finset.sum_insert hnot]

private lemma sumFin_eq_sum {m : ℕ} (f : Fin m → ℤ) : sumFin m f = ∑ x : Fin m, f x := by
  unfold sumFin
  rw [sumFinAux_eq_sum m (Nat.le_refl m) f]
  have hset : Finset.univ.filter (fun x : Fin m => x.val < m) = Finset.univ := by
    ext x; simp
  rw [hset]

private lemma canonDeg_eq (i : Fin 46) (u : Fin 10) :
    canonDeg i u = gDeg (canonGraph i) u := by
  unfold canonDeg
  rw [sumFin_eq_sum, gDeg_eq_sum_adj]
  apply Finset.sum_congr rfl; intro v _
  by_cases h : canonAdj i u v = true <;> simp [canonGraph, h]

private lemma canonGraph_invs (i : Fin 46) :
    gS1 (canonGraph i) = 2 * (canonInv i).e ∧
    (canonGraph i).edgeFinset.card = canonEdgeCount i ∧
    gS2 (canonGraph i) = (canonInv i).D2 ∧
    gS3 (canonGraph i) = (canonInv i).D3 ∧
    gS4 (canonGraph i) = (canonInv i).D4 ∧
    gEDP (canonGraph i) = (canonInv i).EDP ∧
    gTord (canonGraph i) = (canonInv i).Tord ∧
    gTDord (canonGraph i) = (canonInv i).TDord ∧
    gQord (canonGraph i) = (canonInv i).Qord := by
  have hok := allFin_eq_true computeInv8_ok i
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hinv, hec⟩
  have hS1 : sumFin 10 (fun u => canonDeg i u) = gS1 (canonGraph i) := by
    rw [sumFin_eq_sum]; unfold gS1
    apply Finset.sum_congr rfl; intro u _; exact canonDeg_eq i u
  have hD2 : sumFin 10 (fun u => (canonDeg i u) ^ 2) = gS2 (canonGraph i) := by
    rw [sumFin_eq_sum]; unfold gS2
    apply Finset.sum_congr rfl; intro u _; rw [canonDeg_eq i u]
  have hD3 : sumFin 10 (fun u => (canonDeg i u) ^ 3) = gS3 (canonGraph i) := by
    rw [sumFin_eq_sum]; unfold gS3
    apply Finset.sum_congr rfl; intro u _; rw [canonDeg_eq i u]
  have hD4 : sumFin 10 (fun u => (canonDeg i u) ^ 4) = gS4 (canonGraph i) := by
    rw [sumFin_eq_sum]; unfold gS4
    apply Finset.sum_congr rfl; intro u _; rw [canonDeg_eq i u]
  have hEDP : sumFin 10 (fun u => sumFin 10 (fun v =>
      if canonAdj i u v then canonDeg i u * canonDeg i v else 0)) = gEDP (canonGraph i) := by
    simp_rw [sumFin_eq_sum]; unfold gEDP
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : canonAdj i u v = true <;> simp [canonGraph, canonDeg_eq, h]
  have hTord : sumFin 10 (fun u => sumFin 10 (fun v =>
      if canonAdj i u v then sumFin 10 (fun w =>
        if canonAdj i v w && canonAdj i w u then (1 : ℤ) else 0) else 0)) = gTord (canonGraph i) := by
    simp_rw [sumFin_eq_sum]; unfold gTord
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h1 : canonAdj i u v = true
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_congr rfl; intro w _
      by_cases h2 : canonAdj i v w = true <;> by_cases h3 : canonAdj i w u = true <;>
        simp [canonGraph, h1, h2, h3]
    · simp only [h1]
      symm; apply Finset.sum_eq_zero; intro w _
      simp [canonGraph, h1]
  have hTDord : sumFin 10 (fun u => sumFin 10 (fun v =>
      if canonAdj i u v then sumFin 10 (fun w =>
        if canonAdj i v w && canonAdj i w u then canonDeg i u else 0) else 0)) = gTDord (canonGraph i) := by
    simp_rw [sumFin_eq_sum]; unfold gTDord
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h1 : canonAdj i u v = true
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_congr rfl; intro w _
      by_cases h2 : canonAdj i v w = true <;> by_cases h3 : canonAdj i w u = true <;>
        simp [canonGraph, canonDeg_eq, h1, h2, h3]
    · simp only [h1]
      symm; apply Finset.sum_eq_zero; intro w _
      simp [canonGraph, h1]
  have hQord : sumFin 10 (fun u => sumFin 10 (fun v =>
      if canonAdj i u v then sumFin 10 (fun w =>
        if !(u == w) && canonAdj i v w then sumFin 10 (fun z =>
          if !(v == z) && canonAdj i w z && canonAdj i z u then (1 : ℤ) else 0) else 0) else 0)) =
      gQord (canonGraph i) := by
    simp_rw [sumFin_eq_sum]; unfold gQord
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h1 : canonAdj i u v = true
    · simp only [h1, ↓reduceIte]
      apply Finset.sum_congr rfl; intro w _
      by_cases huw : u = w
      · subst huw; simp [canonGraph]
      · by_cases h2 : canonAdj i v w = true
        · have hb2 : (!(u == w) && canonAdj i v w) = true := by
            simp [huw, h2]
          simp only [hb2, ↓reduceIte]
          apply Finset.sum_congr rfl; intro z _
          by_cases hvz : v = z
          · subst hvz; simp [canonGraph]
          · by_cases h3 : canonAdj i w z = true <;> by_cases h4 : canonAdj i z u = true <;>
              simp [canonGraph, h1, h2, h3, h4, huw, hvz]
        · have hb2 : (!(u == w) && canonAdj i v w) = false := by
            simp [h2]
          simp only [hb2, Bool.false_eq_true, ↓reduceIte]
          symm; apply Finset.sum_eq_zero; intro z _
          simp [canonGraph, h2]
    · simp only [h1]
      symm; apply Finset.sum_eq_zero; intro w _
      apply Finset.sum_eq_zero; intro z _
      simp [canonGraph, h1]
  have he_eq : (canonInv i).e = gS1 (canonGraph i) / 2 := by
    have := congrArg Inv8.e hinv
    simpa [computeInv8, hS1] using this.symm
  have hS1_even : gS1 (canonGraph i) = 2 * ((canonGraph i).edgeFinset.card : ℤ) :=
    gS1_eq_two_mul_card_edges (canonGraph i)
  have hcard_eq : ((canonGraph i).edgeFinset.card : ℤ) = (canonInv i).e := by
    rw [he_eq, hS1_even, Int.mul_ediv_cancel_left _ (by decide)]
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : ((canonGraph i).edgeFinset.card : ℤ) = (canonEdgeCount i : ℤ) := hcard_eq.trans hec
    exact_mod_cast this
  · exact hD2.symm.trans (congrArg Inv8.D2 hinv)
  · exact hD3.symm.trans (congrArg Inv8.D3 hinv)
  · exact hD4.symm.trans (congrArg Inv8.D4 hinv)
  · exact hEDP.symm.trans (congrArg Inv8.EDP hinv)
  · exact hTord.symm.trans (congrArg Inv8.Tord hinv)
  · exact hTDord.symm.trans (congrArg Inv8.TDord hinv)
  · exact hQord.symm.trans (congrArg Inv8.Qord hinv)

private lemma transTable_iso (i : Fin 20) (a b : Fin 10) (hvalid : validAddPair i a b = true) :
    ∃ j : Fin 46, ∃ ψ : Fin 10 ≃ Fin 10,
      ∀ x y : Fin 10,
        ((canonGraph ⟨i.val, by omega⟩).Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔
        (canonGraph j).Adj (ψ x) (ψ y) := by
  have hi := allFin_eq_true checkAllTrans_ok i
  have ha := allFin_eq_true hi a
  have hb := allFin_eq_true ha b
  unfold checkTransEntry at hb
  simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb
  set res := transTable i a b
  have hinj : Function.Injective res.2.apply := by
    intro x y hxy
    have h1 := allFin_eq_true (allFin_eq_true hb x) y
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq] at h1
    rcases h1.1 with hne | heq
    · exact absurd hxy hne
    · exact heq
  let ψ : Fin 10 ≃ Fin 10 := Equiv.ofBijective res.2.apply (Finite.injective_iff_bijective.mp hinj)
  refine ⟨res.1, ψ, fun x y => ?_⟩
  have h1 := allFin_eq_true (allFin_eq_true hb x) y
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  have hadj := h1.2
  change (canonAdj ⟨i.val, by omega⟩ x y = true ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ↔
    canonAdj res.1 (res.2.apply x) (res.2.apply y) = true
  rw [← hadj]
  unfold addEdgeBool
  simp [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc]

private lemma fin10_iso_canon_of_card : ∀ e : ℕ, e ≤ 5 →
    ∀ K : SimpleGraph (Fin 10), K.edgeFinset.card = e →
      ∃ idx : Fin 46, Nonempty (K ≃g canonGraph idx) := by
  intro e
  induction e with
  | zero =>
    intro _ K hcard
    have hempty : K.edgeFinset = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨(0 : Fin 46), ⟨⟨Equiv.refl (Fin 10), ?_⟩⟩⟩
    intro x y
    have hK : ¬ K.Adj x y := by
      intro h
      have hmem : s(x, y) ∈ K.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h
      rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty _)
    have hC : ¬ (canonGraph (0 : Fin 46)).Adj x y := by
      change ¬ (canonAdj (0 : Fin 46) x y = true)
      simp [canonAdj, canonEdgesList]
    simp [hK, hC]
  | succ e ih =>
    intro he5 K hcard
    have hpos : 0 < K.edgeFinset.card := by omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
    induction s using Sym2.ind with
    | _ u v =>
      have huv_adj : K.Adj u v := SimpleGraph.mem_edgeFinset.mp hs
      have huv_ne : u ≠ v := K.ne_of_adj huv_adj
      let K' : SimpleGraph (Fin 10) := {
        Adj := fun x y => K.Adj x y ∧ s(x, y) ≠ s(u, v)
        symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun x ⟨h1, _⟩ => K.loopless.irrefl x h1⟩
      }
      have hK'_edges : K'.edgeFinset = K.edgeFinset.erase s(u, v) := by
        ext e'
        induction e' using Sym2.ind with
        | _ x y =>
          simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeSet]
          change (K.Adj x y ∧ s(x, y) ≠ s(u, v)) ↔ s(x, y) ≠ s(u, v) ∧ K.Adj x y
          tauto
      have hK'_card : K'.edgeFinset.card = e := by
        rw [hK'_edges, Finset.card_erase_of_mem hs, hcard]; omega
      have hK'_card_cl : @Finset.card (Sym2 (Fin 10))
          (@SimpleGraph.edgeFinset (Fin 10) K' (@SimpleGraph.fintypeEdgeSet (Fin 10) K' Sym2.instFintype (fun a b => Classical.propDecidable (K'.Adj a b)))) = e := by
        convert hK'_card
      obtain ⟨i46, ⟨φ⟩⟩ := ih (by omega) K' hK'_card_cl
      have hi_ec : canonEdgeCount i46 = e := by
        have h1 := (canonGraph_invs i46).2.1
        have hs1 : gS1 K' = gS1 (canonGraph i46) := by
          unfold gS1 gDeg
          refine Fintype.sum_equiv φ.toEquiv _ _ (fun x => ?_)
          have hdeg : K'.degree x = (canonGraph i46).degree (φ x) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun y _ => φ y) ?_ ?_ ?_
            · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact φ.map_rel_iff.mpr hy
            · intro y₁ _ y₂ _ h; exact φ.injective h
            · intro z hz
              rw [SimpleGraph.mem_neighborFinset] at hz
              refine ⟨φ.symm z, ?_, φ.apply_symm_apply z⟩
              rw [SimpleGraph.mem_neighborFinset]
              exact φ.map_rel_iff.mp (by simpa using hz)
          convert congrArg Nat.cast hdeg
          rfl
        rw [gS1_eq_two_mul_card_edges, gS1_eq_two_mul_card_edges] at hs1
        have hcard_K' : ((@SimpleGraph.edgeFinset (Fin 10) K'
            (@SimpleGraph.fintypeEdgeSet (Fin 10) K' Sym2.instFintype (fun a b => Classical.propDecidable (K'.Adj a b)))).card : ℤ) = (e : ℤ) := by
          exact_mod_cast hK'_card_cl
        have hcard_C : (((canonGraph i46).edgeFinset.card : ℕ) : ℤ) = (canonEdgeCount i46 : ℤ) := by
          exact_mod_cast h1
        have hs1' : 2 * (e : ℤ) = 2 * (canonEdgeCount i46 : ℤ) := by
          convert hs1 using 2 <;> [exact hcard_K'.symm; exact hcard_C.symm]
        omega
      have hi20 : i46.val < 20 := canonIdx_lt_20 i46 (by omega)
      let i20 : Fin 20 := ⟨i46.val, hi20⟩
      have hi46_eq : (⟨i20.val, by omega⟩ : Fin 46) = i46 := Fin.ext rfl
      set a₀ := φ u
      set b₀ := φ v
      have hab_ne : a₀ ≠ b₀ := fun heq => huv_ne (φ.injective heq)
      have hab_nadj : ¬ (canonGraph i46).Adj a₀ b₀ := by
        intro h
        have h' : K'.Adj u v := φ.map_rel_iff.mp h
        exact h'.2 rfl
      set vM := canonVMax i46
      have hvM_le : vM ≤ 8 := by
        have := canonVMax_le i46; omega
      -- Helper: any perm fixing < vM is an automorphism of canonGraph i46
      have haut : ∀ τ : Equiv.Perm (Fin 10), (∀ x : Fin 10, x.val < vM → τ x = x) →
          ∀ x y : Fin 10, (canonGraph i46).Adj x y ↔ (canonGraph i46).Adj (τ x) (τ y) := by
        intro τ hfix x y
        constructor
        · intro h
          have hlt := canonAdj_lt_vMax i46 x y h
          rw [hfix x hlt.1, hfix y hlt.2]; exact h
        · intro h
          have hlt := canonAdj_lt_vMax i46 (τ x) (τ y) h
          have hx : τ x = x := τ.injective (hfix (τ x) hlt.1)
          have hy : τ y = y := τ.injective (hfix (τ y) hlt.2)
          rwa [hx, hy] at h
      -- Construct τ fixing < vM and (a, b) with validAddPair i20 a b = true and {τ a₀, τ b₀} = {a, b}
      have hnorm : ∃ (τ : Equiv.Perm (Fin 10)) (a b : Fin 10),
          (∀ x : Fin 10, x.val < vM → τ x = x) ∧
          ((τ a₀ = a ∧ τ b₀ = b) ∨ (τ a₀ = b ∧ τ b₀ = a)) ∧
          validAddPair i20 a b = true := by
        by_cases ha : a₀.val < vM
        · by_cases hb : b₀.val < vM
          · by_cases hlt : a₀.val < b₀.val
            · refine ⟨1, a₀, b₀, fun _ _ => rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
              unfold validAddPair
              have hna : canonAdj i46 a₀ b₀ = false := Bool.eq_false_iff.mpr hab_nadj
              simp only [hi46_eq, hna, Bool.not_false, Bool.and_true, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq]
              left; left; exact ⟨hlt, hb⟩
            · have hgt : b₀.val < a₀.val := by
                have : a₀.val ≠ b₀.val := fun h => hab_ne (Fin.ext h)
                omega
              refine ⟨1, b₀, a₀, fun _ _ => rfl, Or.inr ⟨rfl, rfl⟩, ?_⟩
              unfold validAddPair
              have hna : canonAdj i46 b₀ a₀ = false := by
                rw [canonAdj_symm]; exact Bool.eq_false_iff.mpr hab_nadj
              simp only [hi46_eq, hna, Bool.not_false, Bool.and_true, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq]
              left; left; exact ⟨hgt, ha⟩
          · let v0 : Fin 10 := ⟨vM, by omega⟩
            refine ⟨Equiv.swap b₀ v0, a₀, v0, ?_, Or.inl ⟨?_, Equiv.swap_apply_left b₀ v0⟩, ?_⟩
            · intro x hx
              exact Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ hx)) (fun h => by simp [v0, Fin.ext_iff] at h; omega)
            · exact Equiv.swap_apply_of_ne_of_ne (fun h => hb (h ▸ ha)) (fun h => by simp [v0, Fin.ext_iff] at h; omega)
            · unfold validAddPair
              simp only [hi46_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left; right; exact ⟨ha, rfl⟩
        · by_cases hb : b₀.val < vM
          · let v0 : Fin 10 := ⟨vM, by omega⟩
            refine ⟨Equiv.swap a₀ v0, b₀, v0, ?_, Or.inr ⟨Equiv.swap_apply_left a₀ v0, ?_⟩, ?_⟩
            · intro x hx
              exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx)) (fun h => by simp [v0, Fin.ext_iff] at h; omega)
            · exact Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hb)) (fun h => by simp [v0, Fin.ext_iff] at h; omega)
            · unfold validAddPair
              simp only [hi46_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              left; right; exact ⟨hb, rfl⟩
          · let v0 : Fin 10 := ⟨vM, by omega⟩
            let v1 : Fin 10 := ⟨vM + 1, by omega⟩
            let τ₁ : Equiv.Perm (Fin 10) := Equiv.swap a₀ v0
            let b₁ : Fin 10 := τ₁ b₀
            have hb₁_ge : ¬ b₁.val < vM := by
              intro hlt
              have : τ₁ b₀ = b₀ := by
                have h1 := Equiv.swap_apply_of_ne_of_ne (a := a₀) (b := v0) (x := b₁)
                  (fun h => ha (h ▸ hlt)) (fun h => by simp [v0, Fin.ext_iff] at h; omega)
                have h2 : τ₁ b₁ = b₀ := Equiv.swap_apply_self a₀ v0 b₀
                exact h2.symm.trans h1 |>.symm
              exact hb (this ▸ hlt)
            have hb₁_ne_v0 : b₁ ≠ v0 := by
              intro heq
              have : τ₁ b₀ = τ₁ a₀ := heq.trans (Equiv.swap_apply_left a₀ v0).symm
              exact hab_ne (τ₁.injective this).symm
            have hv0_ne_v1 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
            let τ₂ : Equiv.Perm (Fin 10) := Equiv.swap b₁ v1
            let τ : Equiv.Perm (Fin 10) := τ₂ * τ₁
            refine ⟨τ, v0, v1, ?_, Or.inl ⟨?_, ?_⟩, ?_⟩
            · intro x hx
              have h1 : τ₁ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hx))
                (fun h => by simp [v0, Fin.ext_iff] at h; omega)
              have h2 : τ₂ x = x := Equiv.swap_apply_of_ne_of_ne (fun h => hb₁_ge (h ▸ hx))
                (fun h => by simp [v1, Fin.ext_iff] at h; omega)
              simp [τ, h1, h2]
            · change τ₂ (τ₁ a₀) = v0
              rw [Equiv.swap_apply_left]
              exact Equiv.swap_apply_of_ne_of_ne hb₁_ne_v0.symm hv0_ne_v1
            · change τ₂ b₁ = v1
              exact Equiv.swap_apply_left b₁ v1
            · unfold validAddPair
              simp only [hi46_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              right; exact ⟨rfl, rfl⟩
      obtain ⟨τ, a, b, hτ_fix, hτ_ab, hvalid⟩ := hnorm
      obtain ⟨j, ψ, hψ⟩ := transTable_iso i20 a b hvalid
      refine ⟨j, ⟨⟨φ.toEquiv.trans (τ.trans ψ), ?_⟩⟩⟩
      intro x y
      change (canonGraph j).Adj (ψ (τ (φ x))) (ψ (τ (φ y))) ↔ K.Adj x y
      rw [← hψ (τ (φ x)) (τ (φ y)), hi46_eq, ← haut τ hτ_fix (φ x) (φ y), φ.map_rel_iff]
      have hpair : ((τ (φ x) = a ∧ τ (φ y) = b) ∨ (τ (φ x) = b ∧ τ (φ y) = a)) ↔ s(x, y) = s(u, v) := by
        have h1 : ∀ p q : Fin 10, τ (φ p) = τ (φ q) ↔ p = q := fun p q =>
          ⟨fun h => φ.injective (τ.injective h), fun h => by rw [h]⟩
        rcases hτ_ab with ⟨ha_eq, hb_eq⟩ | ⟨ha_eq, hb_eq⟩
        · rw [← ha_eq, ← hb_eq, h1 x u, h1 y v, h1 x v, h1 y u, Sym2.eq_iff]
        · rw [← ha_eq, ← hb_eq, h1 x v, h1 y u, h1 x u, h1 y v, Sym2.eq_iff]; tauto
      rw [hpair]
      change ((K.Adj x y ∧ s(x, y) ≠ s(u, v)) ∨ s(x, y) = s(u, v)) ↔ K.Adj x y
      constructor
      · rintro (⟨h, _⟩ | hs')
        · exact h
        · rw [Sym2.eq_iff] at hs'
          rcases hs' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huv_adj
          · exact huv_adj.symm
      · intro h; by_cases hs' : s(x, y) = s(u, v)
        · exact Or.inr hs'
        · exact Or.inl ⟨h, hs'⟩

-- Compression from Fin n to Fin 10
private def compressIso {n : ℕ} (F : SimpleGraph (Fin n)) (K : SimpleGraph (Fin 10)) : Prop :=
  ∃ e : {v : Fin n // 0 < F.degree v} ≃ {w : Fin 10 // 0 < K.degree w},
    ∀ x y, F.Adj x.1 y.1 ↔ K.Adj (e x).1 (e y).1

private lemma pos_degree_of_adj {m : ℕ} {F : SimpleGraph (Fin m)} {u v : Fin m} (h : F.Adj u v) :
    0 < F.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset F u v).mpr h⟩

private lemma exists_adj_of_pos_degree {m : ℕ} {F : SimpleGraph (Fin m)} {u : Fin m}
    (h : 0 < F.degree u) : ∃ v : Fin m, F.Adj u v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  exact ⟨v, (SimpleGraph.mem_neighborFinset F u v).mp hv⟩

private lemma exists_compress {n : ℕ} (F : SimpleGraph (Fin n)) (hcard : F.edgeFinset.card ≤ 5) :
    ∃ K : SimpleGraph (Fin 10), compressIso F K := by
  let S : Finset (Fin n) := Finset.univ.filter (fun v => 0 < F.degree v)
  have hS_le : S.card ≤ 10 := by
    have h1 : S.card ≤ ∑ v ∈ S, F.degree v := by
      calc S.card = ∑ _v ∈ S, 1 := by simp
        _ ≤ ∑ v ∈ S, F.degree v := Finset.sum_le_sum (fun v hv => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv; exact hv)
    have h2 : ∑ v ∈ S, F.degree v ≤ ∑ v : Fin n, F.degree v :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have h3 : ∑ v : Fin n, F.degree v = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
    omega
  have hcard_sub : Fintype.card {v : Fin n // 0 < F.degree v} = S.card := by
    rw [Fintype.card_subtype]
  let α : {v : Fin n // 0 < F.degree v} ≃ Fin S.card :=
    (Fintype.equivFin {v : Fin n // 0 < F.degree v}).trans (finCongr hcard_sub)
  obtain ⟨K, hK_adj⟩ : ∃ K : SimpleGraph (Fin 10), ∀ x y : Fin 10,
      K.Adj x y ↔ ∃ (hx : x.val < S.card) (hy : y.val < S.card),
        F.Adj (α.symm ⟨x.val, hx⟩).1 (α.symm ⟨y.val, hy⟩).1 :=
    ⟨{ Adj := fun x y => ∃ (hx : x.val < S.card) (hy : y.val < S.card),
         F.Adj (α.symm ⟨x.val, hx⟩).1 (α.symm ⟨y.val, hy⟩).1
       symm := ⟨fun x y ⟨hx, hy, hadj⟩ => ⟨hy, hx, hadj.symm⟩⟩
       loopless := ⟨fun x ⟨hx, _, hadj⟩ => F.loopless.irrefl _ hadj⟩ }, fun _ _ => Iff.rfl⟩
  have hK_pos : ∀ w : Fin 10, 0 < K.degree w ↔ w.val < S.card := by
    intro w
    constructor
    · intro hpos
      obtain ⟨w', hw'⟩ := exists_adj_of_pos_degree hpos
      exact ((hK_adj w w').mp hw').1
    · intro hw
      have hv_pos : 0 < F.degree (α.symm ⟨w.val, hw⟩).1 := (α.symm ⟨w.val, hw⟩).2
      obtain ⟨v', hv'⟩ := exists_adj_of_pos_degree hv_pos
      have hv'_pos : 0 < F.degree v' := pos_degree_of_adj hv'.symm
      let idx' : Fin S.card := α ⟨v', hv'_pos⟩
      let w' : Fin 10 := ⟨idx'.val, by omega⟩
      have hadj : K.Adj w w' := (hK_adj w w').mpr (by
        refine ⟨hw, idx'.isLt, ?_⟩
        have heq : (⟨w'.val, idx'.isLt⟩ : Fin S.card) = α ⟨v', hv'_pos⟩ := Fin.ext rfl
        rw [heq, α.symm_apply_apply]
        exact hv')
      exact pos_degree_of_adj hadj
  let e : {v : Fin n // 0 < F.degree v} ≃ {w : Fin 10 // 0 < K.degree w} := {
    toFun := fun x => ⟨⟨(α x).val, by omega⟩, (hK_pos _).mpr (α x).isLt⟩
    invFun := fun y => α.symm ⟨y.1.val, (hK_pos y.1).mp y.2⟩
    left_inv := fun x => by
      have h : (⟨(α x).val, (hK_pos ⟨(α x).val, by omega⟩).mp ((hK_pos _).mpr (α x).isLt)⟩ : Fin S.card) = α x :=
        Fin.ext rfl
      exact (congrArg α.symm h).trans (α.symm_apply_apply x)
    right_inv := fun y => by
      apply Subtype.ext; apply Fin.ext
      change (α (α.symm ⟨y.1.val, (hK_pos y.1).mp y.2⟩)).val = y.1.val
      rw [α.apply_symm_apply]
  }
  refine ⟨K, e, fun x y => ?_⟩
  rw [hK_adj]
  constructor
  · intro hadj
    refine ⟨(α x).isLt, (α y).isLt, ?_⟩
    have hx : (⟨(e x).1.val, (α x).isLt⟩ : Fin S.card) = α x := Fin.ext rfl
    have hy : (⟨(e y).1.val, (α y).isLt⟩ : Fin S.card) = α y := Fin.ext rfl
    rw [hx, hy, α.symm_apply_apply, α.symm_apply_apply]
    exact hadj
  · rintro ⟨hx, hy, hadj⟩
    have hx' : (⟨(e x).1.val, hx⟩ : Fin S.card) = α x := Fin.ext rfl
    have hy' : (⟨(e y).1.val, hy⟩ : Fin S.card) = α y := Fin.ext rfl
    rw [hx', hy', α.symm_apply_apply, α.symm_apply_apply] at hadj
    exact hadj

private lemma compressIso_trans_iso {n : ℕ} {F : SimpleGraph (Fin n)} {K K' : SimpleGraph (Fin 10)}
    (hc : compressIso F K) (ψ : K ≃g K') : compressIso F K' := by
  obtain ⟨e, he⟩ := hc
  have hdeg : ∀ w : Fin 10, K.degree w = K'.degree (ψ w) := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => ψ y) ?_ ?_ ?_
    · intro y hy; rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact ψ.map_rel_iff.mpr hy
    · intro y₁ _ y₂ _ h; exact ψ.injective h
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      refine ⟨ψ.symm z, ?_, ψ.apply_symm_apply z⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact ψ.map_rel_iff.mp (by simpa using hz)
  let eψ : {w : Fin 10 // 0 < K.degree w} ≃ {w : Fin 10 // 0 < K'.degree w} := {
    toFun := fun w => ⟨ψ w.1, by rw [← hdeg]; exact w.2⟩
    invFun := fun w => ⟨ψ.symm w.1, by rw [hdeg, ψ.apply_symm_apply]; exact w.2⟩
    left_inv := fun w => Subtype.ext (ψ.symm_apply_apply w.1)
    right_inv := fun w => Subtype.ext (ψ.apply_symm_apply w.1)
  }
  refine ⟨e.trans eψ, fun x y => ?_⟩
  rw [he x y, ← ψ.map_rel_iff]
  rfl

private lemma sum_eq_sum_posDeg {m : ℕ} (F : SimpleGraph (Fin m)) (f : Fin m → ℤ)
    (h0 : ∀ v : Fin m, F.degree v = 0 → f v = 0) :
    ∑ v : Fin m, f v = ∑ x : {v : Fin m // 0 < F.degree v}, f x.1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun v : Fin m => 0 < F.degree v)))]
  · symm
    refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
    · intro x _; simp [x.2]
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  · intro v _ hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hv
    exact h0 v hv

private lemma invariants_eq_of_compressIso {n : ℕ} {F : SimpleGraph (Fin n)} {K : SimpleGraph (Fin 10)}
    (hc : compressIso F K) :
    gS1 F = gS1 K ∧ gS2 F = gS2 K ∧ gS3 F = gS3 K ∧ gS4 F = gS4 K ∧
    gEDP F = gEDP K ∧ gTord F = gTord K ∧ gTDord F = gTDord K ∧ gQord F = gQord K := by
  obtain ⟨e, he⟩ := hc
  have hdeg : ∀ x : {v : Fin n // 0 < F.degree v}, gDeg F x.1 = gDeg K (e x).1 := by
    intro x
    rw [gDeg_eq_sum_adj, gDeg_eq_sum_adj]
    rw [sum_eq_sum_posDeg F _ (fun v hv => by
      have hn : ¬ F.Adj x.1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [sum_eq_sum_posDeg K _ (fun w hw => by
      have hn : ¬ K.Adj (e x).1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro y _
    simp only [he x y]
  have hS1 : gS1 F = gS1 K := by
    unfold gS1
    rw [sum_eq_sum_posDeg F _ (fun v hv => by simp [gDeg, hv]),
      sum_eq_sum_posDeg K _ (fun w hw => by simp [gDeg, hw]), ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl (fun x _ => hdeg x)
  have hS2 : gS2 F = gS2 K := by
    unfold gS2
    rw [sum_eq_sum_posDeg F _ (fun v hv => by simp [gDeg, hv]),
      sum_eq_sum_posDeg K _ (fun w hw => by simp [gDeg, hw]), ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl (fun x _ => by rw [hdeg x])
  have hS3 : gS3 F = gS3 K := by
    unfold gS3
    rw [sum_eq_sum_posDeg F _ (fun v hv => by simp [gDeg, hv]),
      sum_eq_sum_posDeg K _ (fun w hw => by simp [gDeg, hw]), ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl (fun x _ => by rw [hdeg x])
  have hS4 : gS4 F = gS4 K := by
    unfold gS4
    rw [sum_eq_sum_posDeg F _ (fun v hv => by simp [gDeg, hv]),
      sum_eq_sum_posDeg K _ (fun w hw => by simp [gDeg, hw]), ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl (fun x _ => by rw [hdeg x])
  have hEDP : gEDP F = gEDP K := by
    unfold gEDP
    rw [sum_eq_sum_posDeg F _ (fun u hu => Finset.sum_eq_zero (fun v _ => by
      have hn : ¬ F.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn]))]
    rw [sum_eq_sum_posDeg K _ (fun u hu => Finset.sum_eq_zero (fun v _ => by
      have hn : ¬ K.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn]))]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro x _
    rw [sum_eq_sum_posDeg F _ (fun v hv => by
      have hn : ¬ F.Adj x.1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [sum_eq_sum_posDeg K _ (fun v hv => by
      have hn : ¬ K.Adj (e x).1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro y _
    simp only [he x y, hdeg x, hdeg y]
  have hTord : gTord F = gTord K := by
    unfold gTord
    rw [sum_eq_sum_posDeg F _ (fun u hu => Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ F.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn])))]
    rw [sum_eq_sum_posDeg K _ (fun u hu => Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ K.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn])))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro x _
    rw [sum_eq_sum_posDeg F _ (fun v hv => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ F.Adj x.1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [sum_eq_sum_posDeg K _ (fun v hv => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ K.Adj (e x).1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro y _
    rw [sum_eq_sum_posDeg F _ (fun w hw => by
      have hn : ¬ F.Adj y.1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [sum_eq_sum_posDeg K _ (fun w hw => by
      have hn : ¬ K.Adj (e y).1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro z _
    simp only [he x y, he y z, he z x]
  have hTDord : gTDord F = gTDord K := by
    unfold gTDord
    rw [sum_eq_sum_posDeg F _ (fun u hu => Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ F.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn])))]
    rw [sum_eq_sum_posDeg K _ (fun u hu => Finset.sum_eq_zero (fun v _ => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ K.Adj u v := fun h => by have := pos_degree_of_adj h; omega
      simp [hn])))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro x _
    rw [sum_eq_sum_posDeg F _ (fun v hv => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ F.Adj x.1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [sum_eq_sum_posDeg K _ (fun v hv => Finset.sum_eq_zero (fun w _ => by
      have hn : ¬ K.Adj (e x).1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro y _
    rw [sum_eq_sum_posDeg F _ (fun w hw => by
      have hn : ¬ F.Adj y.1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [sum_eq_sum_posDeg K _ (fun w hw => by
      have hn : ¬ K.Adj (e y).1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro z _
    simp only [he x y, he y z, he z x, hdeg x]
  have hQord : gQord F = gQord K := by
    unfold gQord
    rw [sum_eq_sum_posDeg F _ (fun u hu => Finset.sum_eq_zero (fun v _ =>
      Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun z _ => by
        have hn : ¬ F.Adj u v := fun h => by have := pos_degree_of_adj h; omega
        simp [hn]))))]
    rw [sum_eq_sum_posDeg K _ (fun u hu => Finset.sum_eq_zero (fun v _ =>
      Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun z _ => by
        have hn : ¬ K.Adj u v := fun h => by have := pos_degree_of_adj h; omega
        simp [hn]))))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro x _
    rw [sum_eq_sum_posDeg F _ (fun v hv => Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun z _ => by
      have hn : ¬ F.Adj x.1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])))]
    rw [sum_eq_sum_posDeg K _ (fun v hv => Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun z _ => by
      have hn : ¬ K.Adj (e x).1 v := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro y _
    rw [sum_eq_sum_posDeg F _ (fun w hw => Finset.sum_eq_zero (fun z _ => by
      have hn : ¬ F.Adj y.1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [sum_eq_sum_posDeg K _ (fun w hw => Finset.sum_eq_zero (fun z _ => by
      have hn : ¬ K.Adj (e y).1 w := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn]))]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro z _
    rw [sum_eq_sum_posDeg F _ (fun t ht => by
      have hn : ¬ F.Adj z.1 t := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [sum_eq_sum_posDeg K _ (fun t ht => by
      have hn : ¬ K.Adj (e z).1 t := fun h => by have := pos_degree_of_adj h.symm; omega
      simp [hn])]
    rw [← Equiv.sum_comp e]; apply Finset.sum_congr rfl; intro t _
    have hxz : x.1 ≠ z.1 ↔ (e x).1 ≠ (e z).1 := by
      constructor
      · intro h heq; exact h (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      · intro h heq; exact h (congrArg Subtype.val (congrArg e (Subtype.ext heq)))
    have hyt : y.1 ≠ t.1 ↔ (e y).1 ≠ (e t).1 := by
      constructor
      · intro h heq; exact h (congrArg Subtype.val (e.injective (Subtype.ext heq)))
      · intro h heq; exact h (congrArg Subtype.val (congrArg e (Subtype.ext heq)))
    simp only [hxz, hyt, he x y, he y z, he z t, he t x]
  exact ⟨hS1, hS2, hS3, hS4, hEDP, hTord, hTDord, hQord⟩

private lemma exists_compress_canon {n : ℕ} (F : SimpleGraph (Fin n)) (hcard : F.edgeFinset.card ≤ 5) :
    ∃ idx : Fin 46, compressIso F (canonGraph idx) := by
  obtain ⟨K, hc⟩ := exists_compress F hcard
  have hKcard : K.edgeFinset.card ≤ 5 := by
    have hs1 := (invariants_eq_of_compressIso hc).1
    rw [gS1_eq_two_mul_card_edges, gS1_eq_two_mul_card_edges] at hs1
    omega
  obtain ⟨idx, ⟨ψ⟩⟩ := fin10_iso_canon_of_card K.edgeFinset.card hKcard K rfl
  exact ⟨idx, compressIso_trans_iso hc ψ⟩

private lemma iso_of_compressIso_same {n : ℕ} {F₁ F₂ : SimpleGraph (Fin n)} {K : SimpleGraph (Fin 10)}
    (hc₁ : compressIso F₁ K) (hc₂ : compressIso F₂ K) : Nonempty (F₁ ≃g F₂) := by
  obtain ⟨e₁, he₁⟩ := hc₁
  obtain ⟨e₂, he₂⟩ := hc₂
  let ePos : {v : Fin n // 0 < F₁.degree v} ≃ {v : Fin n // 0 < F₂.degree v} := e₁.trans e₂.symm
  have hePos : ∀ x y, F₁.Adj x.1 y.1 ↔ F₂.Adj (ePos x).1 (ePos y).1 := by
    intro x y
    rw [he₁ x y, he₂ (ePos x) (ePos y)]
    simp [ePos]
  have hcard_pos : Fintype.card {v : Fin n // 0 < F₁.degree v} =
      Fintype.card {v : Fin n // 0 < F₂.degree v} := Fintype.card_congr ePos
  have hcard_zero : Fintype.card {v : Fin n // ¬ 0 < F₁.degree v} =
      Fintype.card {v : Fin n // ¬ 0 < F₂.degree v} := by
    have h1 := Fintype.card_subtype_compl (fun v : Fin n => 0 < F₁.degree v)
    have h2 := Fintype.card_subtype_compl (fun v : Fin n => 0 < F₂.degree v)
    omega
  let eZero : {v : Fin n // ¬ 0 < F₁.degree v} ≃ {v : Fin n // ¬ 0 < F₂.degree v} :=
    Fintype.equivOfCardEq hcard_zero
  let φ : Fin n ≃ Fin n :=
    (Equiv.sumCompl (fun v : Fin n => 0 < F₁.degree v)).symm.trans
      ((Equiv.sumCongr ePos eZero).trans (Equiv.sumCompl (fun v : Fin n => 0 < F₂.degree v)))
  refine ⟨⟨φ, ?_⟩⟩
  intro u v
  by_cases hu : 0 < F₁.degree u
  · by_cases hv : 0 < F₁.degree v
    · have hφu : φ u = (ePos ⟨u, hu⟩).1 := by
        show (Equiv.sumCompl _ (Equiv.sumCongr ePos eZero ((Equiv.sumCompl _).symm u))) = _
        rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x => 0 < F₁.degree x) hu]; rfl
      have hφv : φ v = (ePos ⟨v, hv⟩).1 := by
        show (Equiv.sumCompl _ (Equiv.sumCongr ePos eZero ((Equiv.sumCompl _).symm v))) = _
        rw [Equiv.sumCompl_symm_apply_of_pos (p := fun x => 0 < F₁.degree x) hv]; rfl
      rw [hφu, hφv]
      exact (hePos ⟨u, hu⟩ ⟨v, hv⟩).symm
    · have hφv : φ v = (eZero ⟨v, hv⟩).1 := by
        show (Equiv.sumCompl _ (Equiv.sumCongr ePos eZero ((Equiv.sumCompl _).symm v))) = _
        rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x => 0 < F₁.degree x) hv]; rfl
      have h1 : ¬ F₁.Adj u v := fun h => hv (pos_degree_of_adj h.symm)
      have h2 : ¬ F₂.Adj (φ u) (φ v) := fun h => by
        rw [hφv] at h
        exact (eZero ⟨v, hv⟩).2 (pos_degree_of_adj h.symm)
      simp [h1, h2]
  · have hφu : φ u = (eZero ⟨u, hu⟩).1 := by
      show (Equiv.sumCompl _ (Equiv.sumCongr ePos eZero ((Equiv.sumCompl _).symm u))) = _
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun x => 0 < F₁.degree x) hu]; rfl
    have h1 : ¬ F₁.Adj u v := fun h => hu (pos_degree_of_adj h)
    have h2 : ¬ F₂.Adj (φ u) (φ v) := fun h => by
      rw [hφu] at h
      exact (eZero ⟨u, hu⟩).2 (pos_degree_of_adj h)
    simp [h1, h2]

/-! ### Section 6: Separating Canonical Pairs & Final Proof -/

private lemma canonIdx_eq_of_rels {n j : ℕ} (hn : 7 < n) (hj : j ≤ n - 1)
    {idx₁ idx₂ : Fin 46}
    (hS1 : 2 * (canonInv idx₁).e = 2 * (canonInv idx₂).e)
    (hS2 : (canonInv idx₁).D2 = (canonInv idx₂).D2)
    (hc3 : P1 ((n - 1 : ℤ) - j) j * ((canonInv idx₁).D3 - (canonInv idx₂).D3) -
      P3 ((n - 1 : ℤ) - j) j * ((canonInv idx₁).Tord - (canonInv idx₂).Tord) = 0)
    (hc4 : P1 ((n - 1 : ℤ) - j) j *
        ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * (2 * (canonInv idx₁).e)) *
            ((canonInv idx₁).D3 - (canonInv idx₂).D3) -
          6 * ((canonInv idx₁).D4 - (canonInv idx₂).D4)) +
      P2 ((n - 1 : ℤ) - j) j *
        (-24 * ((canonInv idx₁).D3 - (canonInv idx₂).D3) -
          12 * ((canonInv idx₁).EDP - (canonInv idx₂).EDP)) +
      P3 ((n - 1 : ℤ) - j) j *
        ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * (2 * (canonInv idx₁).e)) *
            ((canonInv idx₁).Tord - (canonInv idx₂).Tord) -
          24 * ((canonInv idx₁).D3 - (canonInv idx₂).D3) -
          48 * ((canonInv idx₁).EDP - (canonInv idx₂).EDP) +
          24 * ((canonInv idx₁).TDord - (canonInv idx₂).TDord)) +
      P4 ((n - 1 : ℤ) - j) j *
        (-24 * ((canonInv idx₁).EDP - (canonInv idx₂).EDP) +
          24 * ((canonInv idx₁).Tord - (canonInv idx₂).Tord) +
          6 * ((canonInv idx₁).Qord - (canonInv idx₂).Qord)) = 0) :
    idx₁ = idx₂ := by
  by_contra hne
  have hsep := allFin_eq_true (allFin_eq_true allPairsSeparated_ok idx₁) idx₂
  simp only [Bool.or_eq_true, beq_iff_eq] at hsep
  rcases hsep with heq | hsep
  · exact hne heq
  set a : ℤ := (n - 1 : ℤ) - j
  set b : ℤ := (j : ℤ)
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hab : 7 ≤ a + b := by omega
  have hP1 : 0 < P1 a b := P1_pos hab
  have hP3 : 0 < P3 a b := P3_pos ha hb hab
  unfold pairsSeparated at hsep
  set x := canonInv idx₁
  set y := canonInv idx₂
  set dD3 := x.D3 - y.D3
  set dD4 := x.D4 - y.D4
  set dT := x.Tord - y.Tord
  set dEDP := x.EDP - y.EDP
  set dTD := x.TDord - y.TDord
  set dQ := x.Qord - y.Qord
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsep
  rcases hsep with (((he | hD2) | ⟨hprod, hnz⟩) | ⟨⟨⟨⟨⟨hd3, hdt⟩, hd4⟩, hdtd⟩, hdedp⟩, hdq⟩) | ⟨⟨⟨heq3, hne3⟩, hv0⟩, hv1⟩
  · exact he (by omega)
  · exact hD2 hS2
  · rcases lt_trichotomy dD3 0 with hlt | heq | hgt
    · have ht0 : 0 ≤ dT := by nlinarith
      have h1 : P1 a b * dD3 < 0 := mul_neg_of_pos_of_neg hP1 hlt
      have h2 : 0 ≤ P3 a b * dT := mul_nonneg (le_of_lt hP3) ht0
      linarith
    · rw [heq, mul_zero, zero_sub] at hc3
      have hdt0 : dT ≠ 0 := by rcases hnz with h | h <;> [exact absurd heq h; exact h]
      exact mul_ne_zero (ne_of_gt hP3) hdt0 (neg_eq_zero.mp hc3)
    · have ht0 : dT ≤ 0 := by nlinarith
      have h1 : 0 < P1 a b * dD3 := mul_pos hP1 hgt
      have h2 : P3 a b * dT ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hP3) ht0
      linarith
  · rw [hd3, hdt, hd4, hdtd] at hc4
    rcases hdq with hq0 | hq4
    · rw [hq0] at hc4
      have hfac : -12 * dEDP * (P2 a b + 4 * P3 a b + 2 * P4 a b) = 0 := by linarith
      have hpos := P2_add_4P3_add_2P4_pos ha hb hab
      have : -12 * dEDP * (P2 a b + 4 * P3 a b + 2 * P4 a b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by decide) hdedp) (ne_of_gt hpos)
      exact this hfac
    · have hfac : -12 * dEDP * (P2 a b + 4 * P3 a b) = 0 := by
        have hq' : dQ = 4 * dEDP := hq4.symm
        rw [hq'] at hc4; linarith
      have hpos := P2_add_4P3_pos ha hb hab
      have : -12 * dEDP * (P2 a b + 4 * P3 a b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by decide) hdedp) (ne_of_gt hpos)
      exact this hfac
  · have hc3' : (P1 a b - P3 a b) * dD3 = 0 := by rw [← heq3] at hc3; linarith
    rcases mul_eq_zero.mp hc3' with hdiff | h0
    · rw [P1_sub_P3] at hdiff
      have hne_ab2 : a + b - 2 ≠ 0 := by omega
      have hab0 : a * b = 0 := by
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · rcases mul_eq_zero.mp h1 with h3 | h4
          · rcases mul_eq_zero.mp h3 with h5 | h6
            · exact absurd h5 (by decide)
            · rw [h6, zero_mul]
          · rw [h4, mul_zero]
        · exact absurd h2 hne_ab2
      rcases mul_eq_zero.mp hab0 with ha0 | hb0
      · have hP1v : P1 a b = b * (b - 1) * (b - 2) := by rw [ha0]; unfold P1; ring
        have hP2v : P2 a b = -(b * (b - 1) * (b - 2)) := by rw [ha0]; unfold P2; ring
        have hP3v : P3 a b = b * (b - 1) * (b - 2) := by rw [ha0]; unfold P3; ring
        have hP4v : P4 a b = -(b * (b - 1) * (b - 2)) := by rw [ha0]; unfold P4; ring
        have hbpos : 0 < b * (b - 1) * (b - 2) := falling3_pos (by omega)
        rw [hP1v, hP2v, hP3v, hP4v] at hc4
        have hfac : (b * (b - 1) * (b - 2)) *
            (-6 * dD4 - 12 * dEDP + 24 * dTD - 24 * dT - 6 * dQ) = 0 := by
          have h3eq : dD3 = dT := heq3
          rw [h3eq] at hc4
          linarith
        exact mul_ne_zero (ne_of_gt hbpos) hv1 hfac
      · have hP1v : P1 a b = a * (a - 1) * (a - 2) := by rw [hb0]; unfold P1; ring
        have hP2v : P2 a b = a * (a - 1) * (a - 2) := by rw [hb0]; unfold P2; ring
        have hP3v : P3 a b = a * (a - 1) * (a - 2) := by rw [hb0]; unfold P3; ring
        have hP4v : P4 a b = a * (a - 1) * (a - 2) := by rw [hb0]; unfold P4; ring
        have hapos : 0 < a * (a - 1) * (a - 2) := falling3_pos (by omega)
        rw [hP1v, hP2v, hP3v, hP4v] at hc4
        have hfac : (a * (a - 1) * (a - 2)) *
            (-6 * dD4 - 48 * dD3 - 84 * dEDP + 24 * dTD + 24 * dT + 6 * dQ) = 0 := by
          have h3eq : dD3 = dT := heq3
          calc (a * (a - 1) * (a - 2)) *
                (-6 * dD4 - 48 * dD3 - 84 * dEDP + 24 * dTD + 24 * dT + 6 * dQ)
              = (a * (a - 1) * (a - 2)) *
                ((-8 * (n : ℤ) ^ 2 + 32 * (n : ℤ) - 24 + 8 * (2 * x.e)) * dD3 - 6 * dD4) +
                (a * (a - 1) * (a - 2)) * (-24 * dD3 - 12 * dEDP) +
                (a * (a - 1) * (a - 2)) *
                ((8 * (n : ℤ) ^ 2 - 32 * (n : ℤ) + 24 - 8 * (2 * x.e)) * dT - 24 * dD3 - 48 * dEDP + 24 * dTD) +
                (a * (a - 1) * (a - 2)) * (-24 * dEDP + 24 * dT + 6 * dQ) := by rw [h3eq]; ring
            _ = 0 := hc4
        exact mul_ne_zero (ne_of_gt hapos) hv0 hfac
    · exact hne3 h0

private lemma iso_of_compl_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (h : Nonempty (Gᶜ ≃g Hᶜ)) :
    Nonempty (G ≃g H) := by
  obtain ⟨e⟩ := h
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  intro u v
  have h1 := e.map_rel_iff (a := u) (b := v)
  simp only [SimpleGraph.compl_adj] at h1
  constructor
  · intro hadj
    have hne : e u ≠ e v := H.ne_of_adj hadj
    have hne' : u ≠ v := fun h => hne (congrArg e h)
    by_contra hnot
    have : e u ≠ e v ∧ ¬ H.Adj (e u) (e v) := h1.mpr ⟨hne', hnot⟩
    exact this.2 hadj
  · intro hadj
    have hne' : u ≠ v := G.ne_of_adj hadj
    have hne : e u ≠ e v := fun h => hne' (e.injective h)
    by_contra hnot
    have : u ≠ v ∧ ¬ G.Adj u v := h1.mp ⟨hne, hnot⟩
    exact this.2 hadj

private theorem main_proved : ∀ n k : ℕ, 7 < n → 1 ≤ k → k ≤ n → n ≠ 2 * k - 1 →
    ∀ G : SimpleGraph (Fin n), (Gᶜ).edgeFinset.card ≤ 5 →
    ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      hookPoly H (n - k) = hookPoly G (n - k) → Nonempty (G ≃g H) := by
  intro n k hn hk1 hkn _ G hGcard m H hpoly
  have hm : m = n := eq_card_of_hookPoly_eq hn hk1 hkn G H hpoly
  subst m
  have hpoly' : hookPoly (Gᶜ)ᶜ (n - k) = hookPoly (Hᶜ)ᶜ (n - k) := by
    simpa [compl_compl] using hpoly.symm
  have hrels := compl_invariants_rel hn (show n - k ≤ n - 1 by omega) Gᶜ Hᶜ hpoly'
  rcases hrels with ⟨hS1, hS2, hc3, hc4⟩
  have hGcard' : @Finset.card (Sym2 (Fin n))
      (@SimpleGraph.edgeFinset (Fin n) Gᶜ (@SimpleGraph.fintypeEdgeSet (Fin n) Gᶜ Sym2.instFintype (fun a b => Classical.propDecidable (Gᶜ.Adj a b)))) ≤ 5 := by
    convert hGcard
  have hHcard' : @Finset.card (Sym2 (Fin n))
      (@SimpleGraph.edgeFinset (Fin n) Hᶜ (@SimpleGraph.fintypeEdgeSet (Fin n) Hᶜ Sym2.instFintype (fun a b => Classical.propDecidable (Hᶜ.Adj a b)))) ≤ 5 := by
    rw [gS1_eq_two_mul_card_edges, gS1_eq_two_mul_card_edges] at hS1
    omega
  obtain ⟨idx₁, hc₁⟩ := exists_compress_canon Gᶜ hGcard'
  obtain ⟨idx₂, hc₂⟩ := exists_compress_canon Hᶜ hHcard'
  have hinvs₁ := invariants_eq_of_compressIso hc₁
  have hinvs₂ := invariants_eq_of_compressIso hc₂
  have hci₁ := canonGraph_invs idx₁
  have hci₂ := canonGraph_invs idx₂
  have hidx : idx₁ = idx₂ := by
    apply canonIdx_eq_of_rels hn (show n - k ≤ n - 1 by omega)
    · rw [← hci₁.1, ← hci₂.1, ← hinvs₁.1, ← hinvs₂.1]; exact hS1
    · rw [← hci₁.2.2.1, ← hci₂.2.2.1, ← hinvs₁.2.1, ← hinvs₂.2.1]; exact hS2
    · rw [← hci₁.2.2.2.1, ← hci₂.2.2.2.1, ← hci₁.2.2.2.2.2.2.1, ← hci₂.2.2.2.2.2.2.1,
        ← hinvs₁.2.2.1, ← hinvs₂.2.2.1, ← hinvs₁.2.2.2.2.2.1, ← hinvs₂.2.2.2.2.2.1]
      exact hc3
    · rw [← hci₁.1,
        ← hci₁.2.2.2.1, ← hci₂.2.2.2.1,
        ← hci₁.2.2.2.2.1, ← hci₂.2.2.2.2.1,
        ← hci₁.2.2.2.2.2.1, ← hci₂.2.2.2.2.2.1,
        ← hci₁.2.2.2.2.2.2.1, ← hci₂.2.2.2.2.2.2.1,
        ← hci₁.2.2.2.2.2.2.2.1, ← hci₂.2.2.2.2.2.2.2.1,
        ← hci₁.2.2.2.2.2.2.2.2, ← hci₂.2.2.2.2.2.2.2.2,
        ← hinvs₁.1,
        ← hinvs₁.2.2.1, ← hinvs₂.2.2.1,
        ← hinvs₁.2.2.2.1, ← hinvs₂.2.2.2.1,
        ← hinvs₁.2.2.2.2.1, ← hinvs₂.2.2.2.2.1,
        ← hinvs₁.2.2.2.2.2.1, ← hinvs₂.2.2.2.2.2.1,
        ← hinvs₁.2.2.2.2.2.2.1, ← hinvs₂.2.2.2.2.2.2.1,
        ← hinvs₁.2.2.2.2.2.2.2, ← hinvs₂.2.2.2.2.2.2.2]
      exact hc4
  subst hidx
  exact iso_of_compl_iso (iso_of_compressIso_same hc₁ hc₂)

end Sec5b

end OMA.Proof_2607_19411

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19411.main :=
  OMA.Proof_2607_19411.main_proved
