import OMAStatements.S_oeis_a368235
import Mathlib

/-!
Proof of `OMA.S_oeis_a368235.main`: every complex zero `z` of `R(n, -x)` has `Re(z) = 1/2`.

Under the substitution `x = -(1 + i t) / 2`, we have `R(n, -(1 + i t) / 2) = i^n * P_n(t)`, where
`P_0(t) = 1` and `P_{n+1}(t) = (1 + t^2) P_n'(t) - (2n + 1) t P_n(t)` is a real polynomial of
degree `n` with leading coefficient `(-1)^n n!`. Writing `g_n(t) = P_n(t) (1 + t^2)^{-(n + 1/2)}`,
we have `g_n'(t) = g_{n+1}(t)` and `g_n(t) -> 0` as `t -> ±∞`. For `n ≥ 1`, induction using
Rolle's theorem shows `P_n` has `n` distinct real roots, exhausting `deg P_n = n`, so every complex
root `t` of `P_n` is real and hence `Re(z) = 1/2`.
-/

namespace OeisA368235Proof

open OMA.S_oeis_a368235 Polynomial Filter Topology

/-! ### Polynomial recurrence and complex substitution -/

private lemma T_zero_right (n : ℕ) : T n 0 = ((2 * n).choose n * n.factorial : ℚ) / 2 ^ n := by
  simp [T]; ring

private lemma T_succ_zero (n : ℕ) : T (n + 1) 0 = (2 * (n : ℚ) + 1) * T n 0 := by
  rw [T_zero_right, T_zero_right]
  have h1 : (2 * (n + 1)).choose (n + 1) * (n + 1).factorial ^ 2 =
      (2 * (n + 1)) * (2 * n + 1) * ((2 * n).choose n * n.factorial ^ 2) := by
    have ha := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 ≤ 2 * (n + 1))
    have hb := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
    simp only [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at ha
    simp only [show 2 * n - n = n by omega] at hb
    calc (2 * (n + 1)).choose (n + 1) * (n + 1).factorial ^ 2
        = (2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial := by ring
      _ = (2 * (n + 1)).factorial := ha
      _ = (2 * (n + 1)) * (2 * n + 1) * (2 * n).factorial := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
      _ = (2 * (n + 1)) * (2 * n + 1) * ((2 * n).choose n * n.factorial * n.factorial) := by
          rw [hb]
      _ = (2 * (n + 1)) * (2 * n + 1) * ((2 * n).choose n * n.factorial ^ 2) := by ring
  have h1q : ((2 * (n + 1)).choose (n + 1) : ℚ) * ((n + 1).factorial : ℚ) ^ 2 =
      2 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℚ) * (n.factorial : ℚ) ^ 2) := by
    exact_mod_cast h1
  have hfn : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
  have h2n : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
  have h2n0 : (2 : ℚ) ^ n ≠ 0 := by positivity
  rw [mul_div_assoc', div_eq_div_iff h2n h2n0]
  have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hpow : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by ring
  apply mul_right_cancel₀ hfn
  calc ((2 * (n + 1)).choose (n + 1) : ℚ) * ((n + 1).factorial : ℚ) * (2 : ℚ) ^ n *
          ((n + 1).factorial : ℚ)
      = (((2 * (n + 1)).choose (n + 1) : ℚ) * ((n + 1).factorial : ℚ) ^ 2) * (2 : ℚ) ^ n := by
          ring
    _ = 2 * ((n : ℚ) + 1) * (2 * (n : ℚ) + 1) *
          (((2 * n).choose n : ℚ) * (n.factorial : ℚ) ^ 2) * (2 : ℚ) ^ n := by rw [h1q]
    _ = (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℚ) * (n.factorial : ℚ)) * (2 * (2 : ℚ) ^ n) *
          (((n : ℚ) + 1) * (n.factorial : ℚ)) := by ring
    _ = (2 * (n : ℚ) + 1) * (((2 * n).choose n : ℚ) * (n.factorial : ℚ)) * (2 : ℚ) ^ (n + 1) *
          ((n + 1).factorial : ℚ) := by rw [← hpow, ← hfac]

private lemma T_eq_zero_of_lt {n k : ℕ} (hk : n < k) : T n k = 0 := by
  simp [T, Nat.choose_eq_zero_of_lt hk]

private lemma T_succ_succ (n : ℕ) : T (n + 1) (n + 1) = 2 * ((n : ℚ) + 1) * T n n := by
  simp only [T, Nat.choose_self, Nat.sub_self]
  rw [Nat.factorial_succ]
  push_cast
  ring

private lemma T_rec (n k : ℕ) (hk : 1 ≤ k) :
    T (n + 1) k = (2 * (n : ℚ) + 1 - 2 * k) * T n k +
      2 * (2 * (n : ℚ) - k + 2) * T n (k - 1) := by
  rcases lt_trichotomy k (n + 1) with hlt | rfl | hgt
  · have hkn : k ≤ n := by omega
    have hk1 : k - 1 ≤ n := by omega
    have hA : (n.choose k : ℚ) = (n.factorial : ℚ) / ((k.factorial : ℚ) * ((n - k).factorial : ℚ)) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hkn :
        n.choose k * (k.factorial * (n - k).factorial) = n.factorial)
    have hB : (n.choose (k - 1) : ℚ) =
        (n.factorial : ℚ) / (((k - 1).factorial : ℚ) * ((n - (k - 1)).factorial : ℚ)) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hk1 :
        n.choose (k - 1) * ((k - 1).factorial * (n - (k - 1)).factorial) = n.factorial)
    have hC : ((n + 1).choose k : ℚ) =
        ((n + 1).factorial : ℚ) / ((k.factorial : ℚ) * ((n + 1 - k).factorial : ℚ)) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (by simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n + 1) :
        (n + 1).choose k * (k.factorial * (n + 1 - k).factorial) = (n + 1).factorial)
    have hD : ((2 * n - 2 * k).choose (n - k) : ℚ) =
        ((2 * n - 2 * k).factorial : ℚ) / ((n - k).factorial : ℚ) ^ 2 := by
      rw [eq_div_iff (by positivity)]
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n - k ≤ 2 * n - 2 * k)
      rw [show 2 * n - 2 * k - (n - k) = n - k by omega] at this
      exact_mod_cast (by simpa [sq, mul_assoc] using this :
        (2 * n - 2 * k).choose (n - k) * (n - k).factorial ^ 2 = (2 * n - 2 * k).factorial)
    have hE : ((2 * n - 2 * (k - 1)).choose (n - (k - 1)) : ℚ) =
        ((2 * n - 2 * (k - 1)).factorial : ℚ) / ((n - (k - 1)).factorial : ℚ) ^ 2 := by
      rw [eq_div_iff (by positivity)]
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n - (k - 1) ≤ 2 * n - 2 * (k - 1))
      rw [show 2 * n - 2 * (k - 1) - (n - (k - 1)) = n - (k - 1) by omega] at this
      exact_mod_cast (by simpa [sq, mul_assoc] using this :
        (2 * n - 2 * (k - 1)).choose (n - (k - 1)) * (n - (k - 1)).factorial ^ 2 =
          (2 * n - 2 * (k - 1)).factorial)
    have hF : ((2 * (n + 1) - 2 * k).choose (n + 1 - k) : ℚ) =
        ((2 * (n + 1) - 2 * k).factorial : ℚ) / ((n + 1 - k).factorial : ℚ) ^ 2 := by
      rw [eq_div_iff (by positivity)]
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n + 1 - k ≤ 2 * (n + 1) - 2 * k)
      rw [show 2 * (n + 1) - 2 * k - (n + 1 - k) = n + 1 - k by omega] at this
      exact_mod_cast (by simpa [sq, mul_assoc] using this :
        (2 * (n + 1) - 2 * k).choose (n + 1 - k) * (n + 1 - k).factorial ^ 2 =
          (2 * (n + 1) - 2 * k).factorial)
    have hfk : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hfmk : ((n + 1 - k).factorial : ℚ) = ((n : ℚ) + 1 - k) * ((n - k).factorial : ℚ) := by
      have hsub : ((n - k : ℕ) : ℚ) = (n : ℚ) - k := by rw [Nat.cast_sub hkn]
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
      push_cast
      rw [hsub]
      ring
    have hfmk' : ((n - (k - 1)).factorial : ℚ) = ((n + 1 - k).factorial : ℚ) := by
      rw [show n - (k - 1) = n + 1 - k by omega]
    have h2mk : ((2 * (n + 1) - 2 * k).factorial : ℚ) =
        2 * ((n : ℚ) + 1 - k) * (2 * (n : ℚ) + 1 - 2 * k) * ((2 * n - 2 * k).factorial : ℚ) := by
      have hsub : ((2 * n - 2 * k : ℕ) : ℚ) = 2 * (n : ℚ) - 2 * k := by
        rw [Nat.cast_sub (by omega : 2 * k ≤ 2 * n)]; push_cast; ring
      rw [show 2 * (n + 1) - 2 * k = (2 * n - 2 * k) + 2 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      rw [hsub]
      ring
    have h2mk' : ((2 * n - 2 * (k - 1)).factorial : ℚ) = ((2 * (n + 1) - 2 * k).factorial : ℚ) := by
      rw [show 2 * n - 2 * (k - 1) = 2 * (n + 1) - 2 * k by omega]
    have hfn1 : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h4k : (4 : ℚ) ^ k = 4 * (4 : ℚ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    have h2n1 : (2 : ℚ) ^ (n + 1) = 2 * (2 : ℚ) ^ n := by ring
    simp only [T]
    rw [hA, hB, hC, hD, hE, hF, hfmk', h2mk', h2mk, hfmk, hfk, hfn1, h4k, h2n1]
    have hp1 : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
    have hp2 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
    have hp3 : (2 : ℚ) ^ n ≠ 0 := by positivity
    have hp4 : ((n : ℚ) + 1 - k) ≠ 0 := by
      have : (k : ℚ) ≤ n := by exact_mod_cast hkn
      linarith
    have hp5 : (k : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ k := by exact_mod_cast hk
      linarith
    field_simp
    ring
  · rw [T_succ_succ, T_eq_zero_of_lt (by omega : n < n + 1), mul_zero, zero_add]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [T_eq_zero_of_lt hgt, T_eq_zero_of_lt (by omega), T_eq_zero_of_lt (by omega)]
    ring

private lemma R_coeff (n k : ℕ) : (R n).coeff k = if k ≤ n then T n k else 0 := by
  simp only [R, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

private lemma R_rec (n : ℕ) :
    R (n + 1) = -2 * (X ^ 2 + X) * (R n).derivative + C (2 * (n : ℚ) + 1) * (2 * X + 1) * R n := by
  ext k
  have hlin : (-2 * (X ^ 2 + X) * (R n).derivative + C (2 * (n : ℚ) + 1) * (2 * X + 1) * R n).coeff k =
      -2 * (X ^ 2 * (R n).derivative).coeff k - 2 * (X * (R n).derivative).coeff k +
        2 * (2 * (n : ℚ) + 1) * (X * R n).coeff k + (2 * (n : ℚ) + 1) * (R n).coeff k := by
    have hpoly : -2 * (X ^ 2 + X) * (R n).derivative + C (2 * (n : ℚ) + 1) * (2 * X + 1) * R n =
        C (-2 : ℚ) * (X ^ 2 * (R n).derivative) + C (-2 : ℚ) * (X * (R n).derivative) +
          C (2 * (2 * (n : ℚ) + 1)) * (X * R n) + C (2 * (n : ℚ) + 1) * R n := by
      simp only [map_neg, map_add, map_mul, map_ofNat]
      ring
    rw [hpoly]
    simp only [coeff_add, coeff_C_mul]
    ring
  rw [hlin, R_coeff]
  cases k with
  | zero =>
      simp only [Nat.zero_le, ↓reduceIte, coeff_X_pow_mul', coeff_X_mul_zero, mul_zero,
        sub_zero, add_zero]
      rw [R_coeff]
      simp [T_succ_zero]
  | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have h1 : (X ^ 2 * (R n).derivative).coeff (k + 1) =
          if k = 0 then 0 else (k : ℚ) * (R n).coeff k := by
        cases k with
        | zero => simp [coeff_X_pow_mul']
        | succ k' =>
            rw [show k' + 1 + 1 = k' + 2 by omega, coeff_X_pow_mul, coeff_derivative]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.cast_add, Nat.cast_one]
            ring
      have h2 : (X * (R n).derivative).coeff (k + 1) = ((k : ℚ) + 1) * (R n).coeff (k + 1) := by
        rw [coeff_X_mul, coeff_derivative]
        ring
      have h3 : (X * R n).coeff (k + 1) = (R n).coeff k := coeff_X_mul _ _
      rw [h1, h2, h3, R_coeff, R_coeff]
      by_cases hk : k + 1 ≤ n + 1
      · simp only [hk, ↓reduceIte]
        have hkn : k ≤ n := by omega
        simp only [hkn, ↓reduceIte]
        rw [T_rec n (k + 1) hk1]
        simp only [Nat.add_sub_cancel]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte, CharP.cast_eq_zero, mul_zero, zero_add]
          by_cases h1n : 1 ≤ n
          · simp only [h1n, ↓reduceIte]; push_cast; ring
          · have hn0 : n = 0 := by omega
            subst hn0
            simp only [show ¬ 1 ≤ 0 by omega, ↓reduceIte, T_eq_zero_of_lt (by omega : 0 < 1)]
            norm_num
        · simp only [hk0, ↓reduceIte]
          by_cases hkn1 : k + 1 ≤ n
          · simp only [hkn1, ↓reduceIte]; push_cast; ring
          · have hkn_eq : n < k + 1 := by omega
            simp only [show ¬ k + 1 ≤ n by omega, ↓reduceIte, T_eq_zero_of_lt hkn_eq]
            push_cast; ring
      · simp only [hk, ↓reduceIte]
        have hkn : ¬ k ≤ n := by omega
        have hkn1 : ¬ k + 1 ≤ n := by omega
        simp only [hkn, hkn1, ↓reduceIte, mul_zero, ite_self, sub_zero, add_zero]

private noncomputable def P : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => (1 + X ^ 2) * (P n).derivative - C (2 * (n : ℝ) + 1) * X * P n

private lemma R_eval_subst (n : ℕ) :
    ((R n).map (algebraMap ℚ ℂ)).comp (C (-1 / 2 : ℂ) - C (Complex.I / 2) * X) =
      C (Complex.I ^ n) * (P n).map (algebraMap ℝ ℂ) := by
  let g : ℂ[X] := C (-1 / 2 : ℂ) - C (Complex.I / 2) * X
  change ((R n).map (algebraMap ℚ ℂ)).comp g = _
  have hg_deriv : g.derivative = C (-Complex.I / 2) := by
    simp [g, derivative_sub, derivative_C, derivative_mul, derivative_X]
    rw [← map_neg]; congr 1; ring
  have hg_fac : g = C (1 / 2 : ℂ) * (-1 - C Complex.I * X) := by
    have ha : C (-1 / 2 : ℂ) = -C (1 / 2 : ℂ) := by rw [← map_neg, neg_div]
    have hb : C (Complex.I / 2 : ℂ) = C (1 / 2 : ℂ) * C Complex.I := by
      rw [← map_mul]; congr 1; ring
    rw [show g = C (-1 / 2 : ℂ) - C (Complex.I / 2) * X by rfl, ha, hb]
    ring
  have h1g2 : -2 * (g ^ 2 + g) = C (1 / 2 : ℂ) * (1 + X ^ 2) := by
    have h1_half : (1 : ℂ[X]) = C (1 / 2 : ℂ) * 2 := by
      rw [show (2 : ℂ[X]) = C 2 by rw [map_ofNat], ← map_mul]; norm_num
    have hg1_fac : g + 1 = C (1 / 2 : ℂ) * (1 - C Complex.I * X) := by
      calc g + 1 = C (1 / 2 : ℂ) * (-1 - C Complex.I * X) + C (1 / 2 : ℂ) * 2 := by
            rw [hg_fac, ← h1_half]
        _ = C (1 / 2 : ℂ) * (1 - C Complex.I * X) := by ring
    have hcI : C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hc12 : (-2 : ℂ[X]) * C (1 / 2 : ℂ) * C (1 / 2 : ℂ) = -C (1 / 2 : ℂ) := by
      rw [show (-2 : ℂ[X]) = C (-2) by rw [map_neg, map_ofNat], ← map_mul, ← map_mul, ← map_neg]
      congr 1; norm_num
    calc -2 * (g ^ 2 + g) = (-2 * g) * (g + 1) := by ring
      _ = (-2 * C (1 / 2 : ℂ) * C (1 / 2 : ℂ)) *
            ((-1 - C Complex.I * X) * (1 - C Complex.I * X)) := by
          rw [hg1_fac, hg_fac]; ring
      _ = -C (1 / 2 : ℂ) * (-1 + C Complex.I ^ 2 * X ^ 2) := by rw [hc12]; ring
      _ = C (1 / 2 : ℂ) * (1 + X ^ 2) := by rw [hcI]; ring
  have h2g1 : (2 * g + 1) = -C Complex.I * X := by
    have h2_half : (2 : ℂ[X]) * C (1 / 2 : ℂ) = 1 := by
      rw [show (2 : ℂ[X]) = C 2 by rw [map_ofNat], ← map_mul]; norm_num
    calc 2 * g + 1 = (2 * C (1 / 2 : ℂ)) * (-1 - C Complex.I * X) + 1 := by
          rw [hg_fac]; ring
      _ = 1 * (-1 - C Complex.I * X) + 1 := by rw [h2_half]
      _ = -C Complex.I * X := by ring
  induction n with
  | zero =>
      have hR0 : R 0 = 1 := by
        ext k
        rw [R_coeff]
        cases k with
        | zero => simp [T]
        | succ k => simp [coeff_one]
      simp [hR0, P]
  | succ n ih =>
      have hmap : (R (n + 1)).map (algebraMap ℚ ℂ) =
          -2 * (X ^ 2 + X) * ((R n).map (algebraMap ℚ ℂ)).derivative +
            C (2 * (n : ℂ) + 1) * (2 * X + 1) * ((R n).map (algebraMap ℚ ℂ)) := by
        rw [R_rec]
        simp only [Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_neg, Polynomial.map_ofNat, Polynomial.map_one,
          Polynomial.map_pow, Polynomial.map_X, Polynomial.map_natCast,
          Polynomial.derivative_map, map_add, map_mul, map_ofNat, map_natCast, map_one]
      rw [hmap]
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.neg_comp,
        Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.one_comp, Polynomial.ofNat_comp, Nat.cast_ofNat]
      have hchain : (((R n).map (algebraMap ℚ ℂ)).comp g).derivative =
          (((R n).map (algebraMap ℚ ℂ)).derivative.comp g) * C (-Complex.I / 2) := by
        rw [Polynomial.derivative_comp, hg_deriv, mul_comm]
      have hcomp_deriv : ((R n).map (algebraMap ℚ ℂ)).derivative.comp g =
          (((R n).map (algebraMap ℚ ℂ)).comp g).derivative * C (2 * Complex.I) := by
        have hmul : C (-Complex.I / 2) * C (2 * Complex.I) = (1 : ℂ[X]) := by
          rw [← map_mul, show (-Complex.I / 2) * (2 * Complex.I) = 1 by
            calc (-Complex.I / 2) * (2 * Complex.I) = -(Complex.I ^ 2) := by ring
              _ = 1 := by rw [Complex.I_sq]; ring, map_one]
        calc ((R n).map (algebraMap ℚ ℂ)).derivative.comp g
            = ((R n).map (algebraMap ℚ ℂ)).derivative.comp g * (C (-Complex.I / 2) * C (2 * Complex.I)) := by
              rw [hmul, mul_one]
          _ = (((R n).map (algebraMap ℚ ℂ)).derivative.comp g * C (-Complex.I / 2)) * C (2 * Complex.I) := by
              ring
          _ = (((R n).map (algebraMap ℚ ℂ)).comp g).derivative * C (2 * Complex.I) := by
              rw [← hchain]
      rw [hcomp_deriv, h1g2, h2g1, ih]
      have hderiv_ih : (C (Complex.I ^ n) * (P n).map (algebraMap ℝ ℂ)).derivative =
          C (Complex.I ^ n) * (P n).derivative.map (algebraMap ℝ ℂ) := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_map]
      rw [hderiv_ih]
      have hP_map : (P (n + 1)).map (algebraMap ℝ ℂ) =
          (1 + X ^ 2) * (P n).derivative.map (algebraMap ℝ ℂ) -
            C (2 * (n : ℂ) + 1) * X * (P n).map (algebraMap ℝ ℂ) := by
        simp only [P, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add,
          Polynomial.map_one, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
        norm_num
      rw [hP_map]
      have hI1 : C (Complex.I ^ (n + 1)) = C Complex.I * C (Complex.I ^ n) := by
        rw [← map_mul, pow_succ']
      have hhalf2 : C (1 / 2 : ℂ) * C (2 * Complex.I) = C Complex.I := by
        rw [← map_mul]; congr 1; ring
      calc C (1 / 2 : ℂ) * (1 + X ^ 2) * (C (Complex.I ^ n) * (P n).derivative.map (algebraMap ℝ ℂ) * C (2 * Complex.I)) +
            C (2 * (n : ℂ) + 1) * (-C Complex.I * X) * (C (Complex.I ^ n) * (P n).map (algebraMap ℝ ℂ))
          = (C (1 / 2 : ℂ) * C (2 * Complex.I)) * C (Complex.I ^ n) *
              ((1 + X ^ 2) * (P n).derivative.map (algebraMap ℝ ℂ)) -
              (C Complex.I * C (Complex.I ^ n)) *
                (C (2 * (n : ℂ) + 1) * X * (P n).map (algebraMap ℝ ℂ)) := by ring
        _ = C (Complex.I ^ (n + 1)) *
              ((1 + X ^ 2) * (P n).derivative.map (algebraMap ℝ ℂ) -
                C (2 * (n : ℂ) + 1) * X * (P n).map (algebraMap ℝ ℂ)) := by
            rw [hhalf2, ← hI1]; ring

/-! ### Degree, Rolle's theorem, and real-rootedness of `P n` -/

private lemma P_natDegree_le_and_coeff (n : ℕ) :
    (P n).natDegree ≤ n ∧ (P n).coeff n = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
      have hcoeff_gt : ∀ k, n < k → (P n).coeff k = 0 :=
        fun k hk => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 hk)
      have hrec : ∀ k, (P (n + 1)).coeff k =
          (P n).derivative.coeff k + (X ^ 2 * (P n).derivative).coeff k -
            (2 * (n : ℝ) + 1) * (X * P n).coeff k := by
        intro k
        simp only [P, coeff_sub, coeff_add, one_add_mul, mul_assoc, coeff_C_mul]
      constructor
      · rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [hrec]
        have hk2 : 2 ≤ k := by omega
        rw [show k = (k - 2) + 2 by omega, coeff_derivative,
          coeff_X_pow_mul, coeff_derivative,
          show k - 2 + 2 = (k - 2 + 1) + 1 by omega, coeff_X_mul]
        rw [hcoeff_gt _ (by omega), hcoeff_gt _ (by omega)]
        ring
      · rw [hrec]
        have h0 : (P n).derivative.coeff (n + 1) = 0 := by
          rw [coeff_derivative, hcoeff_gt _ (by omega)]
          ring
        have h1 : (X ^ 2 * (P n).derivative).coeff (n + 1) = (n : ℝ) * (P n).coeff n := by
          cases n with
          | zero => simp [P]
          | succ m =>
              rw [show (m + 1 + 1) = m + 2 by omega, coeff_X_pow_mul, coeff_derivative]
              push_cast; ring
        have h2 : (X * P n).coeff (n + 1) = (P n).coeff n := coeff_X_mul _ _
        rw [h0, h1, h2, ih.2, Nat.factorial_succ, pow_succ']
        push_cast
        ring

private lemma P_natDegree (n : ℕ) : (P n).natDegree = n := by
  have ⟨hle, hcoeff⟩ := P_natDegree_le_and_coeff n
  apply le_antisymm hle
  apply le_natDegree_of_ne_zero
  rw [hcoeff]
  exact mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

private lemma P_ne_zero (n : ℕ) : P n ≠ 0 := by
  intro h
  have := (P_natDegree_le_and_coeff n).2
  rw [h, coeff_zero] at this
  have hne : (-1 : ℝ) ^ n * (n.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact hne this.symm

private noncomputable def gFn (n : ℕ) (x : ℝ) : ℝ :=
  (P n).eval x * (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2)

private lemma gFn_eq_zero_iff (n : ℕ) (x : ℝ) : gFn n x = 0 ↔ (P n).eval x = 0 := by
  have hpos : 0 < (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  rw [gFn, mul_eq_zero, or_iff_left hpos.ne']

private lemma hasDerivAt_gFn (n : ℕ) (x : ℝ) : HasDerivAt (gFn n) (gFn (n + 1) x) x := by
  have hu_pos : 0 < 1 + x ^ 2 := by positivity
  have hu : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * x) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x)).congr_deriv ?_
    norm_num
  have hrpow : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ (-(n : ℝ) - 1 / 2))
      ((-(n : ℝ) - 1 / 2) * (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2 - 1) * (2 * x)) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).comp x hu
  have hP : HasDerivAt (fun t : ℝ => (P n).eval t) ((P n).derivative.eval x) x :=
    (P n).hasDerivAt x
  have hprod := hP.mul hrpow
  refine hprod.congr_deriv ?_
  have hexp : -(n : ℝ) - 1 / 2 = 1 + (-(n : ℝ) - 3 / 2) := by ring
  have hrpow_split : (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2) =
      (1 + x ^ 2) * (1 + x ^ 2) ^ (-(n : ℝ) - 3 / 2) := by
    rw [hexp, Real.rpow_add hu_pos, Real.rpow_one]
  have hexp2 : -(n : ℝ) - 1 / 2 - 1 = -(n : ℝ) - 3 / 2 := by ring
  have hexp3 : -((n + 1 : ℕ) : ℝ) - 1 / 2 = -(n : ℝ) - 3 / 2 := by push_cast; ring
  simp only [gFn, P, eval_sub, eval_mul, eval_add, eval_one, eval_pow, eval_X, eval_C]
  rw [hrpow_split, hexp2, hexp3]
  ring

private lemma continuous_gFn (n : ℕ) : Continuous (gFn n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gFn n x).continuousAt

private lemma tendsto_gFn_abs (n : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ |x| → |gFn n x| ≤ C / |x| := by
  let C : ℝ := ∑ k ∈ Finset.range (n + 1), |(P n).coeff k|
  refine ⟨C, fun x hx => ?_⟩
  have hx_pos : 0 < |x| := by linarith
  have hP_bd : |(P n).eval x| ≤ C * |x| ^ n := by
    rw [eval_eq_sum_range, P_natDegree]
    calc |∑ k ∈ Finset.range (n + 1), (P n).coeff k * x ^ k|
        ≤ ∑ k ∈ Finset.range (n + 1), |(P n).coeff k * x ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (n + 1), |(P n).coeff k| * |x| ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ k ∈ Finset.range (n + 1), |(P n).coeff k| * |x| ^ n := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkn : k ≤ n := Finset.mem_range_succ_iff.mp hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hkn) (abs_nonneg _)
      _ = C * |x| ^ n := by rw [← Finset.sum_mul]
  have hbase_le : x ^ 2 ≤ 1 + x ^ 2 := by linarith
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hx_pos)
  have hrpow_le : (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2) ≤ (x ^ 2) ^ (-(n : ℝ) - 1 / 2) :=
    Real.rpow_le_rpow_of_nonpos hx2_pos hbase_le (by linarith)
  have hrpow_x : (x ^ 2) ^ (-(n : ℝ) - 1 / 2) = |x| ^ (-2 * (n : ℝ) - 1) := by
    rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_mul (abs_nonneg x)]
    congr 1; ring
  have hcomb : |x| ^ n * |x| ^ (-2 * (n : ℝ) - 1) ≤ |x| ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast |x| n, ← Real.rpow_add hx_pos]
    apply Real.rpow_le_rpow_of_exponent_le hx
    linarith
  have hrpow_pos : 0 ≤ (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2) :=
    (Real.rpow_pos_of_pos (by positivity) _).le
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc |gFn n x|
      = |(P n).eval x| * (1 + x ^ 2) ^ (-(n : ℝ) - 1 / 2) := by
        rw [gFn, abs_mul, abs_of_nonneg hrpow_pos]
    _ ≤ (C * |x| ^ n) * |x| ^ (-2 * (n : ℝ) - 1) :=
        mul_le_mul hP_bd (hrpow_le.trans_eq hrpow_x) hrpow_pos (by positivity)
    _ = C * (|x| ^ n * |x| ^ (-2 * (n : ℝ) - 1)) := by ring
    _ ≤ C * |x| ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left hcomb hC_nonneg
    _ = C / |x| := by rw [Real.rpow_neg_one, div_eq_mul_inv]

private lemma tendsto_gFn_atTop (n : ℕ) : Tendsto (gFn n) atTop (nhds 0) := by
  obtain ⟨C, hC⟩ := tendsto_gFn_abs n
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_abs_atTop_atTop)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hax : 1 ≤ |x| := hx.trans (le_abs_self x)
  simpa [Real.norm_eq_abs] using hC x hax

private lemma tendsto_gFn_atBot (n : ℕ) : Tendsto (gFn n) atBot (nhds 0) := by
  obtain ⟨C, hC⟩ := tendsto_gFn_abs n
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := C)).div_atTop tendsto_abs_atBot_atTop)
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have hax : 1 ≤ |x| := by rw [abs_of_nonpos (by linarith)]; linarith
  simpa [Real.norm_eq_abs] using hC x hax

private lemma rolle_right (f f' : ℝ → ℝ) (a : ℝ) (ha : f a = 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (htend : Tendsto f atTop (nhds 0)) :
    ∃ c, a < c ∧ f' c = 0 := by
  by_cases hall : ∀ x, a < x → f x = 0
  · refine ⟨a + 1, by linarith, ?_⟩
    have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝 (a + 1)] f := by
      filter_upwards [Ioi_mem_nhds (by linarith : a < a + 1)] with x hx
      exact (hall x hx).symm
    exact ((hderiv (a + 1)).congr_of_eventuallyEq hev).unique (hasDerivAt_const (a + 1) 0)
  · push Not at hall
    rcases hall with ⟨b, hab, hfb⟩
    have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend |f b| (abs_pos.mpr hfb)
    let M : ℝ := max b N + 1
    have hbM : b < M := by dsimp [M]; linarith [le_max_left b N]
    have haM : a ≤ M := by linarith
    have hNM : N ≤ M := by dsimp [M]; linarith [le_max_right b N]
    have hM_lt : |f M| < |f b| := by simpa [Real.dist_eq] using hN M hNM
    obtain ⟨c, hcIcc, hcmax⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, Set.left_mem_Icc.mpr haM⟩ hcont.abs.continuousOn
    have hbc : |f b| ≤ |f c| := hcmax ⟨hab.le, hbM.le⟩
    have hca : c ≠ a := by
      intro heq
      rw [heq, ha, abs_zero] at hbc
      exact (abs_pos.mpr hfb).not_ge hbc
    have hcM : c ≠ M := by
      intro heq
      rw [heq] at hbc
      linarith
    have hcIoo : c ∈ Set.Ioo a M :=
      ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcM⟩
    refine ⟨c, hcIoo.1, ?_⟩
    have hloc_abs : IsLocalMax (fun x => |f x|) c := by
      filter_upwards [Ioo_mem_nhds hcIoo.1 hcIoo.2] with x hx
      exact hcmax ⟨hx.1.le, hx.2.le⟩
    by_cases hfc : 0 ≤ f c
    · have hloc' : IsLocalMax f c := by
        filter_upwards [hloc_abs] with x hx
        have h1 : f x ≤ |f x| := le_abs_self (f x)
        have h2 : |f c| = f c := abs_of_nonneg hfc
        linarith
      exact hloc'.hasDerivAt_eq_zero (hderiv c)
    · have hfc_neg : f c < 0 := lt_of_not_ge hfc
      have hloc' : IsLocalMin f c := by
        filter_upwards [hloc_abs] with x hx
        have h1 : -f x ≤ |f x| := neg_le_abs (f x)
        have h2 : |f c| = -f c := abs_of_neg hfc_neg
        linarith
      exact hloc'.hasDerivAt_eq_zero (hderiv c)

private lemma rolle_left (f f' : ℝ → ℝ) (a : ℝ) (ha : f a = 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (htend : Tendsto f atBot (nhds 0)) :
    ∃ c, c < a ∧ f' c = 0 := by
  have hderiv' : ∀ x, HasDerivAt (fun t => f (-t)) (-f' (-x)) x := fun x => by
    refine ((hderiv (-x)).comp x (hasDerivAt_neg x)).congr_deriv ?_
    ring
  have htend' : Tendsto (fun t => f (-t)) atTop (nhds 0) :=
    htend.comp tendsto_neg_atTop_atBot
  obtain ⟨c', hc', hfc'⟩ := rolle_right (fun t => f (-t)) (fun x => -f' (-x)) (-a)
    (by simpa using ha) hderiv' htend'
  exact ⟨-c', by linarith, by linarith⟩

private lemma P_real_roots :
    ∀ n : ℕ, 1 ≤ n → ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i, (P n).eval (r i) = 0
  | 0, hn => False.elim (by omega)
  | 1, _ => by
      refine ⟨fun _ => 0, ?_, ?_⟩
      · intro i j hij
        omega
      · intro _
        simp [P]
  | n + 2, _ => by
      obtain ⟨r, hr_mono, hr_root⟩ := P_real_roots (n + 1) (by omega)
      have hg_root : ∀ i : Fin (n + 1), gFn (n + 1) (r i) = 0 := fun i =>
        (gFn_eq_zero_iff (n + 1) (r i)).mpr (hr_root i)
      obtain ⟨s0, hs0_lt, hs0_g⟩ :=
        rolle_left (gFn (n + 1)) (gFn (n + 2)) (r 0) (hg_root 0)
          (hasDerivAt_gFn (n + 1)) (tendsto_gFn_atBot (n + 1))
      obtain ⟨s_last, hsl_gt, hsl_g⟩ :=
        rolle_right (gFn (n + 1)) (gFn (n + 2)) (r ⟨n, by omega⟩) (hg_root ⟨n, by omega⟩)
          (hasDerivAt_gFn (n + 1)) (tendsto_gFn_atTop (n + 1))
      have hmid : ∀ i : Fin n, ∃ m : ℝ, r ⟨i.1, by omega⟩ < m ∧ m < r ⟨i.1 + 1, by omega⟩ ∧
          gFn (n + 2) m = 0 := by
        intro i
        have hlt : r ⟨i.1, by omega⟩ < r ⟨i.1 + 1, by omega⟩ :=
          hr_mono (by simp [Fin.lt_def])
        obtain ⟨m, hmIoo, hmg⟩ := exists_hasDerivAt_eq_zero hlt
          (continuous_gFn (n + 1)).continuousOn
          ((hg_root ⟨i.1, by omega⟩).trans (hg_root ⟨i.1 + 1, by omega⟩).symm)
          (fun x _ => hasDerivAt_gFn (n + 1) x)
        exact ⟨m, hmIoo.1, hmIoo.2, hmg⟩
      choose m hm_left hm_right hm_g using hmid
      let s : Fin (n + 2) → ℝ := fun j =>
        if hj0 : j.1 = 0 then s0
        else if hjlast : j.1 = n + 1 then s_last
        else m ⟨j.1 - 1, by omega⟩
      refine ⟨s, Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
      · intro j
        dsimp [s]
        by_cases hj0 : j.1 = 0
        · rw [dif_pos hj0]
          by_cases hn0 : n = 0
          · subst hn0
            rw [dif_pos (by omega : j.1 + 1 = 0 + 1)]
            have hr0 : r ⟨0, by omega⟩ = r 0 := congrArg r (Fin.ext rfl)
            linarith
          · rw [dif_neg (by omega : ¬ j.1 + 1 = n + 1)]
            have h0lt := hm_left ⟨0, by omega⟩
            have hr0 : r ⟨0, by omega⟩ = r 0 := congrArg r (Fin.ext rfl)
            have hm0 : m ⟨j.1, by omega⟩ = m ⟨0, by omega⟩ :=
              congrArg m (Fin.ext (by simp [hj0]))
            rw [hr0] at h0lt
            rw [hm0]
            linarith
        · have hj_last : ¬ j.1 = n + 1 := by omega
          rw [dif_neg hj0, dif_neg hj_last]
          by_cases hjlast : j.1 = n
          · rw [dif_pos (by omega : j.1 + 1 = n + 1)]
            have hrlast := hm_right ⟨j.1 - 1, by omega⟩
            have heq : r ⟨j.1 - 1 + 1, by omega⟩ = r ⟨n, by omega⟩ :=
              congrArg r (Fin.ext (by simp; omega))
            rw [heq] at hrlast
            linarith
          · rw [dif_neg (by omega : ¬ j.1 + 1 = n + 1)]
            have h1 := hm_right ⟨j.1 - 1, by omega⟩
            have h2 := hm_left ⟨j.1, by omega⟩
            have heq : r ⟨j.1 - 1 + 1, by omega⟩ = r ⟨j.1, by omega⟩ :=
              congrArg r (Fin.ext (by simp; omega))
            rw [heq] at h1
            linarith
      · intro j
        dsimp [s]
        split_ifs
        · exact (gFn_eq_zero_iff (n + 2) s0).mp hs0_g
        · exact (gFn_eq_zero_iff (n + 2) s_last).mp hsl_g
        · exact (gFn_eq_zero_iff (n + 2) _).mp (hm_g _)

private lemma P_complex_roots_real {n : ℕ} {t : ℂ} (ht : aeval t (P n) = 0) : t.im = 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [P] at ht
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨r, hr_mono, hr_root⟩ := P_real_roots n hn1
    let Q : ℂ[X] := (P n).map (algebraMap ℝ ℂ)
    have hQ_ne : Q ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr (P_ne_zero n)
    have hQ_deg : Q.natDegree = n := by
      rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, P_natDegree]
    let S : Finset ℂ := Finset.univ.image (fun i => (r i : ℂ))
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro w hw
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨i, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot, eval_map, ← aeval_def]
      change aeval (algebraMap ℝ ℂ (r i)) (P n) = 0
      rw [aeval_algebraMap_apply]
      simp [aeval_def, eval₂_id, hr_root i]
    have hS_card : S.card = n := by
      rw [Finset.card_image_of_injective _ (fun i j hij =>
        hr_mono.injective (Complex.ofReal_injective hij)), Finset.card_fin]
    have hQ_card : Q.roots.toFinset.card ≤ n := by
      calc Q.roots.toFinset.card
          ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := card_roots' Q
        _ = n := hQ_deg
    have hS_eq : S = Q.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have ht_mem : t ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot, eval_map, ← aeval_def]
      exact ht
    rw [← hS_eq] at ht_mem
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at ht_mem
    rcases ht_mem with ⟨i, rfl⟩
    simp

theorem main_proof : ∀ n : ℕ, ∀ z : ℂ, aeval (-z) (R n) = 0 → z.re = 1 / 2 := by
  intro n z hz
  let t : ℂ := -Complex.I * (2 * z - 1)
  have hsub : -1 / 2 - Complex.I / 2 * t = -z := by
    dsimp [t]
    calc -1 / 2 - Complex.I / 2 * (-Complex.I * (2 * z - 1))
        = -1 / 2 + (Complex.I ^ 2) / 2 * (2 * z - 1) := by ring
      _ = -1 / 2 + (-1) / 2 * (2 * z - 1) := by rw [Complex.I_sq]
      _ = -z := by ring
  have hcomp := congrArg (eval t) (R_eval_subst n)
  simp only [eval_comp, eval_sub, eval_C, eval_mul, eval_X, eval_map] at hcomp
  have hR_eval : (R n).eval₂ (algebraMap ℚ ℂ) (-1 / 2 - Complex.I / 2 * t) = aeval (-z) (R n) := by
    rw [hsub, aeval_def]
  rw [hR_eval, hz, eq_comm, mul_eq_zero] at hcomp
  have hIn : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  rcases hcomp with hIn0 | hPt
  · exact False.elim (hIn hIn0)
  · have ht_im : t.im = 0 := P_complex_roots_real (by simpa [aeval_def] using hPt)
    have htim : t.im = 1 - 2 * z.re := by
      simp [t]
    linarith

end OeisA368235Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a368235.main :=
  OeisA368235Proof.main_proof
