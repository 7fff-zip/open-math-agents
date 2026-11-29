import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `Erdos114.erdos_114.R1.H2.R1.H2.R1.H3`

Purely algebraic proof of `BetaRootLowerBound` (Zhang, Section 7): for `n ≥ 256`, `2 ≤ k`,
`256 * k ≤ 33 * n`, a centered monic polynomial `G : ℂ[X]` of degree `n` whose normalized `k`-th
derivative has roots `ξ : Fin (n - k) → ℂ` satisfying `‖ξ i‖ ≤ 577/1000` and
`∑ ‖ξ i‖ ≤ 229/100`, and any `z : ℂ` with `‖z‖ ≥ 19/20`, the derivative of the high-degree
truncation `H(z) = ∑_{j=0}^{n-k} G.coeff (n - j) * z^{n - j}` satisfies
`‖H'(z)‖ ≥ (24/25) * n * ‖z‖^(n - 1) * exp (-46/5)`.

Proof outline:
1. Express `H'(z) / (n * z^(n - 1)) = L (∏ i, (1 - (ξ i / z) * X))`, where `L` is the linear
   functional sending `X^r ↦ C(n - 1, r) / C(m, r)` (`m = n - k`).
2. Center at the harmonic mean `t₀ = m / (n - 1)` by factoring
   `1 - (ξ i / z) * X = (1 - ξ i / (t₀ * z)) * (1 + c i * (1 - t₀ * X))`, where
   `c i = ξ i / (t₀ * z - ξ i)`. Then
   `L (∏ i, (1 - (ξ i / z) * X)) = (∏ i, (1 - ξ i / (t₀ * z))) * ∑_{j=0}^m e_j(c) * μ_j`,
   with `μ_j = L ((1 - t₀ * X)^j)`.
3. Since `L` annihilates `(m * X - (n - 1)) * p + X * (1 - X) * p'` whenever `deg p < m`,
   evaluating at `p = (1 - t₀ * X)^(j - 1)` gives the exact three-term recurrence
   `(n - 1) * (m - j + 1) * μ_j = (j - 1) * (k - 1) * μ_{j - 2} - (j - 1) * (m + 2k - 2) * μ_{j - 1}`,
   with `μ_0 = 1`, `μ_1 = 0`.
4. Using `esymm_mean_bound` from the parent reduction and summing the recurrence on
   `b_j = C(m, j) * ((46/5) / m)^j * |μ_j|` for `3 ≤ j ≤ m` yields
   `∑_{j=2}^m b_j ≤ (40/37) * b_2 ≤ 1/37 < 1/25`, while
   `∏ i, ‖1 - ξ i / (t₀ * z)‖ ≥ exp (-4 * ∑ ‖ξ i‖) ≥ exp (-46/5)`.
-/

namespace Erdos114H3Proof

open Polynomial Finset
open OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1

/- ### Section 1: Binomial Coefficient Identities and Linear Functionals -/

private noncomputable def betaCoeff (n m r : ℕ) : ℝ :=
  ((n - 1).choose r : ℝ) / (m.choose r : ℝ)

private noncomputable def LReal (n m : ℕ) (p : ℝ[X]) : ℝ :=
  ∑ r ∈ range (m + 1), p.coeff r * betaCoeff n m r

private noncomputable def LComplex (n m : ℕ) (p : ℂ[X]) : ℂ :=
  ∑ r ∈ range (m + 1), p.coeff r * (betaCoeff n m r : ℂ)

private lemma LReal_add (n m : ℕ) (p q : ℝ[X]) :
    LReal n m (p + q) = LReal n m p + LReal n m q := by
  simp only [LReal, coeff_add, add_mul, sum_add_distrib]

private lemma LReal_C_mul (n m : ℕ) (a : ℝ) (p : ℝ[X]) :
    LReal n m (C a * p) = a * LReal n m p := by
  simp only [LReal, coeff_C_mul, mul_assoc, ← mul_sum]

private lemma LReal_sum {ι : Type*} (n m : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    LReal n m (∑ i ∈ s, f i) = ∑ i ∈ s, LReal n m (f i) := by
  simp only [LReal, finsetSum_coeff, sum_mul]
  exact sum_comm

private lemma LReal_X_pow (n m r : ℕ) (hr : r ≤ m) :
    LReal n m (X ^ r) = betaCoeff n m r := by
  unfold LReal
  simp only [coeff_X_pow, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range (m + 1)) r, if_pos (mem_range.mpr (by omega))]

private lemma LComplex_C_mul (n m : ℕ) (a : ℂ) (p : ℂ[X]) :
    LComplex n m (C a * p) = a * LComplex n m p := by
  simp only [LComplex, coeff_C_mul, mul_assoc, ← mul_sum]

private lemma LComplex_sum {ι : Type*} (n m : ℕ) (s : Finset ι) (f : ι → ℂ[X]) :
    LComplex n m (∑ i ∈ s, f i) = ∑ i ∈ s, LComplex n m (f i) := by
  simp only [LComplex, finsetSum_coeff, sum_mul]
  exact sum_comm

private lemma LComplex_map_ofReal (n m : ℕ) (p : ℝ[X]) :
    LComplex n m (p.map (Complex.ofRealHom)) = (LReal n m p : ℂ) := by
  unfold LComplex LReal
  push_cast
  refine sum_congr rfl fun r _ => ?_
  rw [coeff_map]
  rfl

private lemma betaCoeff_step (n m r : ℕ) (hr : r < m) (_hmn : m < n) :
    ((m - r : ℕ) : ℝ) * betaCoeff n m (r + 1) = ((n - 1 - r : ℕ) : ℝ) * betaCoeff n m r := by
  unfold betaCoeff
  have hcm0 : (m.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hcm1 : (m.choose (r + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hm_id : (m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      ((m - r : ℕ) : ℝ) * (m.choose r : ℝ) := by
    have h := Nat.choose_succ_right_eq m r
    have hR : (m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) = (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  have hn_id : ((n - 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      ((n - 1 - r : ℕ) : ℝ) * ((n - 1).choose r : ℝ) := by
    have h := Nat.choose_succ_right_eq (n - 1) r
    have hR : ((n - 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
        ((n - 1).choose r : ℝ) * ((n - 1 - r : ℕ) : ℝ) := by
      exact_mod_cast h
    linarith
  field_simp
  apply mul_right_cancel₀ hr1
  calc ((m - r : ℕ) : ℝ) * ((n - 1).choose (r + 1) : ℝ) * (m.choose r : ℝ) * ((r + 1 : ℕ) : ℝ)
      = ((m - r : ℕ) : ℝ) * (m.choose r : ℝ) * (((n - 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) := by ring
    _ = ((m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (((n - 1 - r : ℕ) : ℝ) * ((n - 1).choose r : ℝ)) := by
        rw [hm_id, hn_id]
    _ = (m.choose (r + 1) : ℝ) * ((n - 1 - r : ℕ) : ℝ) * ((n - 1).choose r : ℝ) * ((r + 1 : ℕ) : ℝ) := by ring

private lemma LReal_op_eq_zero (n m : ℕ) (hmn : m < n) (p : ℝ[X])
    (hdeg : ∀ r : ℕ, m ≤ r → p.coeff r = 0) :
    LReal n m ((C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * p + X * (1 - X) * p.derivative) = 0 := by
  have hp_eq : p = ∑ r ∈ range m, C (p.coeff r) * X ^ r := by
    ext j
    rw [finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j < m
    · rw [sum_ite_eq (range m) j, if_pos (mem_range.mpr hj)]
    · rw [sum_eq_zero (fun r hr => if_neg (by have := mem_range.mp hr; omega)), hdeg j (by omega)]
  have hderiv : p.derivative = ∑ r ∈ range m, C (p.coeff r) * (X ^ r : ℝ[X]).derivative := by
    conv_lhs => rw [hp_eq]
    rw [map_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [derivative_C_mul]
  have hmul1 : (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * p =
      ∑ r ∈ range m, (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * (C (p.coeff r) * X ^ r) := by
    conv_lhs => rw [hp_eq]
    rw [mul_sum]
  rw [hmul1, hderiv, mul_sum, ← sum_add_distrib, LReal_sum]
  refine sum_eq_zero fun r hr => ?_
  have hrm : r < m := mem_range.mp hr
  have hXderiv : X * (X ^ r : ℝ[X]).derivative = C (r : ℝ) * X ^ r := by
    cases r with
    | zero => simp
    | succ s =>
      rw [derivative_X_pow, C_eq_natCast]
      push_cast
      ring
  have hterm :
      (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * (C (p.coeff r) * X ^ r) +
        X * (1 - X) * (C (p.coeff r) * (X ^ r : ℝ[X]).derivative) =
      C (p.coeff r) * (C ((m - r : ℕ) : ℝ) * X ^ (r + 1) +
        C (-(((n - 1 - r : ℕ) : ℝ))) * X ^ r) := by
    have hsub1 : (C ((m - r : ℕ) : ℝ) : ℝ[X]) = C (m : ℝ) - C (r : ℝ) := by
      rw [Nat.cast_sub hrm.le, map_sub]
    have hsub2 : (C (-(((n - 1 - r : ℕ) : ℝ))) : ℝ[X]) = C (r : ℝ) - C ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n - 1), neg_sub, map_sub]
    rw [hsub1, hsub2]
    have hX1 : X * (1 - X) * (C (p.coeff r) * (X ^ r : ℝ[X]).derivative) =
        C (p.coeff r) * (1 - X) * (X * (X ^ r : ℝ[X]).derivative) := by ring
    rw [hX1, hXderiv]
    ring
  rw [hterm, LReal_C_mul, LReal_add, LReal_C_mul, LReal_C_mul,
    LReal_X_pow n m (r + 1) (by omega), LReal_X_pow n m r (by omega)]
  have hstep := betaCoeff_step n m r hrm hmn
  rw [hstep]
  ring

/- ### Section 2: Centered Moments `μ_j` and Three-Term Recurrence -/

private noncomputable def tZero (n m : ℕ) : ℝ :=
  (m : ℝ) / ((n - 1 : ℕ) : ℝ)

private noncomputable def mu (n m j : ℕ) : ℝ :=
  LReal n m ((1 - C (tZero n m) * X) ^ j)

private lemma mu_zero (n m : ℕ) : mu n m 0 = 1 := by
  unfold mu
  rw [pow_zero]
  have h := LReal_X_pow n m 0 (Nat.zero_le m)
  rw [pow_zero] at h
  rw [h]
  simp [betaCoeff]

private lemma mu_one (n m : ℕ) (hm : 1 ≤ m) (hmn : m < n) : mu n m 1 = 0 := by
  unfold mu tZero
  rw [pow_one, sub_eq_add_neg, show -(C ((m : ℝ) / ((n - 1 : ℕ) : ℝ)) * X) =
      C (-((m : ℝ) / ((n - 1 : ℕ) : ℝ))) * X by rw [map_neg]; ring,
    LReal_add, LReal_C_mul]
  have h0 : LReal n m 1 = 1 := by
    have h := LReal_X_pow n m 0 (Nat.zero_le m)
    rw [pow_zero] at h
    rw [h]; simp [betaCoeff]
  have h1 : LReal n m X = ((n - 1 : ℕ) : ℝ) / (m : ℝ) := by
    have h := LReal_X_pow n m 1 hm
    rw [pow_one] at h
    rw [h]; simp [betaCoeff]
  rw [h0, h1]
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

private lemma mu_recurrence (n k j : ℕ) (hk : 2 ≤ k) (hkn : k < n) (hj2 : 2 ≤ j) (hjm : j ≤ n - k) :
    let m := n - k
    ((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * mu n m j =
      ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2) -
      ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1) := by
  intro m
  set U : ℝ[X] := 1 - C (tZero n m) * X with hU_def
  have hm_pos : 1 ≤ m := by omega
  have hmn : m < n := by omega
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1R : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdegU : U.natDegree ≤ 1 := by
    rw [hU_def]
    calc (1 - C (tZero n m) * X).natDegree
        ≤ max (1 : ℝ[X]).natDegree (C (tZero n m) * X).natDegree := natDegree_sub_le _ _
      _ ≤ max 0 (0 + 1) := by
          gcongr
          · simp
          · exact (natDegree_mul_le).trans (by simp)
      _ = 1 := by norm_num
  have hdeg_p : ∀ r : ℕ, m ≤ r → (U ^ (j - 1)).coeff r = 0 := by
    intro r hr
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (U ^ (j - 1)).natDegree ≤ (j - 1) * U.natDegree := natDegree_pow_le
    have h2 : (j - 1) * U.natDegree ≤ j - 1 := by
      calc (j - 1) * U.natDegree ≤ (j - 1) * 1 := Nat.mul_le_mul_left _ hdegU
        _ = j - 1 := mul_one _
    omega
  have hzero := LReal_op_eq_zero n m hmn (U ^ (j - 1)) hdeg_p
  have hderivU : U.derivative = -C (tZero n m) := by
    rw [hU_def, derivative_sub, derivative_one, derivative_C_mul, derivative_X, mul_one, zero_sub]
  have hderiv_pow : (U ^ (j - 1)).derivative =
      C ((j - 1 : ℕ) : ℝ) * U ^ (j - 2) * (-C (tZero n m)) := by
    rw [derivative_pow, hderivU, C_eq_natCast, show j - 1 - 1 = j - 2 by omega]
  have hquad :
      (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * U +
        X * (1 - X) * (C ((j - 1 : ℕ) : ℝ) * (-C (tZero n m))) =
      C (-(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) / (m : ℝ))) * U ^ 2 +
      C (-(((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) / (m : ℝ))) * U +
      C ((((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / (m : ℝ))) := by
    apply Polynomial.funext
    intro x
    simp only [hU_def, tZero, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one,
      eval_neg]
    have h1 : ((n - 1 : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) - 1 := by
      have : n - 1 + 1 = m + k := by omega
      have hR : ((n - 1 : ℕ) : ℝ) + 1 = (m : ℝ) + (k : ℝ) := by exact_mod_cast this
      linarith
    have h2 : ((m - j + 1 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) + 1 := by
      have : m - j + 1 + j = m + 1 := by omega
      have hR : ((m - j + 1 : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h3 : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
    have h4 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h5 : ((m + 2 * k - 2 : ℕ) : ℝ) = (m : ℝ) + 2 * (k : ℝ) - 2 := by
      have : m + 2 * k - 2 + 2 = m + 2 * k := by omega
      have hR : ((m + 2 * k - 2 : ℕ) : ℝ) + 2 = (m : ℝ) + 2 * (k : ℝ) := by exact_mod_cast this
      linarith
    field_simp
    rw [h1, h2, h3, h4, h5]
    ring
  have hpoly :
      (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ)) * U ^ (j - 1) +
        X * (1 - X) * (U ^ (j - 1)).derivative =
      C (-(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) / (m : ℝ))) * U ^ j +
      C (-(((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) / (m : ℝ))) * U ^ (j - 1) +
      C ((((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / (m : ℝ))) * U ^ (j - 2) := by
    rw [hderiv_pow]
    have hUj : U ^ j = U ^ (j - 2) * U ^ 2 := by rw [← pow_add]; congr 1; omega
    have hUj1 : U ^ (j - 1) = U ^ (j - 2) * U := by rw [← pow_succ]; congr 1; omega
    have hmul := congrArg (fun q : ℝ[X] => U ^ (j - 2) * q) hquad
    linear_combination hmul +
      C (-(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) / (m : ℝ))) * hUj.symm +
      (C (-(((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) / (m : ℝ))) -
        (C (m : ℝ) * X - C ((n - 1 : ℕ) : ℝ))) * hUj1.symm
  rw [hpoly, LReal_add, LReal_add, LReal_C_mul, LReal_C_mul, LReal_C_mul] at hzero
  change -(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) / (m : ℝ)) * mu n m j +
      -(((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) / (m : ℝ)) * mu n m (j - 1) +
      (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / (m : ℝ)) * mu n m (j - 2) = 0 at hzero
  have hm_mul := congrArg (fun x : ℝ => (m : ℝ) * x) hzero
  simp only [mul_zero] at hm_mul
  have hclear : (m : ℝ) * (-(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) / (m : ℝ)) * mu n m j +
      -(((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) / (m : ℝ)) * mu n m (j - 1) +
      (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) / (m : ℝ)) * mu n m (j - 2)) =
      -(((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * mu n m j) -
      ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1) +
      ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2) := by
    field_simp
    ring
  linarith

/- ### Section 3: Tail Sum Bound via Recurrence Contraction -/

private lemma tail_sum_bound (n k : ℕ) (hn : 256 ≤ n) (hk : 2 ≤ k) (hkn : 256 * k ≤ 33 * n) :
    let m := n - k
    let C₀ : ℝ := 46 / 5
    ∑ j ∈ Icc 2 m, (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j * |mu n m j| ≤ 1 / 25 := by
  intro m C₀
  set b : ℕ → ℝ := fun j => (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j * |mu n m j| with hb_def
  have hm_ge : 223 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    positivity
  have hC₀_pos : (0 : ℝ) < C₀ := by norm_num [C₀]
  have hb_nonneg : ∀ j, 0 ≤ b j := fun j => by positivity
  have hb1 : b 1 = 0 := by
    simp [b, mu_one n m (by omega) (by omega)]
  have hrat_k : ((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 33 / 256 := by
    rw [div_le_iff₀ hn1_pos]
    have hnat : 256 * (k - 1) ≤ 33 * (n - 1) := by omega
    have hR : (256 : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ 33 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hb2 : b 2 ≤ 1 / 40 := by
    have hrec2 : ((n - 1 : ℕ) : ℝ) * ((m - 2 + 1 : ℕ) : ℝ) * mu n m 2 =
        ((2 - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (2 - 2) -
        ((2 - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (2 - 1) :=
      mu_recurrence n k 2 hk (by omega) le_rfl (by omega)
    rw [show 2 - 2 = 0 by norm_num, show 2 - 1 = 1 by norm_num,
      mu_zero, mu_one n m (by omega) (by omega)] at hrec2
    have hmu2 : mu n m 2 = ((k - 1 : ℕ) : ℝ) / (((n - 1 : ℕ) : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
      have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : m - 2 + 1 = m - 1 := by omega
      rw [hsub] at hrec2
      simp only [Nat.cast_one, one_mul, mul_one, mul_zero, sub_zero] at hrec2
      field_simp
      linarith
    have hmu2_nonneg : 0 ≤ mu n m 2 := by rw [hmu2]; positivity
    have hchoose2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 := by
      have hR : (m.choose 2 : ℝ) * 2 = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
        have h2 : m.choose 2 * 2 = m * (m - 1) := by
          have := Nat.choose_succ_right_eq m 1
          simp only [Nat.choose_one_right] at this
          omega
        exact_mod_cast h2
      linarith
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb2_eq : b 2 = (C₀ ^ 2 / (2 * (m : ℝ))) * (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
      dsimp only [b]
      rw [abs_of_nonneg hmu2_nonneg, hchoose2, hmu2]
      field_simp
    rw [hb2_eq]
    have hm_inv : C₀ ^ 2 / (2 * (m : ℝ)) ≤ C₀ ^ 2 / (2 * 223) := by
      have hmR : (223 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      gcongr
    calc (C₀ ^ 2 / (2 * (m : ℝ))) * (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
        ≤ (C₀ ^ 2 / (2 * 223)) * (33 / 256) :=
          mul_le_mul hm_inv hrat_k (by positivity) (by positivity)
      _ ≤ 1 / 40 := by norm_num [C₀]
  have hstep : ∀ j ∈ Icc 3 m, b j ≤ (1 / 20 : ℝ) * b (j - 1) + (1 / 40 : ℝ) * b (j - 2) := by
    intro j hj
    obtain ⟨hj3, hjm⟩ := mem_Icc.mp hj
    have hrec : ((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * mu n m j =
        ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2) -
        ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1) :=
      mu_recurrence n k j hk (by omega) (by omega) hjm
    have hm_sub_pos : (0 : ℝ) < ((m - j + 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - j + 1 := by omega
      positivity
    have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) := by positivity
    have habs : ((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * |mu n m j| ≤
        ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)| +
        ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)| := by
      have hlhs : |((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * mu n m j| =
          ((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * |mu n m j| := by
        rw [abs_mul, abs_of_pos hden_pos]
      rw [← hlhs, hrec]
      calc |((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2) -
            ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1)|
          ≤ |((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2)| +
            |((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1)| := abs_sub _ _
        _ = ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)| +
            ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)| := by
            have ha1 : |((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * mu n m (j - 2)| =
                ((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            have ha2 : |((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * mu n m (j - 1)| =
                ((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
            rw [ha1, ha2]
    have hch1 : (m.choose j : ℝ) * (j : ℝ) = ((m - j + 1 : ℕ) : ℝ) * (m.choose (j - 1) : ℝ) := by
      have h := Nat.choose_succ_right_eq m (j - 1)
      have hj1 : j - 1 + 1 = j := by omega
      have hmj : m - (j - 1) = m - j + 1 := by omega
      rw [hj1, hmj] at h
      have hR : (m.choose j : ℝ) * (j : ℝ) = (m.choose (j - 1) : ℝ) * ((m - j + 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      linarith
    have hch2 : (m.choose (j - 1) : ℝ) * ((j - 1 : ℕ) : ℝ) =
        ((m - j + 2 : ℕ) : ℝ) * (m.choose (j - 2) : ℝ) := by
      have h := Nat.choose_succ_right_eq m (j - 2)
      have hj2 : j - 2 + 1 = j - 1 := by omega
      have hmj : m - (j - 2) = m - j + 2 := by omega
      rw [hj2, hmj] at h
      have hR : (m.choose (j - 1) : ℝ) * ((j - 1 : ℕ) : ℝ) =
          (m.choose (j - 2) : ℝ) * ((m - j + 2 : ℕ) : ℝ) := by
        exact_mod_cast h
      linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hpow1 : (C₀ / (m : ℝ)) ^ j = (C₀ / (m : ℝ)) ^ (j - 1) * (C₀ / (m : ℝ)) := by
      rw [← pow_succ]; congr 1; omega
    have hpow2 : (C₀ / (m : ℝ)) ^ j = (C₀ / (m : ℝ)) ^ (j - 2) * (C₀ / (m : ℝ)) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    have hbj_le : b j ≤
        (((j - 1 : ℕ) : ℝ) / (j : ℝ) * (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
          (C₀ / (m : ℝ))) * b (j - 1) +
        ((((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) *
          (C₀ / (m : ℝ)) ^ 2) * b (j - 2) := by
      have hfac_nn : 0 ≤ (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j / (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) := by
        positivity
      have hscaled := mul_le_mul_of_nonneg_left habs hfac_nn
      have hlhs_eq :
          (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j / (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
            (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ) * |mu n m j|) = b j := by
        rw [hb_def]; field_simp
      have hrhs_eq1 :
          (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j / (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
            (((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)|) =
          (((j - 1 : ℕ) : ℝ) / (j : ℝ) * (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            (C₀ / (m : ℝ))) * b (j - 1) := by
        rw [hb_def, hpow1]
        have hch1' : (m.choose j : ℝ) / ((m - j + 1 : ℕ) : ℝ) = (m.choose (j - 1) : ℝ) / (j : ℝ) := by
          field_simp; linarith
        calc (m.choose j : ℝ) * ((C₀ / (m : ℝ)) ^ (j - 1) * (C₀ / (m : ℝ))) /
              (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
              (((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)|)
            = ((m.choose j : ℝ) / ((m - j + 1 : ℕ) : ℝ)) *
              ((C₀ / (m : ℝ)) ^ (j - 1) * (C₀ / (m : ℝ)) / ((n - 1 : ℕ) : ℝ)) *
              (((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)|) := by ring
          _ = ((m.choose (j - 1) : ℝ) / (j : ℝ)) *
              ((C₀ / (m : ℝ)) ^ (j - 1) * (C₀ / (m : ℝ)) / ((n - 1 : ℕ) : ℝ)) *
              (((j - 1 : ℕ) : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) * |mu n m (j - 1)|) := by rw [hch1']
          _ = (((j - 1 : ℕ) : ℝ) / (j : ℝ) * (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
              (C₀ / (m : ℝ))) * ((m.choose (j - 1) : ℝ) * (C₀ / (m : ℝ)) ^ (j - 1) * |mu n m (j - 1)|) := by ring
      have hrhs_eq2 :
          (m.choose j : ℝ) * (C₀ / (m : ℝ)) ^ j / (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
            (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)|) =
          ((((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) *
            (C₀ / (m : ℝ)) ^ 2) * b (j - 2) := by
        rw [hb_def, hpow2]
        have hch1' : (m.choose j : ℝ) / ((m - j + 1 : ℕ) : ℝ) = (m.choose (j - 1) : ℝ) / (j : ℝ) := by
          field_simp; linarith
        calc (m.choose j : ℝ) * ((C₀ / (m : ℝ)) ^ (j - 2) * (C₀ / (m : ℝ)) ^ 2) /
              (((n - 1 : ℕ) : ℝ) * ((m - j + 1 : ℕ) : ℝ)) *
              (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)|)
            = ((m.choose j : ℝ) / ((m - j + 1 : ℕ) : ℝ)) *
              ((C₀ / (m : ℝ)) ^ (j - 2) * (C₀ / (m : ℝ)) ^ 2 / ((n - 1 : ℕ) : ℝ)) *
              (((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)|) := by ring
          _ = ((m.choose (j - 1) : ℝ) * ((j - 1 : ℕ) : ℝ)) / (j : ℝ) *
              ((C₀ / (m : ℝ)) ^ (j - 2) * (C₀ / (m : ℝ)) ^ 2 / ((n - 1 : ℕ) : ℝ)) *
              (((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)|) := by rw [hch1']; ring
          _ = (((m - j + 2 : ℕ) : ℝ) * (m.choose (j - 2) : ℝ)) / (j : ℝ) *
              ((C₀ / (m : ℝ)) ^ (j - 2) * (C₀ / (m : ℝ)) ^ 2 / ((n - 1 : ℕ) : ℝ)) *
              (((k - 1 : ℕ) : ℝ) * |mu n m (j - 2)|) := by rw [hch2]
          _ = ((((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) *
              (C₀ / (m : ℝ)) ^ 2) * ((m.choose (j - 2) : ℝ) * (C₀ / (m : ℝ)) ^ (j - 2) * |mu n m (j - 2)|) := by ring
      rw [hlhs_eq, mul_add, hrhs_eq2, hrhs_eq1, add_comm] at hscaled
      exact hscaled
    have hc1 : ((j - 1 : ℕ) : ℝ) / (j : ℝ) * (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        (C₀ / (m : ℝ)) ≤ 1 / 20 := by
      have hjj : ((j - 1 : ℕ) : ℝ) / (j : ℝ) ≤ 1 := by
        rw [div_le_one hj_pos]; exact_mod_cast Nat.sub_le j 1
      have hmk : ((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 289 / 256 := by
        rw [div_le_iff₀ hn1_pos]
        have hnat : 256 * (m + 2 * k - 2) ≤ 289 * (n - 1) := by omega
        have hR : (256 : ℝ) * ((m + 2 * k - 2 : ℕ) : ℝ) ≤ 289 * ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hcm : C₀ / (m : ℝ) ≤ C₀ / 223 := by
        have hmR : (223 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        gcongr
      calc ((j - 1 : ℕ) : ℝ) / (j : ℝ) * (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) *
            (C₀ / (m : ℝ))
          ≤ 1 * (289 / 256) * (C₀ / 223) := by
            have h12 : ((j - 1 : ℕ) : ℝ) / (j : ℝ) *
                (((m + 2 * k - 2 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 * (289 / 256) :=
              mul_le_mul hjj hmk (by positivity) (by positivity)
            exact mul_le_mul h12 hcm (by positivity) (by positivity)
        _ ≤ 1 / 20 := by norm_num [C₀]
    have hc2 : (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) *
        (C₀ / (m : ℝ)) ^ 2 ≤ 1 / 40 := by
      have hmj : ((m - j + 2 : ℕ) : ℝ) / (j : ℝ) ≤ (m : ℝ) / 3 := by
        rw [div_le_div_iff₀ hj_pos (by norm_num)]
        have hnat : 3 * (m - j + 2) ≤ m * j := by
          have : 3 * (m - j + 2) ≤ 3 * m := by omega
          have : 3 * m ≤ m * j := by nlinarith
          omega
        have hR : (3 : ℝ) * ((m - j + 2 : ℕ) : ℝ) ≤ (m : ℝ) * (j : ℝ) := by exact_mod_cast hnat
        linarith
      have hcm : C₀ ^ 2 / (3 * (m : ℝ)) ≤ C₀ ^ 2 / (3 * 223) := by
        have hmR : (223 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        gcongr
      calc (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) *
            (C₀ / (m : ℝ)) ^ 2
          ≤ (33 / 256) * ((m : ℝ) / 3) * (C₀ / (m : ℝ)) ^ 2 := by
            have h12 : (((k - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) * (((m - j + 2 : ℕ) : ℝ) / (j : ℝ)) ≤
                (33 / 256) * ((m : ℝ) / 3) :=
              mul_le_mul hrat_k hmj (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right h12 (by positivity)
        _ = (33 / 256) * (C₀ ^ 2 / (3 * (m : ℝ))) := by field_simp
        _ ≤ (33 / 256) * (C₀ ^ 2 / (3 * 223)) := by gcongr
        _ ≤ 1 / 40 := by norm_num [C₀]
    have h1 := mul_le_mul_of_nonneg_right hc1 (hb_nonneg (j - 1))
    have h2 := mul_le_mul_of_nonneg_right hc2 (hb_nonneg (j - 2))
    linarith
  set S : ℝ := ∑ j ∈ Icc 2 m, b j with hS_def
  have hsplit : S = b 2 + ∑ j ∈ Icc 3 m, b j := by
    rw [hS_def]
    have hIcc : Icc 2 m = insert 2 (Icc 3 m) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
  have hsum1 : ∑ j ∈ Icc 3 m, b (j - 1) ≤ S := by
    have hbij : ∑ j ∈ Icc 3 m, b (j - 1) = ∑ r ∈ Icc 2 (m - 1), b r := by
      refine sum_nbij' (fun j => j - 1) (fun r => r + 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro r hr; rw [mem_Icc] at hr ⊢; omega
      · intro j hj; rw [mem_Icc] at hj; omega
      · intro r _; omega
      · intro j _; rfl
    rw [hbij, hS_def]
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.sub_le m 1)) (fun r _ _ => hb_nonneg r)
  have hsum2 : ∑ j ∈ Icc 3 m, b (j - 2) ≤ S := by
    have hbij : ∑ j ∈ Icc 3 m, b (j - 2) = ∑ r ∈ Icc 1 (m - 2), b r := by
      refine sum_nbij' (fun j => j - 2) (fun r => r + 2) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj ⊢; omega
      · intro r hr; rw [mem_Icc] at hr ⊢; omega
      · intro j hj; rw [mem_Icc] at hj; omega
      · intro r _; omega
      · intro j _; rfl
    rw [hbij]
    have hIcc1 : Icc 1 (m - 2) = insert 1 (Icc 2 (m - 2)) := by
      ext r; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc1, sum_insert (by simp), hb1, zero_add, hS_def]
    refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.sub_le m 2)) (fun r _ _ => hb_nonneg r)
  have htail : ∑ j ∈ Icc 3 m, b j ≤ (1 / 20 : ℝ) * S + (1 / 40 : ℝ) * S := by
    calc ∑ j ∈ Icc 3 m, b j
        ≤ ∑ j ∈ Icc 3 m, ((1 / 20 : ℝ) * b (j - 1) + (1 / 40 : ℝ) * b (j - 2)) := sum_le_sum hstep
      _ = (1 / 20 : ℝ) * (∑ j ∈ Icc 3 m, b (j - 1)) +
          (1 / 40 : ℝ) * (∑ j ∈ Icc 3 m, b (j - 2)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ ≤ (1 / 20 : ℝ) * S + (1 / 40 : ℝ) * S := by gcongr
  linarith

/- ### Section 4: Polynomial Expansion and Main Proof of H3 -/

private lemma prod_one_add_C_mul {m : ℕ} (a : Fin m → ℂ) (Q : ℂ[X]) :
    (∏ i : Fin m, (1 + C (a i) * Q)) =
      ∑ j ∈ range (m + 1), C (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, a i) * Q ^ j := by
  have hrew : (∏ i : Fin m, (1 + C (a i) * Q)) =
      ∏ i ∈ (univ : Finset (Fin m)), (C (a i) * Q + 1) := by
    refine prod_congr rfl fun i _ => add_comm _ _
  rw [hrew, Finset.prod_add]
  have hterm : ∀ t ∈ (univ : Finset (Fin m)).powerset,
      (∏ i ∈ t, C (a i) * Q) * (∏ _i ∈ (univ : Finset (Fin m)) \ t, (1 : ℂ[X])) =
      C (∏ i ∈ t, a i) * Q ^ t.card := by
    intro t _
    rw [prod_const_one, mul_one, prod_mul_distrib, ← map_prod C, prod_const]
  rw [sum_congr rfl hterm]
  have hmaps : ∀ t ∈ (univ : Finset (Fin m)).powerset, t.card ∈ range (m + 1) := by
    intro t _
    rw [mem_range]
    have hle : t.card ≤ m := by simpa [Fintype.card_fin] using card_le_univ t
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun j _ => ?_
  have hfilt : (univ : Finset (Fin m)).powerset.filter (fun t => t.card = j) =
      (univ : Finset (Fin m)).powersetCard j := by
    ext t; simp [mem_powersetCard]
  rw [hfilt, map_sum, sum_mul]
  refine sum_congr rfl fun t ht => ?_
  rw [(mem_powersetCard.mp ht).2]

private lemma mul_choose_pred (n j : ℕ) (hj : j < n) :
    (n - j) * n.choose j = n * (n - 1).choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ih' := ih (by omega)
    have h1 := Nat.choose_succ_right_eq n j
    have h2 := Nat.choose_succ_right_eq (n - 1) j
    have hsub : n - 1 - j = n - (j + 1) := by omega
    rw [hsub] at h2
    apply Nat.mul_right_cancel (Nat.succ_pos j)
    calc (n - (j + 1)) * n.choose (j + 1) * (j + 1)
        = (n - (j + 1)) * (n.choose (j + 1) * (j + 1)) := by ring
      _ = (n - (j + 1)) * (n.choose j * (n - j)) := by rw [h1]
      _ = (n - (j + 1)) * ((n - j) * n.choose j) := by ring
      _ = (n - (j + 1)) * (n * (n - 1).choose j) := by rw [ih']
      _ = n * ((n - 1).choose j * (n - (j + 1))) := by ring
      _ = n * ((n - 1).choose (j + 1) * (j + 1)) := by rw [← h2]
      _ = n * (n - 1).choose (j + 1) * (j + 1) := by ring

private lemma h3_main :
    ∀ n k : ℕ, 256 ≤ n → 2 ≤ k → 256 * k ≤ 33 * n →
      ∀ G : ℂ[X], G.Monic → G.natDegree = n → G.coeff (n - 1) = 0 →
        ∀ ξ : Fin (n - k) → ℂ,
          (List.ofFn ξ : Multiset ℂ) =
            (C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G).roots →
          (∀ i : Fin (n - k), ‖ξ i‖ ≤ (577 / 1000 : ℝ)) →
          (∑ i : Fin (n - k), ‖ξ i‖) ≤ (229 / 100 : ℝ) →
          ∀ z : ℂ, (19 / 20 : ℝ) ≤ ‖z‖ →
            (24 / 25 : ℝ) * (n : ℝ) * ‖z‖ ^ (n - 1) * Real.exp (-(46 / 5 : ℝ)) ≤
              ‖(∑ j ∈ Finset.range (n - k + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z‖ := by
  intro n k hn hk hkn G hG hdG hcG ξ hξ hξ_max hξ_sum z hz
  let m : ℕ := n - k
  have hklt : k < n := by omega
  have hm_ge : 223 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  set P : ℂ[X] := C (n.descFactorial k : ℂ)⁻¹ * Polynomial.derivative^[k] G with hP_def
  obtain ⟨hP_mon, hP_deg, _, hratio⟩ := monicIteratedDerivative_props hklt G hG hdG hcG
  -- Step 1: Express H'(z) = n * z^(n - 1) * LComplex n m F where F = ∏ i, (1 - C (ξ i / z) * X)
  set F : ℂ[X] := ∏ i : Fin m, (1 + C (-ξ i / z) * X) with hF_def
  have hF_coeff : ∀ j ≤ m, F.coeff j = P.coeff (m - j) * (z⁻¹) ^ j := by
    intro j hj
    rw [hF_def, prod_one_add_C_mul, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq (range (m + 1)) j, if_pos (mem_range.mpr (by omega))]
    rw [monic_coeff_eq_powersetCard P hP_mon hP_deg ξ hξ j hj, sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have htc : t.card = j := (mem_powersetCard.mp ht).2
    calc ∏ i ∈ t, (-ξ i / z)
        = ∏ i ∈ t, (-ξ i * z⁻¹) := prod_congr rfl fun i _ => div_eq_mul_inv _ _
      _ = (∏ i ∈ t, (-ξ i)) * (∏ _i ∈ t, z⁻¹) := prod_mul_distrib
      _ = (∏ i ∈ t, (-ξ i)) * (z⁻¹) ^ j := by rw [prod_const, htc]
  have hH_deriv :
      (∑ j ∈ range (m + 1), C (G.coeff (n - j)) * X ^ (n - j)).derivative.eval z =
      (n : ℂ) * z ^ (n - 1) * LComplex n m F := by
    rw [map_sum, eval_finsetSum, LComplex, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := by have := mem_range.mp hj; omega
    have hnj_pos : 1 ≤ n - j := by omega
    have hnj_sub : n - j = (n - j - 1) + 1 := by omega
    rw [derivative_C_mul, derivative_X_pow, eval_mul, eval_C, eval_mul, eval_C, eval_pow, eval_X]
    have hG_coeff := (hratio j hjm).symm
    have hpow_z : z ^ (n - j - 1) = z ^ (n - 1) * (z⁻¹) ^ j := by
      have h1 : z ^ (n - j - 1) * z ^ j = z ^ (n - 1) := by
        rw [← pow_add]; congr 1; omega
      calc z ^ (n - j - 1) = z ^ (n - j - 1) * (z ^ j * (z⁻¹) ^ j) := by
            rw [← mul_pow, mul_inv_cancel₀ hz_ne, one_pow, mul_one]
        _ = (z ^ (n - j - 1) * z ^ j) * (z⁻¹) ^ j := by ring
        _ = z ^ (n - 1) * (z⁻¹) ^ j := by rw [h1]
    have hchoose_id : ((n - j : ℕ) : ℂ) * (n.choose j : ℂ) =
        (n : ℂ) * ((n - 1).choose j : ℂ) := by
      exact_mod_cast mul_choose_pred n j (by omega)
    rw [hG_coeff, hpow_z, hF_coeff j hjm]
    unfold betaCoeff
    push_cast
    have hcm_ne : (m.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
    have hn_id' : ((n - j : ℕ) : ℂ) * ((n.choose j : ℂ) / (m.choose j : ℂ)) =
        (n : ℂ) * (((n - 1).choose j : ℂ) / (m.choose j : ℂ)) := by
      field_simp
      linear_combination hchoose_id
    calc ((n.choose j : ℂ) / (m.choose j : ℂ) * P.coeff (m - j)) *
          (((n - j : ℕ) : ℂ) * (z ^ (n - 1) * (z⁻¹) ^ j))
        = (((n - j : ℕ) : ℂ) * ((n.choose j : ℂ) / (m.choose j : ℂ))) *
          (P.coeff (m - j) * (z ^ (n - 1) * (z⁻¹) ^ j)) := by ring
      _ = ((n : ℂ) * (((n - 1).choose j : ℂ) / (m.choose j : ℂ))) *
          (P.coeff (m - j) * (z ^ (n - 1) * (z⁻¹) ^ j)) := by rw [hn_id']
      _ = (n : ℂ) * z ^ (n - 1) * (P.coeff (m - j) * (z⁻¹) ^ j *
          (((n - 1).choose j : ℂ) / (m.choose j : ℂ))) := by ring
  -- Step 2: Center F around t₀ = m / (n - 1)
  set t₀ : ℝ := tZero n m with ht₀_def
  have ht₀_ge : (223 / 256 : ℝ) ≤ t₀ := by
    rw [ht₀_def, tZero, le_div_iff₀ (by
      have : 1 ≤ n - 1 := by omega
      positivity : (0 : ℝ) < ((n - 1 : ℕ) : ℝ))]
    have hnat : 223 * (n - 1) ≤ 256 * m := by omega
    have hR : (223 : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ 256 * (m : ℝ) := by exact_mod_cast hnat
    linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (by norm_num) ht₀_ge
  have ht₀z_ge : ∀ i : Fin m, (1 / 4 : ℝ) ≤ t₀ * ‖z‖ - ‖ξ i‖ := by
    intro i
    have h1 : (223 / 256 : ℝ) * (19 / 20) ≤ t₀ * ‖z‖ :=
      mul_le_mul ht₀_ge hz (by norm_num) (by positivity)
    have h2 := hξ_max i
    linarith
  have hden_ge : ∀ i : Fin m, (1 / 4 : ℝ) ≤ ‖(t₀ : ℂ) * z - ξ i‖ := by
    intro i
    have htri : ‖(t₀ : ℂ) * z‖ - ‖ξ i‖ ≤ ‖(t₀ : ℂ) * z - ξ i‖ := norm_sub_norm_le _ _
    have hnorm : ‖(t₀ : ℂ) * z‖ = t₀ * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
    linarith [ht₀z_ge i]
  have hden_ne : ∀ i : Fin m, (t₀ : ℂ) * z - ξ i ≠ 0 := fun i =>
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hden_ge i))
  set c : Fin m → ℂ := fun i => ξ i / ((t₀ : ℂ) * z - ξ i) with hc_def
  set U_C : ℂ[X] := 1 - C (t₀ : ℂ) * X with hUC_def
  have hF_factor :
      F = C (∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))) * ∏ i : Fin m, (1 + C (c i) * U_C) := by
    rw [hF_def, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have ht₀C_ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
    have hdi := hden_ne i
    have hmul_eq : C (1 - ξ i / ((t₀ : ℂ) * z)) * (1 + C (c i) * U_C) =
        C ((1 - ξ i / ((t₀ : ℂ) * z)) * (1 + c i)) +
        C ((1 - ξ i / ((t₀ : ℂ) * z)) * (-(c i * (t₀ : ℂ)))) * X := by
      rw [hUC_def]
      simp only [map_add, map_mul, map_neg, map_one]
      ring
    have hs1 : (1 - ξ i / ((t₀ : ℂ) * z)) * (1 + c i) = 1 := by
      rw [hc_def]; field_simp; ring
    have hs2 : (1 - ξ i / ((t₀ : ℂ) * z)) * (-(c i * (t₀ : ℂ))) = -ξ i / z := by
      rw [hc_def]; field_simp
    rw [hmul_eq, hs1, hs2, map_one]
  have hLF_eq :
      LComplex n m F =
      (∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))) *
        (1 + ∑ j ∈ Icc 2 m,
          (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)) := by
    rw [hF_factor, LComplex_C_mul, prod_one_add_C_mul, LComplex_sum]
    congr 1
    have hterm_mu : ∀ j ∈ range (m + 1),
        LComplex n m (C (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * U_C ^ j) =
        (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ) := by
      intro j _
      rw [LComplex_C_mul]
      congr 1
      have hmap : U_C ^ j = ((1 - C t₀ * X) ^ j).map Complex.ofRealHom := by
        rw [hUC_def, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
        rfl
      rw [hmap, LComplex_map_ofReal]
      rfl
    rw [sum_congr rfl hterm_mu]
    have hrange : range (m + 1) = insert 0 (insert 1 (Icc 2 m)) := by
      ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp), sum_insert (by simp)]
    rw [mu_zero, mu_one n m (by omega) (by omega)]
    simp
  -- Step 3: Lower bound ‖∏ i, (1 - ξ i / (t₀ * z))‖ ≥ exp (-46/5)
  have hprod_lb : Real.exp (-(46 / 5 : ℝ)) ≤ ‖∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))‖ := by
    rw [norm_prod]
    have hfac : ∀ i : Fin m, Real.exp (-(4 * ‖ξ i‖)) ≤ ‖1 - ξ i / ((t₀ : ℂ) * z)‖ := by
      intro i
      have htri : ‖(1 : ℂ)‖ - ‖ξ i / ((t₀ : ℂ) * z)‖ ≤ ‖1 - ξ i / ((t₀ : ℂ) * z)‖ :=
        norm_sub_norm_le _ _
      rw [norm_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at htri
      have htz_pos : 0 < t₀ * ‖z‖ := mul_pos ht₀_pos hz_pos
      have hmargin := ht₀z_ge i
      have hdiff_pos : 0 < t₀ * ‖z‖ - ‖ξ i‖ := lt_of_lt_of_le (by norm_num) hmargin
      have hfrac : 1 - ‖ξ i‖ / (t₀ * ‖z‖) = (1 + ‖ξ i‖ / (t₀ * ‖z‖ - ‖ξ i‖))⁻¹ := by
        field_simp
        ring
      have hle4 : ‖ξ i‖ / (t₀ * ‖z‖ - ‖ξ i‖) ≤ 4 * ‖ξ i‖ := by
        rw [div_le_iff₀ hdiff_pos]
        have hnn : 0 ≤ ‖ξ i‖ := norm_nonneg _
        nlinarith
      have hexp : 1 + ‖ξ i‖ / (t₀ * ‖z‖ - ‖ξ i‖) ≤ Real.exp (4 * ‖ξ i‖) := by
        calc 1 + ‖ξ i‖ / (t₀ * ‖z‖ - ‖ξ i‖) ≤ 1 + 4 * ‖ξ i‖ := by linarith
          _ ≤ Real.exp (4 * ‖ξ i‖) := by linarith [Real.add_one_le_exp (4 * ‖ξ i‖)]
      have hinv : Real.exp (-(4 * ‖ξ i‖)) ≤ (1 + ‖ξ i‖ / (t₀ * ‖z‖ - ‖ξ i‖))⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ (by positivity) hexp
      linarith
    calc Real.exp (-(46 / 5 : ℝ))
        ≤ Real.exp (-(4 * ∑ i : Fin m, ‖ξ i‖)) := by
          apply Real.exp_le_exp.mpr
          linarith
      _ = Real.exp (∑ i : Fin m, -(4 * ‖ξ i‖)) := by
          congr 1; rw [sum_neg_distrib, ← mul_sum]
      _ = ∏ i : Fin m, Real.exp (-(4 * ‖ξ i‖)) := Real.exp_sum _ _
      _ ≤ ∏ i : Fin m, ‖1 - ξ i / ((t₀ : ℂ) * z)‖ :=
          prod_le_prod (fun i _ => (Real.exp_pos _).le) (fun i _ => hfac i)
  -- Step 4: Lower bound ‖1 + tail‖ ≥ 24 / 25
  have hc_sum : (∑ i : Fin m, ‖c i‖) ≤ 46 / 5 := by
    have hci : ∀ i : Fin m, ‖c i‖ ≤ 4 * ‖ξ i‖ := by
      intro i
      rw [hc_def, norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge i))]
      have hnn : 0 ≤ ‖ξ i‖ := norm_nonneg _
      nlinarith [hden_ge i]
    calc ∑ i : Fin m, ‖c i‖ ≤ ∑ i : Fin m, 4 * ‖ξ i‖ := sum_le_sum fun i _ => hci i
      _ = 4 * ∑ i : Fin m, ‖ξ i‖ := by rw [← mul_sum]
      _ ≤ 4 * (229 / 100) := by linarith
      _ ≤ 46 / 5 := by norm_num
  have hsum_lb : (24 / 25 : ℝ) ≤
      ‖(1 : ℂ) + ∑ j ∈ Icc 2 m,
        (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)‖ := by
    set T : ℂ := ∑ j ∈ Icc 2 m,
        (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)
    have htri : 1 - ‖T‖ ≤ ‖(1 : ℂ) + T‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-T)
      simp only [sub_neg_eq_add, norm_one, norm_neg] at h
      exact h
    have hT_le : ‖T‖ ≤ 1 / 25 := by
      have hs_ne : (univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm_pos⟩, mem_univ _⟩
      calc ‖T‖ ≤ ∑ j ∈ Icc 2 m,
            ‖(∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Icc 2 m, (m.choose j : ℝ) * ((46 / 5 : ℝ) / (m : ℝ)) ^ j * |mu n m j| := by
            refine sum_le_sum fun j hj => ?_
            have hjm : j ≤ m := (mem_Icc.mp hj).2
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            calc ‖∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i‖
                ≤ ∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ‖∏ i ∈ t, c i‖ := norm_sum_le _ _
              _ = ∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, ‖c i‖ :=
                  sum_congr rfl fun t _ => norm_prod _ _
              _ ≤ (m.choose j : ℝ) * ((∑ i : Fin m, ‖c i‖) / (m : ℝ)) ^ j := by
                  simpa [Fintype.card_fin] using
                    esymm_mean_bound (univ : Finset (Fin m)) hs_ne (fun i => ‖c i‖)
                      (fun i _ => norm_nonneg _) j (by simpa [Fintype.card_fin] using hjm)
              _ ≤ (m.choose j : ℝ) * ((46 / 5 : ℝ) / (m : ℝ)) ^ j := by
                  have hnn : 0 ≤ ∑ i : Fin m, ‖c i‖ := sum_nonneg fun i _ => norm_nonneg _
                  gcongr
        _ ≤ 1 / 25 := tail_sum_bound n k hn hk hkn
    linarith
  -- Step 5: Combine everything
  rw [hH_deriv, hLF_eq, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
  have hcomb : (24 / 25 : ℝ) * Real.exp (-(46 / 5 : ℝ)) ≤
      ‖∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))‖ *
      ‖(1 : ℂ) + ∑ j ∈ Icc 2 m,
        (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)‖ := by
    calc (24 / 25 : ℝ) * Real.exp (-(46 / 5 : ℝ))
        = Real.exp (-(46 / 5 : ℝ)) * (24 / 25 : ℝ) := mul_comm _ _
      _ ≤ ‖∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))‖ *
          ‖(1 : ℂ) + ∑ j ∈ Icc 2 m,
            (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)‖ :=
          mul_le_mul hprod_lb hsum_lb (by norm_num) (norm_nonneg _)
  have hpref_nn : 0 ≤ (n : ℝ) * ‖z‖ ^ (n - 1) := by positivity
  calc (24 / 25 : ℝ) * (n : ℝ) * ‖z‖ ^ (n - 1) * Real.exp (-(46 / 5 : ℝ))
      = ((n : ℝ) * ‖z‖ ^ (n - 1)) * ((24 / 25 : ℝ) * Real.exp (-(46 / 5 : ℝ))) := by ring
    _ ≤ ((n : ℝ) * ‖z‖ ^ (n - 1)) *
        (‖∏ i : Fin m, (1 - ξ i / ((t₀ : ℂ) * z))‖ *
         ‖(1 : ℂ) + ∑ j ∈ Icc 2 m,
           (∑ t ∈ (univ : Finset (Fin m)).powersetCard j, ∏ i ∈ t, c i) * (mu n m j : ℂ)‖) :=
        mul_le_mul_of_nonneg_left hcomb hpref_nn

end Erdos114H3Proof

theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H2_R1.H3 :=
  Erdos114H3Proof.h3_main
