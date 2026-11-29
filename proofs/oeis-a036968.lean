import OMAStatements.S_oeis_a036968
import Mathlib.Data.Nat.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-!
Fu, Lin, and Sun proved this identity in *Permanent identities, combinatorial sequences,
and permutation statistics*, https://arxiv.org/abs/2109.11506, Section 2.1.

This formalization evaluates the alternating Ferrers permanent using the central factorial
recurrence. Its signed inverse-binomial series satisfies the differential equation of the
second derivative of `X tanh(X/2)`, which yields the Bernoulli-number formula.
-/

namespace A036968

/-- The central factorial numbers with squares on the diagonal of the recurrence. -/
def stirling : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => stirling m r + (r + 1)^2 * stirling m (r + 1)

theorem stirling_eq_zero_of_lt {m r : ℕ} (h : m < r) : stirling m r = 0 := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => exact (Nat.lt_irrefl 0 h).elim
    | succ r => rfl
  | succ m ih =>
    cases r with
    | zero => exact (Nat.not_lt_zero _ h).elim
    | succ r =>
      have h' := Nat.lt_of_succ_lt_succ h
      simp [stirling, ih h', ih (Nat.lt_trans h' (Nat.lt_succ_self r))]

end A036968

open PowerSeries

namespace A036968

noncomputable section

abbrev Series := ℚ⟦X⟧

abbrev D := PowerSeries.derivative ℚ

def plus : Series := rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ)

def minus : Series := rescale (-(1 / 2) : ℚ) (PowerSeries.exp ℚ)

def u : Series := plus - minus

def c : Series := C (1 / 2 : ℚ) * (plus + minus)

theorem pair_inverse : plus * minus = 1 := by
  unfold plus minus
  rw [exp_mul_exp_eq_exp_add]
  norm_num [rescale_zero]

theorem sq_plus : plus ^ 2 = PowerSeries.exp ℚ := by
  rw [pow_two, plus, exp_mul_exp_eq_exp_add]
  norm_num

private theorem const_rescaled_exp (a : ℚ) : constantCoeff (rescale a (PowerSeries.exp ℚ)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul, coeff_exp]
  norm_num

theorem const_u : constantCoeff u = 0 := by
  simp [u, plus, minus, const_rescaled_exp]

theorem const_c : constantCoeff c = 1 := by
  norm_num [c, plus, minus, const_rescaled_exp]

theorem coeff_u_one : coeff 1 u = 1 := by
  norm_num [u, plus, minus, coeff_rescale, coeff_exp]

theorem derivative_rescaled_exp (a : ℚ) :
    D (rescale a (PowerSeries.exp ℚ)) = C a * rescale a (PowerSeries.exp ℚ) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_C_mul, coeff_exp, Algebra.algebraMap_self,
    RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem derivative_u : D u = c := by
  unfold u c plus minus
  rw [map_sub, derivative_rescaled_exp, derivative_rescaled_exp, map_neg]
  ring

theorem derivative_c : D c = C (1 / 4 : ℚ) * u := by
  unfold u c plus minus
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, map_add,
    derivative_rescaled_exp, derivative_rescaled_exp, map_neg]
  change C (1 / 2 : ℚ) * _ = _
  rw [show (C (1 / 4 : ℚ) : Series) = (C (1 / 2 : ℚ))^2 by rw [← map_pow]; norm_num]
  ring

theorem hyperbolic : c^2 = 1 + C (1 / 4 : ℚ) * u^2 := by
  unfold c u
  rw [show (C (1 / 4 : ℚ) : Series) = (C (1 / 2 : ℚ))^2 by rw [← map_pow]; norm_num]
  have h : (4 : Series) * (C (1 / 2 : ℚ))^2 = 1 := by
    rw [← map_ofNat C 4, ← map_pow, ← map_mul]
    norm_num
  linear_combination (4 * (C (1 / 2 : ℚ))^2) * pair_inverse + h

theorem inv_c : c * c⁻¹ = 1 := c.mul_inv_cancel (by rw [const_c]; norm_num)

theorem D_mul (f g : Series) : D (f * g) = D f * g + f * D g := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  ring

end

end A036968

open PowerSeries

namespace A036968

noncomputable section

def tangent : Series := C (1 / 2 : ℚ) * u * c⁻¹

/-- The exponential generating function whose even coefficients give the signed
Genocchi numbers after multiplying by the corresponding factorial. -/
def expected : Series := D (D (X * tangent))

private theorem scalar_quarter : (C (1 / 4 : ℚ) : Series) = (C (1 / 2 : ℚ)) ^ 2 := by
  rw [← map_pow]
  norm_num

private theorem scalar_twice_half : (2 : Series) * C (1 / 2 : ℚ) = 1 := by
  rw [← map_ofNat C 2, ← map_mul]
  norm_num

theorem derivative_tangent : D tangent = C (1 / 2 : ℚ) * (c⁻¹)^2 := by
  unfold tangent
  rw [D_mul, D_mul, derivative_C, zero_mul, zero_add, derivative_u, derivative_inv', derivative_c]
  have hc : c^2 * (c⁻¹)^2 = 1 := by rw [← mul_pow, inv_c, one_pow]
  have hu : C (1 / 4 : ℚ) * u^2 * (c⁻¹)^2 = 1 - (c⁻¹)^2 := by
    calc
      _ = (c^2 - 1) * (c⁻¹)^2 := by rw [hyperbolic]; ring
      _ = 1 - (c⁻¹)^2 := by rw [sub_mul, hc, one_mul]
  linear_combination (C (1 / 2 : ℚ)) * inv_c - (C (1 / 2 : ℚ)) * hu

theorem expected_formula : expected = (c⁻¹)^2 - X * C (1 / 4 : ℚ) * u * (c⁻¹)^3 := by
  unfold expected
  rw [D_mul, derivative_X, one_mul, derivative_tangent, map_add, derivative_tangent,
    D_mul, derivative_X, one_mul, D_mul, derivative_C, zero_mul, zero_add, derivative_pow,
    derivative_inv', derivative_c, scalar_quarter]
  linear_combination (c⁻¹)^2 * scalar_twice_half -
    X * u * (c⁻¹)^3 * (C (1 / 2 : ℚ))^2 * scalar_twice_half

theorem expected_ode : (2 * c * u) * D expected + (u^2 - 2) * expected + 2 = 0 := by
  have hD : D expected = -(3 * C (1 / 4 : ℚ) * u * (c⁻¹)^3) -
      X * C (1 / 4 : ℚ) * c * (c⁻¹)^3 +
      3 * X * (C (1 / 4 : ℚ))^2 * u^2 * (c⁻¹)^4 := by
    rw [expected_formula, map_sub, derivative_pow, derivative_inv', derivative_c,
      D_mul, D_mul, D_mul, derivative_X, one_mul, derivative_C, mul_zero, add_zero,
      derivative_u, derivative_pow, derivative_inv', derivative_c]
    norm_num
    ring
  let q : Series := C (1 / 4 : ℚ)
  let i := c⁻¹
  have hquarter : 4 * q = 1 := by
    dsimp [q]
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hhyper : c ^ 2 = 1 + q * u ^ 2 := hyperbolic
  have hInv : c * i = 1 := inv_c
  have hInvSq : c^2 * i^2 = 1 := by rw [← mul_pow, hInv, one_pow]
  have hconstant : (u^2-2) - 6*q*u^2 = -2*c^2 := by
    linear_combination 2 * hhyper - u^2 * hquarter
  have hx : -2*q*c^2 + 6*q^2*u^2 - q*u^2 + 2*q = 0 := by
    linear_combination -2*q*hhyper + q*u^2*hquarter
  rw [hD, expected_formula]
  change (2*c*u)*(-(3*q*u*i^3) - X*q*c*i^3 + 3*X*q^2*u^2*i^4) +
    (u^2-2)*(i^2-X*q*u*i^3)+2 = 0
  calc
    _ = (((u^2-2)-6*q*u^2)*i^2 + 2) +
        X*u*i^3*(-2*q*c^2 + 6*q^2*u^2 - q*u^2 + 2*q) := by
      linear_combination (-6*q*u^2*i^2 + 6*X*q^2*u^3*i^3) * hInv
    _ = -2 * (c^2 * i^2) + 2 := by rw [hconstant, hx]; ring
    _ = 0 := by rw [hInvSq]; ring

theorem coeff_expected_one : coeff 1 expected = 0 := by
  have h : constantCoeff (D expected) = 0 := by
    rw [expected_formula, map_sub, derivative_pow, derivative_inv', derivative_c,
      D_mul, D_mul, D_mul, derivative_X, one_mul, derivative_C, mul_zero, add_zero]
    simp [const_u]
  rw [← coeff_zero_eq_constantCoeff, coeff_derivative] at h
  simpa using h

private def G : Series := 2 * (bernoulliPowerSeries ℚ - rescale (2 : ℚ) (bernoulliPowerSeries ℚ))

private theorem G_relation : G * (PowerSeries.exp ℚ + 1) = 2 * X := by
  let B := bernoulliPowerSeries ℚ
  let E := PowerSeries.exp ℚ
  have hB : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB2 : rescale (2 : ℚ) B * (E^2 - 1) = 2 * X := by
    have h := congrArg (rescale (2 : ℚ)) hB
    have he : rescale (2 : ℚ) E = E^2 := (exp_pow_eq_rescale_exp (A := ℚ) 2).symm
    rw [map_mul, map_sub, map_one, he, rescale_X, map_ofNat] at h
    exact h
  have hne : E - 1 ≠ 0 := by
    intro hf
    have h1 := congrArg (coeff 1) hf
    norm_num [E, coeff_exp] at h1
  apply mul_right_cancel₀ hne
  change 2 * (B - rescale (2 : ℚ) B) * (E + 1) * (E - 1) = (2 * X) * (E - 1)
  linear_combination 2 * (E + 1) * hB - 2 * hB2

private theorem tangent_relation : tangent * (PowerSeries.exp ℚ + 1) = PowerSeries.exp ℚ - 1 := by
  have hc : plus * (2 * c) = PowerSeries.exp ℚ + 1 := by
    unfold c
    calc
      _ = plus * ((2 * C (1 / 2 : ℚ)) * (plus + minus)) := by ring
      _ = plus ^ 2 + plus * minus := by rw [scalar_twice_half]; ring
      _ = _ := by rw [sq_plus, pair_inverse]
  rw [← hc]
  unfold tangent u
  linear_combination (C (1 / 2 : ℚ)) * 2 * (plus - minus) * plus * inv_c +
    (plus - minus) * plus * scalar_twice_half + sq_plus - pair_inverse

theorem x_tangent : X * tangent = X - G := by
  let E := PowerSeries.exp ℚ
  have hne : E + 1 ≠ 0 := by
    intro h
    have h0 := congrArg constantCoeff h
    norm_num [E] at h0
  apply mul_right_cancel₀ hne
  have h1 : tangent * (E + 1) = E - 1 := tangent_relation
  have h2 : G * (E + 1) = 2 * X := G_relation
  linear_combination X * h1 + h2

theorem coeff_G (n : ℕ) : coeff n G = OMA.S_oeis_a036968.a n / (n.factorial : ℚ) := by
  unfold G OMA.S_oeis_a036968.a
  rw [← map_ofNat C 2, coeff_C_mul, map_sub, coeff_rescale]
  simp [bernoulliPowerSeries]
  ring

theorem coeff_expected (n : ℕ) :
    coeff n expected * (n.factorial : ℚ) = -OMA.S_oeis_a036968.a (n + 2) := by
  rw [expected, x_tangent, coeff_derivative, coeff_derivative, map_sub, coeff_G]
  have hc : coeff (n + 1 + 1) (X : Series) = 0 := by simp [coeff_X]
  rw [hc, zero_sub]
  rw [show n+1+1=n+2 by omega]
  simp only [show n + 2 = (n+1).succ by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have h0 : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  push_cast
  ring

end

end A036968

open PowerSeries

namespace A036968

noncomputable section

private theorem D_power_u (k : ℕ) : D (u ^ (k+1)) = C ((k : ℚ)+1) * u^k * c := by
  rw [derivative_pow, show k+1-1=k by omega, derivative_u, map_add, map_one, map_natCast]
  push_cast
  rfl

private theorem second_u (r : ℕ) : D (D ((u^2)^(r+1))) =
    C ((2*(r : ℚ)+2)*(2*(r : ℚ)+1)) * (u^2)^r +
      C (((r : ℚ)+1)^2) * (u^2)^(r+1) := by
  simp only [← pow_mul]
  rw [show 2*(r+1)=2*r+1+1 by omega, D_power_u (2*r+1), D_mul, D_mul,
    derivative_C, zero_mul, zero_add, D_power_u (2*r), derivative_c,
    show 2*r+1+1=2*r+2 by omega, pow_add u (2*r) 2, pow_add u (2*r) 1, pow_one]
  have hquarter : C (1 / 4 : ℚ) * 4 = (1 : Series) := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hc : c^2 = 1 + C (1 / 4 : ℚ) * u^2 := hyperbolic
  push_cast
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat]
  linear_combination (2*C (r : ℚ)+2)*(2*C (r : ℚ)+1)*u^(2*r) * hc +
    (C (r : ℚ)+1)^2*u^(2*r)*u^2 * hquarter

theorem factorial_pair (m : ℕ) :
    ((2*(m+1)).factorial : ℚ) = (2*(m : ℚ)+2) * (2*(m : ℚ)+1) * ((2*m).factorial : ℚ) := by
  rw [show 2*(m+1)=(2*m+1).succ by omega, Nat.factorial_succ (2*m+1),
    show 2*m+1=(2*m).succ by omega, Nat.factorial_succ (2*m)]
  push_cast
  ring

def scaled (m r : ℕ) : ℚ :=
  coeff (2*m) ((u^2)^r) * ((2*m).factorial : ℚ) / ((2*r).factorial : ℚ)

private theorem scaled_succ (m r : ℕ) :
    scaled (m+1) (r+1) = scaled m r + ((r : ℚ)+1)^2 * scaled m (r+1) := by
  have h := congrArg (coeff (2*m)) (second_u r)
  simp only [coeff_derivative, map_add, coeff_C_mul] at h
  rw [show 2*m+1+1=2*(m+1) by omega] at h
  push_cast at h
  have h' : coeff (2*(m+1)) ((u^2)^(r+1)) * ((2*(m:ℚ)+2)*(2*(m:ℚ)+1)) =
    ((2*(r:ℚ)+2)*(2*(r:ℚ)+1))*coeff (2*m) ((u^2)^r) +
      ((r:ℚ)+1)^2*coeff (2*m) ((u^2)^(r+1)) := by
    linear_combination h
  unfold scaled
  calc
    _ = (coeff (2*(m+1)) ((u^2)^(r+1)) * ((2*(m:ℚ)+2)*(2*(m:ℚ)+1))) *
          (((2*m).factorial : ℚ) / ((2*(r+1)).factorial : ℚ)) := by
      rw [factorial_pair m]
      ring
    _ = _ := by
      rw [h', factorial_pair r]
      have hr0 : ((2*r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*r)
      have hr1 : 2 * (r:ℚ) + 1 ≠ 0 := by positivity
      have hr2 : 2 * (r:ℚ) + 2 ≠ 0 := by positivity
      field_simp

theorem scaled_stirling (m r : ℕ) : scaled m r = (stirling m r : ℚ) := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero => norm_num [scaled, stirling]
    | succ r =>
      simp [scaled, stirling, coeff_zero_eq_constantCoeff, const_u]
  | succ m ih =>
    cases r with
    | zero => simp [scaled, stirling, coeff_one]
    | succ r =>
      rw [scaled_succ, ih, ih, stirling]
      push_cast
      rfl

end

end A036968

open PowerSeries Finset

namespace A036968

noncomputable section

private def weight (r : ℕ) : ℚ :=
  (-1 : ℚ)^r * (r.factorial : ℚ)^2 / ((2*r).factorial : ℚ)

private theorem weight_zero : weight 0 = 1 := by norm_num [weight]

private theorem weight_recurrence (r : ℕ) :
    (4 * (r : ℚ) + 2) * weight (r+1) = -((r : ℚ) + 1) * weight r := by
  unfold weight
  rw [show 2*(r+1)=(2*r+1).succ by omega, Nat.factorial_succ (2*r+1)]
  rw [show 2*r+1=(2*r).succ by omega, Nat.factorial_succ (2*r), Nat.factorial_succ r]
  push_cast
  rw [pow_succ (-1 : ℚ) r]
  have hr : (r : ℚ) + 1 ≠ 0 := by positivity
  have hr1 : 2 * (r : ℚ) + 1 ≠ 0 := by positivity
  have hr2 : 2 * (r : ℚ) + 1 + 1 ≠ 0 := by positivity
  have hf : ((2*r).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*r)
  field_simp
  ring

private def K : Series := mk weight

private theorem coeff_X_step (n : ℕ) (f : Series) : coeff (n+1) (X*f) = coeff n f := by
  simpa only [pow_one] using coeff_X_pow_mul f 1 n

private theorem K_ode : ((4 + X) * X) * D K + (X - 2) * K + 2 = 0 := by
  rw [show ((4 + X) * X) * D K + (X - 2) * K + 2 =
     4 * (X * D K) + X * (X * D K) + X*K - 2*K + 2 by ring]
  ext n
  by_cases hn : n = 0
  · subst n
    simp [coeff_zero_eq_constantCoeff, K, weight_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcross : coeff (r + 1) (X * (X * D K)) = (r : ℚ) * weight r := by
    rw [coeff_X_step]
    cases r with
    | zero => simp [coeff_zero_X_mul]
    | succ r => simp [coeff_derivative, K, mul_comm]
  rw [map_add, map_sub, map_add, map_add, hcross]
  rw [← map_ofNat C 4, ← map_ofNat C 2]
  simp only [coeff_C_mul, coeff_X_step, coeff_derivative, K, coeff_mk, coeff_C,
    Nat.succ_ne_zero, if_false, add_zero, map_zero]
  linear_combination weight_recurrence r

private theorem subst_u_sq : HasSubst (u^2) :=
  HasSubst.of_constantCoeff_zero' (by simp [const_u])

private def F : Series := K.subst (u^2)

private theorem F_ode : (2 * c * u) * D F + (u^2 - 2) * F + 2 = 0 := by
  let hom : Series →ₐ[ℚ] Series := PowerSeries.substAlgHom subst_u_sq
  have h := congrArg hom K_ode
  have hX : hom (X : Series) = u^2 := PowerSeries.substAlgHom_X subst_u_sq
  have hK : hom K = F := by
    change (PowerSeries.substAlgHom (R := ℚ) subst_u_sq) K = F
    rw [PowerSeries.coe_substAlgHom subst_u_sq]
    rfl
  have hD : hom (D K) = (D K).subst (u^2) := by
    change (PowerSeries.substAlgHom (R := ℚ) subst_u_sq) (D K) = _
    rw [PowerSeries.coe_substAlgHom subst_u_sq]
  simp only [map_add, map_mul, map_sub, map_ofNat, hX, hK, hD, map_zero] at h
  have hder : D F = (D K).subst (u^2) * (2*u*c) := by
    rw [F, derivative_subst subst_u_sq, derivative_pow, derivative_u]
    norm_num [mul_assoc]
  have hquarter : (4 : Series) * C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]
    norm_num
  have hquad : (4 : Series) * c^2 = 4 + u^2 := by
    rw [hyperbolic, mul_add, mul_one, ← mul_assoc, hquarter, one_mul]
  rw [hder]
  calc
    _ = (4*c^2)*u^2*(D K).subst (u^2) + (u^2-2)*F+2 := by ring
    _ = 0 := by rw [hquad]; exact h

private theorem coeff_power_u_zero {n r : ℕ} (h : n < r) : coeff n (u ^ r) = 0 := by
  obtain ⟨v, hv⟩ := (X_dvd_iff (φ := u)).mpr const_u
  rw [hv, mul_pow, mul_comm, coeff_mul_X_pow', if_neg (by omega : ¬ r ≤ n)]

private theorem power_coeff_zero {m r : ℕ} (h : m < r) :
    coeff (2*m) ((u^2)^r) = 0 := by
  rw [← pow_mul]
  exact coeff_power_u_zero (by omega)

private theorem coeff_F_above (n r : ℕ) (h : n < 2*r) :
    coeff n ((u^2)^r) = 0 := by
  rw [← pow_mul]
  exact coeff_power_u_zero h

private theorem coeff_F_one : coeff 1 F = 0 := by
  rw [F, coeff_subst' subst_u_sq]
  apply finsum_eq_zero_of_forall_eq_zero
  intro r
  cases r with
  | zero => simp
  | succ r => rw [coeff_F_above 1 _ (by omega), smul_zero]

private theorem coeff_F_sum (m : ℕ) :
    coeff (2*m) F = ∑ r ∈ range (m+1), weight r * coeff (2*m) ((u^2)^r) := by
  rw [F, coeff_subst' subst_u_sq]
  simp only [K, coeff_mk, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro r hr
  rw [Function.mem_support] at hr
  by_contra! hh
  change r ∉ range (m+1) at hh
  rw [mem_range] at hh
  exact hr (by rw [power_coeff_zero (by omega : m < r), mul_zero])

private theorem constant_two : constantCoeff (2 : Series) = 2 := by
  exact map_ofNat PowerSeries.constantCoeff 2

private theorem constant_from_ode {f : Series}
    (h : (2*c*u)*D f+(u^2-2)*f+2=0) : constantCoeff f = 1 := by
  have h0 := congrArg PowerSeries.constantCoeff h
  simp [const_u, constant_two] at h0
  linarith

private theorem leading_v : coeff 1 ((2 : Series)*c*u) = 2 := by
  rw [mul_assoc, ← map_ofNat C 2, coeff_C_mul, coeff_mul]
  simp [Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff,
    const_c, const_u, coeff_u_one]

private theorem F_eq_expected : F = expected := by
  let gap := F - expected
  have hODE : (2*c*u)*D gap+(u^2-2)*gap = 0 := by
    dsimp [gap]
    rw [map_sub]
    linear_combination F_ode - expected_ode
  have each (n : ℕ) : coeff n gap = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsmall : n < 2
      · interval_cases n
        · simp [gap, constant_from_ode F_ode, constant_from_ode expected_ode]
        · simp [gap, coeff_F_one, coeff_expected_one]
      have hn : 2 ≤ n := by omega
      have hl : coeff n ((2*c*u)*D gap) = 2 * ((n : ℚ) * coeff n gap) := by
        rw [coeff_mul, sum_eq_single (1,n-1)]
        · simp only [leading_v, coeff_derivative, show n-1+1=n by omega]
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          ring
        · rintro ⟨i,j⟩ hij hne
          have hs : i + j = n := mem_antidiagonal.mp hij
          by_cases hi : i = 0
          · subst i
            simp [coeff_zero_eq_constantCoeff, const_u]
          have hic : i ≠ 1 := by
            intro he
            subst i
            exact hne (Prod.ext rfl (by omega))
          rw [coeff_derivative, ih (j+1) (by omega), zero_mul, mul_zero]
        · intro hh
          exact (hh (mem_antidiagonal.mpr (by simp; omega))).elim
      have hr : coeff n ((u^2-2)*gap) = -2 * coeff n gap := by
        rw [coeff_mul, sum_eq_single (0,n)]
        · simp [coeff_zero_eq_constantCoeff, const_u, constant_two]
        · rintro ⟨i,j⟩ hij hne
          have hs : i + j = n := mem_antidiagonal.mp hij
          have hi : i ≠ 0 := by
            intro he
            subst i
            exact hne (Prod.ext rfl (by omega))
          rw [ih j (by omega), mul_zero]
        · intro hh
          exact (hh (mem_antidiagonal.mpr (by simp))).elim
      have he := congrArg (coeff n) hODE
      simp only [map_add, map_zero, hl, hr] at he
      have prodzero : (2 * ((n : ℚ) - 1)) * coeff n gap = 0 := by
        linear_combination he
      have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      exact (mul_eq_zero.mp prodzero).resolve_left (by linarith)
  apply PowerSeries.ext
  intro n
  exact sub_eq_zero.mp (by simpa only [gap, map_sub] using each n)

theorem signed_genocchi (m : ℕ) : -OMA.S_oeis_a036968.a (2*m+2) =
    ∑ r ∈ range (m+1), (-1 : ℚ)^r * (r.factorial : ℚ)^2 * (stirling m r : ℚ) := by
  rw [← coeff_expected (2*m), ← F_eq_expected, coeff_F_sum, Finset.sum_mul]
  refine sum_congr rfl ?_
  intro r _
  rw [← scaled_stirling m r]
  unfold weight scaled
  ring

end

end A036968

namespace A036968

open Equiv Finset

section Semiring

variable {R : Type*} [CommSemiring R]

/-- Expansion of a permanent at the initial column. -/
theorem permanent_column_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ i : Fin (n+1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.prod_univ_succ, Matrix.permanent, Finset.mul_sum,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Fin.succAbove_zero, Equiv.coe_refl, id, Matrix.submatrix_apply]
  · calc
      _ = A j.succ 0 * ((A.submatrix j.succ.succAbove Fin.succ).submatrix j.cycleRange id).permanent := by
        rw [Matrix.permanent, mul_sum]
        apply sum_congr rfl
        intro σ _
        simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
          Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
          Matrix.submatrix_apply, id_eq]
      _ = _ := by rw [Matrix.permanent_permute_cols]

/-- Expansion of a permanent at the initial row. -/
theorem permanent_row_zero {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.permanent = ∑ j : Fin (n+1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  rw [← Matrix.permanent_transpose A, permanent_column_zero]
  apply sum_congr rfl
  intro j _
  rw [← Matrix.permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  simp only [Matrix.transpose_apply, Matrix.transpose_submatrix]

/-- A permanent can be written with the permutation acting on columns. -/
theorem permanent_apply_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    A.permanent = ∑ σ : Equiv.Perm ι, ∏ i, A i (σ i) := by
  rw [← Matrix.permanent_transpose A, Matrix.permanent]
  rfl

/-- Zero rows give a zero permanent. -/
theorem permanent_of_zero_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i : ι) (hi : ∀ j, A i j = 0) : A.permanent = 0 := by
  rw [permanent_apply_rows]
  apply sum_eq_zero
  intro σ _
  exact prod_eq_zero (mem_univ i) (hi (σ i))

/-- The permanent of the all-one matrix is the factorial of its dimension. -/
theorem permanent_all_ones (n : ℕ) :
    (Matrix.of (fun _ _ : Fin n => (1 : R))).permanent = (n.factorial : R) := by
  simp [Matrix.permanent, Fintype.card_perm]

/-- Permuting the entries independently in both index sets preserves the permanent. -/
theorem permanent_change_indices {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β R) :
    (A.submatrix e e).permanent = A.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv (e.permCongr)
  intro σ
  apply Fintype.prod_equiv e
  intro i
  simp [Equiv.permCongr_apply]

/-- Pull a scalar from every row of a matrix. -/
theorem permanent_mul_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (f : ι → R) :
    (Matrix.of (fun i j => f i * A i j)).permanent = (∏ i, f i) * A.permanent := by
  rw [permanent_apply_rows, permanent_apply_rows, mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [Matrix.of_apply, prod_mul_distrib]

end Semiring

/-- Subtracting one row from another subtracts their individual permanents. -/
theorem permanent_update_row_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (i : ι) (v w : ι → ℤ) :
    (A.updateRow i (v-w)).permanent = (A.updateRow i v).permanent - (A.updateRow i w).permanent := by
  simp only [permanent_apply_rows, ← mul_prod_erase _ _ (mem_univ i), Matrix.updateRow_self]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  have hj (u : ι → ℤ) : (∏ j ∈ (univ.erase i), A.updateRow i u j (σ j)) =
      ∏ j ∈ (univ.erase i), A j (σ j) := by
    apply prod_congr rfl
    intro j hj
    rw [Matrix.updateRow_ne (ne_of_mem_erase hj)]
  rw [hj, hj, hj, Pi.sub_apply, sub_mul]

end A036968

namespace A036968

open Finset Equiv

/-- The alternating half-line restrictions, followed by the carried all-one rows. -/
def blockEntry (m r i j : ℕ) : ℤ :=
  if i < 2*m then
    if i%2=0 then if r+i ≤ j then 1 else 0
    else if j < r+i then 1 else 0
  else 1

/-- Matrix with `m` alternating row pairs and `r` carried all-one rows. -/
def blockMatrix (n m r : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => blockEntry m r i.val j.val

def blockPermanent (m r : ℕ) : ℤ := (blockMatrix (r+2*m) m r).permanent

@[simp] theorem blockPermanent_zero (r : ℕ) : blockPermanent 0 r = (r.factorial : ℤ) := by
  simpa [blockPermanent, blockMatrix, blockEntry] using (permanent_all_ones (R := ℤ) r)

private def growingBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  blockMatrix (r+2*m+2) (m+1) r

private def plusBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (growingBlock m r).updateRow 0 (fun _ => 1)

private def minusBlock (m r : ℕ) : Matrix (Fin (r+2*m+2)) (Fin (r+2*m+2)) ℤ :=
  (growingBlock m r).updateRow 0 (fun j => if j.val<r then 1 else 0)

private theorem growingBlock_row_one (m r : ℕ) (j : Fin (r+2*m+2)) :
    growingBlock m r ⟨1, by omega⟩ j = if j.val < r+1 then 1 else 0 := by
  simp [growingBlock, blockMatrix, blockEntry, show 1<2*(m+1) by omega]

private theorem growingBlock_subtraction (m r : ℕ) :
    (growingBlock m r).permanent = (plusBlock m r).permanent - (minusBlock m r).permanent := by
  have he : growingBlock m r = (growingBlock m r).updateRow 0
      ((fun _ => (1 : ℤ)) - (fun j : Fin (r+2*m+2) => if j.val<r then 1 else 0)) := by
    ext i j
    by_cases hi : i=0
    · subst i
      rw [Matrix.updateRow_self, Pi.sub_apply]
      by_cases hj : j.val < r
      · simp [growingBlock, blockMatrix, blockEntry, show 0 < 2*(m+1) by omega, hj,
          Nat.not_le_of_gt hj]
      · simp [growingBlock, blockMatrix, blockEntry, show 0 < 2*(m+1) by omega, hj,
          Nat.le_of_not_gt hj]
    · rw [Matrix.updateRow_ne hi]
  unfold plusBlock minusBlock
  rw [← permanent_update_row_sub, ← he]

/-- Deleting a column below a given threshold lowers the threshold by one. -/
theorem succAbove_lt_threshold {n t : ℕ} (pivot : Fin (n+1)) (j : Fin n) (h : pivot.val<t) :
    (pivot.succAbove j).val < t ↔ j.val < t-1 := by
  by_cases hlt : j.castSucc < pivot
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have := Fin.lt_def.mp hlt
    simp only [Fin.val_castSucc] at this ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt)]
    simp only [Fin.val_succ]
    omega

private theorem blockEntry_shift (m r u i x y : ℕ)
    (h : x < r+i+2 ↔ y < u+i) : blockEntry (m+1) r (i+2) x = blockEntry m u i y := by
  have hr : i+2 < 2*(m+1) ↔ i < 2*m := by omega
  have hp : (i+2)%2=i%2 := by omega
  have ht : r+(i+2)=r+i+2 := by omega
  have hle : r+i+2 ≤ x ↔ u+i ≤ y := by omega
  simp [blockEntry, hr, hp, ht, h, hle]

private theorem sum_fin_threshold (n t : ℕ) (ht : t≤n) (c : ℤ) :
    (∑ j : Fin n, if j.val<t then c else 0) = (t : ℤ)*c := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j<t then c else 0) n, ← sum_filter]
  have hf : (range n).filter (fun j => j<t) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [hf, sum_const, card_range, nsmul_eq_mul]

private theorem minusBlock_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r)
    (k : Fin (r+2*m+1)) (hk : k.val<r) :
    ((minusBlock m r).submatrix Fin.succ j.succAbove).submatrix Fin.succ k.succAbove =
      blockMatrix (r+2*m) m r := by
  ext i c
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply]
  unfold minusBlock
  rw [Matrix.updateRow_ne (Fin.succ_ne_zero _)]
  change blockEntry (m+1) r (i.val+2) (j.succAbove (k.succAbove c)).val =
    blockEntry m r i.val c.val
  apply blockEntry_shift
  have hj' : j.val<r+i.val+2 := by omega
  have hk' : k.val<r+i.val+2-1 := by omega
  rw [succAbove_lt_threshold _ _ hj', succAbove_lt_threshold _ _ hk']
  simp

private theorem minusBlock_first_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val<r) :
    ((minusBlock m r).submatrix Fin.succ j.succAbove).permanent = (r : ℤ)*blockPermanent m r := by
  rw [permanent_row_zero]
  trans ∑ k : Fin (r+2*m+1), if k.val<r then blockPermanent m r else 0
  · apply sum_congr rfl
    intro k _
    have hc : (j.succAbove k).val < r+1 ↔ k.val<r := by
      simpa using succAbove_lt_threshold j k (show j.val<r+1 by omega)
    have he : ((minusBlock m r).submatrix Fin.succ j.succAbove) 0 k =
        if k.val<r then 1 else 0 := by
      rw [Matrix.submatrix_apply, minusBlock, Matrix.updateRow_ne (Fin.succ_ne_zero _)]
      change growingBlock m r ⟨1, by omega⟩ (j.succAbove k) = _
      simp only [growingBlock_row_one, hc]
    rw [he]
    split_ifs with hk
    · rw [one_mul, minusBlock_minor _ _ _ hj _ hk]
      rfl
    · rw [zero_mul]
  · exact sum_fin_threshold _ _ (by omega) _

private theorem minusBlock_permanent (m r : ℕ) :
    (minusBlock m r).permanent = (r : ℤ)^2 * blockPermanent m r := by
  rw [permanent_row_zero]
  trans ∑ j : Fin (r+2*m+2), if j.val<r then (r : ℤ)*blockPermanent m r else 0
  · apply sum_congr rfl
    intro j _
    rw [minusBlock, Matrix.updateRow_self]
    split_ifs with hj
    · rw [one_mul, ← minusBlock, minusBlock_first_minor m r j hj]
    · rw [zero_mul]
  · rw [sum_fin_threshold _ _ (by omega), pow_two, mul_assoc]

private def swapFirstTwo (n : ℕ) : Perm (Fin (n+2)) := Equiv.swap 0 ⟨1, by omega⟩

private theorem swapFirstTwo_succ_succ (n : ℕ) (i : Fin n) :
    swapFirstTwo n i.succ.succ = i.succ.succ := by
  unfold swapFirstTwo
  apply swap_apply_of_ne_of_ne
  · exact Fin.succ_ne_zero _
  · intro h
    have := congrArg Fin.val h
    simp only [Fin.val_succ] at this
    omega

private theorem plusBlock_minor (m r : ℕ) (j : Fin (r+2*m+2)) (hj : j.val <r+1) :
    ((((plusBlock m r).submatrix (swapFirstTwo (r+2*m)) id).submatrix Fin.succ j.succAbove).submatrix
      (finRotate (r+2*m+1)) id) = blockMatrix (r+2*m+1) m (r+1) := by
  ext i c
  simp only [Matrix.submatrix_apply, id_eq]
  by_cases hi : i=Fin.last (r+2*m)
  · subst i
    rw [finRotate_last]
    change (plusBlock m r) (swapFirstTwo (r+2*m) ⟨1, by omega⟩) (j.succAbove c) = _
    rw [swapFirstTwo, swap_apply_right, plusBlock, Matrix.updateRow_self]
    simp [blockMatrix, blockEntry, show ¬ r+2*m<2*m by omega]
  · have hi' : i.val < r+2*m := by
      have h := i.isLt
      rw [Fin.ext_iff, Fin.val_last] at hi
      omega
    let i' : Fin (r+2*m) := ⟨i.val, hi'⟩
    have hrot : finRotate (r+2*m+1) i = i'.succ :=
      Fin.ext (by rw [coe_finRotate_of_ne_last hi]; rfl)
    rw [hrot, swapFirstTwo_succ_succ, plusBlock,
      Matrix.updateRow_ne (Fin.succ_ne_zero _)]
    change blockEntry (m+1) r (i.val+2) (j.succAbove c).val = blockEntry m (r+1) i.val c.val
    apply blockEntry_shift
    have hc := succAbove_lt_threshold j c (show j.val<r+i.val+2 by omega)
    rw [show r+i.val+2-1=r+1+i.val by omega] at hc
    exact hc

private theorem plusBlock_permanent (m r : ℕ) :
    (plusBlock m r).permanent = (r+1 : ℕ) * blockPermanent m (r+1) := by
  rw [← Matrix.permanent_permute_cols (swapFirstTwo (r+2*m)) (plusBlock m r), permanent_row_zero]
  trans ∑ j : Fin (r+2*m+2), if j.val<r+1 then blockPermanent m (r+1) else 0
  · apply sum_congr rfl
    intro j _
    rw [Matrix.submatrix_apply, id_eq]
    have he : (plusBlock m r) (swapFirstTwo (r+2*m) 0) j = if j.val<r+1 then 1 else 0 := by
      have hne : (⟨1, by omega⟩ : Fin (r+2*m+2)) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        change (1 : ℕ) = 0 at hv
        omega
      rw [swapFirstTwo, swap_apply_left, plusBlock, Matrix.updateRow_ne hne, growingBlock_row_one]
    rw [he]
    split_ifs with hj
    · rw [one_mul, ← Matrix.permanent_permute_cols (finRotate (r+2*m+1)), plusBlock_minor m r j hj]
      unfold blockPermanent
      exact congrArg (fun n => (blockMatrix n m (r+1)).permanent) (by omega)
    · rw [zero_mul]
  · exact sum_fin_threshold _ _ (by omega) _

/-- Each alternating pair either transfers one all-one row or uses two restricted columns. -/
theorem blockPermanent_succ (m r : ℕ) :
    blockPermanent (m+1) r = (r+1 : ℕ)*blockPermanent m (r+1) - (r : ℤ)^2 * blockPermanent m r := by
  change (growingBlock m r).permanent = _
  rw [growingBlock_subtraction, plusBlock_permanent, minusBlock_permanent]

end A036968

namespace A036968

open Finset

/-- The floor matrix in the statement, written with zero-based indices. -/
def floorMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (2*((i : ℤ)+1)-((j : ℤ)+1))/(n : ℤ)

theorem floorPermanent_even (m : ℕ) (hm : 0 < m) :
    (floorMatrix (2*m)).permanent = 0 := by
  apply permanent_of_zero_row _ (⟨m-1, by omega⟩ : Fin (2*m))
  intro j
  change (2*((((m-1 : ℕ) : ℤ))+1)-((j.val : ℤ)+1))/((2*m : ℕ) : ℤ) = 0
  have hj := j.isLt
  exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private def rowSign (m i : ℕ) : ℤ := if i < m then -1 else 1

private def absMatrix (m : ℕ) : Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℤ :=
  Matrix.of fun i j => rowSign m i.val * floorMatrix (2*m+1) i j

private theorem absMatrix_early {m : ℕ} (i j : Fin (2*m+1)) (hi : i.val < m) :
    absMatrix m i j = if 2*i.val+1 < j.val then 1 else 0 := by
  have hj := j.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change rowSign m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [rowSign, if_pos hi]
  split_ifs with h
  · rw [show (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) = -1 from
      (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [neg_one_mul]; omega)]
    decide
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega), mul_zero]

private theorem absMatrix_late {m : ℕ} (i j : Fin (2*m+1)) (hi : m ≤ i.val) :
    absMatrix m i j = if 2*m+j.val ≤ 2*i.val then 1 else 0 := by
  have hj := j.isLt
  have hi' := i.isLt
  have hd : 0 < ((2*m+1 : ℕ) : ℤ) := by omega
  change rowSign m i.val * ( (2*((i.val : ℤ)+1)-((j.val : ℤ)+1))/((2*m+1 : ℕ) : ℤ) ) = _
  rw [rowSign, if_neg (Nat.not_lt.mpr hi), one_mul]
  split_ifs with h
  · exact (Int.ediv_eq_iff_of_pos hd).mpr (by simp only [one_mul]; omega)
  · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)

private theorem floorPermanent_signed (m : ℕ) :
    (floorMatrix (2*m+1)).permanent = (-1 : ℤ)^m * (absMatrix m).permanent := by
  have he : floorMatrix (2*m+1) = Matrix.of (fun i j =>
      rowSign m i.val * absMatrix m i j) := by
    ext i j
    change floorMatrix (2*m+1) i j = rowSign m i.val *
      (rowSign m i.val * floorMatrix (2*m+1) i j)
    by_cases h : i.val < m <;> simp [rowSign,h]
  rw [he, permanent_mul_rows, Fin.prod_univ_eq_prod_range (rowSign m)]
  simp only [rowSign]
  have hfilter : (range (2*m+1)).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← prod_filter, hfilter, prod_const, card_range]

/-- Move the two forced rows to the front, and interleave the remaining two row types. -/
private def arrangedValue (k i : ℕ) : ℕ :=
  if i=0 then k
  else if i=1 then k+1
  else if i-2 < 2*k then
    if (i-2)%2=0 then (i-2)/2 else k+2+(i-2)/2
  else 2*k+2

private def arrangedRow (k : ℕ) (i : Fin (2*k+3)) : Fin (2*k+3) :=
  ⟨arrangedValue k i.val, by have := i.isLt; unfold arrangedValue; split_ifs <;> omega⟩

private theorem arrangedRow_injective (k : ℕ) : Function.Injective (arrangedRow k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  have he := congrArg Fin.val h
  change arrangedValue k i.val = arrangedValue k j.val at he
  unfold arrangedValue at he
  split_ifs at he <;> omega

private noncomputable def arrangedPerm (k : ℕ) : Equiv.Perm (Fin (2*k+3)) :=
  Equiv.ofBijective (arrangedRow k) (Finite.injective_iff_bijective.mp (arrangedRow_injective k))

private noncomputable def arrangedMatrix (k : ℕ) :
    Matrix (Fin (2*k+3)) (Fin (2*k+3)) ℤ :=
  (absMatrix (k+1)).submatrix (arrangedPerm k) id

private theorem arranged_apply (k : ℕ) (i j : Fin (2*k+3)) :
    arrangedMatrix k i j = absMatrix (k+1) (arrangedRow k i) j := rfl

private theorem initial_forced {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) R) (p : Fin (n+1))
    (h : ∀ j, A 0 j = if j=p then 1 else 0) :
    A.permanent = (A.submatrix Fin.succ p.succAbove).permanent := by
  rw [permanent_row_zero, sum_eq_single p]
  · rw [h, if_pos rfl, one_mul]
  · intro j _ hj
    rw [h, if_neg hj, zero_mul]
  · simp

private theorem arranged_forced_last (k : ℕ) (j : Fin (2*k+3)) :
    arrangedMatrix k 0 j = if j=Fin.last (2*k+2) then 1 else 0 := by
  rw [arranged_apply, absMatrix_early _ _ (by simp [arrangedRow, arrangedValue])]
  have hj := j.isLt
  have ht : 2*(arrangedRow k 0).val+1 < j.val ↔ j=Fin.last (2*k+2) := by
    rw [Fin.ext_iff]
    simp [arrangedRow, arrangedValue]
    omega
  simp only [ht]

private theorem arranged_forced_first (k : ℕ) (j : Fin (2*k+2)) :
    ((arrangedMatrix k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove) 0 j =
      if j=0 then 1 else 0 := by
  rw [Matrix.submatrix_apply, Fin.succAbove_last, arranged_apply,
    absMatrix_late _ _ (by simp [arrangedRow, arrangedValue])]
  have ht : 2*(k+1)+j.castSucc.val ≤ 2*(arrangedRow k (0 : Fin (2*k+2)).succ).val ↔ j=0 := by
    rw [Fin.ext_iff]
    simp [arrangedRow, arrangedValue]
  simp only [ht]

private theorem arranged_remaining (k : ℕ) :
    (((arrangedMatrix k).submatrix Fin.succ (Fin.last (2*k+2)).succAbove).submatrix
      Fin.succ (0 : Fin (2*k+2)).succAbove) = blockMatrix (2*k+1) k 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, arranged_apply]
  change absMatrix (k+1) (arrangedRow k i.succ.succ) j.succ.castSucc = blockEntry k 1 i.val j.val
  have hi := i.isLt
  have hj := j.isLt
  have hv : (arrangedRow k i.succ.succ).val =
      if i.val < 2*k then if i.val%2=0 then i.val/2 else k+2+i.val/2 else 2*k+2 := by
    simp [arrangedRow, arrangedValue]
  by_cases he : i.val<2*k
  · by_cases hp : i.val%2=0
    · simp only [he, hp, if_true] at hv
      rw [absMatrix_early _ _ (by omega)]
      simp only [blockEntry, he, hp, if_true, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(i.val/2)+1 < j.val+1 ↔ 1+i.val ≤ j.val := by omega
      simp only [ht]
    · simp only [he, hp, if_true, if_false] at hv
      rw [absMatrix_late _ _ (by omega)]
      simp only [blockEntry, he, hp, if_true, if_false, hv, Fin.val_castSucc, Fin.val_succ]
      have ht : 2*(k+1)+(j.val+1) ≤ 2*(k+2+i.val/2) ↔ j.val<1+i.val := by omega
      simp only [ht]
  · rw [if_neg he] at hv
    rw [absMatrix_late _ _ (by omega)]
    simp only [blockEntry, he, if_false, hv, Fin.val_castSucc, Fin.val_succ]
    exact if_pos (by omega)

theorem floorPermanent_odd_block (m : ℕ) :
    (floorMatrix (2*m+1)).permanent = (-1 : ℤ)^m * blockPermanent m 0 := by
  cases m with
  | zero =>
    change (floorMatrix 1).permanent = (-1 : ℤ)^0 * blockPermanent 0 0
    rw [Matrix.permanent_unique, pow_zero, one_mul, blockPermanent_zero]
    decide
  | succ k =>
    rw [floorPermanent_signed]
    congr 1
    rw [← Matrix.permanent_permute_cols (arrangedPerm k) (absMatrix (k+1))]
    change (arrangedMatrix k).permanent = _
    rw [initial_forced _ (Fin.last (2*k+2)) (arranged_forced_last k),
      initial_forced _ (0 : Fin (2*k+2)) (arranged_forced_first k), arranged_remaining,
      blockPermanent_succ]
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, one_mul, zero_pow (by decide : 2 ≠ 0),
      zero_mul, sub_zero]
    exact congrArg (fun n => (blockMatrix n k 1).permanent) (by omega)

end A036968

namespace A036968

open Finset

private def centralWeight (m r : ℕ) : ℤ :=
  (-1 : ℤ)^r * (r.factorial : ℤ) * (stirling m r : ℤ)

private theorem centralWeight_step (m r : ℕ) :
    centralWeight (m+1) (r+1) =
      ((r+1 : ℕ) : ℤ)^2 * centralWeight m (r+1) -
        ((r+1 : ℕ) : ℤ) * centralWeight m r := by
  simp only [centralWeight, stirling, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.factorial_succ, pow_succ, Nat.cast_one]
  ring

private theorem centralWeight_zero_of_lt {m r : ℕ} (h : m<r) : centralWeight m r = 0 := by
  simp [centralWeight, stirling_eq_zero_of_lt h]

private theorem weighted_block_step (m d : ℕ) :
    (∑ r ∈ range (d+2), centralWeight (d+1) r * blockPermanent m r) =
      -(∑ r ∈ range (d+1), centralWeight d r * blockPermanent (m+1) r) := by
  rw [sum_range_succ' _ (d+1)]
  have hz : centralWeight (d+1) 0 = 0 := by simp [centralWeight, stirling]
  simp only [hz, zero_mul, add_zero, centralWeight_step, sub_mul, sum_sub_distrib]
  have hshift :
      (∑ r ∈ range (d+1), ((r+1 : ℕ) : ℤ)^2 * centralWeight d (r+1) *
        blockPermanent m (r+1)) =
      ∑ r ∈ range (d+1), (r : ℤ)^2 * centralWeight d r * blockPermanent m r := by
    let f (r : ℕ) : ℤ := (r : ℤ)^2 * centralWeight d r * blockPermanent m r
    change (∑ r ∈ range (d+1), f (r+1)) = ∑ r ∈ range (d+1), f r
    have h0 : f 0 = 0 := by simp [f]
    have hlast : f (d+1) = 0 := by simp [f, centralWeight_zero_of_lt (Nat.lt_succ_self _)]
    calc
      _ = (∑ r ∈ range (d+1), f (r+1)) + f 0 := by rw [h0, add_zero]
      _ = ∑ r ∈ range (d+2), f r := (sum_range_succ' f (d+1)).symm
      _ = _ := by rw [sum_range_succ, hlast, add_zero]
  rw [hshift, ← sum_sub_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro r _
  rw [blockPermanent_succ]
  ring

private theorem weighted_blocks (m d : ℕ) :
    (∑ r ∈ range (d+1), centralWeight d r * blockPermanent m r) =
      (-1 : ℤ)^d * blockPermanent (m+d) 0 := by
  induction d generalizing m with
  | zero => simp [centralWeight, stirling]
  | succ d ih =>
    rw [weighted_block_step, ih, pow_succ, show m+1+d=m+(d+1) by omega]
    ring

theorem blockPermanent_signed_sum (m : ℕ) :
    (-1 : ℤ)^m * blockPermanent m 0 =
      ∑ r ∈ range (m+1), (-1 : ℤ)^r * (r.factorial : ℤ)^2 * (stirling m r : ℤ) := by
  calc
    _ = ∑ r ∈ range (m+1), centralWeight m r * blockPermanent 0 r := by
      simpa only [Nat.zero_add] using (weighted_blocks 0 m).symm
    _ = _ := ?_
  simp only [blockPermanent_zero, centralWeight]
  apply sum_congr rfl
  intro r _
  ring

end A036968

namespace A036968

open Finset

theorem floorPermanent_odd (m : ℕ) :
    (floorMatrix (2*m+1)).permanent =
      ∑ r ∈ range (m+1), (-1 : ℤ)^r * (r.factorial : ℤ)^2 * (stirling m r : ℤ) := by
  rw [floorPermanent_odd_block, blockPermanent_signed_sum]

end A036968

open OMA.S_oeis_a036968 A036968

theorem OMA.solution : type_of% @OMA.S_oeis_a036968.main := by
  intro n hn
  change -a (n + 1) = ((floorMatrix n).permanent : ℚ)
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, hm⟩ := he
    have h : n = 2 * m := by omega
    subst n
    rw [h] at hn ⊢
    rw [floorPermanent_even m (by omega), Int.cast_zero]
    have hb : bernoulli (2*m+1) = 0 := bernoulli_eq_zero_of_odd ⟨m, by omega⟩ (by omega)
    simp [a, hb]
  · obtain ⟨m, hm⟩ := ho
    subst n
    rw [show 2*m+1+1=2*m+2 by omega, signed_genocchi, floorPermanent_odd]
    push_cast
    rfl
