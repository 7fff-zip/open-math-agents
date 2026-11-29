import OMAStatements.S_oeis_a377096

/-!
# The odd diagonal of OEIS A377096

Source: <https://oeis.org/A377096>. The even diagonal fixes the odd part of the
logarithmic derivative of the inverse unit. Reflection converts this into the
two-step recurrence for the odd coefficients.
-/

namespace PowerSeries

variable {K : Type*} [Field K] [CharZero K]

/-- The logarithmic Jacobian of $x=tU(t)$ is $1+tU'/U$. -/
noncomputable def logJacobian (U : K⟦X⟧ˣ) : K⟦X⟧ :=
  1 + X * derivative K (U : K⟦X⟧) * (↑U⁻¹ : K⟦X⟧)

/-- In positive degree $n$, the $n$-th coefficient of $U^{-n}(1+XU'/U)$ vanishes. -/
theorem coeff_invPow_logJacobian_succ (U : K⟦X⟧ˣ) (k : ℕ) :
    coeff (k + 1) ((↑U⁻¹ : K⟦X⟧) ^ (k + 1) * logJacobian U) = 0 := by
  let V : K⟦X⟧ := ↑U⁻¹
  let T := V ^ (k + 1) * derivative K (U : K⟦X⟧) * V
  have hd : derivative K (V ^ (k + 1)) = -((k + 1) • T) := by
    rw [derivative_pow, show derivative K V = -V ^ 2 * derivative K (U : K⟦X⟧) from
      derivative_inv U]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, T, pow_succ]
    ring
  have h := congrArg (coeff k) hd
  rw [coeff_derivative, map_neg, map_nsmul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at h
  change coeff (k + 1) (V ^ (k + 1) * (1 + X * derivative K (U : K⟦X⟧) * V)) = 0
  rw [show V ^ (k + 1) * (1 + X * derivative K (U : K⟦X⟧) * V) =
      V ^ (k + 1) + X * T by dsimp [T]; ring, map_add, coeff_succ_X_mul]
  apply (mul_eq_zero.mp (show ((k : K) + 1) * _ = 0 by linear_combination h)).resolve_left
  exact_mod_cast Nat.succ_ne_zero k

/-- Coefficient extraction after substituting $XU$ for $X$, for any unit $U$. -/
theorem coeff_changeOfVariables (U : K⟦X⟧ˣ) (m : ℕ) (f : K⟦X⟧) :
    coeff m ((↑U⁻¹ : K⟦X⟧) ^ m * logJacobian U * f.subst (X * (U : K⟦X⟧))) =
      coeff m f := by
  have hs : HasSubst (X * (U : K⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  induction m generalizing f with
  | zero =>
    conv_lhs => rw [eq_X_mul_shift_add_const f]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
    change coeff 0 (_ * (_ + C (constantCoeff f))) = _
    simp [logJacobian]
  | succ k ih =>
    let g := mk fun p => coeff (p + 1) f
    have hf : f = X * g + C (constantCoeff f) := eq_X_mul_shift_add_const f
    conv_lhs => rw [hf]
    rw [subst_add hs, subst_mul hs, subst_X hs, subst_C]
    change coeff (k+1) (_ * (_ + C (constantCoeff f))) = _
    rw [mul_add, map_add, coeff_mul_C, coeff_invPow_logJacobian_succ, zero_mul, add_zero]
    let V : K⟦X⟧ := ↑U⁻¹
    have hu : V * (U : K⟦X⟧) = 1 := U.inv_mul
    rw [show V ^ (k+1) * logJacobian U * (X * (U : K⟦X⟧) * g.subst (X * (U : K⟦X⟧))) =
      X * (V ^ k * logJacobian U * g.subst (X * (U : K⟦X⟧))) by
        rw [pow_succ]; linear_combination
          (X * V ^ k * logJacobian U * g.subst (X * (U : K⟦X⟧))) * hu]
    rw [coeff_succ_X_mul, ih]
    exact coeff_mk _ _

/-- If $A(tB^5)=B^2$, extract $[x^m]A^p$
using $B^{2p-5m}(1+5tB'/B)$. The exponent $2p-5m$ is an integer. -/
theorem coeff_pow_changeOfVariables_quintic (A : K⟦X⟧) (B : K⟦X⟧ˣ)
    (h : A.subst (X * (B : K⟦X⟧) ^ 5) = (B : K⟦X⟧) ^ 2) (m p : ℕ) :
    coeff m (A ^ p) =
      coeff m ((↑(B ^ (2 * (p : ℤ) - 5 * (m : ℤ))) : K⟦X⟧) *
        (1 + 5 * X * derivative K (B : K⟦X⟧) * (↑B⁻¹ : K⟦X⟧))) := by
  have hs : HasSubst (X * (B : K⟦X⟧) ^ 5) := HasSubst.of_constantCoeff_zero' (by simp)
  have hj : logJacobian (B ^ 5) =
      1 + 5 * X * derivative K (B : K⟦X⟧) * (↑B⁻¹ : K⟦X⟧) := by
    simp only [logJacobian, Units.val_pow_eq_pow_val, derivative_pow, ← inv_pow]
    norm_num
    have hu := congrArg (fun u : K⟦X⟧ => u ^ 4) B.mul_inv
    linear_combination (5 * X * derivative K (B : K⟦X⟧) * (↑B⁻¹ : K⟦X⟧)) * hu
  rw [← coeff_changeOfVariables (B ^ 5) m (A ^ p), hj, Units.val_pow_eq_pow_val,
    subst_pow hs, h, zpow_sub, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
  simp only [zpow_ofNat, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
  ring_nf

end PowerSeries

namespace Quintic377096

open PowerSeries

private abbrev S := PowerSeries ℚ

private theorem subst_const (f g : S) (hg : g.constantCoeff = 0) :
    PowerSeries.constantCoeff (f.subst g : S) = f.constantCoeff := by
  have h := HasSubst.of_constantCoeff_zero' hg
  conv_lhs => rw [f.eq_X_mul_shift_add_const, subst_add h, subst_mul h, subst_X h]
  rw [subst_C]
  change constantCoeff (g * _ + C (constantCoeff f)) = _
  simp [hg]

private theorem subst_linear (f g : S) (hg : g.constantCoeff = 0) :
    coeff 1 (f.subst g : S) = coeff 1 g * coeff 1 f := by
  have h := HasSubst.of_constantCoeff_zero' hg
  conv_lhs => rw [f.eq_X_mul_shift_add_const, subst_add h, subst_mul h, subst_X h]
  rw [subst_C]
  change coeff 1 (g * _ + C (constantCoeff f)) = _
  rw [map_add, coeff_one_mul, subst_const _ _ hg, hg]
  simp

/-- A series `A = 1 + X + O(X²)` admits the lift `B` with `B² = A(X B⁵)`. -/
theorem exists_lift (A : PowerSeries ℚ) (h0 : A.constantCoeff = 1) (h1 : coeff 1 A = 1) :
    ∃ B : (PowerSeries ℚ)ˣ,
      constantCoeff (B : PowerSeries ℚ) = 1 ∧ coeff 1 (B : PowerSeries ℚ) = 1 / 2 ∧
      A.subst (X * (B : PowerSeries ℚ)^5) = (B : PowerSeries ℚ)^2 := by
  let F : S := binomialSeries ℚ (1/2 : ℚ)
  have hF : F ^ 2 = 1 + X := by
    dsimp only [F]
    rw [pow_two, ← binomialSeries_add]
    convert binomialSeries_nat (R := ℚ) (A := ℚ) 1 using 1 <;> norm_num
  have hz : (A - 1).constantCoeff = 0 := by simp [h0]
  let e := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hz)
  have he1 : e X = A - 1 := substAlgHom_X _
  let Q : S := e F
  have hQ : Q^2 = A := by
    change (e F)^2 = A
    rw [← map_pow, hF, map_add, map_one, he1]
    ring
  have hQ0 : Q.constantCoeff = 1 := by
    change constantCoeff (substAlgHom _ F : S) = 1
    rw [coe_substAlgHom]
    rw [subst_const _ _ hz]
    simp [F]
  have uQ : IsUnit Q := isUnit_iff_constantCoeff.mpr (hQ0 ▸ isUnit_one)
  let U := uQ.unit
  have hU : (U : S) = Q := uQ.unit_spec
  have hUi : constantCoeff (↑(U⁻¹) : S) = 1 := by
    have h := congrArg (constantCoeff (R := ℚ)) U.mul_inv
    rw [map_mul, hU, hQ0, one_mul, map_one] at h
    exact h
  let P : S := X * (↑(U⁻¹) : S)^5
  have hP0 : P.constantCoeff = 0 := by simp [P]
  have hP1 : coeff 1 P = 1 := by simp [P, hUi]
  let hp := hP1 ▸ (isUnit_one : IsUnit (1 : ℚ))
  let g := P.substInvOfIsUnit hp
  have hg : g.constantCoeff = 0 := constantCoeff_substInvOfIsUnit _ _
  let d := substAlgHom (R := ℚ) (HasSubst.of_constantCoeff_zero' hg)
  let B := Units.map d.toMonoidHom U
  have hB : (B : S) = d Q := congrArg d hU
  have hB0 : constantCoeff (B : S) = 1 := by
    rw [hB]; simpa only [d, coe_substAlgHom] using (subst_const Q g hg).trans hQ0
  have hinv : d P = X := by
    simpa only [d, coe_substAlgHom] using subst_substInvOfIsUnit_right P hP0 hp
  have heq : g = X * (B : S)^5 := by
    rw [← hinv]
    change g = d (X * (↑(U⁻¹) : S)^5) * (d (U : S))^5
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul]
    simp [d, substAlgHom_X]
  have hs : A.subst (X * (B : S)^5) = (B : S)^2 := by
    rw [← heq, hB, ← map_pow, hQ]
    simp only [d, coe_substAlgHom]
  refine ⟨B, hB0, ?_, hs⟩
  have h := congrArg (coeff 1 (R := ℚ)) hs
  rw [subst_linear _ _ (by simp), coeff_one_pow] at h
  simp [hB0, h1] at h
  linarith

private theorem odd_logDeriv (A : S) (B : Sˣ)
    (h : A.subst (X * (B : S) ^ 5) = (B : S) ^ 2)
    (he : ∀ n : ℕ, 1 ≤ n → coeff (2*n) (A ^ (5*n)) = -5) (k : ℕ) :
    coeff (2*k+1) (derivative ℚ (B : S) * (↑B⁻¹ : S)) = -1 := by
  have e := coeff_pow_changeOfVariables_quintic A B h (2*(k+1)) (5*(k+1))
  rw [he _ (by omega)] at e
  have hz : 2 * ((5*(k+1) : ℕ) : ℤ) - 5 * ((2*(k+1) : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [hz, zpow_zero, Units.val_one, one_mul,
    show 5 * X * derivative ℚ (B : S) * (↑B⁻¹ : S) =
      5 • (X * (derivative ℚ (B : S) * (↑B⁻¹ : S))) by rw [nsmul_eq_mul]; push_cast; ring,
    map_add, map_nsmul, coeff_one, if_neg (by omega),
    show 2*(k+1) = (2*k+1)+1 by omega, coeff_succ_X_mul] at e
  linear_combination -e / 5

private theorem reflected_ode (F : S) (hF : ∀ k, coeff (2*k+1) F = 1) :
    (1-X^2) * (F - rescale (-1 : ℚ) F) = 2*X := by
  have hg (k : ℕ) : coeff k (F - rescale (-1 : ℚ) F) = if k % 2 = 0 then 0 else 2 := by
    rw [map_sub, coeff_rescale]
    by_cases h : k % 2 = 0
    · rw [if_pos h, show k = 2*(k/2) by omega, pow_mul]
      norm_num
    · rw [if_neg h, show k = 2*(k/2)+1 by omega, pow_succ, pow_mul, hF]
      norm_num
  ext n
  rw [sub_mul, one_mul, map_sub, hg, two_mul, map_add, coeff_X]
  match n with
  | 0 | 1 => norm_num [coeff_X_pow_mul']
  | k+2 =>
    rw [coeff_X_pow_mul, hg]
    simp

private theorem derivative_reflect (f : S) : derivative ℚ (rescale (-1 : ℚ) f) = -rescale (-1 : ℚ) (derivative ℚ f) := by
  ext n
  rw [coeff_derivative, coeff_rescale, map_neg, coeff_rescale, coeff_derivative, pow_succ]
  ring

/-- An odd coefficient condition on the logarithmic derivative determines the reflected product. -/
private theorem reflected_product (B : Sˣ) (hB : constantCoeff (B : S) = 1)
    (hF : ∀ k, coeff (2*k+1) (derivative ℚ (B : S) * (↑B⁻¹ : S)) = 1) :
    (↑B⁻¹ : S) = (1-X^2) * rescale (-1 : ℚ) (B : S) := by
  let F := derivative ℚ (B : S) * (↑B⁻¹ : S)
  have hf : F * (B : S) = derivative ℚ (B : S) := by simp [F, mul_assoc]
  have ode := reflected_ode F hF
  have hc : constantCoeff (rescale (-1 : ℚ) (B : S)) = 1 := by
    simpa only [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul] using hB
  have hp : (1-X^2) * rescale (-1 : ℚ) (B : S) * (B : S) = 1 := by
    apply derivative.ext
    · simp only [Derivation.leibniz, smul_eq_mul, map_sub, derivative_one, derivative_pow,
        derivative_X, derivative_reflect, ← hf]
      norm_num
      linear_combination (rescale (-1 : ℚ) (B : S) * (B : S)) * ode
    · simp [hB, hc]
  calc
    (↑B⁻¹ : S) = ((1-X^2) * rescale (-1 : ℚ) (B : S) * (B : S)) * (↑B⁻¹ : S) := by rw [hp, one_mul]
    _ = _ := by simp [mul_assoc]

/-- The negative even diagonal gives a reflected product for the reciprocal unit. -/
private theorem even_reflection (A : S) (B : Sˣ)
    (h : A.subst (X * (B : S) ^ 5) = (B : S) ^ 2) (hB : constantCoeff (B : S) = 1)
    (he : ∀ n : ℕ, 1 ≤ n → coeff (2*n) (A ^ (5*n)) = -5) :
    (B : S) = (1-X^2) * rescale (-1 : ℚ) (↑B⁻¹ : S) := by
  have hc := congrArg (constantCoeff (R := ℚ)) B.mul_inv
  rw [map_mul, hB, one_mul, map_one] at hc
  have hd : derivative ℚ (↑B⁻¹ : S) * (B : S) =
      -(derivative ℚ (B : S) * (↑B⁻¹ : S)) := by
    rw [derivative_inv]
    linear_combination -((↑B⁻¹ : S) * derivative ℚ (B : S)) * B.mul_inv
  have hV (k : ℕ) : coeff (2*k+1) (derivative ℚ (↑B⁻¹ : S) * (B : S)) = 1 := by
    rw [hd, map_neg, odd_logDeriv A B h he, neg_neg]
  simpa only [inv_inv] using reflected_product B⁻¹ hc (by simpa only [inv_inv] using hV)

/-- Extract the odd coefficients of the reflected reciprocal. -/
private theorem reflected_coeff (B : Sˣ)
    (hr : (B : S) = (1-X^2) * rescale (-1 : ℚ) (↑B⁻¹ : S))
    (n : ℕ) (hn : 1 ≤ n) : coeff (2*n+1) (B : S) =
      -coeff (2*n+1) (↑B⁻¹ : S) + coeff (2*n-1) (↑B⁻¹ : S) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [hr, sub_mul, one_mul, map_sub, coeff_X_pow_mul', if_pos (by omega),
    show 2*(k+1)+1-2 = 2*k+1 by omega, show 2*(k+1)-1 = 2*k+1 by omega,
    coeff_rescale, coeff_rescale]
  norm_num [pow_succ, pow_mul]

end Quintic377096

open PowerSeries Quintic377096

theorem OMA.solution : type_of% @OMA.S_oeis_a377096.main := by
  intro A h0 h1 he ho
  obtain ⟨B, hB, hb, h⟩ := exists_lift A h0 h1
  have hr := reflected_coeff B (even_reflection A B h hB he)
  let U : PowerSeries ℚ := ↑B
  let V : PowerSeries ℚ := ↑B⁻¹
  let J := 1 + 5 * X * derivative ℚ U * V
  have hU : U * J = U + 5 • (X * derivative ℚ U) := by
    dsimp only [J]
    rw [nsmul_eq_mul]
    linear_combination (5 * X * derivative ℚ U) * B.mul_inv
  have hV : V * J = V - 5 • (X * derivative ℚ V) := by
    dsimp only [J]
    rw [show derivative ℚ V = -V ^ 2 * derivative ℚ U from derivative_inv B, nsmul_eq_mul]
    ring
  have plus (n : ℕ) : coeff (2*n+1) (A ^ (5*n+3)) =
      (10 * (n : ℚ) + 6) * coeff (2*n+1) U := by
    rw [coeff_pow_changeOfVariables_quintic A B h]
    rw [show (2 : ℤ) * ↑(5*n+3) - 5 * ↑(2*n+1) = 1 by push_cast; ring, zpow_one]
    change coeff (2*n+1) (U * J) = _
    rw [hU, map_add, map_nsmul, coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring
  have minus (n : ℕ) : coeff (2*n+1) (A ^ (5*n+2)) =
      -(10 * (n : ℚ) + 4) * coeff (2*n+1) V := by
    rw [coeff_pow_changeOfVariables_quintic A B h]
    rw [show (2 : ℤ) * ↑(5*n+2) - 5 * ↑(2*n+1) = -1 by push_cast; ring, zpow_neg_one]
    change coeff (2*n+1) (V * J) = _
    rw [hV, map_sub, map_nsmul, coeff_succ_X_mul, coeff_derivative, nsmul_eq_mul]
    push_cast
    ring
  have hc := congrArg (constantCoeff (R := ℚ)) B.mul_inv
  rw [map_mul, hB, one_mul, map_one] at hc
  have hv : coeff 1 V = -(1 / 2) := by
    have eq := congrArg (coeff 1 (R := ℚ)) B.mul_inv
    rw [coeff_one_mul, hB, hc, hb] at eq
    change coeff 1 (↑B⁻¹ : PowerSeries ℚ) = -(1 / 2)
    simp at eq
    linarith
  have recOdd (n : ℕ) (hn : 1 ≤ n) :
      coeff (2*n+1) V = (5 * (n : ℚ) + 3) * coeff (2*n-1) V := by
    have eq := ho n hn
    rw [minus, plus, show coeff (2*n+1) U = -coeff (2*n+1) V + coeff (2*n-1) V from hr n hn]
      at eq
    linear_combination eq / 2
  have closed (n : ℕ) : coeff (2*n+1) V =
      -(1 / 2) * ∏ k ∈ Finset.Icc 1 n, (5 * (k : ℚ) + 3) := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [recOdd _ (by omega), show 2*(n+1)-1 = 2*n+1 by omega, ih,
        Finset.prod_Icc_succ_top (by omega)]
      ring
  intro n _
  rw [minus, closed]
  ring
