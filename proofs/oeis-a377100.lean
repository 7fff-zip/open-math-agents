import OMAStatements.S_oeis_a377100
import Mathlib

/-!
Modulo 3 the equation `A(x) A(x^2) = A(x^3) + A(x)^2 A(x^2)` is solved by `V = x/(1-x)`: clearing
denominators, the identity becomes `(1-x)(1-x^3) = (1-x)^2 (1-x^2) + x (1-x^3)`, and the difference
of the two sides is `3x^3(x-1)`, which vanishes in `F_3[x]` (`V_sol`). Over every commutative ring
the solution with `a(0) = 0`, `a(1) = 1` is unique (`uniq`): if two solutions agree below degree
`m ≥ 2`, write the second as `A + x^m D`; the difference of the equations is
`x^(m+2) D B(x^2) = x^(m+3) Q`, with `A = x B` and `B(0) = 1`, so `D(0) = 0`. Hence the reduction
of `A` modulo 3 is `V`, all of whose coefficients from degree 1 on are `1`.
-/

namespace OMA.P377100

open PowerSeries

section general

variable {R : Type*} [CommRing R]

/-- The equation, with `A(x^m)` written as `expand m`. -/
def Sol (A : R⟦X⟧) : Prop :=
  coeff 0 A = 0 ∧ coeff 1 A = 1 ∧
    A * expand 2 two_ne_zero A = expand 3 three_ne_zero A + A ^ 2 * expand 2 two_ne_zero A

lemma uniq {A A' : R⟦X⟧} (hA : Sol A) (hA' : Sol A') : A = A' := by
  obtain ⟨h0, h1, he⟩ := hA
  obtain ⟨h0', h1', he'⟩ := hA'
  obtain ⟨B, rfl⟩ : X ∣ A := X_dvd_iff.mpr (by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0)
  have hB : coeff 0 B = 1 := by rw [← h1, coeff_succ_X_mul]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | _ | k
  · rw [h0, h0']
  · rw [h1, h1']
  · have hdvd : X ^ (k + 2) ∣ A' - X * B := by
      rw [X_pow_dvd_iff]
      intro m hm
      rw [map_sub, ih m hm, sub_self]
    obtain ⟨D, hD⟩ := hdvd
    have hA'eq : A' = X * B + X ^ (k + 2) * D := by rw [← hD]; ring
    subst hA'eq
    simp only [map_add, map_mul, map_pow, expand_X] at he he'
    set E2B := expand 2 two_ne_zero B
    set E2D := expand 2 two_ne_zero D
    set E3B := expand 3 three_ne_zero B
    set E3D := expand 3 three_ne_zero D
    have key : X ^ (k + 4) * (D * E2B) = X ^ (k + 5) *
        (-X ^ k * B * E2D - X ^ (2 * k + 1) * D * E2D + X ^ (2 * k + 1) * E3D + 2 * B * D * E2B +
          X ^ (k + 1) * D ^ 2 * E2B + X ^ (k + 1) * (B + X ^ (k + 1) * D) ^ 2 * E2D) := by
      linear_combination he' - he
    have hc := congrArg (coeff (k + 4)) key
    rw [coeff_X_pow_mul', coeff_X_pow_mul', if_pos le_rfl, if_neg (by omega), Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul] at hc
    have hE : constantCoeff E2B = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_expand, if_pos (dvd_zero 2), Nat.zero_div, hB]
    rw [hE, mul_one] at hc
    rw [map_add, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      hc, add_zero]

lemma Sol.map {S : Type*} [CommRing S] (f : R →+* S) {A : R⟦X⟧} (h : Sol A) :
    Sol (PowerSeries.map f A) := by
  obtain ⟨h0, h1, he⟩ := h
  refine ⟨by rw [coeff_map, h0, map_zero], by rw [coeff_map, h1, map_one], ?_⟩
  have := congrArg (PowerSeries.map f) he
  simpa only [map_mul, map_add, map_pow, map_expand] using this

end general

section mod3

lemma three_eq_zero : (3 : (ZMod 3)⟦X⟧) = 0 := by
  rw [show (3 : (ZMod 3)⟦X⟧) = C (3 : ZMod 3) from (map_ofNat C 3).symm,
    show (3 : ZMod 3) = 0 by decide, map_zero]

/-- `x / (1 - x)`. -/
noncomputable def V : (ZMod 3)⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else 1

lemma V_mul : V * (1 - X) = X := by
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm, coeff_X]
  rcases n with _ | _ | n
  · simp [V]
  · simp [V, coeff_succ_X_mul]
  · rw [coeff_succ_X_mul]; simp [V]

lemma V_sol : Sol V := by
  refine ⟨by simp [V], by simp [V], ?_⟩
  have h1 := V_mul
  have h2 : expand 2 two_ne_zero V * (1 - X ^ 2) = X ^ 2 := by
    have := congrArg (expand 2 two_ne_zero) h1
    simpa only [map_mul, map_sub, map_one, expand_X] using this
  have h3 : expand 3 three_ne_zero V * (1 - X ^ 3) = X ^ 3 := by
    have := congrArg (expand 3 three_ne_zero) h1
    simpa only [map_mul, map_sub, map_one, expand_X] using this
  set V2 := expand 2 two_ne_zero V
  set V3 := expand 3 three_ne_zero V
  have hM : ((1 - X) ^ 2 * (1 - X ^ 2) * (1 - X ^ 3) : (ZMod 3)⟦X⟧) ≠ 0 := by
    have hX : ∀ j : ℕ, 0 < j → (1 - X ^ j : (ZMod 3)⟦X⟧) ≠ 0 := by
      intro j hj h
      have := congrArg (coeff 0) h
      rw [map_sub, coeff_one, coeff_X_pow, if_pos rfl, if_neg (by omega)] at this
      simp at this
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ?_) (hX 2 (by norm_num))) (hX 3 (by norm_num))
    simpa using hX 1 (by norm_num)
  apply mul_left_cancel₀ hM
  have e1 : (1 - X) ^ 2 * (1 - X ^ 2) * (1 - X ^ 3) * (V * V2) =
      (1 - X) * (1 - X ^ 3) * (V * (1 - X)) * (V2 * (1 - X ^ 2)) := by ring
  have e2 : (1 - X) ^ 2 * (1 - X ^ 2) * (1 - X ^ 3) * (V3 + V ^ 2 * V2) =
      (1 - X) ^ 2 * (1 - X ^ 2) * (V3 * (1 - X ^ 3)) +
        (1 - X ^ 3) * (V * (1 - X)) ^ 2 * (V2 * (1 - X ^ 2)) := by ring
  rw [e1, e2, h1, h2, h3]
  linear_combination X ^ 6 * (X - 1) * three_eq_zero

end mod3

lemma psSubPow_eq (A : ℤ⟦X⟧) (m : ℕ) (hm : m ≠ 0) :
    OMA.S_oeis_a377100.psSubPow A m = expand m hm A := by
  ext n
  simp [OMA.S_oeis_a377100.psSubPow, coeff_expand]

end OMA.P377100

open OMA.S_oeis_a377100 OMA.P377100 in
theorem OMA.solution : type_of% @OMA.S_oeis_a377100.main := by
  intro A hA n hn
  obtain ⟨h0, h1, he⟩ := hA
  have hS : Sol A := ⟨h0, h1, by
    rwa [psSubPow_eq A 2 two_ne_zero, psSubPow_eq A 3 three_ne_zero] at he⟩
  have hW : PowerSeries.map (Int.castRingHom (ZMod 3)) A = V := uniq (hS.map _) V_sol
  have := congrArg (PowerSeries.coeff n) hW
  rw [PowerSeries.coeff_map, V, PowerSeries.coeff_mk, if_neg (by omega)] at this
  have h2 : ((PowerSeries.coeff n A : ℤ) : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simpa using this
  exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ 3).mp h2
