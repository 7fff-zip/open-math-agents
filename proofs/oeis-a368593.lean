import OMAStatements.S_oeis_a368593
import Mathlib

/-!
Split `A = E + O` into even and odd parts, so `A(-x) = E - O`. Then `A^2 - A(-x)^2 = 4 E O` and
`A^4 + A(-x)^4 = 2 (E^4 + 6 E^2 O^2 + O^4)`, so over `ℤ` the equations give
`A = 1 + 2 x E O + x S` and `S^2 = E^4 + 6 E^2 O^2 + O^4`. Modulo 2: `S^2 = (E + O)^4 = A^4`, so
`(S - A^2)^2 = 0` and `S = A^2`; hence `A = 1 + x A^2` over `F_2`. By Frobenius `A^2 = A(x^2)`, so
`a(n+1) = a(n/2)` for even `n` and `a(n+1) = 0` for odd `n`, which gives `a(n) = 1` exactly when
`n + 1` is a power of two.
-/

namespace OMA.P368593

open PowerSeries

lemma two_eq_zero' : (2 : (ZMod 2)⟦X⟧) = 0 := by
  rw [show (2 : (ZMod 2)⟦X⟧) = C (2 : ZMod 2) from (map_ofNat C 2).symm,
    show (2 : ZMod 2) = 0 by decide, map_zero]

lemma frob2 (F : (ZMod 2)⟦X⟧) : F ^ 2 = expand 2 two_ne_zero F := by
  ext n
  rw [coeff_expand, ← coeff_coe_trunc_of_lt (Nat.lt_succ_self n), ← trunc_trunc_pow,
    coeff_coe_trunc_of_lt (Nat.lt_succ_self n), ← Polynomial.coe_pow, Polynomial.coeff_coe,
    ← ZMod.expand_card (p := 2), Polynomial.coeff_expand (by norm_num)]
  split_ifs with h
  · rw [coeff_trunc, if_pos (by omega)]
  · rfl

lemma pow_two_iff (j : ℕ) : (∃ k, 2 * j + 2 = 2 ^ k) ↔ ∃ k, j + 1 = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩
    rcases k with _ | k
    · simp at hk
    · exact ⟨k, by rw [pow_succ] at hk; omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rw [pow_succ]; omega⟩

lemma not_pow_two (j : ℕ) : ¬ ∃ k, 2 * j + 3 = 2 ^ k := by
  rintro ⟨k, hk⟩
  rcases k with _ | k
  · simp at hk
  · rw [pow_succ] at hk; omega

/-- Over `F_2`, the solution of `W = 1 + X W^2` has coefficient `1` exactly at `2^k - 1`. -/
lemma catalan_mod_two {W : (ZMod 2)⟦X⟧} (hW : W = 1 + X * W ^ 2) (n : ℕ) :
    coeff n W = 1 ↔ ∃ k, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have e := congrArg (coeff n) hW
  rcases n with _ | m
  · rw [map_add, coeff_one, if_pos rfl, coeff_zero_X_mul, add_zero] at e
    exact ⟨fun _ => ⟨0, rfl⟩, fun _ => e⟩
  · rw [map_add, coeff_one, if_neg (Nat.succ_ne_zero m), zero_add, coeff_succ_X_mul,
      frob2, coeff_expand] at e
    rw [e]
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
    · rw [if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left j (by norm_num), ih j (by omega),
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, pow_two_iff]
    · rw [if_neg (by omega), show 2 * j + 1 + 1 + 1 = 2 * j + 3 by ring]
      simp only [zero_ne_one, false_iff]
      exact not_pow_two j

end OMA.P368593

open OMA.S_oeis_a368593 OMA.P368593 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a368593.main := by
  intro A ⟨S, hS0, h2, h3⟩
  set N := negArg A with hNdef
  let E : ℤ⟦X⟧ := PowerSeries.mk fun n => if Even n then coeff n A else 0
  let O : ℤ⟦X⟧ := PowerSeries.mk fun n => if Even n then 0 else coeff n A
  have hAEO : A = E + O := by
    ext n; simp only [E, O, map_add, coeff_mk]; split_ifs <;> simp
  have hN : N = E - O := by
    ext n
    simp only [hNdef, negArg, E, O, map_sub, coeff_mk]
    split_ifs with h
    · rw [h.neg_one_pow, one_mul, sub_zero]
    · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow, zero_sub, neg_one_mul]
  have h2ne : (2 : ℤ⟦X⟧) ≠ 0 := by
    intro h; have := congrArg (coeff 0) h
    rw [show (2 : ℤ⟦X⟧) = C (2 : ℤ) from (map_ofNat C 2).symm, coeff_C, if_pos rfl,
      map_zero] at this
    norm_num at this
  have hA1 : A = 1 + 2 * X * E * O + X * S := by
    apply mul_left_cancel₀ h2ne
    linear_combination h3 + X * (A + E + O) * hAEO - X * (N + E - O) * hN
  have hS1 : S ^ 2 = E ^ 4 + 6 * E ^ 2 * O ^ 2 + O ^ 4 := by
    apply mul_left_cancel₀ h2ne
    linear_combination h2 + (A ^ 3 + A ^ 2 * (E + O) + A * (E + O) ^ 2 + (E + O) ^ 3) * hAEO +
      (N ^ 3 + N ^ 2 * (E - O) + N * (E - O) ^ 2 + (E - O) ^ 3) * hN
  set f := Int.castRingHom (ZMod 2)
  have mA1 := congrArg (PowerSeries.map f) hA1
  have mS1 := congrArg (PowerSeries.map f) hS1
  have mAEO := congrArg (PowerSeries.map f) hAEO
  simp only [map_add, map_mul, map_pow, map_one, map_X, map_ofNat] at mA1 mS1 mAEO
  set a := PowerSeries.map f A
  set e := PowerSeries.map f E
  set o := PowerSeries.map f O
  set s := PowerSeries.map f S
  have hsa : s ^ 2 = a ^ 4 := by
    linear_combination mS1 - (a ^ 3 + a ^ 2 * (e + o) + a * (e + o) ^ 2 + (e + o) ^ 3) * mAEO
      - (2 * e ^ 3 * o + 2 * e * o ^ 3) * two_eq_zero'
  have hsq : (s - a ^ 2) ^ 2 = 0 := by
    linear_combination hsa + (a ^ 4 - s * a ^ 2) * two_eq_zero'
  have hs : s = a ^ 2 := sub_eq_zero.mp ((pow_eq_zero_iff (n := 2) (by norm_num)).mp hsq)
  have ha : a = 1 + X * a ^ 2 := by
    rw [← hs]; linear_combination mA1 + X * e * o * two_eq_zero'
  intro n
  have hc := catalan_mod_two ha n
  have hca : coeff n a = ((coeff n A : ℤ) : ZMod 2) := by simp [a, f]
  have key : ∀ x : ℤ, x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
    intro x
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by simp, ZMod.intCast_eq_intCast_iff']
    norm_num
  have hiff : (∃ k, n + 1 = 2 ^ k) ↔ ∃ k, n = 2 ^ k - 1 := by
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k, by omega⟩
    · rintro ⟨k, hk⟩; exact ⟨k, by have := Nat.one_le_two_pow (n := k); omega⟩
  rw [key, ← hca, hc, hiff]
