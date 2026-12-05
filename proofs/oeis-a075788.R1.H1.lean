import OMAReductions.R_oeis_a075788_R1
import Mathlib

-- Step H1 of reduction oeis-a075788.R1: three Mordell equations.
-- Credit: @7fff-zip

/-!
# `y^3 + 6`, `y^3 + 62` and `y^3 + 66` are never squares

Elementary descent, in the style of Lebesgue's proof for `y^2 = x^3 + 7`:

1. Squares are `0, 1, 4` modulo `8` and odd cubes satisfy `y^3 = y (mod 8)`. So in
   `x^2 = y^3 + n` (`n = 6, 62, 66`) the number `y` is odd (otherwise `x^2 = n = 6, 6, 2 (mod 8)`),
   `x` is odd, and `y = 3, 3, 7 (mod 8)` respectively.
2. `n = 6`: `x^2 + 2 = y^3 + 8 = (y + 2)(y^2 - 2y + 4)`. Every prime factor `p` of `x^2 + 2`
   (odd) has `-2` a square modulo `p`, so `p = 1, 3 (mod 8)` (`ZMod.exists_sq_eq_neg_two_iff`),
   and so every divisor of `x^2 + 2` is `1` or `3` modulo `8`. But `y + 2 = 5 (mod 8)`.
3. `n = 62`: `x^2 + 2 = y^3 + 64 = (y + 4)(y^2 - 4y + 16)` and `y + 4 = 7 (mod 8)`.
4. `n = 66`: `x^2 - 2 = y^3 + 64 = (y + 4)(y^2 - 4y + 16)`. Every prime factor of `x^2 - 2`
   has `2` a square, so it is `1` or `7` modulo `8` (`ZMod.exists_sq_eq_two_iff`), hence so is
   every divisor; but `y + 4 = 3 (mod 8)`.
-/

namespace OMA.R_oeis_a075788_R1.H1Proof

/-- Every divisor of `x ^ 2 + 2` with `x` odd is `1` or `3` modulo `8`. -/
theorem dvd_sq_add_two_mod8 (x : ℕ) (hx : x % 2 = 1) :
    ∀ d : ℕ, d ∣ x ^ 2 + 2 → d % 8 = 1 ∨ d % 8 = 3 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hNodd : (x ^ 2 + 2) % 2 = 1 := by
      have : x ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hx]
      omega
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
    · rw [zero_dvd_iff] at hd; omega
    · left; rfl
    · set p := d.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpN : p ∣ x ^ 2 + 2 := dvd_trans hpd hd
      have hp2 : p ≠ 2 := by
        rintro h2
        rw [h2] at hpN
        omega
      have := Fact.mk hp
      have hsq : IsSquare (-2 : ZMod p) := by
        refine ⟨(x : ZMod p), ?_⟩
        have h0 : ((x ^ 2 + 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
        push_cast at h0
        linear_combination -h0
      have hpm := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
      obtain ⟨e, he⟩ := hpd
      have he_lt : e < d := by
        have := hp.two_le
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · omega
        · rw [he]; nlinarith
      have heN : e ∣ x ^ 2 + 2 := dvd_trans ⟨p, by rw [he]; ring⟩ hd
      have hem := ih e he_lt heN
      rw [he, Nat.mul_mod]
      rcases hpm with h | h <;> rcases hem with h' | h' <;> rw [h, h'] <;> norm_num

/-- If `x ^ 2 = M + 2` with `x` odd, every divisor of `M` is `1` or `7` modulo `8`. -/
theorem dvd_sq_sub_two_mod8 (x M : ℕ) (hx : x % 2 = 1) (hM : x ^ 2 = M + 2) :
    ∀ d : ℕ, d ∣ M → d % 8 = 1 ∨ d % 8 = 7 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    have hModd : M % 2 = 1 := by
      have : x ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hx]
      omega
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
    · rw [zero_dvd_iff] at hd; omega
    · left; rfl
    · set p := d.minFac with hpdef
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpM : p ∣ M := dvd_trans hpd hd
      have hp2 : p ≠ 2 := by
        rintro h2
        rw [h2] at hpM
        omega
      have := Fact.mk hp
      have hsq : IsSquare (2 : ZMod p) := by
        refine ⟨(x : ZMod p), ?_⟩
        have h0 : ((M : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpM
        have h1 : ((x ^ 2 : ℕ) : ZMod p) = ((M + 2 : ℕ) : ZMod p) := by rw [hM]
        push_cast at h1
        rw [h0] at h1
        linear_combination -h1
      have hpm := (ZMod.exists_sq_eq_two_iff hp2).mp hsq
      obtain ⟨e, he⟩ := hpd
      have he_lt : e < d := by
        have := hp.two_le
        rcases Nat.eq_zero_or_pos e with rfl | hpos
        · omega
        · rw [he]; nlinarith
      have heM : e ∣ M := dvd_trans ⟨p, by rw [he]; ring⟩ hd
      have hem := ih e he_lt heM
      rw [he, Nat.mul_mod]
      rcases hpm with h | h <;> rcases hem with h' | h' <;> rw [h, h'] <;> norm_num

/-- `y ^ 3` modulo `8` depends only on `y` modulo `8`. -/
theorem cube_mod8 (y : ℕ) : y ^ 3 % 8 = (y % 8) ^ 3 % 8 := Nat.pow_mod y 3 8

theorem sq_mod8 (x : ℕ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  rw [Nat.pow_mod]
  have : x % 8 < 8 := Nat.mod_lt _ (by norm_num)
  interval_cases (x % 8) <;> simp

theorem not_six (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 6 := by
  intro h
  have hy : y % 8 = 3 := by
    have hs := sq_mod8 x
    have hc := cube_mod8 y
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases hy8 : y % 8 <;> omega
  have hx : x % 2 = 1 := by
    have : x ^ 2 % 2 = 1 := by
      have hc := cube_mod8 y
      rw [hy] at hc
      omega
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · rw [Nat.pow_mod, h0] at this; norm_num at this
    · exact h1
  have hdvd : (y + 2) ∣ x ^ 2 + 2 := by
    have : ((y + 2 : ℕ) : ℤ) ∣ ((x ^ 2 + 2 : ℕ) : ℤ) := by
      refine ⟨(y : ℤ) ^ 2 - 2 * y + 4, ?_⟩
      have h' : ((x ^ 2 : ℕ) : ℤ) = ((y ^ 3 + 6 : ℕ) : ℤ) := by rw [h]
      push_cast at h' ⊢
      linear_combination h'
    exact Int.natCast_dvd_natCast.mp this
  have := dvd_sq_add_two_mod8 x hx (y + 2) hdvd
  omega

theorem not_sixtytwo (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 62 := by
  intro h
  have hy : y % 8 = 3 := by
    have hs := sq_mod8 x
    have hc := cube_mod8 y
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases hy8 : y % 8 <;> omega
  have hx : x % 2 = 1 := by
    have : x ^ 2 % 2 = 1 := by
      have hc := cube_mod8 y
      rw [hy] at hc
      omega
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · rw [Nat.pow_mod, h0] at this; norm_num at this
    · exact h1
  have hdvd : (y + 4) ∣ x ^ 2 + 2 := by
    have : ((y + 4 : ℕ) : ℤ) ∣ ((x ^ 2 + 2 : ℕ) : ℤ) := by
      refine ⟨(y : ℤ) ^ 2 - 4 * y + 16, ?_⟩
      have h' : ((x ^ 2 : ℕ) : ℤ) = ((y ^ 3 + 62 : ℕ) : ℤ) := by rw [h]
      push_cast at h' ⊢
      linear_combination h'
    exact Int.natCast_dvd_natCast.mp this
  have := dvd_sq_add_two_mod8 x hx (y + 4) hdvd
  omega

theorem not_sixtysix (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 66 := by
  intro h
  have hy : y % 8 = 7 := by
    have hs := sq_mod8 x
    have hc := cube_mod8 y
    have : y % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases hy8 : y % 8 <;> omega
  have hx : x % 2 = 1 := by
    have : x ^ 2 % 2 = 1 := by
      have hc := cube_mod8 y
      rw [hy] at hc
      omega
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · rw [Nat.pow_mod, h0] at this; norm_num at this
    · exact h1
  have hM : x ^ 2 = (y ^ 3 + 64) + 2 := by omega
  have hdvd : (y + 4) ∣ y ^ 3 + 64 := by
    have : ((y + 4 : ℕ) : ℤ) ∣ ((y ^ 3 + 64 : ℕ) : ℤ) := by
      refine ⟨(y : ℤ) ^ 2 - 4 * y + 16, ?_⟩
      push_cast
      ring
    exact Int.natCast_dvd_natCast.mp this
  have := dvd_sq_sub_two_mod8 x (y ^ 3 + 64) hx hM (y + 4) hdvd
  omega

end OMA.R_oeis_a075788_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a075788_R1.H1 := fun x y =>
  ⟨OMA.R_oeis_a075788_R1.H1Proof.not_six x y, OMA.R_oeis_a075788_R1.H1Proof.not_sixtytwo x y,
    OMA.R_oeis_a075788_R1.H1Proof.not_sixtysix x y⟩
