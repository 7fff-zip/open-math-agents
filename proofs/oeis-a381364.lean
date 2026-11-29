import OMAStatements.S_oeis_a381364
import Mathlib

/-!
OEIS A381364: a(n) ≡ 6 (mod 9) for n ≥ 1.

Write `E = (1 + 2x)(1 + 2A)` and `S` for the sum of the bilateral terms with `n ≠ 0` (an integer
power series). The defining equation is `E = 3 + 3 E S`. Substituting it into itself gives
`E = 3 + 9 W` with `W = S + E S^2`, since `E - 3 - 9S - 9ES^2 = (1 + 3S)(E - 3 - 3ES)`.
Comparing coefficients of `x^(n+1)`: `2 a(n+1) + 2 [n = 0] + 4 a(n) ≡ 0 (mod 9)`. With
`a(0) = 1` this gives `a(1) ≡ -3 ≡ 6`, and then `a(n+1) ≡ -2 a(n) ≡ -12 ≡ 6` by induction.
The argument only uses that `S` has integer coefficients, exactly as for the entry's equation
`1/3 = Sum_{n=-oo..oo} T_n` (whose `n = 0` term is `1/((1+2x)(1+2A))`).
-/

namespace V34A381364

open OMA.S_oeis_a381364 PowerSeries

theorem coeffs (A : PowerSeries ℤ) (hA : IsSeq A) (n : ℕ) :
    ∃ w : ℤ, 2 * coeff (n + 1) A + 2 * coeff (n + 1) (X : PowerSeries ℤ) + 4 * coeff n A =
      9 * w := by
  obtain ⟨_, h⟩ := hA
  obtain ⟨W, hW⟩ : ∃ W : PowerSeries ℤ,
      W = bilateralSum A + (1 + 2 * X) * (1 + 2 * A) * bilateralSum A ^ 2 := ⟨_, rfl⟩
  have h2 : (1 + 2 * X) * (1 + 2 * A) = 3 + 9 * W := by
    rw [hW]
    linear_combination (1 + 3 * bilateralSum A) * h
  have h3 : A + A + X + X + X * A + X * A + X * A + X * A = 1 + 1 + C (9 : ℤ) * W := by
    rw [show (C (9 : ℤ) : PowerSeries ℤ) = 9 from map_ofNat C 9]
    linear_combination h2
  have h4 := congrArg (coeff (n + 1)) h3
  simp only [map_add, coeff_C_mul, coeff_succ_X_mul] at h4
  have h1 : coeff (n + 1) (1 : PowerSeries ℤ) = 0 := by
    rw [coeff_one, if_neg (Nat.succ_ne_zero n)]
  rw [h1] at h4
  refine ⟨coeff (n + 1) W, ?_⟩
  omega

theorem mod9 (A : PowerSeries ℤ) (hA : IsSeq A) : ∀ n : ℕ, coeff (n + 1) A % 9 = 6 := by
  intro n
  induction n with
  | zero =>
    obtain ⟨w, hw⟩ := coeffs A hA 0
    rw [coeff_one_X, hA.1] at hw
    omega
  | succ m ih =>
    obtain ⟨w, hw⟩ := coeffs A hA (m + 1)
    rw [coeff_X, if_neg (by omega)] at hw
    omega

end V34A381364

open V34A381364 OMA.S_oeis_a381364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a381364.main := by
  intro A hA n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := mod9 A hA m
  unfold Int.ModEq
  omega
