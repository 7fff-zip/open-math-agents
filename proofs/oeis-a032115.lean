import OMAStatements.S_oeis_a032115
import Mathlib

open OMA.S_oeis_a032115 PowerSeries

/-! With `E = exp` and `E⁻ = exp(-x)`, the functional equation says
`(1 - 2x) (2G - 2 + (1 - 2x) E) = E⁻`. Its coefficient of `x ^ (j + 2)` is a first order relation
`2 a (j+2) - 4 (j+2) a (j+1) + (4 (j+2)^2 - 8 (j+2) + 1) = (-1)^j` (`rel`), and the recurrence is a
combination of four instances of it. -/

theorem OMA.A032115.nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℚ⟦X⟧) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem OMA.A032115.rel (G : ℚ⟦X⟧) (hG : G * (2 * (1 - 2 * X) * exp ℚ) =
    1 + 2 * (1 - 2 * X) * exp ℚ - (1 - 2 * X) ^ 2 * (exp ℚ) ^ 2) (j : ℕ) :
    2 * a G (j + 2) - 4 * (j + 2) * a G (j + 1) + (4 * ((j : ℚ) + 2) ^ 2 - 8 * (j + 2) + 1) =
      (-1) ^ j := by
  have h : 2 * G - 4 * (X * G) - 2 + 4 * X + exp ℚ - 4 * (X * exp ℚ) + 4 * (X * (X * exp ℚ)) =
      evalNegHom (exp ℚ) := by
    linear_combination evalNegHom (exp ℚ) * hG -
      (1 - 2 * X) * (2 * G - 2 + (1 - 2 * X) * exp ℚ) * exp_mul_exp_neg_eq_one (A := ℚ)
  have h := congrArg (coeff (j + 2)) h
  simp only [OMA.A032115.nC, map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C, coeff_X,
    coeff_exp, evalNegHom, coeff_rescale] at h
  simp at h
  have hf : (j.factorial : ℚ) ≠ 0 := by positivity
  simp only [a, Nat.factorial_succ] at h ⊢
  push_cast at h ⊢
  field_simp at h
  linear_combination h

theorem OMA.solution : type_of% @OMA.S_oeis_a032115.main := by
  intro G hG n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  have r := OMA.A032115.rel G hG
  have r4 := r (k + 4)
  have r3 := r (k + 3)
  have r1 := r (k + 1)
  have r0 := r k
  simp only [Nat.reduceSubDiff]
  push_cast at r4 r3 r1 r0 ⊢
  linear_combination (1 / 2 : ℚ) * r4 - r3 + r1 - (1 / 2 : ℚ) * r0
