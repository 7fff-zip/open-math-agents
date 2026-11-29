import OMAStatements.S_oeis_a008287

-- First proof: @caa1982 (#27719), who also formalized the statement (#9526).
open Polynomial Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a008287.main := by
  intro n k _
  let f (j : ℕ) : ℤ :=
    (-2 : ℤ) ^ j * (n.choose j : ℤ) * ((3 * n - 2 * j).choose (k - j) : ℤ)
  have h : (1 + X + X ^ 2 + X ^ 3 : ℤ[X]) = C (-2) * X * (1 + X) + (1 + X) ^ 3 := by
    simp only [map_neg, C_ofNat]; ring
  rw [OMA.S_oeis_a008287.T, h, add_pow, finsetSum_coeff]
  calc
    _ = ∑ j ∈ range (n + 1), if j ≤ k then f j else 0 := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      have hpow : 3 * n - 2 * j = j + 3 * (n - j) := by omega
      calc
        _ = (C ((-2 : ℤ) ^ j * (n.choose j : ℤ)) *
            (X ^ j * (1 + X) ^ (3 * n - 2 * j))).coeff k := by
          congr 1
          rw [hpow, pow_add, ← pow_mul, mul_pow, mul_pow, ← C_pow, map_mul, C_eq_natCast]
          ring
        _ = _ := by
          rw [coeff_C_mul, coeff_X_pow_mul', add_comm (1 : ℤ[X]) X, coeff_X_add_one_pow]
          simp [f, mul_ite]
    _ = ∑ j ∈ range (min n k + 1), f j := by
      rw [← sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range]
      omega
    _ = ∑ j ∈ range (k + 1), f j := by
      refine sum_subset (range_mono (by omega)) fun j hj hmin => ?_
      simp at hj hmin
      simp [f, Nat.choose_eq_zero_of_lt (show n < j by omega)]
