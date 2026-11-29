import Mathlib

/-!
# Signed partition products with largest part 9 and coefficients in {-1, 0, 1}

Source: https://mathoverflow.net/questions/151173
Credit: Sudharsan Rajendiran

The generating function for partitions with largest part `n` is
`x^n (1 + x + x^2 + ...)(1 + x^2 + x^4 + ...) ... (1 + x^n + x^{2n} + ...)`. Replace some of the
plus signs by minus signs and expand the product. The question asks whether the resulting series
can have all its coefficients in `{-1, 0, 1}`; the answer is yes for `n = 1, ..., 8`, and `n = 9`
is the first open case. We state the claim that such a choice of signs exists for `n = 9`.

Conventions: the `k`-th factor (`k = 1, ..., 9`) becomes `∑_{j ≥ 0} ε k j x^{k j}` with every sign
`ε k j ∈ {1, -1}` and `ε k 0 = 1` (the constant term `1` carries no plus sign); the signs may be
chosen independently for every term of every factor. The product is taken in `PowerSeries ℤ`.
-/

namespace OMA.S_mo_151173

/-- The signed version of the factor `1 + x^k + x^{2k} + ...` with signs `e j` on `x^{k j}`. -/
noncomputable def signedFactor (k : ℕ) (e : ℕ → ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => if k ∣ m then e (m / k) else 0

open PowerSeries in
theorem main :
    ∃ ε : ℕ → ℕ → ℤ, (∀ k j, ε k j = 1 ∨ ε k j = -1) ∧ (∀ k, ε k 0 = 1) ∧
      ∀ m : ℕ, coeff m (X ^ 9 * ∏ k ∈ Finset.Icc 1 9, signedFactor k (ε k)) ∈
        ({-1, 0, 1} : Set ℤ) := by
  sorry

end OMA.S_mo_151173
