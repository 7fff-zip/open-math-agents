import Mathlib

/-!
# OEIS A343784: The Liouville number Sum_{k>=1} A065043(k)/2^k

Source: https://oeis.org/A343784
Credit: Sudharsan Rajendiran

A343784 is the decimal expansion of `Sum_{k>=1} A065043(k)/2^k = 0.58116231881196...`, where
A065043 is the characteristic function of the numbers with an even number of prime factors counted
with multiplicity (equivalently, `Sum_{k>=1} (1 + lambda(k))/2^(k+1)` with Liouville's `lambda`).
It is named the Liouville number and conjectured to be transcendental by Borwein and Coons (2008).
We state that it is transcendental over `ℚ`.

Conventions: `ArithmeticFunction.cardFactors k` is `Ω(k)`, the number of prime factors of `k`
counted with multiplicity (`Ω(1) = 0`, so `k = 1` contributes `1/2`). The sum over `k ≥ 1` is
written as a `tsum` over `k : ℕ` of the term for `k + 1`.
-/

namespace OMA.S_oeis_a343784

/-- A065043(k): `1` if `k` has an even number of prime factors counted with multiplicity, else `0`. -/
def A065043 (k : ℕ) : ℕ := if Even (ArithmeticFunction.cardFactors k) then 1 else 0

/-- The Liouville number `Sum_{k>=1} A065043(k)/2^k`. -/
noncomputable def liouvilleNumber : ℝ := ∑' k : ℕ, (A065043 (k + 1) : ℝ) / 2 ^ (k + 1)

theorem main : Transcendental ℚ liouvilleNumber := by
  sorry

end OMA.S_oeis_a343784
