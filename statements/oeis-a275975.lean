import Mathlib

/-!
# OEIS A275975: decimal expansion of Sum_{k>=0} (-1)^k / 2^(2^k)

Source: https://oeis.org/A275975
Credit: Sudharsan Rajendiran

A275975 is the decimal expansion of `Sum_{k>=0} (-1)^k / 2^(2^k) = 0.3086090085...`. The entry
recalls that numbers `Sum_{k>=0} x^(2^k)` with algebraic `x`, `|x| < 1`, are transcendental (Mahler
1930, Adamczewski 2013) and conjectures that the alternating sign does not invalidate this property,
i.e. that this constant is transcendental (Kevin Ryde, Jul 2019, remarks that this follows from
results of Kempner). We state: the constant is transcendental over `ℚ`.

Conventions: the constant is the real number `∑' k : ℕ, (-1)^k / 2^(2^k)` (an absolutely convergent
series).
-/

namespace OMA.S_oeis_a275975

/-- The constant `Sum_{k>=0} (-1)^k / 2^(2^k)`. -/
noncomputable def c : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / 2 ^ (2 ^ k)

/-- Conjecture: `Sum_{k>=0} (-1)^k / 2^(2^k)` is transcendental. -/
theorem main : Transcendental ℚ c := by
  sorry

end OMA.S_oeis_a275975
