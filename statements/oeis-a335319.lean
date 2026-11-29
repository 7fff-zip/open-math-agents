import Mathlib

/-!
# A335319: Sum_{n>=2} (-1)^n/(n*phi(n))

Source: https://oeis.org/A335319
Credit: @max-otc

Claim: the series Sum_{n>=2} (-1)^n/(n*phi(n)) converges (here: is summable) and its value is
0.5592286807..., the decimal expansion listed in the OEIS data (87 digits).
Conventions: terms with n < 2 are set to 0; the sum is over all of ℕ.
The 87 listed digits are stated as floor(S * 10^87) equalling the integer with those digits.
Not stated here: the vague 'approximately 0.558' of the original 2004 conjecture.
-/

namespace OMA.S_oeis_a335319

/-- The summand: (-1)^n / (n * phi n) for n ≥ 2, and 0 otherwise. -/
noncomputable def f (n : ℕ) : ℝ :=
  if n < 2 then 0 else (-1 : ℝ) ^ n / ((n : ℝ) * (Nat.totient n : ℝ))

/-- The OEIS data digits of the decimal expansion, most significant first. -/
def digitsList : List ℕ :=
  [5,5,9,2,2,8,6,8,0,7,1,2,4,2,8,0,4,2,4,2,5,4,3,4,3,3,6,7,0,3,9,8,2,0,6,7,4,8,6,5,6,5,3,6,1,2,4,2,4,2,8,2,7,3,1,6,5,9,0,0,8,9,1,0,2,5,6,6,6,2,2,6,3,7,6,2,9,4,6,0,9,0,0,4,8,5,4]

theorem main : Summable f ∧
    ⌊(∑' n, f n) * (10 : ℝ) ^ digitsList.length⌋ =
      ((Nat.ofDigits 10 digitsList.reverse : ℕ) : ℤ) := by
  sorry

end OMA.S_oeis_a335319
