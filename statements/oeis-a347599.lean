import Mathlib

/-!
# Genocchi permutations counted by Genocchi numbers (Sun's conjecture)

Source: https://oeis.org/A347599

Credit: @max-otc

Claim: let P(m) be the number of permutations sigma of {1..m} such that
Product_{k=1..m} floor((2k - sigma(k)) / m) is nonzero. Then P(n-1) = |G(n)| for n ≥ 2,
where G(n) = n! [x^n] 2x/(exp(x)+1) (A036968, signed, G(2) = -1).
Conventions: permutations of Fin m are shifted by 1, floor division is Int.fdiv.
The absolute value is used because A036968 carries signs (G(2) = -1) while P counts are nonnegative.
Not stated here: the derived formula for Bernoulli numbers.
-/

namespace OMA.S_oeis_a347599

/-- Number of Genocchi permutations of order m. -/
def P (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) =>
    ∀ j : Fin m, Int.fdiv (2 * ((j : ℤ) + 1) - (((σ j : Fin m) : ℤ) + 1)) (m : ℤ) ≠ 0)).card

/-- Genocchi numbers (A036968): n! times the coefficient of x^n in 2x/(exp(x)+1). -/
noncomputable def G (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (2 * PowerSeries.X * (PowerSeries.exp ℚ + 1)⁻¹)

theorem main : ∀ n : ℕ, 2 ≤ n → (P (n - 1) : ℚ) = |G n| := by
  sorry

end OMA.S_oeis_a347599
