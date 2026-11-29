import Mathlib

/-!
# Closed form for the generating series of permutations weighted by fixed points

Source: https://mathoverflow.net/questions/464306

With D_m the number of derangements of m letters, the question asks for a closed form of
the bivariate series whose coefficient of X^n is the sum over k of D_(n-k) t^k / (k! (n-k)!),
i.e. the exponential generating series of the species of permutations weighted by
t^(number of fixed points). The answer is exp(t X) exp(-X) / (1 - X).

Here t is the polynomial variable of the coefficient ring ℚ[t], `rescale t (exp _)` is
exp(t X), `rescale (-1) (exp _)` is exp(-X), and the division by 1 - X is stated by
multiplying the series by 1 - X, which is not a zero divisor.
-/

open PowerSeries Finset

namespace OMA.S_mo_464306

/-- The series sum over n of (sum over k ≤ n of D_(n-k) t^k / (k! (n-k)!)) X^n. -/
noncomputable def S : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => ∑ k ∈ range (n + 1),
    Polynomial.C ((numDerangements (n - k) : ℚ) /
      ((Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ))) * Polynomial.X ^ k

theorem main : S * (1 - PowerSeries.X) =
    rescale (Polynomial.X : Polynomial ℚ) (exp (Polynomial ℚ)) *
      rescale (-1 : Polynomial ℚ) (exp (Polynomial ℚ)) := by
  sorry

end OMA.S_mo_464306
