import Mathlib

/-!
# OEIS A301982: Expansion of Product_{k>=1} (1 + x^k)^A034448(k)

Source: https://oeis.org/A301982
Credit: @max-otc

Conjecture: a(n) ~ exp(3 * Pi^(2/3) * n^(2/3) / 2^(5/3)) / (2^(4/3) * sqrt(3) * Pi^(1/6) * n^(2/3)).
Conventions: offset 0. A034448 is the sum of the unitary divisors of k (divisors d with gcd(d, k/d) = 1).
a(n) is the coefficient of x^n in the product over k from 1 to n, since factors with k > n do not affect that coefficient.
The asymptotic is stated as IsEquivalent at atTop over the reals.
-/

namespace OMA.S_oeis_a301982

open Polynomial

/-- A034448: sum of the unitary divisors of n. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ (Nat.divisors n).filter (fun d => Nat.Coprime d (n / d)), d

/-- A301982(n): coefficient of x^n in the product of (1 + x^k)^usigma(k). -/
noncomputable def a (n : ℕ) : ℕ :=
  ((∏ k ∈ Finset.Icc 1 n, ((1 : ℕ[X]) + X ^ k) ^ usigma k).coeff n)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp (3 * Real.pi ^ ((2:ℝ)/3) * (n:ℝ) ^ ((2:ℝ)/3) / (2:ℝ) ^ ((5:ℝ)/3))
        / ((2:ℝ) ^ ((4:ℝ)/3) * Real.sqrt 3 * Real.pi ^ ((1:ℝ)/6) * (n:ℝ) ^ ((2:ℝ)/3))) := by
  sorry

end OMA.S_oeis_a301982
