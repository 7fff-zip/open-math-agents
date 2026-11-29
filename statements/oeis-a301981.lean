import Mathlib

/-!
# A301981: Euler transform of A034448 (unitary sigma), asymptotic conjecture

Source: https://oeis.org/A301981
Credit: @max-otc

Conjecture: a(n) ~ exp((3*Pi*n)^(2/3)/2 - 1/2) * A^6 / (2 * 3^(5/6) * Pi^(1/3) * n^(5/6)),
where A is the Glaisher-Kinkelin constant.
Conventions: offset 0; a(n) is the coefficient of x^n in Product_{k>=1} 1/(1-x^k)^usigma(k)
(product truncated to k ≤ n, which is exact for that coefficient).
The Glaisher-Kinkelin constant is defined as A = exp(1/12 - zeta'(-1)).
-/

namespace OMA.S_oeis_a301981

/-- usigma(n): sum of unitary divisors of n (A034448). -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

/-- A301981(n): coefficient of x^n in the product over k = 1..n of
(1/(1-x^k))^usigma(k), with 1/(1-x^k) written as the geometric series. -/
noncomputable def a (n : ℕ) : ℕ :=
  PowerSeries.coeff n
    (∏ k ∈ Finset.Icc 1 n,
      (PowerSeries.mk (fun m : ℕ => if k ∣ m then (1 : ℕ) else 0)) ^ usigma k)

/-- Glaisher-Kinkelin constant A = exp(1/12 - zeta'(-1)). -/
noncomputable def glaisher : ℝ :=
  Real.exp (1 / 12 - (deriv riemannZeta (-1)).re)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ =>
        Real.exp ((3 * Real.pi * n) ^ ((2 : ℝ) / 3) / 2 - 1 / 2) * glaisher ^ 6 /
          (2 * (3 : ℝ) ^ ((5 : ℝ) / 6) * Real.pi ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 6))) := by
  sorry

end OMA.S_oeis_a301981
