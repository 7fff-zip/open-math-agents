import Mathlib

/-!
# OEIS A400361: asymptotic conjecture for the partial sums

Source: https://oeis.org/A400361

Credit: @max-otc

Claim: with a(n) = A018804(n) - A384628(n) (offset 1), sum_{k=1..n} a(k) = (3/pi^2) n^2 log n + C n^2 + o(n^2),
where C = (3/pi^2)(-1/2 + 2 gamma - 6 zeta'(2)/pi^2) - pi^2/12 - (1/2) sum_{d>=1} phi(d) (digamma(1+1/d)+gamma)/d^2.
Conventions: digamma(1+x)+gamma is written as sum_{m>=1} x/(m(m+x)), which equals it exactly.
Here x = 1/d, so the term is 1/(m(dm+1)). zeta'(2) is the real part of the complex derivative of riemannZeta at 2.
Not stated here: the numerical value C = -1.2036....
-/

namespace OMA.S_oeis_a400361

/-- A400361: sum_{k=1..n} gcd(n,k) - sum_{k=1..n} gcd(n, floor(n/k)). -/
def a (n : ℕ) : ℤ :=
  (∑ k ∈ Finset.Icc 1 n, (Nat.gcd n k : ℤ)) - ∑ k ∈ Finset.Icc 1 n, (Nat.gcd n (n / k) : ℤ)

/-- digamma(1 + 1/d) + gamma as the series sum_{m>=1} 1/(m(dm+1)). -/
noncomputable def dg (d : ℕ) : ℝ :=
  ∑' m : ℕ, 1 / (((m : ℝ) + 1) * ((d : ℝ) * ((m : ℝ) + 1) + 1))

/-- The constant C from the conjecture. -/
noncomputable def C : ℝ :=
  (3 / Real.pi ^ 2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant
      - 6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2)
    - Real.pi ^ 2 / 12
    - (1 / 2) * ∑' d : ℕ, (Nat.totient (d + 1) : ℝ) * dg (d + 1) / (((d : ℝ) + 1) ^ 2)

theorem main :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℤ) : ℝ)
        - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2 * Real.log n - C * (n : ℝ) ^ 2)
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a400361
