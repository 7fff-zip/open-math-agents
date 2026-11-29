import Mathlib

/-!
# Glaisher's I-numbers: numerators, and the L(2n+1, chi3) conjecture

Source: https://oeis.org/A047788
Credit: @max-otc

Claim: with a(n) / b(n) the reduced fraction of Glaisher's I(n) (b = A047789), for all n ≥ 0,
L(2n+1, chi3) = a(n)/b(n) * (2*Pi)^(2n+1) / ((2n)! * 3^(2n+3/2)).
Conventions: offset 0. I(n) = (-1)^n (2n)! [x^(2n)] (3/2)/(1+2cosh x), which matches the
OEIS data (1/2, 1/3, 1, 7, 809/9, ...). The coefficients u_n = [x^(2n)] are computed by the
recurrence from (1+2cosh x) * F = 3/2: u_0 = 1/2, u_n = -(1/3) sum_{j=1..n} 2/(2j)! u_{n-j}.
L(s, chi3) is the sum over k ≥ 1 of chi3(k)/k^s, with chi3 of period 3 taking values
0, 1, -1 at k = 0, 1, 2 mod 3. For n = 0 the series is only conditionally convergent, so it is
stated as convergence of partial sums.
-/

namespace OMA.S_oeis_a047788

/-- Lists of the coefficients u_0, ..., u_n of x^(2k) in (3/2)/(1+2cosh x). -/
def seq : ℕ → List ℚ
  | 0 => [1 / 2]
  | n + 1 =>
    seq n ++ [-(1 / 3) * ∑ j ∈ Finset.range (n + 1),
      (2 / ((2 * (j + 1)).factorial : ℚ)) * (seq n).getD (n - j) 0]

/-- Glaisher's I(n) as a rational number. -/
def I (n : ℕ) : ℚ :=
  (-1) ^ n * ((2 * n).factorial : ℚ) * (seq n).getD n 0

/-- Numerators of Glaisher's I-numbers. -/
def a (n : ℕ) : ℤ := (I n).num

/-- Denominators of Glaisher's I-numbers. -/
def b (n : ℕ) : ℕ := (I n).den

/-- The non-principal Dirichlet character modulo 3. -/
def chi3 (k : ℕ) : ℝ := if k % 3 = 1 then 1 else if k % 3 = 2 then -1 else 0

theorem main : ∀ n : ℕ,
    Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * n + 1)))
      Filter.atTop
      (nhds ((a n : ℝ) / (b n : ℝ) * (2 * Real.pi) ^ (2 * n + 1) /
        (((2 * n).factorial : ℝ) * (3 : ℝ) ^ ((2 * n : ℝ) + 3 / 2)))) := by
  sorry

end OMA.S_oeis_a047788
