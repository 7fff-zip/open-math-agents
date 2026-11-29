import Mathlib

/-!
# OEIS A383115: number of m with floor(sqrt m) = n and C(m) = 1

Source: https://oeis.org/A383115
Credit: @max-otc

Claim: Sum_{n=1..N} a(n) ~ 4*N^(3/2)/3 as N → ∞, where a(n) = #{m : n^2 <= m <= n^2+2n, C(m)=1} and
C(m) = floor(sqrt(A033677(m))) - floor(sqrt(A033676(m))), with A033676(m) the largest divisor of m that is <= sqrt m
and A033677(m) = m / A033676(m). Offset 1; the subtraction in C is done in ℤ.
Not stated here: the second conjecture (sum ~ 2 * Sum A382306(n)), because it depends on A382286, which is not defined here.
-/

namespace OMA.S_oeis_a383115

/-- A033676: the largest divisor of m that is at most sqrt m. -/
def lo (m : ℕ) : ℕ := ((Nat.divisors m).filter (fun d => d * d ≤ m)).sup id

/-- A033677: the smallest divisor of m that is at least sqrt m, equal to m / lo m. -/
def hi (m : ℕ) : ℕ := m / lo m

/-- C(m) = floor(sqrt(A033677 m)) - floor(sqrt(A033676 m)) as an integer. -/
def C (m : ℕ) : ℤ := (Nat.sqrt (hi m) : ℤ) - (Nat.sqrt (lo m) : ℤ)

/-- a(n) = number of m in [n^2, n^2+2n] with C(m) = 1. -/
def a (n : ℕ) : ℕ := ((Finset.Icc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => C m = 1)).card

/-- Sum_{n=1..N} a(n) ~ 4 N^(3/2) / 3. -/
theorem main : Filter.Tendsto
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ)) / (4 / 3 * (N : ℝ) ^ ((3 : ℝ) / 2)))
    Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a383115
