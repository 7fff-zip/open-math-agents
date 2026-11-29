import Mathlib

/-!
# OEIS A396847: radius of convergence and A(r) = 1

Source: https://oeis.org/A396847
Credit: @max-otc

Claim: let r be the radius of convergence of A(x) = sum a(n) x^n. Then A(r) = 1, and iterating y -> y + y^prime(n) for n = 1, 2, 3, ... starting from y = r tends to 1.
Conventions: offset 1. F 0 = X + X^2 and F (m+1) = F m + (F m)^(prime(m+2)), where the (m+2)-th prime is Nat.nth Nat.Prime (m+1). a k is the coefficient of x^k in F k, which is stable for the infinite composition. The radius r is the sup of the nonnegative x with summable series. A(r) = 1 is stated as HasSum (the series converges at r with sum 1).
Not stated here: the decimal digits of r.
-/

namespace OMA.S_oeis_a396847

/-- Finite stages of the nested composition, as polynomials over ℕ. -/
noncomputable def F : ℕ → Polynomial ℕ
  | 0 => Polynomial.X + Polynomial.X ^ 2
  | (m + 1) => F m + (F m) ^ (Nat.nth Nat.Prime (m + 1))

/-- The sequence a(k) (offset 1): coefficient of x^k in the stabilised composition. -/
noncomputable def a (k : ℕ) : ℕ := (F k).coeff k

/-- Radius of convergence of the series sum a(n) x^n. -/
noncomputable def r : ℝ := sSup {x : ℝ | 0 ≤ x ∧ Summable (fun n => (a n : ℝ) * x ^ n)}

/-- Iteration y_0 = r, y_{n+1} = y_n + y_n^prime(n+1). -/
noncomputable def y : ℕ → ℝ
  | 0 => r
  | (n + 1) => y n + (y n) ^ (Nat.nth Nat.Prime n)

theorem main : HasSum (fun n => (a n : ℝ) * r ^ n) 1 ∧
    Filter.Tendsto y Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a396847
