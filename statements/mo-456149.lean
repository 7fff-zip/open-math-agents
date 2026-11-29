import Mathlib

/-!
# MO 456149: a Möbius-weighted point count equals the level-11 eta product at squarefree n

Source: https://mathoverflow.net/questions/456149
Credit: Sudharsan Rajendiran

Let `g(n) = Σ_{d ∣ n} d μ(d)` (the Dirichlet inverse of Euler's totient) and
`f(x,y) = x^3 - x^2 - y^2 - y`. Define (OEIS A366450)
`A366450(n) = Σ_{k=1}^n Σ_{y=1}^n Σ_{x=1}^n g(k) [gcd(f(x,y), n) = k] / n`.
A006571 is the expansion of `q ∏_{k ≥ 1} (1 - q^k)^2 (1 - q^(11k))^2`. Mats Granvik asks to prove or
disprove `A366450(A005117(n)) = A006571(A005117(n))`, A005117 being the squarefree numbers, i.e.
`A366450(m) = A006571(m)` for every squarefree `m ≥ 1`. We state this identity (checked for all
squarefree `m ≤ 80`).

Conventions: `[·]` is the Iverson bracket; `gcd(f(x,y), n)` is `Int.gcd` (nonnegative);
A366450 is computed in `ℚ`. A006571(m) is the coefficient of `q^m` in the polynomial
`q ∏_{k=1}^{m} (1 - q^k)^2 (1 - q^(11k))^2` (the factors with `k > m` do not affect it).
-/

namespace OMA.S_mo_456149

/-- `g(n) = Σ_{d ∣ n} d μ(d)`. -/
def g (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ) * ArithmeticFunction.moebius d

/-- The cubic `f(x,y) = x^3 - x^2 - y^2 - y`. -/
def f (x y : ℤ) : ℤ :=
  x ^ 3 - x ^ 2 - y ^ 2 - y

/-- A366450(n). -/
noncomputable def A366450 (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
    (if Int.gcd (f x y) n = k then (g k : ℚ) else 0) / n

/-- A006571(m): the coefficient of `q^m` in `q ∏ (1 - q^k)^2 (1 - q^(11k))^2`. -/
noncomputable def A006571 (m : ℕ) : ℤ :=
  (Polynomial.X * ∏ k ∈ Finset.Icc 1 m,
    (1 - Polynomial.X ^ k) ^ 2 * (1 - Polynomial.X ^ (11 * k)) ^ 2 : Polynomial ℤ).coeff m

theorem main :
    ∀ m : ℕ, 1 ≤ m → Squarefree m → A366450 m = (A006571 m : ℚ) := by
  sorry

end OMA.S_mo_456149
