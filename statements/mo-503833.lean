import Mathlib

/-!
# Irreducibility of the p-periodic polynomials of f(x) = x - 1/x

Source: https://mathoverflow.net/questions/503833

Credit: @max-otc

Claim: for every prime p, the polynomial g_p = numerator(f^p(x) - x) is irreducible over ℚ, where f(x) = x - 1/x.
Conventions: f^n(x) = N_n/D_n with N_0 = X, D_0 = 1, N_{n+1} = N_n^2 - D_n^2, D_{n+1} = N_n D_n. Here gcd(N_n, D_n) = 1 at every step, so the numerator of f^n(x) - x is N_n - X * D_n. This polynomial has degree 2^n - 2 and is considered over ℚ.
Not stated here: the remarks about Eisenstein-type properties and the periodic points being totally real units.
-/

namespace OMA.S_mo_503833

open Polynomial

/-- The pair (numerator, denominator) of the n-th iterate of f(x) = x - 1/x = (x^2-1)/x. -/
noncomputable def iter (n : ℕ) : ℚ[X] × ℚ[X] :=
  (fun q : ℚ[X] × ℚ[X] => (q.1 ^ 2 - q.2 ^ 2, q.1 * q.2))^[n] (X, 1)

/-- g_n, the numerator of f^n(x) - x. -/
noncomputable def g (n : ℕ) : ℚ[X] := (iter n).1 - X * (iter n).2

theorem main : ∀ p : ℕ, p.Prime → Irreducible (g p) := by
  sorry

end OMA.S_mo_503833
