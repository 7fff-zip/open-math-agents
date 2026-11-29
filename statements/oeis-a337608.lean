import Mathlib

/-!
# OEIS A337608: Lal's constant, the Hardy-Littlewood constant for A217795

Source: https://oeis.org/A337608
Credit: Sudharsan Rajendiran

A337608 is the decimal expansion of Lal's constant
`c = (Pi^4/(2^7 log(1+sqrt 2)^2)) * Prod_{primes p = 1 (mod 8)} (1 - 4/p)^2 ((p+1)/(p-1))^4 p(p-8)/(p-4)^2`
`= 0.79220823816...`. Shanks (1967) conjectured that the number of primes of the form `(m+1)^4 + 1`
such that `(m-1)^4 + 1` is also prime, with `m <= x`, is asymptotic to `c * li_2(x)`, where
`li_2(x) = Integral_{t=2..x} dt/log(t)^2`. We state this asymptotic equivalence.

Conventions: `m` ranges over the positive integers `1 <= m <= x` (for `m = 1`, `(m-1)^4+1 = 1` is
not prime, so this agrees with counting over all naturals); `x` runs over the naturals. Each factor
of the product simplifies to `(p+1)^4 (p-8)/((p-1)^4 p)`, which we use; the factors are positive and
`1 + O(1/p^2)`, so the product converges absolutely and is taken as a `tprod` over the subtype of
primes `p` with `p % 8 = 1`. The equivalence is `Asymptotics.IsEquivalent` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a337608

/-- The Euler factor `(1 - 4/p)^2 ((p+1)/(p-1))^4 p(p-8)/(p-4)^2 = (p+1)^4 (p-8)/((p-1)^4 p)`. -/
noncomputable def factor (p : ℕ) : ℝ :=
  ((p : ℝ) + 1) ^ 4 * ((p : ℝ) - 8) / (((p : ℝ) - 1) ^ 4 * p)

/-- Lal's constant (A337608). -/
noncomputable def lalConst : ℝ :=
  Real.pi ^ 4 / (2 ^ 7 * Real.log (1 + Real.sqrt 2) ^ 2) *
    ∏' p : {p : ℕ // p.Prime ∧ p % 8 = 1}, factor p.1

/-- The number of `m` with `1 <= m <= x` such that `(m+1)^4 + 1` and `(m-1)^4 + 1` are both prime. -/
def count (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun m => ((m + 1) ^ 4 + 1).Prime ∧ ((m - 1) ^ 4 + 1).Prime).card

/-- `li_2(x) = Integral_{t=2..x} dt/log(t)^2`. -/
noncomputable def li2 (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (count x : ℝ))
      (fun x : ℕ => lalConst * li2 (x : ℝ)) := by
  sorry

end OMA.S_oeis_a337608
