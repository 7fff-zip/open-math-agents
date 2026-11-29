import Mathlib

/-!
# OEIS A065486: Decimal expansion of Product_{p prime} (1 + 1/(p+1)^2)

Source: https://oeis.org/A065486
Credit: Sudharsan Rajendiran

A065486 is the decimal expansion of the constant `c = ∏_{p prime} (1 + 1/(p+1)^2) = 1.26655...`.
The entry (Amiram Eldar, Jun 24 2026, citing Tóth, 2026, p. 5, eq. (11)) records that `c` is the
constant in the conjectured formula `∑_{a,b ≤ x} f(a,b) ~ c x^2`, where
`f(a,b) = gcd(ab, a+b)/gcd(a,b)`. We state this asymptotic conjecture.

Conventions: `f(a,b)` is computed in `ℕ` (it is always an integer, since `gcd(a,b)` divides
`gcd(ab, a+b)`), the sum runs over `1 ≤ a, b ≤ x` with `x : ℕ` (equivalent to real `x` via
`⌊x⌋`), `~` is `Asymptotics.IsEquivalent` along `Filter.atTop`, and the product is the
unconditional product `∏'` over `Nat.Primes`.
-/

namespace OMA.S_oeis_a065486

/-- The constant `c = ∏_{p prime} (1 + 1/(p+1)^2)` whose decimal expansion is A065486. -/
noncomputable def c : ℝ := ∏' p : Nat.Primes, (1 + 1 / ((p : ℝ) + 1) ^ 2)

/-- `f(a,b) = gcd(ab, a+b)/gcd(a,b)`. -/
def f (a b : ℕ) : ℕ := Nat.gcd (a * b) (a + b) / Nat.gcd a b

/-- `S(x) = ∑_{1 ≤ a, b ≤ x} f(a,b)`. -/
def S (x : ℕ) : ℕ := ∑ a ∈ Finset.Icc 1 x, ∑ b ∈ Finset.Icc 1 x, f a b

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun x : ℕ => (S x : ℝ)) (fun x : ℕ => c * (x : ℝ) ^ 2) := by
  sorry

end OMA.S_oeis_a065486
