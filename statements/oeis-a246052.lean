import Mathlib

/-!
# OEIS A246052: Denominators of h(n-k) h(k) / h(n), h(x) = zeta(2x) (4^x - 2)

Source: https://oeis.org/A246052
Credit: Sudharsan Rajendiran

A246052 is the triangle `T(n, k)`, `0 ≤ k ≤ n`, of denominators of the rational numbers
`h(n-k) h(k) / h(n)` with `h(x) = ζ(2x) (4^x - 2)`. A240978(n) is the largest prime divisor of
A246053(n), the denominator of `h(⌈n/2⌉) h(⌊n/2⌋) / h(n)`. The entry conjectures:
A240978(n) divides `T(n, k)` for all `1 ≤ k ≤ n - 1` and `n ≥ 2`.

Conventions: by Euler's formula `ζ(2x) = (-1)^(x+1) B_(2x) (2π)^(2x) / (2 (2x)!)` for all `x ≥ 0`
(this includes `ζ(0) = -1/2`). In `h(n-k) h(k) / h(n)` the powers of `2π` cancel, so the quotient
equals `r(n-k) r(k) / r(n)` with the rational number `r(x) = (-1)^(x+1) B_(2x) (4^x - 2) / (2 (2x)!)`,
where `B_m` is Mathlib's `bernoulli m` (only even indices occur, where the sign convention of `B_1`
is irrelevant). Denominators are those of reduced fractions (`Rat.den`).
-/

namespace OMA.S_oeis_a246052

/-- The rational part `r(x)` of `h(x) = ζ(2x) (4^x - 2) = r(x) (2π)^(2x)`. -/
def r (x : ℕ) : ℚ :=
  (-1) ^ (x + 1) * bernoulli (2 * x) * (4 ^ x - 2) / (2 * (Nat.factorial (2 * x) : ℚ))

/-- A246052: `T(n, k)` is the denominator of `h(n-k) h(k) / h(n)`. -/
def T (n k : ℕ) : ℕ := (r (n - k) * r k / r n).den

/-- A246053(n): the denominator of `h(⌈n/2⌉) h(⌊n/2⌋) / h(n)`. -/
def A246053 (n : ℕ) : ℕ := (r ((n + 1) / 2) * r (n / 2) / r n).den

/-- A240978(n): the largest prime divisor of A246053(n). -/
def A240978 (n : ℕ) : ℕ := (A246053 n).primeFactors.sup id

theorem main : ∀ n k : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n - 1 → A240978 n ∣ T n k := by
  sorry

end OMA.S_oeis_a246052
