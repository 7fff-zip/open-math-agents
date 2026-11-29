import Mathlib

/-!
# OEIS A266214: numbers n not coprime to the numerator of zeta(2n)/Pi^(2n)

Source: https://oeis.org/A266214
Credit: Sudharsan Rajendiran

A266214 lists the numbers `n >= 1` that are not coprime to the numerator of `zeta(2n)/Pi^(2n)`.
The entry states two conjectures:
* Conjecture 1: `a(n) = 2 * A072823(n+1)` for `n >= 1`, where A072823 lists the numbers that are
  not the sum of two powers of 2 (its first term is 1, which is skipped by the shift `n+1`).
  Since both sides are strictly increasing, this says: `n` is a term iff `n = 2m` with `m ≠ 1`
  and `m` not of the form `2^i + 2^j` (`i, j >= 0`).
* Conjecture 2: the corresponding GCDs `gcd(n, numerator(zeta(2n)/Pi^(2n)))` are powers of 2.
We state both, for all `n >= 1`, as a conjunction.

Conventions: by Euler's formula, `zeta(2n)/Pi^(2n) = (-1)^(n+1) * 2^(2n-1) * B(2n) / (2n)!`, a
rational number; as in the OEIS PARI program we use `r n = 2^(2n-1) * bernoulli (2n) / (2n)!`
(the sign does not affect the gcd) and take the absolute value of its reduced numerator.
-/

namespace OMA.S_oeis_a266214

/-- `zeta(2n)/Pi^(2n)` up to sign: `2^(2n-1) * B(2n) / (2n)!`. -/
def r (n : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * n - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ)

/-- `gcd(n, numerator(zeta(2n)/Pi^(2n)))`. -/
def g (n : ℕ) : ℕ :=
  Nat.gcd n (r n).num.natAbs

/-- `m` is a sum of two powers of 2 (the complement of A072823). -/
def IsSumTwoPow2 (m : ℕ) : Prop :=
  ∃ i j : ℕ, m = 2 ^ i + 2 ^ j

/-- Conjecture 1 (membership form of `a(n) = 2 * A072823(n+1)`) and Conjecture 2 (the gcds are
powers of 2). -/
theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (g n ≠ 1 ↔ (Even n ∧ n / 2 ≠ 1 ∧ ¬ IsSumTwoPow2 (n / 2)))) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, g n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a266214
