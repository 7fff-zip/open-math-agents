import Mathlib

/-!
# OEIS A388408: numbers k such that 128 * 3^k + 1 is prime

Source: https://oeis.org/A388408
Credit: Sudharsan Rajendiran

A388408 lists the `k ≥ 0` such that `128 * 3^k + 1` is prime. The OEIS entry conjectures that this
sequence intersects A384228 (the `k` such that `128 * 3^k - 1` is prime) only at `k = 2`, giving the
twin primes around `N = 2^7 * 3^2 = 1152` (searched up to `k = 254000`).

Conventions: we state the conjecture directly as: the only natural number `k` for which both
`128 * 3^k + 1` and `128 * 3^k - 1` are prime is `k = 2` (natural-number subtraction is harmless
here since `128 * 3^k ≥ 1`).
-/

namespace OMA.S_oeis_a388408

/-- `k` is a term of A388408: `128 * 3^k + 1` is prime. -/
def IsTerm (k : ℕ) : Prop := (128 * 3 ^ k + 1).Prime

/-- `k` is a term of A384228: `128 * 3^k - 1` is prime. -/
def IsTermMinus (k : ℕ) : Prop := (128 * 3 ^ k - 1).Prime

theorem main : {k : ℕ | IsTerm k ∧ IsTermMinus k} = {2} := by
  sorry

end OMA.S_oeis_a388408
