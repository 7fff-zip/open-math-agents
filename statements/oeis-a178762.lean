import Mathlib

/-!
# OEIS A178762: Prime numbers that are Fibonacci integers

Source: https://oeis.org/A178762
Credit: Sudharsan Rajendiran

A Fibonacci integer is a number that can be written as a product and/or quotient of Fibonacci
numbers (A000045); e.g. `107 = Fib(36)/(Fib(18) Fib(3) Fib(4)^3)`. A178762 lists the primes that
are Fibonacci integers. Luca, Pomerance and Wagner conjecture that this sequence is infinite; we
state this as `Set.Infinite`.

Conventions: `m` is a Fibonacci integer iff `(m : ℚ) = ∏ Fib(k)^(e k)` for some finitely supported
integer exponent function `e : ℕ →₀ ℤ` (using `Nat.fib`, `Nat.fib 0 = 0`; a nonzero exponent on
`Fib(0)` would make the product `0`, so it never matters for primes).
-/

namespace OMA.S_oeis_a178762

/-- `m` is a Fibonacci integer: a product of integer powers of Fibonacci numbers. -/
def IsFibInt (m : ℕ) : Prop :=
  ∃ e : ℕ →₀ ℤ, (m : ℚ) = e.prod (fun k j => ((Nat.fib k : ℕ) : ℚ) ^ j)

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ IsFibInt p} := by
  sorry

end OMA.S_oeis_a178762
