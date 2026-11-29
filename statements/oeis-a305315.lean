import Mathlib

/-!
# OEIS A305315: a(n) = sqrt(5*F(6n+1)^2 - 4), and Markoff triples with Fibonacci maximum

Source: https://oeis.org/A305315
Credit: Sudharsan Rajendiran

A305315(n) = sqrt(5 * b(n)^2 - 4) with b(n) = Fibonacci(6n+1). The entry (Wolfdieter Lang)
explains that every odd-indexed Fibonacci number `m` is the largest member of the ordered Markoff
triple `[1, y, m]`, and states the conjecture that the odd-indexed Fibonacci numbers appear as
largest numbers only in the ordered Markoff triples with `x = 1` (a special case of the
Frobenius-Markoff uniqueness conjecture).

We state: for every `k` and all positive integers `x <= y <= m = F(2k+1)` with
`x^2 + y^2 + m^2 = 3 x y m`, we have `x = 1`.

Conventions: `Nat.fib` with `fib 0 = 0`, `fib 1 = 1`; the odd-indexed Fibonacci numbers are
`fib (2k+1)`, `k >= 0`. An ordered Markoff triple is `(x, y, m)` of positive integers with
`x <= y <= m` and `x^2 + y^2 + m^2 = 3xym`.
-/

namespace OMA.S_oeis_a305315

/-- `(x, y, m)` is an ordered Markoff triple. -/
def IsOrderedMarkoff (x y m : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ m ∧ x ^ 2 + y ^ 2 + m ^ 2 = 3 * x * y * m

/-- Conjecture: an odd-indexed Fibonacci number is the largest member only of ordered Markoff
triples with smallest member `1`. -/
theorem main : ∀ k x y : ℕ, IsOrderedMarkoff x y (Nat.fib (2 * k + 1)) → x = 1 := by
  sorry

end OMA.S_oeis_a305315
