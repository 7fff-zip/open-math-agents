import Mathlib

/-!
# A086685: number of `1 <= i < n` such that `i*n+1` is prime

Source: https://oeis.org/A086685
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A086685(n) (offset 1) is the number of `1 <= i < n` such that `i*n+1` is prime, that is, the
number of primes `p < n^2` with `p == 1 (mod n)`: 0, 1, 1, 2, 1, 4, 2, 2, 3, 5, 3, 6, ...
For instance for `n = 10` the values `i = 1, 3, 4, 6, 7` give primes, so `a(10) = 5`.

Conjecture (Thomas Ordowski, Oct 21 2014, recorded as the standard conjecture):
`a(n) ~ n^2/(2 phi(n) log n)`, where `phi` is Euler's totient function.

Formalization notes:
* The statement is the asymptotic equivalence of real sequences as `n` tends to infinity.
-/

namespace OMA.S_oeis_a086685

/-- A086685(n): the number of `i` with `1 ≤ i < n` and `i n + 1` prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter fun i : ℕ => (i * n + 1).Prime).card

/-- `a(n) ~ n^2 / (2 φ(n) log n)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ 2 / (2 * (Nat.totient n : ℝ) * Real.log (n : ℝ))) := by
  sorry

end OMA.S_oeis_a086685
