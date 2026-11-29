import Mathlib

/-!
# MathOverflow 318749: an unbounded orbit of `n ↦ φ(n) + σ(n) - n`?

Source: https://mathoverflow.net/questions/318749
Credit: Sudharsan Rajendiran

Let `a_{n+1} = φ(a_n) + σ(a_n) - a_n`, with `φ` Euler's totient and `σ` the sum of divisors.
The question asks whether there is a starting value `a_0` for which the sequence `(a_n)` is
unbounded. (Since `φ(n) + σ(n) ≥ 2n`, every such sequence is non-decreasing, so this is
equivalent to the existence of `a_0 ≥ 2` whose orbit never meets a prime.) We state the
positive answer.

Conventions: `a_0` ranges over the natural numbers (`a_0 = 0` gives the constant sequence `0`);
the subtraction is in `ℕ` and is exact because `σ(n) ≥ n`.
-/

namespace OMA.S_mo_318749

/-- The map `n ↦ φ(n) + σ(n) - n`. -/
def step (n : ℕ) : ℕ := Nat.totient n + ArithmeticFunction.sigma 1 n - n

theorem main :
    ∃ a₀ : ℕ, ¬ BddAbove (Set.range fun n : ℕ => step^[n] a₀) := by
  sorry

end OMA.S_mo_318749
