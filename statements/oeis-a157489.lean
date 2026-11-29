import Mathlib

/-!
# OEIS A157489: numbers n such that n-5 and n+5 each have exactly 5 prime factors

Source: https://oeis.org/A157489
Credit: Sudharsan Rajendiran

A157489 lists the numbers `n` such that `n - 5` and `n + 5` are both divisible by exactly 5 primes,
counted with multiplicity. Robert Israel observed (Mar 20 2020) that Dickson's conjecture implies
that this sequence is infinite (taking `a, b` coprime to each other and to 10 with 4 prime factors
each, and `n = c + k a b` with `(n-5)/a` and `(n+5)/b` prime for infinitely many `k`). We state
this conditional claim: Dickson's conjecture implies that the sequence is infinite.

Conventions: `n - 5` and `n + 5` are taken with `n > 5` (so `n - 5` is a positive integer), and
the number of prime factors with multiplicity is `ArithmeticFunction.cardFactors` (Omega).
Dickson's conjecture: for linear forms `a_i m + b_i` with integers `a_i >= 1` and `b_i`, if no prime
divides `Prod_i (a_i m + b_i)` for every integer `m`, then there are infinitely many natural
numbers `m` for which all `a_i m + b_i` are (positive) primes.
-/

namespace OMA.S_oeis_a157489

/-- Dickson's conjecture. -/
def DicksonConjecture : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℤ), (∀ i, 1 ≤ a i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (a i * m + b i)) →
    Set.Infinite {m : ℕ | ∀ i, 0 < a i * m + b i ∧ (a i * m + b i).natAbs.Prime}

/-- `n` is a term of A157489: `n - 5` and `n + 5` both have exactly 5 prime factors counted with
multiplicity. -/
def IsTerm (n : ℕ) : Prop :=
  5 < n ∧ ArithmeticFunction.cardFactors (n - 5) = 5 ∧ ArithmeticFunction.cardFactors (n + 5) = 5

theorem main : DicksonConjecture → Set.Infinite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a157489
