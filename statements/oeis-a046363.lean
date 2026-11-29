import Mathlib

/-!
# OEIS A046363: Composite numbers whose sum of prime factors (with multiplicity) is prime

Source: https://oeis.org/A046363
Credit: Sudharsan Rajendiran

A046363 lists the composite numbers `m` whose sum of prime factors counted with multiplicity
(A001414, sopfr) is prime. Elijah Beregovsky remarked (Dec 17 2019) that the ternary Goldbach
conjecture implies that this sequence contains infinitely many terms of A014612 (triprimes:
numbers that are the product of exactly three, not necessarily distinct, primes). We state this
implication exactly as given: the hypothesis is the ternary (weak) Goldbach statement, every odd
number greater than 5 is a sum of three primes.

Conventions: composite means `2 ≤ m` and `m` not prime; the sum of prime factors with multiplicity
is `m.primeFactorsList.sum`; a triprime is a number with `m.primeFactorsList.length = 3`.
(The approximate growth claim `a(n) ≈ c n^k` in the entry is not precise and is not stated.)
-/

namespace OMA.S_oeis_a046363

/-- Membership in A046363: `m` is composite and the sum of its prime factors (with multiplicity)
is prime. -/
def IsTerm (m : ℕ) : Prop :=
  2 ≤ m ∧ ¬ m.Prime ∧ (m.primeFactorsList.sum).Prime

/-- Membership in A014612: `m` is the product of exactly three (not necessarily distinct) primes. -/
def IsTriprime (m : ℕ) : Prop :=
  m.primeFactorsList.length = 3

/-- The ternary Goldbach statement: every odd number greater than 5 is a sum of three primes. -/
def TernaryGoldbach : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ n = p + q + r

theorem main : TernaryGoldbach → Set.Infinite {m : ℕ | IsTerm m ∧ IsTriprime m} := by
  sorry

end OMA.S_oeis_a046363
