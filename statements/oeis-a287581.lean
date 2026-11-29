import Mathlib

/-!
# OEIS A287581: largest squarefree odd primitive abundant number with n prime factors

Source: https://oeis.org/A287581
Credit: Sudharsan Rajendiran

A287581(n), `n >= 5`, is the largest squarefree odd primitive abundant number with `n` prime
factors. The entry gives the formula `a(n+1) = (a(n)/p(n)) * p'(n) * q(n)`, where `p(n) = gpf(a(n))`,
`p'(n) = nextprime(p(n)+1)`, `q(n) = precprime(1/(2/sigma[-1](a(n)/p(n)*p'(n)) - 1))` and
`sigma[-1](x) = sigma(x)/x`, conjectured to hold for all `n >= 5`. We state this recurrence.

Conventions: a primitive abundant number is an abundant number all of whose proper divisors are
deficient (for squarefree odd numbers this agrees with the variant asking that no proper divisor be
abundant, since a squarefree perfect number is even). The number of prime factors is
`m.primeFactors.card` (squarefree, so with or without multiplicity). `a n` is the supremum of the
(finite) set of such numbers. `nextprime(p+1)` (PARI) is the least prime `> p`, and `precprime(x)` is
the largest prime `<= x`, i.e. the largest prime `<= floor(x)`; the abundancy `sigma(x)/x` is taken
in `ℚ`. Starting from `a(5) = 442365 = 3*5*7*11*383` the recurrence reproduces all listed terms
`a(6), ..., a(9)` (checked numerically).
-/

namespace OMA.S_oeis_a287581

/-- Squarefree odd primitive abundant numbers: abundant, with every proper divisor deficient. -/
def IsSqfOddPrimAbundant (m : ℕ) : Prop :=
  Odd m ∧ Squarefree m ∧ m.Abundant ∧ ∀ d ∈ m.properDivisors, d.Deficient

/-- A287581(n): the largest squarefree odd primitive abundant number with `n` prime factors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {m : ℕ | IsSqfOddPrimAbundant m ∧ m.primeFactors.card = n}

/-- The greatest prime factor `gpf(m)`. -/
def gpf (m : ℕ) : ℕ := m.primeFactors.sup id

/-- `nextprime(p + 1)`: the least prime greater than `p`. -/
noncomputable def nextPrimeAfter (p : ℕ) : ℕ := sInf {r : ℕ | r.Prime ∧ p < r}

/-- The abundancy `sigma[-1](x) = sigma(x)/x`. -/
noncomputable def abundancy (x : ℕ) : ℚ := (ArithmeticFunction.sigma 1 x : ℚ) / x

/-- `precprime(x)` for a rational `x`: the largest prime at most `x`. -/
def precprime (x : ℚ) : ℕ := Nat.findGreatest Nat.Prime ⌊x⌋₊

/-- `q(n) = precprime(1/(2/sigma[-1](a(n)/p(n)*p'(n)) - 1))`. -/
noncomputable def q (n : ℕ) : ℕ :=
  precprime (1 / (2 / abundancy (a n / gpf (a n) * nextPrimeAfter (gpf (a n))) - 1))

theorem main :
    ∀ n : ℕ, 5 ≤ n →
      a (n + 1) = a n / gpf (a n) * nextPrimeAfter (gpf (a n)) * q n := by
  sorry

end OMA.S_oeis_a287581
