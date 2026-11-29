import Mathlib

/-!
# Least starting values for arithmetic-derivative orbits that reach zero

Source: https://oeis.org/A394885. For each largest prime exponent `e`,
take the least positive integer with that exponent whose iterated
arithmetic derivative reaches zero. At exponent zero this starts at 1.
-/

namespace OMA.S_oeis_a394885

def arithmeticDerivative (n : ℕ) : ℕ :=
  n.primeFactors.sum fun p => n.factorization p * (n / p)

def maxExponent (n : ℕ) : ℕ :=
  n.primeFactors.sup fun p => n.factorization p

def startsAtExponent (e : ℕ) : Set ℕ :=
  {n | 0 < n ∧ maxExponent n = e ∧ ∃ k : ℕ, (arithmeticDerivative^[k]) n = 0}

theorem main :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ e : ℕ, IsLeast (startsAtExponent e) (a e) := by
  sorry

end OMA.S_oeis_a394885
