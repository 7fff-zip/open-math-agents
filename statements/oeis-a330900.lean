import Mathlib

/-!
# OEIS A330900: number of terms of A066038 not exceeding 10^n

Source: https://oeis.org/A330900
Credit: Sudharsan Rajendiran

A066038 lists the numbers with at least two distinct prime factors whose (distinct) prime factors
sum to a prime. A330900(n) is the number of terms of A066038 that are at most `10^n`.
Luca and Moodley (2020) conjectured that `a(n) ~ exp(gamma) * A006880(n)`, where `gamma` is the
Euler-Mascheroni constant and `A006880(n) = pi(10^n)` is the number of primes up to `10^n`.

Conventions: the prime factors of `m` are `m.primeFactors` (distinct primes, as in the PARI program
of A066038); the asymptotic equivalence is `Asymptotics.IsEquivalent` along `n -> infinity`.
-/

namespace OMA.S_oeis_a330900

/-- Membership in A066038: at least two distinct prime factors, and their sum is prime. -/
abbrev IsA066038 (m : ℕ) : Prop :=
  2 ≤ m.primeFactors.card ∧ (∑ p ∈ m.primeFactors, p).Prime

/-- A330900(n): the number of terms of A066038 that do not exceed `10^n`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 (10 ^ n)).filter IsA066038).card

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.exp Real.eulerMascheroniConstant * (Nat.primeCounting (10 ^ n) : ℝ)) := by
  sorry

end OMA.S_oeis_a330900
