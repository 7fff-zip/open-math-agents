import Mathlib

/-!
# OEIS A236108: nonprimes whose proper divisors are partition numbers

Source: https://oeis.org/A236108
Credit: Sudharsan Rajendiran

A236108 lists the nonprimes `n` whose proper divisors are all partition numbers (terms of A000041).
Michel Marcus observed (Jan 25 2023) that the known terms are squares of terms of A049575 (primes
that are partition numbers) or products of two distinct terms of A049575, and David A. Corneth noted
(Jan 25 2023) that this conjecture holds for terms `<= 10^16`. We state the conjecture for all terms:
every term is `p * q` with `p, q` primes that are partition numbers (`p = q` gives the squares).

Conventions: terms are nonprime `n > 1` (as in the Maple program, which excludes `1`); the proper
divisors of `n` are `Nat.properDivisors n` (all positive divisors except `n`); a partition number is
a value `p(m) = Fintype.card (Nat.Partition m)` for some `m ≥ 0`.
-/

namespace OMA.S_oeis_a236108

/-- `d` is a partition number: `d = p(m)` for some `m`. -/
def IsPartNum (d : ℕ) : Prop := ∃ m : ℕ, Fintype.card (Nat.Partition m) = d

/-- `n` is a term of A236108: a nonprime `n > 1` all of whose proper divisors are partition
numbers. -/
def InSeq (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ d ∈ n.properDivisors, IsPartNum d

theorem main :
    ∀ n : ℕ, InSeq n →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ IsPartNum p ∧ IsPartNum q ∧ n = p * q := by
  sorry

end OMA.S_oeis_a236108
