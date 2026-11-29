import Mathlib

/-!
# OEIS A357992: least novel multiple of a prime of a(n-2) not dividing a(n-1)

Source: https://oeis.org/A357992
Credit: Sudharsan Rajendiran

A357992: a(1) = 1, a(2) = 2, a(3) = 3. Thereafter, if there are prime divisors p of a(n-2) which do
not divide a(n-1), a(n) is the least novel multiple of any such p. Otherwise a(n) is the least novel
multiple of the squarefree kernel of a(n-2). (Novel means: a positive integer not already a term.)
The entry (David James Sycamore, Oct 2022) states Conjecture 1: the sequence is a permutation of the
positive integers with primes in natural order. We state Conjecture 1 (every positive integer
occurs, the terms being distinct by construction, and primes appear in increasing order). Its
Conjecture 2 (primes are the slowest numbers to appear) is informal and not stated.

Conventions: indexed from 0, `a k = A357992(k + 1)`. For `n ≥ 0`, `a (n + 3)` is the least positive
`m` different from `a 0, ..., a (n + 2)` such that either some prime of `a (n + 1)` not dividing
`a (n + 2)` divides `m`, or there is no such prime and the squarefree kernel of `a (n + 1)` divides `m`.
`IsSeq` determines `a` uniquely by induction.
-/

namespace OMA.S_oeis_a357992

/-- The squarefree kernel (radical) of `x`. -/
def rad (x : ℕ) : ℕ := ∏ p ∈ x.primeFactors, p

/-- The primes dividing `x` but not `y`. -/
def newPrimes (x y : ℕ) : Finset ℕ := x.primeFactors.filter (fun p => ¬ p ∣ y)

/-- `m` is an admissible value for `a (n + 3)`, given the terms `a 0, ..., a (n + 2)`. -/
def Admissible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ k ≤ n + 2, a k ≠ m) ∧
    ((∃ p ∈ newPrimes (a (n + 1)) (a (n + 2)), p ∣ m) ∨
      (newPrimes (a (n + 1)) (a (n + 2)) = ∅ ∧ rad (a (n + 1)) ∣ m))

/-- `a` is A357992 indexed from 0. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧ ∀ n : ℕ, IsLeast {m : ℕ | Admissible a n m} (a (n + 3))

theorem main :
    ∀ a : ℕ → ℕ, IsSeq a →
      (∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m) ∧
      (∀ i j : ℕ, (a i).Prime → (a j).Prime → a i < a j → i < j) := by
  sorry

end OMA.S_oeis_a357992
