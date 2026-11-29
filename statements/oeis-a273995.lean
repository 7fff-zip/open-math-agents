import Mathlib

/-!
# OEIS A273995: even numbers uniquely the difference of two twin-prime members

Source: https://oeis.org/A273995
Credit: Sudharsan Rajendiran

A273995 lists the even numbers with a unique representation as the difference of two primes, each
of which is a member of a pair of twin primes, and one of which is smaller than the even number
under consideration. The entry asks whether every even n > 2 can be so written (perhaps not
uniquely); T. S. Van Kortryk conjectures that there are, if any, only finitely many even integers
for which this is not true. We state this conjecture: the set of even n > 2 having no
representation n = p - q with p, q twin-prime members and q < n is finite.

Conventions: p is a member of a pair of twin primes iff p is prime and p + 2 or p - 2 is prime
(natural subtraction, which is harmless since p - 2 ≤ 1 for p ≤ 3). The larger prime of the
difference is written n + q.
-/

namespace OMA.S_oeis_a273995

/-- p is a member of a pair of twin primes. -/
def IsTwinMember (p : ℕ) : Prop := p.Prime ∧ ((p + 2).Prime ∨ (p - 2).Prime)

theorem main :
    {n : ℕ | Even n ∧ 2 < n ∧
      ¬ ∃ q : ℕ, q < n ∧ IsTwinMember q ∧ IsTwinMember (n + q)}.Finite := by
  sorry

end OMA.S_oeis_a273995
