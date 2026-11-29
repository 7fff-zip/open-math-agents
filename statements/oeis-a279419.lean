import Mathlib

/-!
# OEIS A279419: terms of A284919 adjacent to a term of A277688

Source: https://oeis.org/A279419
Credit: Sudharsan Rajendiran

A284919 is the set of even integers E such that there is no prime p < E with E - p and E + p both
prime. A277688 is the set of odd numbers k such that there is no prime p < k/2 with k - 2p and
k + 2p both prime. A279419 lists the numbers k in A284919 such that k - 1 or k + 1 is in A277688.
The authors of the entry conjecture that the sequence is infinite; we state that the set of its
terms is infinite.

Conventions: all numbers are natural numbers (0 is the first term of A284919 and of A279419);
p < k/2 is written 2p < k, and k - 1 is only considered for k ≥ 1.
-/

namespace OMA.S_oeis_a279419

/-- Membership in A284919. -/
def InA284919 (e : ℕ) : Prop :=
  Even e ∧ ¬ ∃ p : ℕ, p < e ∧ p.Prime ∧ (e - p).Prime ∧ (e + p).Prime

/-- Membership in A277688. -/
def InA277688 (k : ℕ) : Prop :=
  Odd k ∧ ¬ ∃ p : ℕ, 2 * p < k ∧ p.Prime ∧ (k - 2 * p).Prime ∧ (k + 2 * p).Prime

theorem main :
    Set.Infinite {k : ℕ | InA284919 k ∧ ((1 ≤ k ∧ InA277688 (k - 1)) ∨ InA277688 (k + 1))} := by
  sorry

end OMA.S_oeis_a279419
