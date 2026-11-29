import Mathlib

/-!
# OEIS A158232: numbers N such that 13N and N13 are both prime

Source: https://oeis.org/A158232
Credit: Sudharsan Rajendiran

A158232 lists the natural numbers `N` such that both the decimal concatenations `13N` (13 prefixed)
and `N13` (13 appended) are prime. The entry conjectures that the sequence is infinite, and also
that infinitely many primes are terms of the sequence. We state both conjectures as a conjunction.

Conventions: for `N >= 1` with `d` decimal digits, `13N = 13 * 10^d + N` and `N13 = 100 N + 13`;
`d` is `(Nat.digits 10 N).length`. Terms are taken `N >= 1`, matching the data (first term 1).
-/

namespace OMA.S_oeis_a158232

/-- `N` is a term of A158232: `13N` and `N13` are both prime. -/
def IsTerm (N : ℕ) : Prop :=
  1 ≤ N ∧ (13 * 10 ^ (Nat.digits 10 N).length + N).Prime ∧ (100 * N + 13).Prime

theorem main :
    Set.Infinite {N : ℕ | IsTerm N} ∧ Set.Infinite {N : ℕ | IsTerm N ∧ N.Prime} := by
  sorry

end OMA.S_oeis_a158232
