import Mathlib

/-!
# OEIS A126699: lesser of twin simili-primes of order 2

Source: https://oeis.org/A126699
Credit: Sudharsan Rajendiran

The simili-primes of order 2 (A123929) are produced by a sieve: starting with `3`, each next term is
the second integer larger than the previous term that is not divisible by any earlier term
(the first such integer gives the primes). Two consecutive simili-primes `p < q` of order 2 are
twins if `q - p = 3`, and A126699 lists the lesser members `p`. It is conjectured that this sequence
is infinite.

Conventions: `sims n` is the list of the first `n + 1` simili-primes (matching the PARI program of
A123929); `s k` is A123929(k + 1), i.e. 0-indexed; the next term is `Nat.nth P 1` (the second
element) of the predicate `P m := last < m ∧ no term divides m`. The conjecture is that the set of
values `s k` with `s (k + 1) = s k + 3` is infinite.
-/

namespace OMA.S_oeis_a126699

/-- The next simili-prime of order 2 after the list `l`: the second integer larger than the last term
of `l` that is not divisible by any term of `l`. -/
noncomputable def nextSim (l : List ℕ) : ℕ :=
  Nat.nth (fun m => l.getLastD 0 < m ∧ ∀ x ∈ l, ¬ x ∣ m) 1

/-- The first `n + 1` simili-primes of order 2, in increasing order. -/
noncomputable def sims : ℕ → List ℕ
  | 0 => [3]
  | n + 1 => sims n ++ [nextSim (sims n)]

/-- A123929(k + 1): the simili-primes of order 2, 0-indexed. -/
noncomputable def s (k : ℕ) : ℕ := (sims k).getLastD 0

theorem main : Set.Infinite {p : ℕ | ∃ k : ℕ, s k = p ∧ s (k + 1) = s k + 3} := by
  sorry

end OMA.S_oeis_a126699
