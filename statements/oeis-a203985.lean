import Mathlib

/-!
# OEIS A203985: earliest permutation of the primes whose absolute differences give the nonprimes

Source: https://oeis.org/A203985
Credit: Sudharsan Rajendiran

A203985 (offset 1) is the lexicographically earliest permutation of the primes such that the
successive absolute differences yield a permutation of all nonprime numbers. As explained by
M. F. Hasler (Jan 09 2012) and implemented in his PARI program, the definition is to be understood
greedily: the next term is the smallest prime not occurring earlier such that the successive
absolute differences (all rows of the triangle of iterated absolute differences) only yield 1 or
composite numbers, and none of these occurs twice (nor equals an earlier term).
It is only conjectured that this sequence is a permutation of the primes and that the successive
differences yield all composite integers (and 1).

Conventions: the state after n terms is the last diagonal of the difference triangle, as a list
`[a(n), |a(n) - a(n-1)|, ...]` (one entry per row), together with the finite set of all entries of
the triangle so far. Adding a candidate t produces the new diagonal `newDiag d t`: its first entry
is t and each next entry is the absolute difference of the previous new entry and the corresponding
old entry. Terms are distinct and the difference entries are distinct by construction, so the
conjecture is: the terms are exactly the primes and the difference entries (rows 1, 2, ...) are
exactly the positive nonprimes.
-/

namespace OMA.S_oeis_a203985

/-- The new last diagonal of the difference triangle when t is appended after diagonal d. -/
def newDiag : List ℕ → ℕ → List ℕ
  | [], t => [t]
  | x :: xs, t => t :: newDiag xs (Int.natAbs ((t : ℤ) - x))

/-- Candidate t is admissible after diagonal d with used entries `used`. -/
def Valid (d : List ℕ) (used : Finset ℕ) (t : ℕ) : Prop :=
  t.Prime ∧ (∀ x ∈ newDiag d t, x ∉ used) ∧ (newDiag d t).Nodup ∧
    ∀ x ∈ (newDiag d t).tail, ¬ x.Prime

/-- One greedy step: append the least admissible prime. -/
noncomputable def step (s : List ℕ × Finset ℕ) : List ℕ × Finset ℕ :=
  let t := sInf {t : ℕ | Valid s.1 s.2 t}
  (newDiag s.1 t, s.2 ∪ (newDiag s.1 t).toFinset)

/-- The state (last diagonal, all entries) after n terms. -/
noncomputable def st (n : ℕ) : List ℕ × Finset ℕ := step^[n] ([], ∅)

/-- A203985(n) for n ≥ 1: the first entry of the last diagonal after n terms. -/
noncomputable def a (n : ℕ) : ℕ := (st n).1.headD 0

theorem main :
    {p : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a n = p} = {p : ℕ | p.Prime} ∧
      {m : ℕ | ∃ n : ℕ, m ∈ (st n).1.tail} = {m : ℕ | 0 < m ∧ ¬ m.Prime} := by
  sorry

end OMA.S_oeis_a203985
