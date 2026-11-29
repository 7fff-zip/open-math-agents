import Mathlib

/-!
# OEIS A002121: a(n) = -a(n-2) + sum of a(n-p) over primes 3 <= p <= n

Source: https://oeis.org/A002121
Credit: Sudharsan Rajendiran

A002121 is defined by `a(0) = 1`, `a(1) = 0`, `a(2) = -1` and, for `n ≥ 3`,
`a(n) = -a(n-2) + Sum_{primes p with 3 ≤ p ≤ n} a(n-p)`. It arises in studying the Goldbach
conjecture. T. D. Noe observed (Dec 2006) that the last negative term appears to be `a(303)`.
We state: `a(303) < 0` and `a(n) ≥ 0` for every `n > 303`.

Conventions: the sequence is computed by a list table `tab N` holding `a(0), ..., a(N+2)`;
each new term is appended using the recurrence on the already computed prefix.
-/

namespace OMA.S_oeis_a002121

/-- Table of the first terms: `tab N = [a(0), ..., a(N+2)]`. The appended term at index
`m = length` is `-a(m-2) + Sum_{primes 3 ≤ p ≤ m} a(m-p)`. -/
def tab : ℕ → List ℤ
  | 0 => [1, 0, -1]
  | N + 1 =>
    let l := tab N
    let m := l.length
    l ++ [-(l.getD (m - 2) 0) +
      ∑ p ∈ (Finset.range (m + 1)).filter (fun p => 3 ≤ p ∧ p.Prime), l.getD (m - p) 0]

/-- A002121(n). -/
def a (n : ℕ) : ℤ := (tab n).getD n 0

theorem main : a 303 < 0 ∧ ∀ n : ℕ, 303 < n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a002121
