import Mathlib

/-!
# OEIS A002122: self-convolution of A002121

Source: https://oeis.org/A002122
Credit: Sudharsan Rajendiran

A002122(n) = Sum_{t=0..n} g(t) g(n-t), where `g = A002121` is defined by `g(0) = 1`, `g(1) = 0`,
`g(2) = -1` and, for `n ≥ 3`, `g(n) = -g(n-2) + Sum_{primes p with 3 ≤ p ≤ n} g(n-p)`. It arises
in studying the Goldbach conjecture. T. D. Noe observed (Dec 2006) that the last negative term
appears to be `a(485)`. We state: `a(485) < 0` and `a(n) ≥ 0` for every `n > 485`.

Conventions: `g` is computed by a list table `tab N` holding `g(0), ..., g(N+2)`; each new term
is appended using the recurrence on the already computed prefix.
-/

namespace OMA.S_oeis_a002122

/-- Table of the first terms of A002121: `tab N = [g(0), ..., g(N+2)]`. The appended term at
index `m = length` is `-g(m-2) + Sum_{primes 3 ≤ p ≤ m} g(m-p)`. -/
def tab : ℕ → List ℤ
  | 0 => [1, 0, -1]
  | N + 1 =>
    let l := tab N
    let m := l.length
    l ++ [-(l.getD (m - 2) 0) +
      ∑ p ∈ (Finset.range (m + 1)).filter (fun p => 3 ≤ p ∧ p.Prime), l.getD (m - p) 0]

/-- A002121(n). -/
def g (n : ℕ) : ℤ := (tab n).getD n 0

/-- A002122(n) = Sum_{t=0..n} g(t) g(n-t). -/
def a (n : ℕ) : ℤ := ∑ t ∈ Finset.range (n + 1), g t * g (n - t)

theorem main : a 485 < 0 ∧ ∀ n : ℕ, 485 < n → 0 ≤ a n := by
  sorry

end OMA.S_oeis_a002122
