import Mathlib

/-!
# OEIS A211204: greedy primes avoiding a full residue system modulo every odd prime

Source: https://oeis.org/A211204
Credit: Sudharsan Rajendiran

A211204 is defined by `a(1) = 2` and, for `n > 1`, `a(n)` is the smallest prime `> a(n-1)` such
that the set `{a(1), ..., a(n)}` lacks at least one residue modulo every odd prime `≤ a(n)`.
The entry conjectures that the sequence contains infinitely many twins with
`a(n) - a(n-1) = 6`.

Conventions: `tab N = [a(1), ..., a(N+1)]` is built greedily; the set lacks a residue modulo `r`
means `∃ c < r, ∀ x ∈ set, x % r ≠ c`. The sequence is 1-indexed: `a n = (tab (n-1)).getD (n-1) 0`.
-/

namespace OMA.S_oeis_a211204

/-- The prime `p` is admissible after the list `l`: it exceeds the last term and the set
`l ∪ {p}` lacks a residue modulo every odd prime `r ≤ p`. -/
def Adm (l : List ℕ) (p : ℕ) : Prop :=
  p.Prime ∧ l.getLastD 0 < p ∧
    ∀ r : ℕ, r.Prime → r ≠ 2 → r ≤ p → ∃ c < r, ∀ x ∈ p :: l, x % r ≠ c

/-- `tab N = [a(1), ..., a(N+1)]`. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [2]
  | N + 1 => tab N ++ [sInf {p : ℕ | Adm (tab N) p}]

/-- A211204(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab (n - 1)).getD (n - 1) 0

theorem main : Set.Infinite {n : ℕ | 2 ≤ n ∧ a n = a (n - 1) + 6} := by
  sorry

end OMA.S_oeis_a211204
