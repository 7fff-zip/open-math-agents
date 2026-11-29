import Mathlib

/-!
# OEIS A288164: earliest sequence with a(n) * a(n+2) having at least 5 distinct prime factors

Source: https://oeis.org/A288164
Credit: Sudharsan Rajendiran

A288164 (offset 1) is the lexicographically earliest sequence of distinct positive terms such
that, for any `n > 0`, `a(n) * a(n+2)` has at least 5 distinct prime factors. Rémy Sigrist
conjectured (Jun 2017) that `a(n) ~ n`; this is what we state.

Conventions: the sequence is built greedily, which gives the lexicographically earliest one here
(a valid continuation always exists, since there are infinitely many unused numbers with 5
distinct prime factors): `a(n)` is the least positive `m` not among `a(1), ..., a(n-1)` such that,
when `n ≥ 3`, `a(n-2) * m` has at least 5 distinct prime factors. The terms are stored in a list
`tab N = [a(1), ..., a(N)]` built by structural recursion, and `a n = (tab n).getD (n - 1) 0`.
The number of distinct prime factors is `Nat.primeFactors.card`, and `a(n) ~ n` is
`Asymptotics.IsEquivalent` along `Filter.atTop` in `ℝ`.
-/

namespace OMA.S_oeis_a288164

/-- The next term after the terms `l = [a(1), ..., a(N)]`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧
    (2 ≤ l.length → 5 ≤ (l.getD (l.length - 2) 0 * m).primeFactors.card)}

/-- `tab N = [a(1), ..., a(N)]`. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [next (tab N)]

/-- A288164(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (n : ℝ)) := by
  sorry

end OMA.S_oeis_a288164
