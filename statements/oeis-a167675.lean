import Mathlib

/-!
# OEIS A167675: least prime p such that p - 2 has n divisors

Source: https://oeis.org/A167675
Credit: Sudharsan Rajendiran

A167675(n) (offset 1) is the least prime `p` such that `p - 2` has exactly `n` divisors, or 0 if no
such prime exists. A number `m` is orderly for `k` (A167408) if `k > tau(m)` and the set of
divisors of `m` is congruent to the set `{1, 2, ..., tau(m)}` modulo `k`. The entry conjectures
that for `n > 2`, `a(n)` is the smallest number that is orderly for `n - 1` values of `k`
(e.g. 11 is orderly exactly for `k = 3` and `k = 9`). We state this for every `n > 2` with
`a(n) ≠ 0` (when `a(n) = 0` there is no smallest such prime to compare with): `a(n)` is the least
positive integer `m` for which exactly `n - 1` values of `k` make `m` orderly.

Conventions: `tau m = m.divisors.card`; congruence of sets modulo `k` is equality of the finsets of
residues `x % k`; the number of values of `k` is `Set.ncard` (which is 0 for `m = 1, 2`, orderly for
infinitely many `k`, so these never qualify as `n - 1 ≥ 2`); `sInf ∅ = 0` gives the 0 convention.
-/

namespace OMA.S_oeis_a167675

/-- `m` is orderly for `k`: `k > tau(m)` and the divisors of `m` are congruent to the set
`{1, ..., tau(m)}` modulo `k`. -/
def Orderly (m k : ℕ) : Prop :=
  m.divisors.card < k ∧
    m.divisors.image (fun d => d % k) = (Finset.Icc 1 m.divisors.card).image (fun i => i % k)

/-- A167675(n): the least prime `p` such that `p - 2` has exactly `n` divisors, or 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ (p - 2).divisors.card = n}

theorem main :
    ∀ n : ℕ, 2 < n → a n ≠ 0 →
      IsLeast {m : ℕ | 1 ≤ m ∧ {k : ℕ | Orderly m k}.ncard = n - 1} (a n) := by
  sorry

end OMA.S_oeis_a167675
