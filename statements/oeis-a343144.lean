import Mathlib

/-!
# A343144: a(n) is the smallest number m with n divisors such that m + 1 has n + 1 divisors; or 0 if no such number exists.

Source: https://oeis.org/A343144
Credit: @joaonevess

Claim (comment of Jon E. Schoenfield, Apr 21 2021): «For each n (except where a(n) = 0), since m and
m+1 have n and n+1 divisors, respectively, and either n or n+1 is odd, it follows that either m or
m+1 is a square; i.e., each term is either a square or one less than a square.» and «For each prime
p, a(p) = q^(p-1) where q is the smallest prime such that q^(p-1) + 1 has p+1 divisors (or, if no
such prime q exists, a(p) = 0).»

Reading: offset 1. `tau m` is the number of divisors of m (A000005). `a n` is the least positive m
with `tau m = n` and `tau (m + 1) = n + 1`; when there is none, `sInf ∅ = 0` in ℕ, which is exactly
the entry's «or 0 if no such number exists». The statement is the conjunction of the two claims:
(1) every nonzero term a(n), n ≥ 1, is a square or one less than a square; (2) for every prime p,
if some prime q has `tau (q^(p-1) + 1) = p + 1` then a(p) = q₀^(p-1) for the least such prime q₀,
and otherwise a(p) = 0. The remaining sentences of the comment report computer searches and are
not part of this statement.

Data check: `tau` on 0..19 gives 0,1,2,2,3,2,4,2,4,3,4,2,6,2,4,4,5,2,6,2 (A000005 for n ≥ 1), and a
bounded search (m < 1000) for the same defining property gives a(1..8) = 1,3,9,15,–,63,729,195,
matching the DATA line 1,3,9,15,0,63,729,195 (a(5) = 0 is the entry's proved value).
-/

namespace OMA.S_oeis_a343144

/-- The number of divisors of `m` (A000005). -/
def tau (m : ℕ) : ℕ := m.divisors.card

/-- A343144: the least positive `m` with `tau m = n` and `tau (m + 1) = n + 1`, or `0` if no such
`m` exists (`sInf ∅ = 0` in ℕ). -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ tau m = n ∧ tau (m + 1) = n + 1}

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ 0 → IsSquare (a n) ∨ IsSquare (a n + 1)) ∧
    (∀ p : ℕ, p.Prime →
      ((∃ q : ℕ, q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1) →
          a p = (sInf {q : ℕ | q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1}) ^ (p - 1)) ∧
      ((¬ ∃ q : ℕ, q.Prime ∧ tau (q ^ (p - 1) + 1) = p + 1) → a p = 0)) := by
  sorry

end OMA.S_oeis_a343144
