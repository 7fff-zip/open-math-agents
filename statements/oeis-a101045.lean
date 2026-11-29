import Mathlib

/-!
# OEIS A101045: Record size primes in A101044

Source: https://oeis.org/A101045
Credit: Sudharsan Rajendiran

A101045 lists the record size primes in A101044, the primes in the order of their first appearance in
A020483 (A020483(m) is the least prime `p` such that `p + 2m` is also prime). Ya-Ping Lu conjectured
(Sep 24 2020) that `lim a(n) / n^2 = 1`.

Conventions: since a new record value of a sequence is always a first appearance, the records of
A101044 are exactly the record values of A020483 (as in the entry's program), which we use:
`p` is a record if `p = A020483(m)` for some `m` with `A020483(m') < p` for all `m' < m`. Here
A020483(m) is `sInf` of the admissible primes (offset 0, so A020483(0) = 2). Offset 1:
`a(n) = Nat.nth isRecord (n - 1)`.
-/

namespace OMA.S_oeis_a101045

/-- A020483(m): the least prime `p` such that `p + 2m` is also prime. -/
noncomputable def lp (m : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ (p + 2 * m).Prime}

/-- `p` is a record value of A020483. -/
def isRecord (p : ℕ) : Prop := ∃ m : ℕ, lp m = p ∧ ∀ m' < m, lp m' < p

/-- A101045(n): the `n`-th record value of A020483 (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth isRecord (n - 1)

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a101045
