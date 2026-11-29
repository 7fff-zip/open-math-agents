import Mathlib

/-!
# OEIS A128605

Smallest positive integer `m` having exactly `n` middle divisors `d` with
`sqrt(m / 2) <= d < sqrt(2 * m)` (equivalently `m <= 2 * d^2` and `d^2 < 2 * m`).

Source: https://oeis.org/A128605

OEIS conjecture (Hartmut F. W. Hoft, Feb 06 2017):
> Conjecture: a(n) = k where p(k) and p(k-1) are the first pair of Dyck paths for the
> symmetric representation of sigma(k) and sigma(k-1), as described in A237593, having
> a gap of exactly n units on the diagonal, i.e., it is the sequence of record gaps in
> sequence A240542.
-/

namespace OMA.S_oeis_a128605

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- Gap on the main diagonal between the Dyck paths `p(j)` and `p(j - 1)` for `SRS(j)`
(equivalently the width of `SRS(j)` on the diagonal, OEIS A240542). -/
def srsDiagWidth (j : ℕ) : ℤ :=
  srsLegWidth j (srsRowLen j)

/-- Number of middle divisors of `m`, i.e. divisors `d | m` with `sqrt(m / 2) <= d < sqrt(2 * m)`
(equivalently `m <= 2 * d^2` and `d^2 < 2 * m`). -/
def numMiddleDivisors (m : ℕ) : ℕ :=
  (m.divisors.filter fun d => m ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * m).card

/-- OEIS A128605: smallest positive integer `m` with exactly `n` middle divisors. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ numMiddleDivisors m = n}

/-- Smallest positive integer `k` whose Dyck paths `p(k)` and `p(k - 1)` have a gap of
exactly `n` units on the main diagonal. -/
noncomputable def a_diag (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ srsDiagWidth k = (n : ℤ)}

/-- OEIS A128605 conjecture (Hartmut F. W. Hoft, Feb 06 2017): for every `n : ℕ`,
`a(n)` equals the smallest positive integer `k` whose Dyck paths `p(k)` and `p(k - 1)`
have diagonal gap `n`. -/
theorem main : ∀ n : ℕ, a n = a_diag n := by
  sorry

end OMA.S_oeis_a128605
