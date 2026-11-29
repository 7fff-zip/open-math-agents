import Mathlib

/-!
# OEIS A365619: least k with A366110(k) = n (zeros conjectured)

Source: https://oeis.org/A365619
Credit: Sudharsan Rajendiran

A366110(k) (`k ≥ 2`) is the difference between the largest and the smallest number whose proper
divisors sum to `k` (0 if there is no such number). A365619(n) (`n ≥ 1`) is the least `k` with
A366110(k) = n, or 0 if there is no such `k`. The entry says that the nonzero values are certain but
the zeros are conjectured (search up to 10^5). We state the conjecture for the zeros among the
listed data terms `n = 1..29`: A365619(n) = 0 for
`n = 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 29`,
i.e. for these `n` there is no `k ≥ 2` with A366110(k) = n.

Conventions: the sum of proper divisors of `m` is `∑ d ∈ m.properDivisors, d`. For `k ≥ 2` the set
of `m` with this sum equal to `k` is finite (a composite `m` has proper divisor sum greater than
`sqrt m`, a prime has sum 1, and `m ≤ 1` has sum 0), so `sSup` and `sInf` are its maximum and minimum;
when the set is empty both are 0 and the difference is 0, as in the definition.
-/

namespace OMA.S_oeis_a365619

/-- A366110(k) for `k ≥ 2`: max minus min of the numbers whose proper divisors sum to `k`
(0 if there is none). -/
noncomputable def a366110 (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∑ d ∈ m.properDivisors, d = k} - sInf {m : ℕ | ∑ d ∈ m.properDivisors, d = k}

open Classical in
/-- A365619(n): the least `k ≥ 2` with A366110(k) = n, or 0 if there is no such `k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if ∃ k : ℕ, 2 ≤ k ∧ a366110 k = n then sInf {k : ℕ | 2 ≤ k ∧ a366110 k = n} else 0

/-- Conjecture: the zeros among the first 29 terms of A365619 are correct. -/
theorem main : ∀ n ∈ ({1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 15, 20, 21, 22, 23, 24, 25, 26, 27, 29} :
    Finset ℕ), a n = 0 := by
  sorry

end OMA.S_oeis_a365619
