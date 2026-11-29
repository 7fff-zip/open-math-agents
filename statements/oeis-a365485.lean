import Mathlib

/-!
# OEIS A365485: a(n) = A365399(10^n)

Source: https://oeis.org/A365485
Credit: Sudharsan Rajendiran

A365485(n) (offset 0) is `A365399(10^n)`, where `A365399(m)` is the length of the longest
subsequence of `1, ..., m` on which the number-of-divisors function `tau` is nondecreasing.
The entry conjectures that `a(n)/10^n` converges to a nonzero value. We state: there is a real
`c ≠ 0` with `a(n)/10^n -> c`.

Conventions: a subsequence of `1, ..., m` is a subset `S` of `{1, ..., m}` (listed increasingly);
`tau` is nondecreasing on it when `i <= j` in `S` implies `tau i <= tau j`; `A365399(m)` is the
largest cardinality of such `S` (the definitions reproduce the listed data, checked numerically).
-/

namespace OMA.S_oeis_a365485

/-- A365399(m): the length of the longest subsequence of `1, ..., m` on which `tau` is
nondecreasing. -/
def longest (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).powerset.filter fun S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≤ j → i.divisors.card ≤ j.divisors.card).sup Finset.card

/-- A365485(n) = A365399(10^n). -/
def a (n : ℕ) : ℕ := longest (10 ^ n)

theorem main :
    ∃ c : ℝ, c ≠ 0 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / 10 ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a365485
