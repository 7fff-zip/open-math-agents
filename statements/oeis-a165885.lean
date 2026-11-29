import Mathlib

/-!
# OEIS A165885: minimum sum of a set covering 1..n by sums of 1 or 2 elements

Source: https://oeis.org/A165885
Credit: Sudharsan Rajendiran

A165885(n) (offset 0) is the minimum sum of a set of positive integers such that every positive
integer `<= n` is the sum of 1 or 2 elements of the set (the 2 elements may coincide: `a(8) = 8` via
`{1, 3, 4}` with `2 = 1 + 1`, `8 = 4 + 4`). By considering the sets `{1, 2, ..., r, 2r, 3r, ...,
(s-1)r}` it is conjectured that `a(n) ~ 3/4 * 2^(1/3) * n^(4/3)`.

Conventions: sets are `Finset ℕ` of positive numbers; `a n` is the `sInf` of the achievable sums
(the set `{1, ..., n}` always works). The asymptotic is `Asymptotics.IsEquivalent` over `ℝ` with real
powers `2^(1/3)` and `n^(4/3)`.
-/

namespace OMA.S_oeis_a165885

/-- A165885(n): the least sum of a finite set of positive integers such that each `m` in `1..n` is an
element or the sum of two (not necessarily distinct) elements. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {s : ℕ | ∃ S : Finset ℕ, (∀ x ∈ S, 0 < x) ∧
    (∀ m ∈ Finset.Icc 1 n, m ∈ S ∨ ∃ x ∈ S, ∃ y ∈ S, x + y = m) ∧ S.sum id = s}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 3 / 4 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((4 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a165885
