import Mathlib

/-!
# OEIS A242085: smallest k, not divisible by 3, with (2k3^n - 1) * 2k3^n - 1 prime

Source: https://oeis.org/A242085
Credit: Sudharsan Rajendiran

A242085(n) (offset 1) is the smallest `k ≥ 1` not divisible by 3 such that
`(2k3^n - 1) * 2k3^n - 1` is prime. Pierre CAMI conjectured (2014) that the ratio `a(n)/n` is
always less than `10`, and that `(1/N) * Sum_{n=1..N} a(n)/n` tends to `1` as `N → ∞`.
We state both conjectures as a conjunction.

Conventions: `a n` is `sInf` of the set of admissible `k ≥ 1` (natural-number arithmetic; all
subtractions are of `1` from numbers `≥ 2`). `a(n)/n < 10` is written `a n < 10 * n` for
`n ≥ 1`; the averages are real numbers and the limit is `Filter.Tendsto` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a242085

/-- A242085(n): the smallest `k ≥ 1` with `3 ∤ k` such that `(2k3^n - 1) * 2k3^n - 1` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ¬ 3 ∣ k ∧ ((2 * k * 3 ^ n - 1) * (2 * k * 3 ^ n) - 1).Prime}

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n < 10 * n) ∧
      Filter.Tendsto
        (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (a n : ℝ) / n) / N)
        Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a242085
