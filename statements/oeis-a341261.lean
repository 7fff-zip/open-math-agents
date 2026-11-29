import Mathlib

/-!
# OEIS A341261: Numbers that occur twice in the Wythoff ceiling array

Source: https://oeis.org/A341261
Credit: Sudharsan Rajendiran

The Wythoff ceiling array (A341260) is `W*(n,k) = F(k+1) * ceil(n * phi) + (n - 1) * F(k)` for
`n, k ≥ 1`, where `F` is the Fibonacci sequence and `phi` the golden ratio. A341261 lists, in
increasing order, the numbers that occur exactly twice in this array: 10, 23, 26, 31, 44, ...
The entry conjectures that the difference sequence (13, 3, 5, 13, 13, 3, 5, ...) has only 4
distinct terms: 3, 5, 10, 13.

Conventions: `F k = Nat.fib k` (so `F 1 = F 2 = 1`); the number of occurrences of `m` counts
pairs `(n, k)` with `n, k ≥ 1`; since `W*(n,k) ≥ n` and `W*(n,k) ≥ k`, it suffices to count over
`[1, m] × [1, m]`. The sequence is indexed from `0` here (`a 0 = 10`, OEIS offset 1), which does not
affect the set of consecutive differences. The conjecture is stated as: the set of differences
`a (i + 1) - a i` is exactly `{3, 5, 10, 13}`.
-/

namespace OMA.S_oeis_a341261

/-- The Wythoff ceiling array `W*(n,k) = F(k+1) * ceil(n * phi) + (n - 1) * F(k)`. -/
noncomputable def W (n k : ℕ) : ℕ :=
  Nat.fib (k + 1) * ⌈(n : ℝ) * Real.goldenRatio⌉₊ + (n - 1) * Nat.fib k

/-- The number of pairs `(n, k)` with `n, k ≥ 1` and `W* n k = m`. -/
noncomputable def occ (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p => W p.1 p.2 = m)).card

/-- A341261, indexed from `0`: the `i`-th smallest number occurring exactly twice in the array. -/
noncomputable def a (i : ℕ) : ℕ :=
  Nat.nth (fun m => occ m = 2) i

theorem main : {d : ℕ | ∃ i, d = a (i + 1) - a i} = {3, 5, 10, 13} := by
  sorry

end OMA.S_oeis_a341261
