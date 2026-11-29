import Mathlib

/-!
# OEIS A339053: first occurrence of initial blocks of A339051 in A339052

Source: https://oeis.org/A339053
Credit: Sudharsan Rajendiran

A339053(n) (offset 1) is the least `k` such that the first `n`-block of A339051 occurs in A339052 beginning at
the `k`-th term (terms of A339052 counted from 1). Here A339051 and A339052 are the even and odd
bisections of the infinite Fibonacci word A096270. The entry (Clark Kimberling, Dec 2020) conjectures that the
sequence includes infinitely many distinct numbers. We state this conjecture (the further remark,
that this would imply every finite block of A339051 occurs infinitely often in A339052, is not stated).

Conventions: with `φ = Real.goldenRatio`, A339051(n) = floor((2n+1)φ) - floor(2nφ) - 1 and
A339052(n) = floor((2n+2)φ) - floor((2n+1)φ) - 1 (offset 0), as in the entries. The `k`-th term
(from 1) of A339052 is `v (k - 1)`; `a n` is the infimum of the admissible `k >= 1` (the junk value
0 occurs only if there is none). Distinct values are counted over `n >= 1`.
-/

namespace OMA.S_oeis_a339053

/-- A339051(n): even bisection of the Fibonacci word A096270. -/
noncomputable def u (n : ℕ) : ℤ :=
  ⌊((2 * n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ - ⌊((2 * n : ℕ) : ℝ) * Real.goldenRatio⌋ - 1

/-- A339052(n): odd bisection of the Fibonacci word A096270. -/
noncomputable def v (n : ℕ) : ℤ :=
  ⌊((2 * n + 2 : ℕ) : ℝ) * Real.goldenRatio⌋ - ⌊((2 * n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ - 1

/-- A339053(n): the least `k >= 1` such that the first `n` terms of A339051 occur in A339052
starting at its `k`-th term. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ ∀ i < n, u i = v (k - 1 + i)}

theorem main : Set.Infinite (a '' Set.Ici 1) := by
  sorry

end OMA.S_oeis_a339053
