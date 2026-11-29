import Mathlib

/-!
# OEIS A366724: first index where A366574 takes the value n

Source: https://oeis.org/A366724
Credit: Sudharsan Rajendiran

A366724(n) is the first index `k` with `A366574(k) = n`, where A366574 is defined by `a(1) = 1` and,
for `n > 1`, `a(n)` is the maximum positive `k` such that the terms `a(t), a(t-m), ..., a(t-(k-1)m)`
(for some `0 < t < n` and `m ≥ 1`) are all equal. The OEIS entry conjectures that for `n > 1`,
`A366724(n) = (n-1)(n^3 + 3n^2 - 10n + 72)/24`; we state it with the denominator multiplied across,
over `ℤ`.

Conventions: the defining condition is read as in the data of A366574: `a(n)` is the length of the
longest arithmetic progression of indices `t - i*m` (`0 ≤ i < k`, `m ≥ 1`) in `1..n-1` on which the
sequence takes the value `a(n-1)` (this reproduces all listed terms of A366574 and the first terms
of A366724). `seqList n` is the list `[a(1), ..., a(n)]` (0-indexed internally), and `a 0 = 0` is a
dummy value excluded by the condition `1 ≤ k` in `firstIdx`.
-/

namespace OMA.S_oeis_a366724

/-- The next term after the list `L = [a(1), ..., a(n-1)]`: the maximal length of an arithmetic
progression of positions in `L` (with positive difference) on which `L` equals its last entry. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sSup {k : ℕ | ∃ t m : ℕ, 1 ≤ m ∧ ∀ i < k,
    i * m ≤ t ∧ t < L.length ∧ L.getD (t - i * m) 0 = L.getLastD 0}

/-- `seqList n = [a(1), ..., a(n)]` for A366574. -/
noncomputable def seqList : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => seqList (n + 1) ++ [next (seqList (n + 1))]

/-- A366574(n) for `n ≥ 1` (with the dummy value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ :=
  (seqList n).getLastD 0

/-- A366724(n): the first index `k ≥ 1` with `A366574(k) = n`. -/
noncomputable def firstIdx (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ a k = n}

/-- Conjecture: for `n > 1`, `24 * A366724(n) = (n-1)(n^3 + 3n^2 - 10n + 72)`. -/
theorem main :
    ∀ n : ℕ, 1 < n →
      (24 : ℤ) * firstIdx n = ((n : ℤ) - 1) * ((n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 - 10 * n + 72) := by
  sorry

end OMA.S_oeis_a366724
