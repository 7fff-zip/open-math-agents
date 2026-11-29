import Mathlib

/-!
# OEIS A291712: earliest sequence with distinct consecutive pairs and parity-alternating repeats

Source: https://oeis.org/A291712
Credit: Sudharsan Rajendiran

A291712 is the lexicographically earliest sequence of positive terms such that, for `m < n`,
`a(m) ≠ a(n)` or `a(m+1) ≠ a(n+1)`, and if `n` is the least `k > m` with `a(k) = a(m)` then `m`
and `n` have different parity. The entry conjectures that `(a(n), a(n+1))` uniquely runs over
all pairs of positive integers. We state: for all positive `x, y` there is exactly one `n ≥ 1`
with `a(n) = x` and `a(n+1) = y`.

Conventions: every admissible prefix can be extended (a fresh value is always allowed), so the
lexicographically earliest sequence is the greedy one. `tab N = [a(1), ..., a(N)]` and
`a n = (tab n).getD (n-1) 0`; list positions are 0-indexed, which does not change parities of
differences.
-/

namespace OMA.S_oeis_a291712

/-- `m` may be appended to the prefix `l`: positive, the new consecutive pair does not occur
earlier, and the previous occurrence of `m` (if any) has the other parity of position. -/
def Ok (l : List ℕ) (m : ℕ) : Prop :=
  1 ≤ m ∧
    (∀ i : ℕ, i + 1 < l.length → (l.getD i 0, l.getD (i + 1) 0) ≠ (l.getLastD 0, m)) ∧
    ∀ i : ℕ, i < l.length → l.getD i 0 = m →
      (∀ j : ℕ, i < j → j < l.length → l.getD j 0 ≠ m) → i % 2 ≠ l.length % 2

/-- `tab N = [a(1), ..., a(N)]`, built greedily. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [sInf {m : ℕ | Ok (tab N) m}]

/-- A291712(n), 1-indexed. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → ∃! n : ℕ, 1 ≤ n ∧ a n = x ∧ a (n + 1) = y := by
  sorry

end OMA.S_oeis_a291712
