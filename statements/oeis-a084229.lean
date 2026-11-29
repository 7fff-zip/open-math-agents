import Mathlib

/-!
# OEIS A084229: Values of n such that b(n) = 3

Source: https://oeis.org/A084229
Credit: Sudharsan Rajendiran

Let `b(1) = 1`, `b(2) = 2`, and for `n ≥ 3` let `b(n)` be the sum of the decimal digits of
`b(1) + ... + b(n-1)` (this is A084228). A084229 lists, in increasing order, the `n` with
`b(n) = 3`. The entry conjectures that `a(n)/n^3` is bounded; we state: there is a real `C` with
`a(n)/n^3 ≤ C` for all `n ≥ 1`.

Conventions: `st n = (b n, b 1 + ... + b n)` is defined by structural recursion, with `st 0 = (0, 0)`;
`a n = Nat.nth (fun k => b k = 3) (n - 1)` (offset 1).
-/

namespace OMA.S_oeis_a084229

/-- `st n = (b n, b 1 + ... + b n)` for the sequence A084228. -/
def st : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (2, 3)
  | n + 3 =>
    let s := (st (n + 2)).2
    let t := (Nat.digits 10 s).sum
    (t, s + t)

/-- A084228(n): `b 1 = 1`, `b 2 = 2`, `b n` = digit sum of `b 1 + ... + b (n-1)`. -/
def b (n : ℕ) : ℕ := (st n).1

/-- A084229(n): the `n`-th index `k` with `b k = 3` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => b k = 3) (n - 1)

theorem main : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (a n : ℝ) / (n : ℝ) ^ 3 ≤ C := by
  sorry

end OMA.S_oeis_a084229
