import Mathlib

/-!
# OEIS A109904: iterated greatest primes of the form k(a(n) - k) + 1

Source: https://oeis.org/A109904
Credit: Sudharsan Rajendiran

A109904 (offset 1): `a(1) = 5`, and `a(n+1)` is the greatest prime of the form `k(a(n) - k) + 1` with
`1 <= k <= floor(a(n)/2)`. Since `k = 1` gives `a(n)` itself, the sequence terminates exactly when no
`k >= 2` gives a prime. It is conjectured that at least one `k >= 2` gives a prime at every step, so
that the sequence is infinite.

Conventions: the entry writes `2 <= k < floor(a(n)/2)`, but read literally this range is empty for
`a(1) = 5` while `k = 2 = floor(5/2)` gives `a(2) = 7`; we state the reading matching the claim that the
sequence is infinite, namely `2 <= k <= floor(a(n)/2)`. `next m` is the maximum over the prime values
(`0` if there are none, which cannot happen for prime `m >= 2`); `b` is the 0-indexed iteration and
`a n = b (n - 1)`.
-/

namespace OMA.S_oeis_a109904

/-- The greatest prime of the form `k(m - k) + 1` with `1 <= k <= m/2`. -/
def next (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (m / 2)).filter (fun k => (k * (m - k) + 1).Prime)).sup (fun k => k * (m - k) + 1)

/-- The sequence indexed from `0`: `b 0 = 5`, `b (n+1) = next (b n)`. -/
def b : ℕ → ℕ
  | 0 => 5
  | n + 1 => next (b n)

/-- A109904(n) for `n >= 1`. -/
def a (n : ℕ) : ℕ := b (n - 1)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 2 ≤ k ∧ k ≤ a n / 2 ∧ (k * (a n - k) + 1).Prime := by
  sorry

end OMA.S_oeis_a109904
