import Mathlib

/-!
# OEIS A353657: difference of the Fibonacci-Lucas and Lucas-Fibonacci representation lengths

Source: https://oeis.org/A353657
Credit: Sudharsan Rajendiran

A353657(n) = A353655(n) - A353656(n), where A353655(n) is the number of terms in the
Fibonacci-Lucas representation of `n` (greedy: take the greatest Fibonacci number `F(k)`, `k >= 2`,
that is `<= n`, then the greatest Lucas number `L(k)`, `k >= 1`, that is `<=` the remainder, and so on,
alternating) and A353656(n) is the number of terms in the Lucas-Fibonacci representation (the same
greedy procedure starting with a Lucas number). The entry conjectures that `a(n) = 0` for infinitely
many `n` and that `(a(n))` is unbounded below and above.

Conventions: offset 1. Lucas numbers are `L(k) = F(k-1) + F(k+1)` for `k >= 1` (so `1, 3, 4, 7, 11, ...`;
`L(0) = 2` is not used). The greedy representation is computed with fuel `n`, which suffices since every
step subtracts at least `1` from a positive remainder.
-/

namespace OMA.S_oeis_a353657

/-- The Lucas number `L(k) = F(k-1) + F(k+1)` (valid for `k >= 1`). -/
def lucas (k : ℕ) : ℕ := Nat.fib (k - 1) + Nat.fib (k + 1)

/-- The greatest Fibonacci number `F(k)` with `k >= 2` that is `<= n` (for `n >= 1`). -/
def gFib (n : ℕ) : ℕ := ((Finset.range (n + 2)).filter (fun k => 2 ≤ k ∧ Nat.fib k ≤ n)).sup Nat.fib

/-- The greatest Lucas number `L(k)` with `k >= 1` that is `<= n` (for `n >= 1`). -/
def gLucas (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (fun k => 1 ≤ k ∧ lucas k ≤ n)).sup lucas

/-- Number of terms of the alternating greedy representation of `n`, starting with a Fibonacci number
if `b = true` and with a Lucas number if `b = false`, with fuel `f`. -/
def cnt : ℕ → Bool → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, b, n => if n = 0 then 0 else 1 + cnt f (!b) (n - if b then gFib n else gLucas n)

/-- A353657(n) = A353655(n) - A353656(n). -/
def a (n : ℕ) : ℤ := (cnt n true n : ℤ) - (cnt n false n : ℤ)

theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 0} ∧
      (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < a n) ∧ (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ a n < M) := by
  sorry

end OMA.S_oeis_a353657
