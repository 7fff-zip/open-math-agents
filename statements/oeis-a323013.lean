import Mathlib

/-!
# A323013: Zorach-type additive triangle with Fibonacci first column

Source: https://oeis.org/A323013
Credit: @max-otc

Claim (conjecture): for k = 1, 2, 3 and n ≥ k, T(n,k) = F(i) - F(j) for some i, j, where F(i) is the smallest Fibonacci number strictly greater than T(n,k).
Conventions: rows n ≥ 1, columns 1 ≤ k ≤ n. T(n,k) = T(n,k-1) + T(n-1,k-1), and the first column is T(2m,1) = F(3m), T(2m+1,1) = F(3m+2). This closed form for the first column is taken from the OEIS comments and matches the listed data. The Lean definition `T` uses 0-based column index (T n 0 is column 1).
Not stated here: the other observed properties listed in the comments (closed forms for T(n,2), T(n,3)).
-/

namespace OMA.S_oeis_a323013

/-- First column: T(2m,1) = F(3m), T(2m+1,1) = F(3m+2). -/
def col (n : ℕ) : ℕ := if n % 2 = 0 then Nat.fib (3 * (n / 2)) else Nat.fib (3 * (n / 2) + 2)

/-- The triangle, with 1-based row n and 0-based column index k (column k+1). -/
def T : ℕ → ℕ → ℕ
  | n, 0 => col n
  | n, k + 1 => T n k + T (n - 1) k

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ 3 → k ≤ n →
    ∃ i j : ℕ, T n (k - 1) < Nat.fib i ∧
      (∀ i' : ℕ, T n (k - 1) < Nat.fib i' → Nat.fib i ≤ Nat.fib i') ∧
      T n (k - 1) + Nat.fib j = Nat.fib i := by
  sorry

end OMA.S_oeis_a323013
