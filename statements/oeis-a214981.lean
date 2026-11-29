import Mathlib

/-!
# OEIS A214981: total number of terms in greedy Lucas-and-Fibonacci representations of 1..n

Source: https://oeis.org/A214981
Credit: Sudharsan Rajendiran

A214981(n) (offset 1) is the total number of terms in the greedy representations of 1, 2, ..., n
using the basis B of all Fibonacci and Lucas numbers (B = 1, 2, 3, 4, 5, 7, 8, 11, 13, 18, 21, ...);
it is the partial sum of A214973. A179180(n) is the total number of summands in the Zeckendorf
(Fibonacci) representations of 1, ..., n (partial sums of A007895). Clark Kimberling conjectured
(Oct 2012) that the limit of A179180(n)/A214981(n) exists and lies between 1.2 and 1.4.

Conventions: Lucas numbers are L(0) = 2, L(1) = 1, L(n+2) = L(n) + L(n+1). A positive integer b is in
the basis iff b = F(i) or b = L(i) for some i; it suffices to search i < b + 2 since F(i), L(i) are at
least i - 1. The greedy step subtracts the largest basis element at most m (always exists since
1 is in the basis); the count uses fuel m, enough since each step subtracts at least 1. The
Zeckendorf count is the length of Mathlib's `Nat.zeckendorf`. We read between as the closed interval
[6/5, 7/5].
-/

namespace OMA.S_oeis_a214981

/-- Lucas numbers: 2, 1, 3, 4, 7, 11, ... -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas n + lucas (n + 1)

/-- `b` is a positive Fibonacci or Lucas number. -/
def inBasis (b : ℕ) : Bool :=
  0 < b && (List.range (b + 2)).any (fun i => Nat.fib i == b || lucas i == b)

/-- Number of terms in the greedy representation of `m` over the Fibonacci-and-Lucas basis,
computed with `k` steps of fuel. -/
def greedyCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m =>
    if m = 0 then 0 else 1 + greedyCount k (m - Nat.findGreatest (fun b => inBasis b = true) m)

/-- A214973(n): number of terms in the greedy Fibonacci-and-Lucas representation of `n`. -/
def a214973 (n : ℕ) : ℕ := greedyCount n n

/-- A214981(n) = A214973(1) + ... + A214973(n). -/
def a214981 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, a214973 k

/-- A179180(n): total number of summands in the Zeckendorf representations of 1, ..., n. -/
def a179180 (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, (Nat.zeckendorf k).length

theorem main : ∃ c : ℝ, 6 / 5 ≤ c ∧ c ≤ 7 / 5 ∧
    Filter.Tendsto (fun n : ℕ => (a179180 n : ℝ) / (a214981 n : ℝ)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a214981
