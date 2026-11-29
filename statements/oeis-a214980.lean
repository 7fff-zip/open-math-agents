import Mathlib

/-!
# OEIS A214980: Positions of zeros in A214979 (Zeckendorf minus Lucas term counts)

Source: https://oeis.org/A214980
Credit: Sudharsan Rajendiran

Let `U(n)` and `V(n)` be the number of terms in the Lucas representations and Zeckendorf (Fibonacci)
representations, respectively, of all the numbers `1, 2, ..., n`. A214980 is the sequence of zeros
of `A214979(n) = V(n) - U(n)`. It is conjectured at A214979 (Clark Kimberling) that A214980 is
infinite. We state: the set of `n ≥ 1` with `V(n) = U(n)` is infinite.

Conventions: Lucas numbers are `L(0) = 2, L(1) = 1, L(k+2) = L(k+1) + L(k)`; the Lucas
representation is the greedy one (repeatedly subtract the largest Lucas number not exceeding the
remainder), as in the examples of A214977 (e.g. `6 = 4 + 2`). The number of terms of the
Zeckendorf representation is `(Nat.zeckendorf m).length`. The greedy step uses fuel `m`, which
suffices since each step decreases the remainder. The definitions reproduce the listed data of
A214977, A179180 and A214980 (checked numerically).
-/

namespace OMA.S_oeis_a214980

/-- The Lucas numbers `2, 1, 3, 4, 7, 11, ...`. -/
def luc : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => luc (k + 1) + luc k

/-- The largest Lucas number not exceeding `m` (every Lucas number `luc k` satisfies `k ≤ luc k`). -/
def largestLucas (m : ℕ) : ℕ := Nat.findGreatest (fun x => ∃ k ≤ x, luc k = x) m

/-- The number of terms of the greedy Lucas representation of `m`, with fuel `f`. -/
def lucasTerms : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, m => if m = 0 then 0 else 1 + lucasTerms f (m - largestLucas m)

/-- `U(n)`: the total number of terms in the Lucas representations of `1, ..., n`. -/
def U (n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 n, lucasTerms m m

/-- `V(n)`: the total number of terms in the Zeckendorf representations of `1, ..., n`. -/
def V (n : ℕ) : ℕ := ∑ m ∈ Finset.Icc 1 n, (Nat.zeckendorf m).length

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ V n = U n} := by
  sorry

end OMA.S_oeis_a214980
