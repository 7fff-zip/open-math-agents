import Mathlib

/-!
# OEIS A289176: positions of 1 in A289174

Source: https://oeis.org/A289176
Credit: Sudharsan Rajendiran

A289174 is the fixed point of the mapping 00->0010, 01->100, 10->011, starting with 00, and A289176
lists the positions of 1 in it. Clark Kimberling conjectured (Jun 2017): a(n)/n -> 1.8..., and if m
denotes this number, then -2 < m - a(n)/n < 1 for n >= 1.

Conventions: one application of the mapping scans the word from left to right, replacing each
block 00, 01, 10 that starts at the current position and moving past it; any other letter (a 1
followed by 1, or a final single letter) is kept unchanged (this is the semantics of the
StringReplace program in the entry). The iterates are w(k), with w(0) = 00. The fixed point is the
infinite word x (0-indexed) such that every letter x(i) is eventually the i-th letter of w(k); it is
unique if it exists, and we assert its existence. a(n) is the 1-indexed position of the n-th 1 in x.
The value 1.8... is read as: m lies in [1.8, 1.9).
-/

namespace OMA.S_oeis_a289176

/-- One application of the mapping 00->0010, 01->100, 10->011. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: t => [0, 0, 1, 0] ++ step t
  | 0 :: 1 :: t => [1, 0, 0] ++ step t
  | 1 :: 0 :: t => [0, 1, 1] ++ step t
  | x :: t => x :: step t
  | [] => []

/-- The k-th iterate of the mapping, starting with 00. -/
def w (k : ℕ) : List ℕ := step^[k] [0, 0]

/-- `x` is the fixed point: each letter is eventually stable in the iterates. -/
def IsFixedPoint (x : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, ∀ᶠ k in Filter.atTop, (w k)[i]? = some (x i)

/-- The n-th term of A289176: the 1-indexed position of the n-th 1 in `x`. -/
noncomputable def a (x : ℕ → ℕ) (n : ℕ) : ℕ := Nat.nth (fun i => x i = 1) (n - 1) + 1

theorem main : ∃ x : ℕ → ℕ, IsFixedPoint x ∧ ∃ m : ℝ, (18 : ℝ) / 10 ≤ m ∧ m < (19 : ℝ) / 10 ∧
    Filter.Tendsto (fun n : ℕ => (a x n : ℝ) / n) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < m - (a x n : ℝ) / n ∧ m - (a x n : ℝ) / n < 1 := by
  sorry

end OMA.S_oeis_a289176
