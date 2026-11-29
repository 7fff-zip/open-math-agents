import Mathlib

/-!
# A276091: sums of distinct terms of A001563, and the zeros of A276339

Source: https://oeis.org/A276091
Credit: @joaonevess

A276091(n) = Sum_{k>=0} A030308(n,k)*A001563(k+1): the binary digits of `n` are read as digits
in the base A001563 = 1, 4, 18, 96, 600, ... (A001563(k) = k*k!). The entry says:

  “Conjectured also to give all numbers n for which A255411(n) = A276340(n)
   (thus zeros of A276339).”

How we read it: the set of values of A276091 is exactly the set of `m >= 0` with
A255411(m) = A276340(m). A276091 is strictly increasing, so “gives all numbers” means equality
of its set of values with that set (offset 0, `a(0) = 0`).

Definitions, each taken from the entry's own definition:
* A030308(n,k) is the binary digit of `n` at position `k` (least significant first): `n.testBit k`.
  A bit of `n` at a position `k >= n` is 0 (as `n < 2^n`), so summing over `k < n` is the full sum.
* A255411(n): “Shift factorial base representation of n one digit left (with 0 added to right),
  increment all nonzero digits by one, then convert back to decimal”. The factorial base digit of
  `n` at position `i >= 1` (weight `i!`) is `(n / i!) % (i+1)` (A007623). After the shift it has
  weight `(i+1)!`, and a nonzero digit `d` becomes `d+1`. Digits at positions `i > n` are 0.
* A276340(n): “Shift left the greedy A001563-base (A276326) representation of n”. The greedy
  representation takes the largest `k` with `A001563(k) <= n` (this is `leadPos n`), the digit
  `n / A001563(k)` at that position, and represents the rest `n % A001563(k)` the same way.
  Shifting left moves a digit from weight A001563(k) to weight A001563(k+1).

Data check (`#eval` in a scratch file): A255411(0..19) = 0, 4, 12, 16, 18, 22, 48, 52, 60, 64, 66,
70, 72, 76, 84, 88, 90, 94, 96, 100; A276340(0..19) = 0, 4, 8, 12, 18, 22, 26, 30, 36, 40, 44, 48,
54, 58, 62, 66, 72, 76, 96, 100; A276091(0..19) = 0, 1, 4, 5, 18, 19, 22, 23, 96, 97, 100, 101,
114, 115, 118, 119, 600, 601, 604, 605; all agree with the DATA lines of A255411, A276340 and
A276091. The `m < 130` with A255411(m) = A276340(m) are 0, 1, 4, 5, 18, 19, 22, 23, 96, 97, 100,
101, 114, 115, 118, 119, the terms of A276091 below 130.
-/

namespace OMA.S_oeis_a276091

open Nat

/-- A001563(k) = k * k!. -/
def A001563 (k : ℕ) : ℕ := k * k !

/-- A276091(n) = Sum_{k>=0} A030308(n,k) * A001563(k+1), where A030308(n,k) is the binary digit
of `n` at position `k`; bits at positions `k >= n` vanish. -/
def A276091 (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if n.testBit k then A001563 (k + 1) else 0

/-- A255411(n): the factorial base digit `d = (n / i!) % (i+1)` of `n` at weight `i!` moves to
weight `(i+1)!` and, when nonzero, becomes `d + 1`. -/
def A255411 (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n,
    if n / i ! % (i + 1) = 0 then 0 else (n / i ! % (i + 1) + 1) * (i + 1) !

/-- Position of the leading digit of the greedy A001563-base representation of `n`:
the largest `k` with `A001563 k ≤ n`. -/
def leadPos (n : ℕ) : ℕ := Nat.findGreatest (fun k => A001563 k ≤ n) n

/-- A276340(n): shift left the greedy A001563-base representation of `n`. The leading digit
`n / A001563 k` (with `k = leadPos n`) moves to weight A001563(k+1); the remainder
`n % A001563 k` is treated the same way. -/
def A276340 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    n / A001563 (leadPos n) * A001563 (leadPos n + 1) + A276340 (n % A001563 (leadPos n))
termination_by n
decreasing_by
  have hpos : 0 < A001563 (leadPos n) := by
    have h1 : 1 ≤ leadPos n :=
      Nat.le_findGreatest (Nat.one_le_iff_ne_zero.mpr h) (by simp [A001563]; omega)
    exact Nat.mul_pos h1 (Nat.factorial_pos _)
  have hle : A001563 (leadPos n) ≤ n := Nat.findGreatest_spec (P := fun k => A001563 k ≤ n)
    (m := 0) (Nat.zero_le _) (by simp [A001563])
  exact lt_of_lt_of_le (Nat.mod_lt _ hpos) hle

/-- The numbers `m` with A255411(m) = A276340(m) are exactly the terms of A276091. -/
theorem main : ∀ m : ℕ, A255411 m = A276340 m ↔ ∃ n : ℕ, A276091 n = m := by
  sorry

end OMA.S_oeis_a276091
