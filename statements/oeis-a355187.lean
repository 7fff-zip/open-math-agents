import Mathlib

/-!
# OEIS A355187: Collatz trajectories with 2^4 as the greatest power of 2

Source: https://oeis.org/A355187
Credit: Sudharsan Rajendiran

A355187(n) (`n ≥ 1`) is the number of positive integers `m ≤ 10^n` whose Collatz trajectory
(A070165: from `m` until it first reaches 1) contains `2^4 = 16` as the greatest power of 2 within it.
Frank M Jackson conjectured (Jun 2022) that `lim_{n → ∞} a(n)/10^n = 15/16`; we state this limit.

Conventions: the Collatz map is `c(m) = m/2` for even `m` and `3m + 1` for odd `m`. Once a trajectory
reaches a power of 2 it halves down to 1, so the greatest power of 2 in the trajectory of `m` is the
first power of 2 it reaches; thus `m` is counted exactly when some iterate `c^[t] m` equals 16 and no
earlier iterate `c^[s] m` (`s < t`) is a power of 2 (for `m = 1` the trajectory is just `1`, which is
not counted).
-/

namespace OMA.S_oeis_a355187

/-- The Collatz map. -/
def c (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

/-- The Collatz trajectory of `m` contains 16 as its greatest power of 2: it reaches 16 before
reaching any other power of 2. -/
def Good (m : ℕ) : Prop :=
  ∃ t : ℕ, c^[t] m = 16 ∧ ∀ s < t, ∀ e : ℕ, c^[s] m ≠ 2 ^ e

/-- A355187(n): the number of `m` in `[1, 10^n]` whose trajectory has 16 as greatest power of 2. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {m : ℕ | 1 ≤ m ∧ m ≤ 10 ^ n ∧ Good m}

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds (15 / 16)) := by
  sorry

end OMA.S_oeis_a355187
