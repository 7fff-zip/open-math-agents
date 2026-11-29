import Mathlib

/-!
# OEIS A081829: Numbers k such that Q(k) > Q(k+1) for the Hofstadter Q-sequence

Source: https://oeis.org/A081829
Credit: Sudharsan Rajendiran

A081829 lists, in increasing order, the numbers `k ≥ 1` with `Q(k) > Q(k+1)`, where `Q` is the
Hofstadter Q-sequence A005185: `Q(1) = Q(2) = 1`, `Q(n) = Q(n - Q(n-1)) + Q(n - Q(n-2))` for `n > 2`.
The entry conjectures that `a(n)/n > 2` (for all `n ≥ 1`) and `a(n)/n → 2`. We state both, as a
conjunction.

Conventions: `Q` is computed by a table `qtab N` holding `Q(0), ..., Q(N+2)` (with a dummy
`Q(0) = 0`); `Q n = (qtab n).getD n 0`. It is not known that `Q` is well defined for all `n`; if an
index `n - Q(n-1)` were ever out of range, natural subtraction and `getD` give junk value `0`.
`a n = Nat.nth (fun k => 1 ≤ k ∧ Q (k+1) < Q k) (n - 1)` (offset 1).
-/

namespace OMA.S_oeis_a081829

/-- Table of the Hofstadter Q-sequence: `qtab N = [Q 0, Q 1, ..., Q (N+2)]`, with dummy `Q 0 = 0`. -/
def qtab : ℕ → List ℕ
  | 0 => [0, 1, 1]
  | N + 1 =>
    let t := qtab N
    let n := N + 3
    t ++ [t.getD (n - t.getD (n - 1) 0) 0 + t.getD (n - t.getD (n - 2) 0) 0]

/-- The Hofstadter Q-sequence A005185 (for `n ≥ 1`). -/
def Q (n : ℕ) : ℕ := (qtab n).getD n 0

/-- A081829(n): the `n`-th number `k ≥ 1` with `Q (k+1) < Q k` (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ Q (k + 1) < Q k) (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → 2 * n < a n) ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 2) := by
  sorry

end OMA.S_oeis_a081829
