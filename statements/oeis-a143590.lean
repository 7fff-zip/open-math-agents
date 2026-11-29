import Mathlib

/-!
# OEIS A143590: lengths of the rows of a Kolakoski fan

Source: https://oeis.org/A143590
Credit: Sudharsan Rajendiran

A143590(n) is the length of row `n` of the Kolakoski fan A143589 (offset 1), based on the
sequence `s = (1, 2, 1, 2, ...)` with initial row `w = (1)`: row 1 is `(1)`, and row `n` starts
with `s(n)` (1 for odd `n`, 2 for even `n`) and is obtained from row `n-1` by Kolakoski
substitution, each entry of row `n-1` giving the length (1 or 2) of the next run of row `n`, the
runs alternating between the symbols 1 and 2. The entry conjectures (following Benoit Cloitre's
conjecture at A111090) that `a(n) (2/3)^n` approaches a constant.

Conventions: rows are lists of naturals; `expand c L` writes runs of lengths given by `L`, the first
run using symbol `c` and the symbols alternating via `c ↦ 3 - c`. `row 0` is an unused placeholder.
The conjecture is stated as the existence of a real `c` with `a(n) (2/3)^n → c`.
-/

namespace OMA.S_oeis_a143590

/-- Kolakoski substitution: runs of lengths given by `L`, starting with symbol `c` and then
alternating between 1 and 2. -/
def expand : ℕ → List ℕ → List ℕ
  | _, [] => []
  | c, e :: t => List.replicate e c ++ expand (3 - c) t

/-- Row `n` of the Kolakoski fan A143589 (`n >= 1`). -/
def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => expand (if n % 2 = 0 then 2 else 1) (row (n + 1))

/-- A143590(n): the length of row `n`. -/
def a (n : ℕ) : ℕ := (row n).length

theorem main :
    ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (a n : ℝ) * (2 / 3 : ℝ) ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a143590
