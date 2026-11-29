import Mathlib

/-!
# OEIS A143589: Kolakoski fan based on A000034 with initial row 1

Source: https://oeis.org/A143589
Credit: Sudharsan Rajendiran

The Kolakoski fan based on a sequence `s` of 1's and 2's with initial row `w` is the array whose
row 1 is `w` and whose row `n` starts with `s(n)` and is obtained by Kolakoski substitution from
row `n - 1`: each term of row `n - 1` is the length of the next run of row `n`, and the run values
alternate, starting with `s(n)`. A143589 is this fan for `s = A000034 = 1, 2, 1, 2, ...` and
`w = (1)`, read by rows. The entry (Clark Kimberling, Aug 25 2008), following Benoit Cloitre's
conjecture at A111090, conjectures that if `L(n)` is the number of terms in row `n` (A143590),
then `L(n) * (2/3)^n` approaches a constant.

Conventions: `s n = 1` for odd `n` and `2` for even `n` (1-based); rows are lists, row `0` is a
dummy empty list; all rows are finite here. Approaching a constant is stated as the existence of a
real `c` with `L(n) * (2/3)^n → c` (the constant is not required to be nonzero, as in the source).
-/

namespace OMA.S_oeis_a143589

/-- A000034 (1-based): 1, 2, 1, 2, ... -/
def s (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 2

/-- Kolakoski substitution: the entries of `l` are the run lengths, run values alternate between
`t` and `3 - t`, starting with `t`. -/
def expand (t : ℕ) (l : List ℕ) : List ℕ :=
  (List.range l.length).flatMap fun i => List.replicate (l.getD i 0) (if i % 2 = 0 then t else 3 - t)

/-- Row `n` of the Kolakoski fan based on A000034 with initial row `1`. -/
def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => expand (s (n + 2)) (row (n + 1))

/-- A143590(n): the number of terms in row `n`. -/
def L (n : ℕ) : ℕ := (row n).length

theorem main :
    ∃ c : ℝ, Filter.Tendsto (fun n : ℕ => (L n : ℝ) * (2 / 3 : ℝ) ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a143589
