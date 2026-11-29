import Mathlib

/-!
# OEIS A287519: a(n)/n -> m = 1.20..., and -1 < m - a(n)/n < 1

Source: https://oeis.org/A287519 (OEIS Foundation, CC BY-SA 4.0).
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

Entry (Clark Kimberling, Jun 17 2017), offset 1: Positions of 0 in A287457; complement of A287186.
Conjecture: a(n)/n -> 1.20..., and if m denotes this number, then -1 < m - a(n)/n < 1 for n >= 1.
Data: 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, ...
A287457 (Clark Kimberling, Jun 17 2017): 1-limiting word of the mapping 00->1000, 10->000,
starting with 00. Data: 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, ...

Formalization notes:
* `replace`, `stage`, `Occurs`, `position` and `ratio` are copied verbatim from the merged
  formalization of the companion entry A287186 (statements/oeis-a287186.lean, the positions of 1 in
  the same word). Letters are booleans, with `true` for 1. `replace` is one left-to-right,
  nonoverlapping pass of the rules 00 -> 1000 and 10 -> 000, copying any other letter.
* The 1-limiting word is the limit of the odd iterates of 00 (`stage true k` is iterate 2k + 1).
  `Occurs true false n p` says that some odd iterate has its n-th 0 at position p, counting from 1.
  `position true false n` is that position, which is a(n), and `ratio true false n = a(n)/n`.
* The entry gives the limit only as 1.20..., so `main` asks for a real number m with
  1.20 <= m < 1.21, the numbers whose decimal expansion starts 1.20, such that a(n)/n tends to m as
  a limit of real numbers and -1 < m - a(n)/n < 1 for every n >= 1. This is the conjunction of both
  parts of the conjecture.
-/

namespace OMA.S_oeis_a287519

/-- One left-to-right, nonoverlapping application of Kimberling's binary replacement. -/
def replace : List Bool → List Bool
  | false :: false :: xs => [true,false,false,false] ++ replace xs
  | true :: false :: xs => [false,false,false] ++ replace xs
  | a :: true :: xs => a :: replace (true :: xs)
  | [a] => [a]
  | [] => []

/-- Odd iterates start at the first iterate of 00, even iterates at its second iterate. -/
def stage (odd : Bool) (k : ℕ) : List Bool :=
  replace^[2*k + (if odd then 1 else 2)] [false,false]

/-- The n-th occurrence is in position p, counting from one, in a finite prefix of the limit. -/
def Occurs (odd bit : Bool) (n p : ℕ) : Prop := ∃ k, ∃ u v : List Bool,
  stage odd k = u ++ bit :: v ∧ n = u.count bit + 1 ∧ p = u.length + 1

noncomputable def position (odd bit : Bool) (n : ℕ) : ℕ := sInf {p | Occurs odd bit n p}

noncomputable def ratio (odd bit : Bool) (n : ℕ) : ℝ := (position odd bit n : ℝ)/n

/-- Kimberling's conjecture for the 0s of the 1-limiting word: a(n)/n tends to a number
m = 1.20..., and -1 < m - a(n)/n < 1 for n >= 1. -/
theorem main : ∃ m : ℝ, (1.20 ≤ m ∧ m < 1.21) ∧
    Filter.Tendsto (ratio true false) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - ratio true false n ∧ m - ratio true false n < 1 := by
  sorry

end OMA.S_oeis_a287519
