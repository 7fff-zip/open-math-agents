import Mathlib

/-!
# OEIS A288552: a(n)/n -> m = 2.34..., and -1 < m - a(n)/n < 2

Source: https://oeis.org/A288552 (OEIS Foundation, CC BY-SA 4.0).
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

Entry (Clark Kimberling, Jun 14 2017), offset 1: Positions of 0 in A288551; complement of A288553.
Conjecture: a(n)/n -> 2.34..., and if m denotes this number, then -1 < m - a(n)/n < 2 for n >= 1.
Data: 1, 2, 5, 6, 9, 10, 13, 16, 17, 20, 23, 24, ...
A288551 (Clark Kimberling, Jun 14 2017): 0-limiting word of the mapping 00->0101, 1->011, starting
with 00. Data: 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, ...

Formalization notes:
* `replace`, `stage`, `Occurs`, `position` and `ratio` are copied verbatim from the merged
  formalization statements/oeis-a288553.lean, which covers the 0- and 1-limiting words of the same
  mapping. Letters are booleans, with `true` for 1. `replace` is one left-to-right, nonoverlapping
  pass of the rules 00 -> 0101 and 1 -> 011, copying any other letter.
* The 0-limiting word is the limit of the even iterates of 00 (`stage false k` is iterate
  2k). `Occurs false false n p` says that such an iterate has its n-th 0 at position p,
  counting from 1. `position false false n` is that position, which is a(n), and
  `ratio false false n = a(n)/n`.
* The entry gives the limit only as 2.34..., so `main` asks for a real number m with
  2.34 <= m < 2.35, the numbers whose decimal expansion starts 2.34, such that a(n)/n tends
  to m as a limit of real numbers and -1 < m - a(n)/n < 2 for every n >= 1. This is the
  conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a288552

/-- One left-to-right, nonoverlapping application of Kimberling's binary replacement. -/
def replace : List Bool → List Bool
  | false :: false :: xs => [false,true,false,true] ++ replace xs
  | true :: xs => [false,true,true] ++ replace xs
  | false :: true :: xs => false :: replace (true :: xs)
  | [false] => [false]
  | [] => []

/-- The even and odd subsequences of actual replacements of the seed 00. -/
def stage (odd : Bool) (k : ℕ) : List Bool :=
  replace^[2*k + (if odd then 1 else 0)] [false,false]

/-- The n-th occurrence is in position p, counting from one, in a finite prefix of the limit. -/
def Occurs (odd bit : Bool) (n p : ℕ) : Prop := ∃ k, ∃ u v : List Bool,
  stage odd k = u ++ bit :: v ∧ n = u.count bit + 1 ∧ p = u.length + 1

noncomputable def position (odd bit : Bool) (n : ℕ) : ℕ := sInf {p | Occurs odd bit n p}

noncomputable def ratio (odd bit : Bool) (n : ℕ) : ℝ := (position odd bit n : ℝ)/n

/-- Kimberling's conjecture for the 0s of the 0-limiting word: a(n)/n tends to a number
m = 2.34..., and -1 < m - a(n)/n < 2 for n >= 1. -/
theorem main : ∃ m : ℝ, (2.34 ≤ m ∧ m < 2.35) ∧
    Filter.Tendsto (ratio false false) Filter.atTop (nhds m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < m - ratio false false n ∧ m - ratio false false n < 2 := by
  sorry

end OMA.S_oeis_a288552
