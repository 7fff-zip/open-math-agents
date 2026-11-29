import Mathlib

/-!
# OEIS A285432: a(n)/n -> m = 1.25..., and -1 < a(n)/n - m < 1

Source: https://oeis.org/A285432 (OEIS Foundation, CC BY-SA 4.0).
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

Entry (Clark Kimberling, Jun 04 2017), offset 1: Positions of 0 in A286939; complement of A285564.
Conjecture: lim_{n->oo} a(n)/n = 1.25..., and if m denotes this number, then -1 < a(n)/n - m < 1
for n >= 1.
Data: 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, ...
A286939 (Clark Kimberling, Jun 04 2017): Fixed point of the mapping 00->001, 1->000, starting with
00.
Data: 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, ...

Formalization notes:
* `step`, `iter` and `W` are the definitions of the merged formalization of the companion entry
  A285564 (statements/oeis-a285564.lean), the positions of 1 in the same word.
* `step` is one pass of StringReplace with the rules 00 -> 001, 1 -> 000 over a finite word: read
  from the left, where a left side starts it is replaced by its right side, and any other letter (a 0
  before a 1, or a final 0) is copied. The two left sides start with different letters, so the order
  in which the rules are tried does not matter.
* `iter n` is the n-th iterate, starting with 00 as in the entry. Each iterate is a prefix of the
  next and iterate i + 1 has more than i letters, so `W i`, letter i of iterate i + 1, is letter i
  of the fixed point: `W` is A286939 indexed from 0.
* `a n` adds 1 to the 0-based index of the n-th 0 of `W`, so positions count from 1 as in the
  entry; `Nat.nth` counts its argument from 0.
* The entry gives the limit only as 1.25..., so `main` asks for a real number m with
  1.25 <= m < 1.26, the numbers whose decimal expansion starts 1.25, such that a(n)/n tends to m as
  a limit of real numbers and -1 < a(n)/n - m < 1 for every n >= 1, with a(n)/n a real quotient.
  This is the conjunction of both parts of the conjecture.
-/

namespace OMA.S_oeis_a285432

open Filter Topology

/-- One pass of StringReplace with the rules 00 -> 001, 1 -> 000 over a finite word, read from the
left; any letter at which no left side starts is copied. -/
def step : List ℕ → List ℕ
  | 0 :: 0 :: l => 0 :: 0 :: 1 :: step l
  | 1 :: l => 0 :: 0 :: 0 :: step l
  | x :: l => x :: step l
  | [] => []

/-- The iterates of the mapping, starting with 00. -/
def iter : ℕ → List ℕ
  | 0 => [0, 0]
  | n + 1 => step (iter n)

/-- A286939 (0-indexed): letter i of iterate i + 1. -/
def W (i : ℕ) : ℕ := (iter (i + 1)).getD i 0

/-- A285432(n): the position, counted from 1 as in the entry, of the n-th 0 of A286939. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => W i = 0) (n - 1) + 1

/-- Kimberling's conjecture: a(n)/n -> m = 1.25..., and -1 < a(n)/n - m < 1. -/
theorem main : ∃ m : ℝ, (1.25 ≤ m ∧ m < 1.26) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  sorry

end OMA.S_oeis_a285432
