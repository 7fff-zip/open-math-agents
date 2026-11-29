import Mathlib

/-!
# OEIS A332603: squarefree words over {1,2,3} grown by rightmost insertions

Source: https://oeis.org/A332603
Credit: Sudharsan Rajendiran

Working over the alphabet {1,2,3}, start with a(1) = 1; then a(n+1) is made by inserting a letter
into a(n) at the rightmost possible position which makes a squarefree word (and the smallest
letter if multiple letters are possible at that place). If no insertion gives a squarefree word,
the sequence terminates. Grytczuk et al. (2020) conjecture that this process never terminates, and
that a(n) converges to an infinite word (A332604). We state both conjectures as a conjunction; the
convergence is read letterwise: for every position i, the i-th letter of a(n) is eventually
constant.

Conventions: words are `List ℕ` with letters 1, 2, 3. A word is squarefree if it contains no
factor of the form v v with v nonempty. Inserting at position k from the right means
`l.take (l.length - k) ++ [c] ++ l.drop (l.length - k)`; positions are tried for k = 0, 1, ...,
`l.length` and, at each position, the letters 1, 2, 3 in increasing order. The term a(n) is
`some w` while the process runs and `none` after it has terminated.
-/

namespace OMA.S_oeis_a332603

/-- A word is squarefree: no two adjacent equal nonempty factors. -/
abbrev SqFree (w : List ℕ) : Prop :=
  ∀ i < w.length, ∀ m < w.length, 0 < m → i + 2 * m ≤ w.length →
    (w.drop i).take m ≠ (w.drop (i + m)).take m

/-- The insertion candidates, in order of preference: rightmost position first, then the
smallest letter. -/
def cands (l : List ℕ) : List (List ℕ) :=
  (List.range (l.length + 1)).flatMap fun k =>
    [1, 2, 3].map fun c => l.take (l.length - k) ++ [c] ++ l.drop (l.length - k)

/-- One step of the process: the first squarefree candidate, if any. -/
def step (l : List ℕ) : Option (List ℕ) := (cands l).find? fun w => decide (SqFree w)

/-- The process started from the word 1, indexed from 0. -/
def run : ℕ → Option (List ℕ)
  | 0 => some [1]
  | n + 1 => (run n).bind step

/-- A332603(n) for n >= 1 (as a word), with `none` meaning the process has terminated. -/
def a (n : ℕ) : Option (List ℕ) := run (n - 1)

theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ≠ none) ∧
      ∃ x : ℕ → ℕ, ∀ i : ℕ, ∀ᶠ n in Filter.atTop, (a n).bind (fun l => l[i]?) = some (x i) := by
  sorry

end OMA.S_oeis_a332603
