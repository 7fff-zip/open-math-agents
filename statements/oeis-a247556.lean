import Mathlib

/-!
# OEIS A247556: exact differential base, two conjectures

Source: https://oeis.org/A247556
Credit: @max-otc

Claim: (1) liminf (a(n+1) - a(n))/n = 1/2, and (2) a(n) ~ log(log n) * A025582(n+1).
Conventions: a has offset 0 and is built by the greedy two-case construction, with the index range i in 1..n-1 taken literally.
A025582 (offset 1, starting at 0) is defined greedily with all differences distinct, which is equivalent to all pairwise sums being distinct. `B n` is A025582(n+1).
The liminf is stated as: for every ε > 0, eventually the ratio exceeds 1/2 - ε, and frequently it is below 1/2 + ε.
-/

namespace OMA.S_oeis_a247556

/-- Whether x is a positive difference L[j] - L[i] with i < j. -/
def inS (L : List ℕ) (x : ℕ) : Bool :=
  (List.range L.length).any fun j => (List.range j).any fun i => L.getD j 0 - L.getD i 0 == x

/-- One step of the A247556 construction: appends one or two terms. -/
def stepA (L : List ℕ) : List ℕ :=
  let n := L.length
  let last := L.getD (n - 1) 0
  let d := ((List.range (last + 2)).find? fun x => 0 < x && !inS L x).getD 1
  if (List.range' 1 (n - 1)).all (fun i => !inS L (last + d - L.getD i 0)) then
    L ++ [last + d]
  else
    let r := ((List.range' 1 (last + 1)).find? fun r =>
      (List.range' 1 (n - 1)).all fun i =>
        !inS L (last + r - L.getD i 0) && !inS L (last + r + d - L.getD i 0)).getD 1
    L ++ [last + r, last + r + d]

/-- The list of terms after k steps. -/
def listA : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => stepA (listA k)

/-- A247556 with offset 0. -/
def a (n : ℕ) : ℕ := (listA (n + 1)).getD n 0

/-- One greedy step for A025582: smallest larger x whose differences to all earlier terms are new. -/
def stepB (L : List ℕ) : List ℕ :=
  let last := L.getD (L.length - 1) 0
  let x := ((List.range' (last + 1) (last + 1)).find? fun x =>
    L.all fun y => !inS L (x - y)).getD (last + 1)
  L ++ [x]

/-- The list of the first k+1 terms of A025582. -/
def listB : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => stepB (listB k)

/-- B n = A025582(n+1). -/
def B (n : ℕ) : ℕ := (listB n).getD n 0

theorem main :
    (∀ ε : ℝ, 0 < ε →
      (∀ᶠ n : ℕ in Filter.atTop, (1:ℝ)/2 - ε < ((a (n+1) : ℝ) - a n) / n) ∧
      (∃ᶠ n : ℕ in Filter.atTop, ((a (n+1) : ℝ) - a n) / n < (1:ℝ)/2 + ε)) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.log (Real.log n) * (B n : ℝ)) := by
  sorry

end OMA.S_oeis_a247556
