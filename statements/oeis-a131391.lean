import Mathlib

/-!
# A131391: Positions of positive integers in A131389, minus 1.

Source: https://oeis.org/A131391
Author of the entry: Clark Kimberling, Jul 06 2007.

The entry says (quoted): "If A131389 is a permutation of the integers, as conjectured,
then A131391 is the complement of A131392."
Here A131392 is "Positions of negative integers in A131389, minus 1". The claim formalized
is this implication (the hypothesis, Kimberling's conjecture in A131389, is not asserted).

A131389 is the sequence d of Rule 1 (given in A131388) with a(1) = 1 and d(1) = 0:
"For k >= 1, let A(k) = {a(1), ..., a(k)} and D(k) = {d(1), ..., d(k)}.
Step 1: If there is an integer h such that 1 - a(k) < h < 0 and h is not in D(k) and
a(k) + h is not in A(k), let d(k+1) be the greatest such h, let a(k+1) = a(k) + h, replace
k by k + 1, and repeat Step 1; otherwise do Step 2.
Step 2: Let h be the least positive integer not in D(k) such that a(k) + h is not in A(k).
Let a(k+1) = a(k) + h and d(k+1) = h. Replace k by k+1 and do Step 1."

Formalization notes.
* Both steps start from the current k, so Rule 1 is: d(k+1) is the Step 1 value if one
  exists, and the Step 2 value otherwise. `step A D a` computes it from the lists A(k), D(k)
  and a = a(k).
  - Step 1 candidates are listed as -1, -2, ..., -a in decreasing order and filtered by the
    three conditions, so the head of the filtered list is the greatest such h.
  - Step 2 candidates are 1, 2, ..., L+1 with L = |A(k)| + |D(k)|, in increasing order.
    At most |D(k)| of them lie in D(k) and at most |A(k)| of them have a(k)+h in A(k), so a
    valid one is among them, and the head of the filtered list is the least positive valid h.
    The final fallback value 1 is never used.
* `run n` holds (A(n+1), D(n+1), a(n+1)) with newest elements first, and
  d(n) = `d n` for n >= 1 (offset 1, as in A131389). This reproduces the listed data of
  A131388, A131389, A131391 and A131392.
* A131391 and A131392 have offset 1: their n-th terms are `Nat.nth` (index n-1) of the sets
  {m | d(m+1) > 0} and {m | d(m+1) < 0}.
* "A131389 is a permutation of the integers": every integer occurs exactly once among
  d(1), d(2), ....
* "A131391 is the complement of A131392": a positive integer m is a term of A131391 if and
  only if it is not a term of A131392. (Both sequences consist of positive integers, since
  d(1) = 0 is neither positive nor negative.)
-/

namespace OMA.S_oeis_a131391

/-- d(k+1) from A(k), D(k) and a(k), by Rule 1. -/
def step (A D : List ℤ) (a : ℤ) : ℤ :=
  match ((List.range a.toNat).map (fun j : ℕ => -((j : ℤ) + 1))).filter
      (fun h => decide (1 - a < h) && !(D.contains h) && !(A.contains (a + h))) with
  | h :: _ => h
  | [] =>
    match ((List.range (A.length + D.length + 1)).map (fun j : ℕ => (j : ℤ) + 1)).filter
        (fun h => !(D.contains h) && !(A.contains (a + h))) with
    | h :: _ => h
    | [] => 1

/-- `run n = (A(n+1), D(n+1), a(n+1))`, lists newest first. -/
def run : ℕ → List ℤ × List ℤ × ℤ
  | 0 => ([1], [0], 1)
  | n + 1 =>
    let s := run n
    let h := step s.1 s.2.1 s.2.2
    ((s.2.2 + h) :: s.1, h :: s.2.1, s.2.2 + h)

/-- A131389(n), offset 1. -/
def d (n : ℕ) : ℤ := (run (n - 1)).2.1.headD 0

/-- A131391(n): the n-th position of a positive integer in A131389, minus 1. -/
noncomputable def A131391 (n : ℕ) : ℕ := Nat.nth (fun m : ℕ => 0 < d (m + 1)) (n - 1)

/-- A131392(n): the n-th position of a negative integer in A131389, minus 1. -/
noncomputable def A131392 (n : ℕ) : ℕ := Nat.nth (fun m : ℕ => d (m + 1) < 0) (n - 1)

theorem main :
    (∀ z : ℤ, ∃! n : ℕ, 1 ≤ n ∧ d n = z) →
      ∀ m : ℕ, 1 ≤ m →
        ((∃ n : ℕ, 1 ≤ n ∧ A131391 n = m) ↔ ¬ ∃ n : ℕ, 1 ≤ n ∧ A131392 n = m) := by
  sorry

end OMA.S_oeis_a131391
