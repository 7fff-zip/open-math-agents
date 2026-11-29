import Mathlib

/-!
# OEIS A334559: winner of the n X n chess-kings elimination game

Source: https://oeis.org/A334559
Credit: Sudharsan Rajendiran

A334559(n), for n ≥ 1, is given by a(2k+1) = (2k)^2 - 1, a(4k+2) = (4k+2)^2 - 3, a(4k) = (4k)^2 - 5,
except a(1) = 1 and a(4) = 2. It is conjectured (Allan C. Wechsler, May 2020) that a(n) is also the
winner of the following game: an n X n board holds n^2 chess kings, numbered 1..n^2 in raster order;
they keep their labels when they move. Kings move in turn 1, 2, ..., n^2, 1, 2, ... A king that has
been captured, or that has no capture available, passes. Otherwise it captures the highest-labeled
king adjacent to it (king move), moving onto that square. Play continues until no remaining king can
capture; the winner is the highest-numbered king remaining.

Conventions: a state is `pos : ℕ → Option (ℤ × ℤ)`, giving the square (row, column) of each living
king (and `none` for captured kings and labels outside 1..n^2). King k starts at row (k-1)/n,
column (k-1) % n. Turn t (t = 0, 1, 2, ...) belongs to king t % n^2 + 1. Once no king can capture,
the state never changes again, so the winner is the largest living label in `state n t` for all
sufficiently large t; we state the conjecture in that form.
-/

namespace OMA.S_oeis_a334559

/-- A334559(n): the closed form from the OEIS name (offset 1). -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 1
  else if n = 4 then 2
  else if n % 2 = 1 then (n - 1) ^ 2 - 1
  else if n % 4 = 2 then n ^ 2 - 3
  else n ^ 2 - 5

/-- Initial state: king k (1 ≤ k ≤ n^2) sits at row (k-1)/n, column (k-1) % n. -/
def init (n : ℕ) : ℕ → Option (ℤ × ℤ) := fun k =>
  if 1 ≤ k ∧ k ≤ n ^ 2 then some ((((k - 1) / n : ℕ) : ℤ), (((k - 1) % n : ℕ) : ℤ)) else none

/-- Whether an (optional) square is a king move away from (or equal to) the square p. -/
def near (p : ℤ × ℤ) : Option (ℤ × ℤ) → Bool
  | some q => decide (|q.1 - p.1| ≤ 1 ∧ |q.2 - p.2| ≤ 1)
  | none => false

/-- Turn t: king i = t % n^2 + 1 captures the highest-labeled adjacent living king, if any. -/
def step (n : ℕ) (pos : ℕ → Option (ℤ × ℤ)) (t : ℕ) : ℕ → Option (ℤ × ℤ) :=
  let i := t % (n ^ 2) + 1
  match pos i with
  | none => pos
  | some p =>
    let cand := (Finset.Icc 1 (n ^ 2)).filter (fun j => j ≠ i ∧ near p (pos j) = true)
    if cand.Nonempty then
      let m := cand.sup id
      Function.update (Function.update pos i (pos m)) m none
    else pos

/-- The state after t turns. -/
def state (n : ℕ) : ℕ → ℕ → Option (ℤ × ℤ)
  | 0 => init n
  | t + 1 => step n (state n t) t

/-- The largest label of a living king in a state. -/
def maxAlive (n : ℕ) (pos : ℕ → Option (ℤ × ℤ)) : ℕ :=
  ((Finset.Icc 1 (n ^ 2)).filter (fun j => (pos j).isSome)).sup id

/-- Conjecture: for every n ≥ 1 the winner of the n X n kings game is A334559(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ T : ℕ, ∀ t ≥ T, maxAlive n (state n t) = a n := by
  sorry

end OMA.S_oeis_a334559
