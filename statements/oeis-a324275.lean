import Mathlib

/-!
# OEIS A324275: infinite greedy pawn paths

Source: https://oeis.org/A324275, with the move rule and board from
https://oeis.org/A324274 and https://oeis.org/A324273.
Credit: 7fff-zip with Codex (gpt-6-astra).

Coordinates are (column,row), with the upper-left square (0,0).
The four possible directions are listed in increasing order of their square
labels: up, left, right, down. A move has distance one from an even square
and distance two from an odd square. Only opposite-parity, unvisited
destinations are allowed. A stopped walk remains stopped.

The statement includes the classification, the reverse prefix down to square2,
and all three conjectured formulas. The fourth-root-of-unity term in the
closed formula is written as its equivalent rational four-periodic sequence.
The generating-function identity is cleared of its denominator, whose
constant coefficient is one.
-/

namespace OMA.S_oeis_a324275

abbrev Square := ℕ × ℕ

def label (p : Square) : ℕ :=
  (p.1 + p.2) * (p.1 + p.2 + 1) / 2 + p.2 + 1

def moves (p : Square) : List Square :=
  let d := if label p % 2 = 0 then 1 else 2
  (if d ≤ p.2 then [(p.1, p.2 - d)] else []) ++
  (if d ≤ p.1 then [(p.1 - d, p.2)] else []) ++
  [(p.1 + d, p.2), (p.1, p.2 + d)]

def nextSquare (p : Square) (visited : Finset Square) : Option Square :=
  (moves p).find? fun q => decide (label q % 2 ≠ label p % 2 ∧ q ∉ visited)

abbrev State := Square × Finset Square

def advance : Option State → Option State
  | none => none
  | some (p, visited) => (nextSquare p visited).map fun q => (q, insert q visited)

def trace (p : Square) (n : ℕ) : Option State :=
  advance^[n] (some (p, {p}))

def position (p : Square) (n : ℕ) : Option Square :=
  (trace p n).map Prod.fst

def InfinitePath (p : Square) : Prop := ∀ n, position p n ≠ none

def infiniteLabel (m : ℕ) : Prop := ∃ p, label p = m ∧ InfinitePath p

noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.nth infiniteLabel (n - 1)

def expectedSquare (n : ℕ) : Square :=
  let k := (n - 1) / 4
  (k + 1, 5 * k + [0, 2, 3, 5][(n - 1) % 4]!)

def phase (n : ℕ) : ℚ := if n % 4 = 0 ∨ n % 4 = 3 then 4 else -4

noncomputable def series : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

theorem main :
    (∀ p, InfinitePath p ↔ ∃ n, 0 < n ∧ p = expectedSquare n) ∧
    (∀ n, 0 < n → ∀ p, label p = a n → ∀ k, k < n →
      (position p k).map label = some (a (n - k))) ∧
    (∀ n, 0 < n → 16 * (a n : ℚ) =
      5 + 7 * (-1) ^ n + phase n + (26 + 6 * (-1) ^ n) * n + 18 * (n : ℚ)^2) ∧
    (let X : PowerSeries ℚ := PowerSeries.X
     (1 - X)^3 * (1 + X)^2 * (1 + X^2) * series =
       X * (2 + 7*X + 3*X^2 + 6*X^3 - X^5 + X^6)) ∧
    (∀ n, 7 < n → (a n : ℤ) =
      a (n-1) + a (n-2) - a (n-3) + a (n-4) - a (n-5) - a (n-6) + a (n-7)) := by
  sorry

end OMA.S_oeis_a324275
