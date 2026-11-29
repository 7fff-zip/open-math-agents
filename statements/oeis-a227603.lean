import Mathlib

/-!
# OEIS A227603: Sorted lattice paths from {6}^n to {0}^n

Source: https://oeis.org/A227603
Credit: Sudharsan Rajendiran

A227603(n) (offset 0) is the number of lattice paths from `(6, 6, ..., 6)` to `(0, 0, ..., 0)`
(n coordinates) using steps that decrement one component such that every point
`(p_1, ..., p_n)` on the path satisfies `p_1 ≤ p_2 ≤ ... ≤ p_n`. Vaclav Kotesovec conjectured
(Nov 21 2016) that `a(n) ~ 2^(5/2) * 6^(6n + 67/2) / (5^29 * π^(5/2) * n^(35/2))`; we state this.

Conventions: as in the Maple program of the entry, a step decreases exactly one component by any
positive amount (the other components unchanged). A path is a list of points `Fin n → ℕ` starting
at the constant `6` point and ending at `0`, consecutive points related by a step, every point
monotone (`Monotone p` means `p_1 ≤ ... ≤ p_n`). Paths have at most `6n + 1` points, so the set is
finite and `a n` is its `Set.ncard`; for n = 0 the single one-point path gives a(0) = 1.
(Check: `a(2) = 8925`.) `~` is `Asymptotics.IsEquivalent` along `Filter.atTop`, with real powers
for `2^(5/2)`, `6^(6n + 67/2)`, `π^(5/2)` and `n^(35/2)`.
-/

namespace OMA.S_oeis_a227603

/-- One step: exactly one component decreases (by a positive amount), the others are unchanged. -/
def Step {n : ℕ} (p q : Fin n → ℕ) : Prop := ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

/-- A path from `{6}^n` to `{0}^n` through points with nondecreasing coordinates. -/
def IsPath (n : ℕ) (L : List (Fin n → ℕ)) : Prop :=
  L.head? = some (fun _ => 6) ∧ L.getLast? = some (fun _ => 0) ∧ L.Chain' Step ∧
    ∀ p ∈ L, Monotone p

/-- A227603(n): the number of such paths. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {L : List (Fin n → ℕ) | IsPath n L}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 : ℝ) ^ ((5 : ℝ) / 2) * (6 : ℝ) ^ (6 * (n : ℝ) + 67 / 2) /
        ((5 : ℝ) ^ 29 * Real.pi ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((35 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a227603
