import Mathlib

/-!
# OEIS A227598: Sorted lattice paths from {n}^7 to {0}^7

Source: https://oeis.org/A227598
Credit: Sudharsan Rajendiran

A227598(n) (offset 0) is the number of lattice paths from `(n, n, n, n, n, n, n)` to
`(0, 0, 0, 0, 0, 0, 0)` using steps that decrement one component such that every point
`(p_1, ..., p_7)` on the path satisfies `p_1 ≤ p_2 ≤ ... ≤ p_7`. Vaclav Kotesovec conjectured
(Nov 21 2016) that `a(n) ~ 25 * sqrt(7) * 8^(7n+44) / (7^17 * 3^43 * π^3 * n^24)`; we state this.

Conventions: as in the Maple program of the entry, a step decreases exactly one component by any
positive amount (the other components unchanged). A path is a list of points `Fin 7 → ℕ` starting
at the constant `n` point and ending at `0`, consecutive points related by a step, every point
monotone (`Monotone p` means `p_1 ≤ ... ≤ p_7`). Paths have at most `7n + 1` points, so the set is
finite and `a n` is its `Set.ncard`. (Check: `a(2) = 1430`, `a(3) = 12310294`.) `~` is
`Asymptotics.IsEquivalent` along `Filter.atTop`.
-/

namespace OMA.S_oeis_a227598

/-- One step: exactly one component decreases (by a positive amount), the others are unchanged. -/
def Step (p q : Fin 7 → ℕ) : Prop := ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

/-- A path from `{n}^7` to `{0}^7` through points with nondecreasing coordinates. -/
def IsPath (n : ℕ) (L : List (Fin 7 → ℕ)) : Prop :=
  L.head? = some (fun _ => n) ∧ L.getLast? = some (fun _ => 0) ∧ L.Chain' Step ∧
    ∀ p ∈ L, Monotone p

/-- A227598(n): the number of such paths. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {L : List (Fin 7 → ℕ) | IsPath n L}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 25 * Real.sqrt 7 * (8 : ℝ) ^ (7 * n + 44) /
        ((7 : ℝ) ^ 17 * (3 : ℝ) ^ 43 * Real.pi ^ 3 * (n : ℝ) ^ 24)) := by
  sorry

end OMA.S_oeis_a227598
