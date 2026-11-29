import Mathlib

/-!
# OEIS A227597: Sorted lattice paths from {n}^6 to {0}^6

Source: https://oeis.org/A227597
Credit: Sudharsan Rajendiran

A227597(n) (offset 0) is the number of lattice paths from `(n, n, n, n, n, n)` to
`(0, 0, 0, 0, 0, 0)` using steps that decrement one component such that every point
`(p_1, ..., p_6)` on the path satisfies `p_1 ≤ p_2 ≤ ... ≤ p_6`. Vaclav Kotesovec conjectured
(Nov 20 2016) that `a(n) ~ 5 * 7^(6n+29) / (2^58 * 3^8 * π^(5/2) * n^(35/2))`; we state this.

Conventions: as in the Maple program of the entry, a step decreases exactly one component by any
positive amount (the other components unchanged). A path is a list of points `Fin 6 → ℕ` starting
at the constant `n` point and ending at `0`, consecutive points related by a step, every point
monotone (`Monotone p` means `p_1 ≤ ... ≤ p_6`). Paths have at most `6n + 1` points, so the set is
finite and `a n` is its `Set.ncard`. (Check: `a(2) = 429`.) `~` is `Asymptotics.IsEquivalent`
along `Filter.atTop`, with real powers for `π^(5/2)` and `n^(35/2)`.
-/

namespace OMA.S_oeis_a227597

/-- One step: exactly one component decreases (by a positive amount), the others are unchanged. -/
def Step (p q : Fin 6 → ℕ) : Prop := ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

/-- A path from `{n}^6` to `{0}^6` through points with nondecreasing coordinates. -/
def IsPath (n : ℕ) (L : List (Fin 6 → ℕ)) : Prop :=
  L.head? = some (fun _ => n) ∧ L.getLast? = some (fun _ => 0) ∧ L.Chain' Step ∧
    ∀ p ∈ L, Monotone p

/-- A227597(n): the number of such paths. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {L : List (Fin 6 → ℕ) | IsPath n L}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 5 * (7 : ℝ) ^ (6 * n + 29) /
        ((2 : ℝ) ^ 58 * (3 : ℝ) ^ 8 * Real.pi ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((35 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a227597
