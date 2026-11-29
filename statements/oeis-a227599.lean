import Mathlib

/-!
# OEIS A227599: Sorted lattice paths from {n}^8 to {0}^8

Source: https://oeis.org/A227599
Credit: Sudharsan Rajendiran

A227599(n) (offset 0) is the number of lattice paths from `(n, n, n, n, n, n, n, n)` to
`(0, 0, 0, 0, 0, 0, 0, 0)` using steps that decrement one component such that every point
`(p_1, ..., p_8)` on the path satisfies `p_1 ≤ p_2 ≤ ... ≤ p_8`. Vaclav Kotesovec conjectured
(Nov 26 2016) that `a(n) ~ 42 * sqrt(5) * 9^(8n+58) / (8^20 * 10^29 * n^(63/2) * π^(7/2))`; we state this.

Conventions: as in the Maple program of the entry, a step decreases exactly one component by any
positive amount (the other components unchanged). A path is a list of points `Fin 8 → ℕ` starting
at the constant `n` point and ending at `0`, consecutive points related by a step, every point
monotone (`Monotone p` means `p_1 ≤ ... ≤ p_8`). Paths have at most `8n + 1` points, so the set is
finite and `a n` is its `Set.ncard`. (Check: `a(2) = 4862`.) `~` is `Asymptotics.IsEquivalent`
along `Filter.atTop`, with real powers for `π^(7/2)` and `n^(63/2)`.
-/

namespace OMA.S_oeis_a227599

/-- One step: exactly one component decreases (by a positive amount), the others are unchanged. -/
def Step (p q : Fin 8 → ℕ) : Prop := ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

/-- A path from `{n}^8` to `{0}^8` through points with nondecreasing coordinates. -/
def IsPath (n : ℕ) (L : List (Fin 8 → ℕ)) : Prop :=
  L.head? = some (fun _ => n) ∧ L.getLast? = some (fun _ => 0) ∧ L.Chain' Step ∧
    ∀ p ∈ L, Monotone p

/-- A227599(n): the number of such paths. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {L : List (Fin 8 → ℕ) | IsPath n L}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => 42 * Real.sqrt 5 * (9 : ℝ) ^ (8 * n + 58) /
        ((8 : ℝ) ^ 20 * (10 : ℝ) ^ 29 * (n : ℝ) ^ ((63 : ℝ) / 2) * Real.pi ^ ((7 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a227599
