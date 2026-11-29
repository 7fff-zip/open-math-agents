import Mathlib

/-!
# OEIS A052281: 4x4 nonnegative integer matrices, symmetric lex-least representative

Source: https://oeis.org/A052281

Credit: @max-otc

Claim: the generating function of A052281 equals the stated rational function (OEIS conjecture).
Conventions: offset 0. a n counts 4x4 matrices over ℕ with all row and column sums n that are
symmetric and lexicographically least (reading row by row) in their orbit under independent row
and column permutations. Each class has a unique lex-least member, so this counts the classes.
-/

namespace OMA.S_oeis_a052281

/-- Row-by-row flattening of a 4x4 matrix. -/
def flat (M : Fin 4 → Fin 4 → ℕ) : List ℕ :=
  (List.finRange 4).flatMap (fun i => (List.finRange 4).map (fun j => M i j))

/-- Matrices with all row and column sums n, symmetric, and lex-least in their orbit. -/
def S (n : ℕ) : Set (Fin 4 → Fin 4 → ℕ) :=
  {M | (∀ i, ∑ j, M i j = n) ∧ (∀ j, ∑ i, M i j = n) ∧ (∀ i j, M i j = M j i) ∧
    ∀ σ τ : Equiv.Perm (Fin 4), ¬ (flat (fun i j => M (σ i) (τ j)) < flat M)}

/-- A052281(n). -/
noncomputable def a (n : ℕ) : ℕ := (S n).ncard

theorem main :
    (PowerSeries.mk (fun n => (a n : ℤ))) *
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 3) ^ 2 * (1 - PowerSeries.X ^ 4) ^ 2 *
        (1 - PowerSeries.X ^ 6) * (1 - PowerSeries.X ^ 9))
    = (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 8 * PowerSeries.X ^ 4
      + 9 * PowerSeries.X ^ 5 + 23 * PowerSeries.X ^ 6 + 23 * PowerSeries.X ^ 7
      + 43 * PowerSeries.X ^ 8 + 42 * PowerSeries.X ^ 9 + 60 * PowerSeries.X ^ 10
      + 59 * PowerSeries.X ^ 11 + 70 * PowerSeries.X ^ 12 + 65 * PowerSeries.X ^ 13
      + 76 * PowerSeries.X ^ 14 + 59 * PowerSeries.X ^ 15 + 64 * PowerSeries.X ^ 16
      + 48 * PowerSeries.X ^ 17 + 45 * PowerSeries.X ^ 18 + 28 * PowerSeries.X ^ 19
      + 33 * PowerSeries.X ^ 20 + 15 * PowerSeries.X ^ 21 + 17 * PowerSeries.X ^ 22
      + 9 * PowerSeries.X ^ 23 + 6 * PowerSeries.X ^ 24 + 3 * PowerSeries.X ^ 25
      + PowerSeries.X ^ 26 : PowerSeries ℤ) := by
  sorry

end OMA.S_oeis_a052281
