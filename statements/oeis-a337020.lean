import Mathlib

/-!
# OEIS A337020: circles of unit area packed in a square of area n

Source: https://oeis.org/A337020
Credit: @max-otc

Claim: for 40 ≤ n ≤ 70, the maximum number of non-overlapping circles of unit area that fit in a square of area n is 31, 31, 33, 33, 34, 35, 36, 36, 38, 39, 39, 40, 41, 42, 42, 43, 44, 44, 46, 46, 47, 48, 49, 50, 52, 52, 53, 53, 54, 55, 56 respectively.
Conventions: offset 1. Circles have radius 1/√π. The square is [0, √n]². A packing of k circles is k centers in [r, √n - r]² with pairwise Euclidean distance at least 2r. a n is the supremum of the packable k.
Not stated here: the terms for n ≤ 39, which the site treats as known or proved.
-/

namespace OMA.S_oeis_a337020

/-- Radius of a circle of unit area. -/
noncomputable def radius : ℝ := 1 / Real.sqrt Real.pi

/-- k non-overlapping unit-area circles fit inside a square of area n. -/
def Packable (n k : ℕ) : Prop :=
  ∃ f : Fin k → ℝ × ℝ,
    (∀ i, radius ≤ (f i).1 ∧ (f i).1 ≤ Real.sqrt n - radius ∧
          radius ≤ (f i).2 ∧ (f i).2 ≤ Real.sqrt n - radius) ∧
    (∀ i j, i ≠ j →
      (2 * radius) ^ 2 ≤ ((f i).1 - (f j).1) ^ 2 + ((f i).2 - (f j).2) ^ 2)

/-- Maximum number of unit-area circles packable in a square of area n. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k : ℕ | Packable n k}

/-- Conjectured values for n = 40, ..., 70. -/
def vals : List ℕ :=
  [31, 31, 33, 33, 34, 35, 36, 36, 38, 39, 39, 40, 41, 42, 42, 43, 44, 44, 46, 46,
   47, 48, 49, 50, 52, 52, 53, 53, 54, 55, 56]

theorem main : ∀ n : ℕ, 40 ≤ n → n ≤ 70 → a n = vals.getD (n - 40) 0 := by
  sorry

end OMA.S_oeis_a337020
