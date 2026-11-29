import Mathlib

/-!
Source: https://mathoverflow.net/questions/433323

The candidate vectors are the columns with zero-based index congruent to
one modulo four. The question includes all matrix sizes that are powers of two.
-/

open Finset Function

namespace OMA.S_mo_433323

/-- An entry of the sum of the scaled cosine matrix and the X-shaped matrix. -/
noncomputable def entry {n : ℕ} (i j : Fin n) : ℝ :=
  (2 / Real.sqrt n) * Real.cos (2 * (i.val : ℝ) * (j.val : ℝ) * Real.pi / n) +
    if i.val = 0 ∧ j.val = 0 then 2
    else if i.val ≠ 0 ∧ j.val ≠ 0 ∧ (i = j ∨ i.val + j.val = n) then 1
    else 0

/-- The set of candidate columns, viewed as vectors over the complex numbers. -/
def candidateColumns (n : ℕ) : Set (Fin n → ℂ) :=
  Set.range fun j : {j : Fin n // j.val % 4 = 1} => fun i => (entry i j.1 : ℂ)

theorem main : ∀ m : ℕ, LinearIndepOn ℂ id (candidateColumns (2 ^ m)) := by sorry

end OMA.S_mo_433323
