import Mathlib

/-!
# Logarithmic area bound for permutation parallelograms

Source: https://mathoverflow.net/questions/514628/area-of-a-union-of-parallelograms-determined-by-a-permutation.
At height `y`, a parallelogram is a horizontal interval of width `1/n`.
Its left endpoint linearly interpolates the corresponding endpoints on
the bottom and top of the unit square. A permutation witnessing the
bound exists exactly when the minimum over all permutations satisfies it.
-/

namespace OMA.S_mo_514628

def parallelogram {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : Set (ℝ × ℝ) :=
  {z | let left := ((1 - z.2) * (i.val : ℝ) + z.2 * ((p i).val : ℝ)) / (n : ℝ)
       0 ≤ z.2 ∧ z.2 ≤ 1 ∧ left ≤ z.1 ∧ z.1 ≤ left + 1 / (n : ℝ)}

noncomputable def area {n : ℕ} (p : Equiv.Perm (Fin n)) : ℝ :=
  (MeasureTheory.volume (⋃ i, parallelogram p i)).toReal

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N,
      ∃ p : Equiv.Perm (Fin n), area p ≤ C / Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_514628
