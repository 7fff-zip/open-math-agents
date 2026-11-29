import Mathlib

/-!
# Even row sums vs even column sums for 0/1 matrices

Source: https://mathoverflow.net/questions/418507

Credit: @max-otc

For k ≥ l, among k × l {0,1}-matrices with exactly i ones, the number with an even number of 1's in every row is at most the number with an even number of 1's in every column, provided i ≤ k * ⌊l/2⌋ - 1.
Conventions: a matrix is the Finset of positions of its 1's in Fin k × Fin l. The bound is stated as i + 1 ≤ k * (l / 2) to avoid truncated subtraction (so it is vacuous when k * ⌊l/2⌋ = 0).
Not stated here: the request for an injection-based proof.
-/

namespace OMA.S_mo_418507

/-- Matrices (as sets of positions of ones) with exactly `i` ones and every row having an even number of ones. -/
def A (k l i : ℕ) : Finset (Finset (Fin k × Fin l)) :=
  (Finset.univ.powersetCard i).filter
    (fun S => ∀ r : Fin k, Even (S.filter (fun p => p.1 = r)).card)

/-- Matrices (as sets of positions of ones) with exactly `i` ones and every column having an even number of ones. -/
def B (k l i : ℕ) : Finset (Finset (Fin k × Fin l)) :=
  (Finset.univ.powersetCard i).filter
    (fun S => ∀ c : Fin l, Even (S.filter (fun p => p.2 = c)).card)

theorem main : ∀ k l i : ℕ, l ≤ k → i + 1 ≤ k * (l / 2) →
    (A k l i).card ≤ (B k l i).card := by
  sorry

end OMA.S_mo_418507
