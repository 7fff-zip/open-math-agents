import Mathlib

namespace OMA.S_mo_504006

/-- Conjugate (transpose) sequence of row sums: number of rows with sum strictly greater than `j`. -/
def conjugate {K : ℕ} (r : Fin K → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin K => j < r i)).card

/-- Upper-bounded Gale-Ryser theorem: for row sums `r : Fin K → ℕ` and nonincreasing column
    upper bounds `c : Fin M → ℕ`, a `(0, 1)`-matrix with exact row sums `r` and column sums
    bounded above by `c` exists if and only if every row sum is at most `M` and every suffix
    of `c` dominates the corresponding suffix of the conjugate sequence `r*`. -/
theorem main :
    ∀ (K M : ℕ) (r : Fin K → ℕ) (c : Fin M → ℕ), Antitone c →
      ((∃ A : Fin K → Fin M → ℕ,
          (∀ i j, A i j = 0 ∨ A i j = 1) ∧
          (∀ i, ∑ j : Fin M, A i j = r i) ∧
          (∀ j, ∑ i : Fin K, A i j ≤ c j)) ↔
        (∀ i : Fin K, r i ≤ M) ∧
        (∀ k : ℕ, k ≤ M →
          ∑ j ∈ Finset.Ico k M, conjugate r j ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => k ≤ j.val), c j)) := by
  sorry

end OMA.S_mo_504006
