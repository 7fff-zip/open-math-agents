import Mathlib

namespace OMA.S_arxiv_2607_18206

/-- Every subfamily of at most k distinct members has a common point. -/
def KWiseIntersecting (n k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A : Finset (Finset (Fin n)), A ⊆ F → A.card ≤ k →
    ∃ x : Fin n, ∀ S ∈ A, x ∈ S

/-- Adding any new subset destroys the intersection property. -/
def MaximalKWiseIntersecting (n k : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  KWiseIntersecting n k F ∧
    ∀ S : Finset (Fin n), S ∉ F → ¬ KWiseIntersecting n k (insert S F)

/-- Theorem 1 of https://arxiv.org/abs/2607.18206. -/
theorem main :
    ∀ k n : ℕ, 4 ≤ k → (k - 1) * (k - 2) ≤ n → (k - 1) ∣ n →
      ∃ F : Finset (Finset (Fin n)), MaximalKWiseIntersecting n k F ∧
        F.card ≤ (4 * k - 10) * 2 ^ (n / (k - 1)) - 7 * (k - 2) := by
  sorry

end OMA.S_arxiv_2607_18206
