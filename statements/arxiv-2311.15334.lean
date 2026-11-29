import Mathlib

/-!
# Numbers of independent sets of trees

Source: arXiv:2311.15334
Credit: @jarrettbranch

For a graph `G`, `i(G)` is its number of independent sets (the Merrifield–Simmons index). The paper
studies *a conjecture that all but finitely many positive integers represent i(T) for some tree T.*

Conventions:
* Independent sets include the empty set. Trees are finite: `T` is a tree on `Fin n` for some `n`.
* `main` states the conjecture.
-/

namespace OMA.S_arxiv_2311_15334

/-- The number of independent sets of a graph on `Fin n`. -/
noncomputable def indepCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {S : Finset (Fin n) // ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v}

/-- All but finitely many positive integers are `i(T)` for a tree `T`. -/
theorem main : ∃ N : ℕ, ∀ m : ℕ, N < m → ∃ (n : ℕ) (T : SimpleGraph (Fin n)), T.IsTree ∧
    indepCount T = m := by
  sorry

end OMA.S_arxiv_2311_15334
