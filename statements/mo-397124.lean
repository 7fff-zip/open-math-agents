import Mathlib

/-!
# MathOverflow 397124: eigenvalues of the Frobenius-Cartan matrix of a poset

Source: https://mathoverflow.net/questions/397124
Credit: Sudharsan Rajendiran

For a finite connected poset `P` let `C` be the matrix with `c_{i,j} = 1` if `i ≤ j` and `0`
otherwise, and let `U = C + Cᵀ` (the Frobenius-Cartan matrix). Question 1 asks whether the number
of positive eigenvalues of `U` is at least the number of negative eigenvalues; this was checked for
posets with at most 7 points (and bounded posets with at most 9 points). We state the affirmative
answer.

Conventions: the poset is a finite type `α` with a partial order; connected means the comparability
relation `a ≤ b ∨ b ≤ a` connects any two points (reflexive-transitive closure). `U` is a real
symmetric matrix, so its eigenvalues (over `ℂ`) are real; they are counted with multiplicity via
`Matrix.IsHermitian.eigenvalues`.
-/

namespace OMA.S_mo_397124

open Classical in
/-- The Frobenius-Cartan matrix `U = C + Cᵀ` of a poset, where `C i j = 1` if `i ≤ j` and `0` otherwise. -/
noncomputable def U (α : Type) [PartialOrder α] : Matrix α α ℝ :=
  fun i j => (if i ≤ j then 1 else 0) + (if j ≤ i then 1 else 0)

/-- A poset is connected if the comparability relation connects any two of its points. -/
def IsConnectedPoset (α : Type) [PartialOrder α] : Prop :=
  ∀ x y : α, Relation.ReflTransGen (fun a b : α => a ≤ b ∨ b ≤ a) x y

theorem main :
    ∀ (α : Type) [Fintype α] [DecidableEq α] [PartialOrder α],
      IsConnectedPoset α → ∀ hU : (U α).IsHermitian,
    (Finset.univ.filter fun i => hU.eigenvalues i < 0).card ≤
      (Finset.univ.filter fun i => 0 < hU.eigenvalues i).card := by
  sorry

end OMA.S_mo_397124
