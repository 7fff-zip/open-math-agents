import OMAReductions.R_wp_frankl_conjecture_R1

/-!
# Frankl's conjecture without singletons and pairs: split off intersection-closed families

H1 is the case where `F` is also closed under intersection. Take a nonempty member `A` with the
fewest members of `F` below it, and `a ∈ A`. Every member `S` avoiding `a` is disjoint from `A`:
otherwise `S ∩ A` is a nonempty member strictly below `A`, with strictly fewer members below it.
So `S ↦ S ∪ A` injects the members avoiding `a` into the members containing `a`.
H2 is the remaining case: some intersection of two members is not a member.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_frankl_conjecture_R1_H2_R1

open Classical in
/-- Families that are also intersection-closed. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ S ∈ F, ∀ x y : α, S ≠ {x, y}) →
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
    ∃ a : α, F.card ≤ 2 * (F.filter (fun A => a ∈ A)).card

open Classical in
/-- The remaining case: `F` is not intersection-closed. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ S ∈ F, ∀ x y : α, S ≠ {x, y}) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ a : α, F.card ≤ 2 * (F.filter (fun A => a ∈ A)).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R1.H2 := by
  intro h1 h2 α F hU hne hS
  by_cases h : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  · exact h1 α F hU hne hS h
  · push_neg at h
    exact h2 α F hU hne hS h

end OMA.R_wp_frankl_conjecture_R1_H2_R1
