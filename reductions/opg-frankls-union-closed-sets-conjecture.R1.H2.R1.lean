import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1

/-!
# Frankl's conjecture without small sets: split off intersection-closed families

H1 is the case where `F` is also closed under intersection. Take a nonempty member `A` of
minimum size and `x ∈ A`. Every `S ∈ F` with `x ∉ S` is disjoint from `A` (else `S ∩ A` would be
a smaller nonempty member, or equal to `A`), so `S ↦ S ∪ A` injects the members avoiding `x`
into the members containing `x`. H2 is the remaining case: some intersection leaves `F`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1

/-- Families that are also intersection-closed. -/
def H1 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∀ S ∈ F, S.card ≠ 1 ∧ S.card ≠ 2) →
      (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
      ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

/-- The remaining case: `F` is not intersection-closed. -/
def H2 : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    (∃ A ∈ F, A.Nonempty) → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∀ S ∈ F, S.card ≠ 1 ∧ S.card ≠ 2) →
      (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
      ∃ x : α, F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card

theorem main : H1 → H2 → OMA.R_opg_frankls_union_closed_sets_conjecture_R1.H2 := by
  intro h1 h2 α _ F hne hU hS
  by_cases h : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
  · exact h1 α F hne hU hS h
  · push_neg at h
    exact h2 α F hne hU hS h

end OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1
