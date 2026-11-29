import OMAReductions.R_UnionClosed_union_closed_R2

/-!
# Union-closed sets without a 3-colour symmetry: split off intersection-closed families

H1 is the case where `A` is also closed under intersection. Take a nonempty member `S₀` of
minimum size and `i ∈ S₀`. Every member avoiding `i` is disjoint from `S₀` (otherwise its
intersection with `S₀` would be a smaller nonempty member, or `S₀` itself), so `X ↦ X ∪ S₀`
injects the members avoiding `i` into the members containing `i`.
H2 is the remaining case: some intersection of two members is not a member.
-/

-- Credit: @dogaozden

namespace OMA.R_UnionClosed_union_closed_R2_H2_R1

open Classical in
/-- Families that are also intersection-closed. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

open Classical in
/-- The remaining case: `A` is not intersection-closed. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), A ≠ {∅} →
    UnionClosed.IsUnionClosed A → (∃ X ∈ A, X ≠ ∅) →
    (¬ ∃ c : Fin m → Fin 3, ∀ X Y : Finset (Fin m),
      (∀ r : Fin 3, (X.filter (fun i => c i = r)).card = (Y.filter (fun i => c i = r)).card) →
      (X ∈ A ↔ Y ∈ A)) →
    (∃ X ∈ A, ∃ Y ∈ A, X ∩ Y ∉ A) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R2.H2 := by
  intro h1 h2 m A hne hU hex hc
  by_cases h : ∀ X ∈ A, ∀ Y ∈ A, X ∩ Y ∈ A
  · exact h1 m A hne hU hex hc h
  · push_neg at h
    exact h2 m A hne hU hex hc h

end OMA.R_UnionClosed_union_closed_R2_H2_R1
