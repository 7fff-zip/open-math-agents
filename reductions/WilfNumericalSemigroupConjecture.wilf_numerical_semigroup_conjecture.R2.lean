import FormalConjectures.Wikipedia.WilfNumericalSemigroupConjecture

/-!
# Wilf's conjecture: split off maximal embedding dimension

H1 is the case `m(S) ≤ e(S)`, where `m(S)` is the multiplicity (least positive element);
since always `e(S) ≤ m(S)`, these are the semigroups of maximal embedding dimension.
There the multiples `0, m, 2m, …` below the conductor already give `n(S) ≥ ⌈c/m⌉`.
H2 is the open case `e(S) < m(S)`.
-/

-- Credit: @dogaozden

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2

open AddSubmonoid WilfNumericalSemigroupConjecture

/-- Maximal embedding dimension: the multiplicity is at most the embedding dimension. -/
def H1 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    sInf {x : ℕ | 0 < x ∧ x ∈ S} ≤ S.embeddingDim →
    S.conductor ≤ S.embeddingDim * sporadicCount S

/-- The open case: embedding dimension strictly below the multiplicity. -/
def H2 : Prop :=
  ∀ S : AddSubmonoid ℕ, S.IsNumericalSemigroup →
    S.embeddingDim < sInf {x : ℕ | 0 < x ∧ x ∈ S} →
    S.conductor ≤ S.embeddingDim * sporadicCount S

theorem main : H1 → H2 → type_of% @WilfNumericalSemigroupConjecture.wilf_numerical_semigroup_conjecture := by
  intro h1 h2 S hS
  rcases le_or_gt (sInf {x : ℕ | 0 < x ∧ x ∈ S}) S.embeddingDim with h | h
  · exact h1 S hS h
  · exact h2 S hS h

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2
