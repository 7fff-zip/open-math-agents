import FormalConjectures.ErdosProblems.«13»

/-!
# Erdős Problem 13 (general arity): split off the arities with at most one summand

For r = 0 the condition forbids every element (each a divides the empty sum 0), so A is empty.
For r = 1 the condition says that A is a divisibility antichain; grouping the elements of
[1, N] by their odd parts gives at most ⌈N/2⌉ elements. Both cases give the bound
N/(r+1) + 1. H1 records these elementary arities, H2 is the remaining problem for r ≥ 2,
where r = 2 is Bedert's theorem and r ≥ 3 is open.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos13_erdos_13_variants_general_R3

open Finset

/-- The bound for the arities 0 and 1. -/
def H1 : Prop :=
  ∀ r : ℕ, r ≤ 1 → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

/-- The bound for every arity r ≥ 2. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ C : ℝ, ∀ N : ℕ, ∀ A ⊆ Icc 1 N,
    (∀ a ∈ A, ∀ (b : Fin r → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) →
    (A.card : ℝ) ≤ (N : ℝ) / (r + 1) + C

theorem main : H1 → H2 → type_of% @Erdos13.erdos_13.variants.general := by
  intro h1 h2 r
  rcases Nat.lt_or_ge r 2 with hr | hr
  · exact h1 r (by omega)
  · exact h2 r hr

end OMA.R_Erdos13_erdos_13_variants_general_R3
