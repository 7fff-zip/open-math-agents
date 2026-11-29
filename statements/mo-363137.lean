import Mathlib

/-!
# A shelling-type ordering of the partitions separating a set B

Source: https://mathoverflow.net/questions/363137
Credit: Sudharsan Rajendiran

Choose `n ∈ ℕ` and a nonempty subset `B` of `[n]`. Consider the set of partitions of `[n]` with
exactly `|B|` parts such that each part has exactly one member of `B`; say it has `t` elements.
The question: is there a way to list its elements `σ₁, ..., σ_t` so that the following holds?
If `i < k` and there exists `τ` in the partition lattice with `σᵢ, σ_k < τ`, then there exist
`j ∈ {1, ..., k - 1}` and `χ` in the partition lattice with `σⱼ, σ_k ⋖ χ ≤ τ` (`⋖` the covering
relation: `χ` is obtained by joining two parts). We state the affirmative answer, for every `n`
and every nonempty `B`.

Conventions: `[n]` is `Fin n`; partitions are `Finpartition (Finset.univ : Finset (Fin n))` with
Mathlib's refinement order (`P ≤ Q` iff every part of `P` lies in a part of `Q`) and its covering
relation `⋖`. Each part containing exactly one member of `B` already forces exactly `|B|` parts.
The listing is an injective `σ : Fin t → _` whose image is exactly the set, indices `0, ..., t - 1`.
-/

namespace OMA.S_mo_363137

/-- Every part of `P` contains exactly one member of `B`. -/
def Separates {n : ℕ} (B : Finset (Fin n)) (P : Finpartition (Finset.univ : Finset (Fin n))) :
    Prop :=
  ∀ p ∈ P.parts, (p ∩ B).card = 1

theorem main :
    ∀ (n : ℕ) (B : Finset (Fin n)), B.Nonempty →
      ∃ (t : ℕ) (σ : Fin t → Finpartition (Finset.univ : Finset (Fin n))),
        Function.Injective σ ∧ (∀ P, Separates B P ↔ ∃ i, σ i = P) ∧
        ∀ i k : Fin t, i < k → ∀ τ : Finpartition (Finset.univ : Finset (Fin n)),
          σ i < τ → σ k < τ → ∃ j < k, ∃ χ, σ j ⋖ χ ∧ σ k ⋖ χ ∧ χ ≤ τ := by
  sorry

end OMA.S_mo_363137
