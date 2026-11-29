import Mathlib

/-!
# MathOverflow 359928: maximal partite subsets of edges of a hypergraph

Source: https://mathoverflow.net/questions/359928
Credit: Sudharsan Rajendiran

A partition of a nonempty set `X` is a family of pairwise disjoint subsets with union `X`. For a
hypergraph `H = (V, E)` with `V ≠ ∅` and `⋃ E = V`, a partition `𝔓` of `V` is splitting if
`|e ∩ P| = 1` for all `e ∈ E` and `P ∈ 𝔓`; `H` is partite if it has a splitting partition.
For `E₁ ⊆ E` the induced subhypergraph is `H|E₁ = (⋃ E₁, E₁)`. The question asks whether
there is always `E₁ ⊆ E` with `H|E₁` partite such that `H|E₂` is not partite for every
`E₂ ⊆ E` strictly containing `E₁`. We state the positive answer.

Conventions: `V` is an arbitrary (possibly infinite) type and edges are arbitrary subsets.
`|e ∩ P| = 1` means `e ∩ P` is a singleton. Following the definition of a partition, an edge set
`E₁` with empty union (e.g. `E₁ = ∅`) is not partite.
-/

namespace OMA.S_mo_359928

variable {V : Type}

/-- `𝔓` is a partition of the nonempty set `X`. -/
def IsPartition (X : Set V) (𝔓 : Set (Set V)) : Prop :=
  X.Nonempty ∧ ⋃₀ 𝔓 = X ∧ ∀ P ∈ 𝔓, ∀ Q ∈ 𝔓, P ≠ Q → Disjoint P Q

/-- The hypergraph `(⋃ E₁, E₁)` is partite: some partition of `⋃ E₁` meets every edge of `E₁`
in exactly one point in every block. -/
def IsPartite (E₁ : Set (Set V)) : Prop :=
  ∃ 𝔓, IsPartition (⋃₀ E₁) 𝔓 ∧ ∀ e ∈ E₁, ∀ P ∈ 𝔓, ∃ x, e ∩ P = {x}

theorem main :
    ∀ (V : Type) (E : Set (Set V)), Nonempty V → ⋃₀ E = Set.univ →
      ∃ E₁ ⊆ E, IsPartite E₁ ∧ ∀ E₂ ⊆ E, E₁ ⊂ E₂ → ¬ IsPartite E₂ := by
  sorry

end OMA.S_mo_359928
