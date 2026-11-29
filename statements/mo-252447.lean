import Mathlib

/-!
# Can graphs of bounded treewidth be covered by two graphs of bounded pathwidth?

Source: https://mathoverflow.net/questions/252447
Credit: @max-otc

Claim: there is f : ℕ → ℕ such that every finite graph G of treewidth at most k is the union
of two subgraphs H₁, H₂ of pathwidth at most f k. The affirmative direction is stated, as the question asks.
Conventions: finite graphs on a Fintype V. H₁, H₂ are graphs on the same vertex set V with H₁ ⊔ H₂ = G.
Extra isolated vertices do not change the width bound. Treewidth and pathwidth are defined by
bags of size at most w + 1 (tree or path decompositions).
-/

namespace OMA.S_mo_252447

/-- Tree decomposition of H of width at most w: a tree on `Fin m` with bags of size at most w+1. -/
def HasTreeDecomp {V : Type} (H : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (m : ℕ) (T : SimpleGraph (Fin m)) (bags : Fin m → Finset V),
    T.IsAcyclic ∧ T.Connected ∧
    (∀ v, ∃ t, v ∈ bags t) ∧
    (∀ u v, H.Adj u v → ∃ t, u ∈ bags t ∧ v ∈ bags t) ∧
    (∀ v, (T.induce {t | v ∈ bags t}).Connected) ∧
    (∀ t, (bags t).card ≤ w + 1)

/-- Path decomposition of H of width at most w: a sequence of n bags of size at most w+1,
each vertex occupying an interval of positions. -/
def HasPathDecomp {V : Type} (H : SimpleGraph V) (w : ℕ) : Prop :=
  ∃ (n : ℕ) (bags : Fin n → Finset V),
    (∀ v, ∃ i, v ∈ bags i) ∧
    (∀ u v, H.Adj u v → ∃ i, u ∈ bags i ∧ v ∈ bags i) ∧
    (∀ v (i j l : Fin n), i ≤ j → j ≤ l → v ∈ bags i → v ∈ bags l → v ∈ bags j) ∧
    (∀ i, (bags i).card ≤ w + 1)

theorem main : ∃ f : ℕ → ℕ, ∀ k : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    HasTreeDecomp G k →
    ∃ H₁ H₂ : SimpleGraph V, H₁ ⊔ H₂ = G ∧ HasPathDecomp H₁ (f k) ∧ HasPathDecomp H₂ (f k) := by
  sorry

end OMA.S_mo_252447
