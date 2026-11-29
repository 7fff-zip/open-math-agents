import Mathlib

/-!
# Kelly–Ulam Reconstruction Conjecture (from OEIS A124002)

Source: https://oeis.org/A124002
Credit: @max-otc

Claim: every simple graph with n ≥ 3 vertices is reconstructible up to isomorphism from the multiset of its vertex-deleted subgraphs.
Formalization: for graphs G, H on Fin n with n ≥ 3, if there is a bijection σ of the vertices such that G minus v is isomorphic to H minus σ v for every v, then G and H are isomorphic. Having the same multiset of isomorphism classes of vertex-deleted subgraphs is equivalent to the existence of such a σ.
Not stated here: the ERN triangle T(n,k) itself and the sum identity with A000088, which the comment gives as an equivalent reformulation.
-/

namespace OMA.S_oeis_a124002

/-- The vertex-deleted subgraph of `G` obtained by removing vertex `v`. -/
def vertexDeleted {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    SimpleGraph ((({v} : Set (Fin n))ᶜ : Set (Fin n))) :=
  G.induce (({v} : Set (Fin n))ᶜ)

/-- Kelly–Ulam reconstruction conjecture. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n),
    (∃ σ : Fin n ≃ Fin n, ∀ v : Fin n,
      Nonempty (vertexDeleted G v ≃g vertexDeleted H (σ v))) →
    Nonempty (G ≃g H) := by
  sorry

end OMA.S_oeis_a124002
