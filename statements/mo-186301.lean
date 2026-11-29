import Mathlib

/-!
# Simple functions on an abstract lattice

Source: https://mathoverflow.net/questions/186301
Problem by user 6262 (MathOverflow; CC BY-SA 3.0).

For a bounded lattice `A`, let `ℝ[A]` be the real vector space with basis `A`
(here `A →₀ ℝ`), and let `I` be the subspace spanned by `⊥` and by the
modularity relations `a + b - (a ⊔ b) - (a ⊓ b)`. Define `Simp(A) = ℝ[A] / I`.
Conjecture 1 of the question asks whether the natural map `A → Simp(A)`,
`a ↦ [a]`, is injective for every bounded lattice.
-/

namespace OMA.S_mo_186301

/-- The subspace of `ℝ[A]` spanned by `⊥` and the modularity relations. -/
noncomputable def rel (A : Type) [Lattice A] [BoundedOrder A] : Submodule ℝ (A →₀ ℝ) :=
  Submodule.span ℝ ({Finsupp.single ⊥ 1} ∪
    Set.range (fun p : A × A =>
      Finsupp.single p.1 1 + Finsupp.single p.2 1
        - Finsupp.single (p.1 ⊔ p.2) 1 - Finsupp.single (p.1 ⊓ p.2) 1))

/-- The natural map `A → Simp(A) = ℝ[A] / I`. -/
noncomputable def toSimp (A : Type) [Lattice A] [BoundedOrder A] : A → (A →₀ ℝ) ⧸ rel A :=
  fun a => Submodule.Quotient.mk (Finsupp.single a 1)

/-- Conjecture 1: the natural map from a bounded lattice to its space of
simple functions is injective. -/
theorem main : ∀ (A : Type) [Lattice A] [BoundedOrder A], Function.Injective (toSimp A) := by
  sorry

end OMA.S_mo_186301
