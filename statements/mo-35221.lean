import Mathlib

/-!
# Does the order-power statistic F force a 1-isomorphism to an abelian group?

Source: https://mathoverflow.net/questions/35221
Credit: Sudharsan Rajendiran

A 1-isomorphism between two groups is a bijection that restricts to an isomorphism on every cyclic
subgroup on either side. For a finite group `G` let `F_G(d₁, d₂)` be the number of elements of `G`
of order `d₁` that can be written as `x ^ d₂` for some `x ∈ G`. The asker asks: if `G`
is a finite abelian group and `H` is a finite (not necessarily abelian) group with `F_G = F_H`,
must there be a 1-isomorphism between `G` and `H`? (Without the abelian hypothesis the answer is
no, by a counterexample of Tom Goodwillie of order 32.) The question is unanswered; we state the
affirmative answer the asker is probing for.

Conventions: `F G d₁ d₂` is defined for all natural numbers `d₁ d₂`, and `F_G = F_H` is equality for
all `d₁ d₂`. This is equivalent to the source version on divisors of the group order: taking
`d₂ = 1` and summing over `d₁` shows `|G| = |H|`, values off the divisors are determined by those
on divisors (`F = 0` when `d₁` does not divide the order, and the image of `x ↦ x ^ d₂` equals the
image of `x ↦ x ^ gcd(d₂, |G|)`). A bijection `φ : G ≃ H` restricts to an isomorphism on the cyclic
subgroup `zpowers g` iff it is multiplicative on it (its image is then automatically a subgroup).
-/

namespace OMA.S_mo_35221

/-- `F G d₁ d₂`: the number of elements of `G` of order `d₁` that are a `d₂`-th power in `G`. -/
noncomputable def F (G : Type) [Group G] (d₁ d₂ : ℕ) : ℕ :=
  {g : G | orderOf g = d₁ ∧ ∃ x : G, x ^ d₂ = g}.ncard

/-- `φ` is a 1-isomorphism: it is multiplicative on every cyclic subgroup of `G`, and its inverse
is multiplicative on every cyclic subgroup of `H`. -/
def IsOneIso {G H : Type} [Group G] [Group H] (φ : G ≃ H) : Prop :=
  (∀ g : G, ∀ a ∈ Subgroup.zpowers g, ∀ b ∈ Subgroup.zpowers g, φ (a * b) = φ a * φ b) ∧
    ∀ h : H, ∀ a ∈ Subgroup.zpowers h, ∀ b ∈ Subgroup.zpowers h,
      φ.symm (a * b) = φ.symm a * φ.symm b

/-- If `G` is finite abelian, `H` is finite, and `F_G = F_H`, then `G` and `H` are 1-isomorphic. -/
theorem main : ∀ (G H : Type) [CommGroup G] [Finite G] [Group H] [Finite H],
    (∀ d₁ d₂ : ℕ, F G d₁ d₂ = F H d₁ d₂) → ∃ φ : G ≃ H, IsOneIso φ := by
  sorry

end OMA.S_mo_35221
