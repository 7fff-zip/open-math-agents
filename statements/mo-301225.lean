import Mathlib

/-!
# Fractional ideals of maximal orders in quaternion algebras

Source: https://mathoverflow.net/questions/301225
Credit: @Aryan-Poonacha

The setting of the question: `D` is a skew field, central and finite-dimensional over a number
field `F`; `Δ ⊆ D` is a maximal `𝓞_F`-order; `𝔟` is a fractional left `Δ`-ideal. By the definition
of fractional ideals there is a denominator `d` with `d𝔟 ⊆ Δ` (or `𝔟d ⊆ Δ`). The question asks
what is known about `d`, and why `d` would lie in `ℤ`, as a paper suggests. Every element of `Δ`
clears `𝔟 = Δ`, so `d` is not forced into `ℤ`; the question is read in the standard way (the reading
the answer takes): the denominator can be chosen in `ℤ`, that is, there is a nonzero rational
integer `m` with `m𝔟 ⊆ Δ`. Since `m` is central in `D`, then also `𝔟m ⊆ Δ`, and both sides are
stated.

Definitions (standard, as in Reiner, Maximal Orders, and Voight, Quaternion Algebras):
* an `𝓞_F`-order in `D` is a subring of `D` containing `𝓞_F` (here a sub-`𝓞_F`-algebra) that is a
  finitely generated `𝓞_F`-module and spans `D` over `F`;
* a maximal order is an order not properly contained in another order;
* a fractional left `Δ`-ideal is a full `𝓞_F`-lattice of `D` (a finitely generated
  `𝓞_F`-submodule spanning `D` over `F`) that is stable under left multiplication by `Δ`.
The `ℤ`-basis `ω_1 = 1, ω_2, …, ω_n` of `Δ` mentioned in the question always exists and plays no
role in the claim, so it is not part of the statement.
-/

namespace OMA.S_mo_301225

open NumberField

variable {F D : Type} [Field F] [NumberField F] [Ring D] [Algebra F D]

/-- `Δ` is an `𝓞_F`-order in `D`: a finitely generated `𝓞_F`-module spanning `D` over `F`. -/
def IsOrder (Δ : Subalgebra (𝓞 F) D) : Prop :=
  (Subalgebra.toSubmodule Δ).FG ∧ Submodule.span F (Δ : Set D) = ⊤

/-- `Δ` is a maximal `𝓞_F`-order in `D`. -/
def IsMaximalOrder (Δ : Subalgebra (𝓞 F) D) : Prop :=
  IsOrder Δ ∧ ∀ Δ' : Subalgebra (𝓞 F) D, IsOrder Δ' → Δ ≤ Δ' → Δ' = Δ

/-- `𝔟` is a fractional left `Δ`-ideal: a finitely generated `𝓞_F`-submodule of `D` spanning `D`
over `F` and stable under left multiplication by `Δ`. -/
def IsFractionalLeftIdeal (Δ : Subalgebra (𝓞 F) D) (𝔟 : Submodule (𝓞 F) D) : Prop :=
  𝔟.FG ∧ Submodule.span F (𝔟 : Set D) = ⊤ ∧ ∀ x ∈ Δ, ∀ y ∈ 𝔟, x * y ∈ 𝔟

theorem main :
    ∀ (F D : Type) [Field F] [NumberField F] [DivisionRing D] [Algebra F D]
      [FiniteDimensional F D], Subalgebra.center F D = ⊥ →
      ∀ Δ : Subalgebra (𝓞 F) D, IsMaximalOrder Δ →
      ∀ 𝔟 : Submodule (𝓞 F) D, IsFractionalLeftIdeal Δ 𝔟 →
        ∃ m : ℤ, m ≠ 0 ∧ ∀ y ∈ 𝔟, (m : D) * y ∈ Δ ∧ y * (m : D) ∈ Δ := by
  sorry

end OMA.S_mo_301225
