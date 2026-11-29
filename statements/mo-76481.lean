import Mathlib

/-!
# MathOverflow 76481: abelian groups of subspaces compatible with the subspace metric

Source: https://mathoverflow.net/questions/76481
Credit: Sudharsan Rajendiran

On the set of all subspaces of `𝔽₂^n` consider the metric `d_S(A,B) = dim(A+B) - dim(A ∩ B)`.
Let `(𝒢, *)` be an abelian group with `𝒢` a set of subspaces of `𝔽₂^n` such that
`d_S(A * B, 0) = d_S(A, B)` for all `A, B ∈ 𝒢`, where `0` is the identity of `(𝒢, *)`. The question
(2011) reports the conjecture that the largest size of such a `𝒢` is `2^n` (the size `2^n` is attained
by the spans of the subsets of a fixed basis). We state: every such group has at most `2^n` elements,
and one with exactly `2^n` elements exists.

Conventions: subspaces are `Submodule (ZMod 2) (Fin n → ZMod 2)`; `A + B` is `A ⊔ B` and `A ∩ B` is
`A ⊓ B`; dimensions are `Module.finrank`. The group operation is an arbitrary `CommGroup` structure
on the subtype of `𝒢` (written multiplicatively, so the identity `0` of the question is `1` here, an
element of `𝒢` that need not be the zero subspace); the size of `𝒢` is `Nat.card`.
-/

namespace OMA.S_mo_76481

/-- The subspaces of `𝔽₂^n`. -/
abbrev Sub (n : ℕ) := Submodule (ZMod 2) (Fin n → ZMod 2)

/-- The subspace metric `d_S(A,B) = dim(A+B) - dim(A ∩ B)`. -/
noncomputable def dS {n : ℕ} (A B : Sub n) : ℕ :=
  Module.finrank (ZMod 2) ↥(A ⊔ B) - Module.finrank (ZMod 2) ↥(A ⊓ B)

/-- The compatibility condition `d_S(A * B, 1) = d_S(A, B)` for a group structure on `𝒢`. -/
def Compatible {n : ℕ} (G : Set (Sub n)) (inst : CommGroup G) : Prop :=
  letI := inst
  ∀ A B : G, dS ((A * B : G) : Sub n) ((1 : G) : Sub n) = dS (A : Sub n) (B : Sub n)

theorem main : ∀ n : ℕ,
    (∀ (G : Set (Sub n)) (inst : CommGroup G), Compatible G inst → Nat.card G ≤ 2 ^ n) ∧
    (∃ (G : Set (Sub n)) (inst : CommGroup G), Compatible G inst ∧ Nat.card G = 2 ^ n) := by
  sorry

end OMA.S_mo_76481
