import Mathlib

namespace OMA.S_mo_65348

/-- MathOverflow 65348, "Around the invariant basis property"
https://mathoverflow.net/questions/65348

A ring `A` has the invariant basis property (Mathlib: `InvariantBasisNumber A`) if all bases of a
finitely generated free `A`-module have the same cardinality. It is known that if, for every `n`,
every surjective endomorphism of `A^n` is bijective, then `A` has the invariant basis property.

Q1 asks whether the converse holds: if `A` has the invariant basis property, must every surjective
`A`-linear endomorphism of `A^n` be bijective (equivalently: if `e_1, …, e_n` span `A^n`, are they a
basis)? We state this converse for all rings `A : Type` with `InvariantBasisNumber A`, all `n`, and
all surjective linear endomorphisms of the free module `Fin n → A`. -/
theorem main : ∀ (A : Type) [Ring A] [InvariantBasisNumber A] (n : ℕ)
    (f : (Fin n → A) →ₗ[A] (Fin n → A)), Function.Surjective f → Function.Bijective f := by
  sorry

end OMA.S_mo_65348
