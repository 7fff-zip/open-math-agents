import Mathlib

/-!
# A natural bijection between join- and meet-irreducibles?

Source: https://mathoverflow.net/questions/427616
Problem by user 19864 (MathOverflow; CC BY-SA 4.0).

A finite modular lattice has as many join-irreducible as meet-irreducible
elements. The question asks whether there is a natural bijection between the
two sets. A natural bijection, defined from the lattice structure alone, would
commute with every lattice automorphism. The statement below asks for such an
automorphism-equivariant bijection in every finite modular lattice.
-/

namespace OMA.S_mo_427616

/-- Every finite modular lattice admits a bijection from its join-irreducible
elements to its meet-irreducible elements that commutes with all lattice
automorphisms. -/
theorem main : ∀ (L : Type) [Lattice L] [IsModularLattice L] [Finite L],
    ∃ f : {a : L // SupIrred a} ≃ {a : L // InfIrred a},
      ∀ (σ : L ≃o L) (j j' : {a : L // SupIrred a}),
        (j' : L) = σ j → (f j' : L) = σ (f j) := by
  sorry

end OMA.S_mo_427616
