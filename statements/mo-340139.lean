import Mathlib

namespace OMA.S_mo_340139

/-- MathOverflow 340139, "Lattices with trivial coinvariants for finite groups"
https://mathoverflow.net/questions/340139

Question: is there a finite group `G` and a `ℤG`-lattice `L ≠ 0` (a `ℤG`-module which is a free
abelian group of finite rank) whose coinvariants `L_G = L / IL` vanish, where `I` is the
augmentation ideal of `ℤG`?

A `ℤG`-module is an abelian group with a distributive `G`-action. `IL` is the subgroup generated
by the elements `g • x - x` (this subgroup is already a `ℤG`-submodule), so `L_G = 0` means that
these elements generate `L` as an abelian group. -/
theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G) (L : Type) (_ : AddCommGroup L)
    (_ : DistribMulAction G L),
    Module.Free ℤ L ∧ Module.Finite ℤ L ∧ Nontrivial L ∧
      AddSubgroup.closure {y : L | ∃ (g : G) (x : L), y = g • x - x} = ⊤ := by
  sorry

end OMA.S_mo_340139
