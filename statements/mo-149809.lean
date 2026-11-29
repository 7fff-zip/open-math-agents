import Mathlib

/-!
# A one-sided Chinese remainder theorem

Source: https://mathoverflow.net/questions/149809

We state the finite Chinese remainder criterion for submodules of a left module
over an arbitrary ring. The left regular module gives the left-ideal version.
Applying it over the opposite ring gives the right-ideal version.
-/

namespace OMA.S_mo_149809

def otherIntersection {R M ι : Type} [Ring R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (i : ι) : Submodule R M :=
  ⨅ j : { j // j ≠ i }, P j.1

theorem main :
    ∀ {R M ι : Type} [Ring R] [AddCommGroup M] [Module R M] [Fintype ι]
      (P : ι → Submodule R M),
    (∀ i, P i ⊔ otherIntersection P i = ⊤) ↔
      ∃ e : (M ⧸ (⨅ i, P i)) ≃ₗ[R] ((i : ι) → M ⧸ P i),
        ∀ m : M, e ((⨅ i, P i).mkQ m) = fun i => (P i).mkQ m := by
  sorry

end OMA.S_mo_149809

