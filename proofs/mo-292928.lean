import OMAStatements.S_mo_292928
import Mathlib

/-!
`J ⊆ Ann(Ann(J))` always holds. If every principal `I ⊆ Ann(Ann(J))` lies in `J`, apply this to
`I = (t)` for each `t ∈ Ann(Ann(J))`; conversely, if `Ann(Ann(J)) = J` there is nothing to
prove. This is the argument given in a comment on the question.
-/

namespace OMA.P292928

lemma le_ann_ann {R : Type} [CommRing R] (J : Ideal R) :
    J ≤ Submodule.annihilator (Submodule.annihilator J : Ideal R) := by
  intro j hj
  rw [Submodule.mem_annihilator]
  intro r hr
  rw [Submodule.mem_annihilator] at hr
  have := hr j hj
  simpa [smul_eq_mul, mul_comm] using this

end OMA.P292928

open OMA.P292928 in
theorem OMA.solution : type_of% @OMA.S_mo_292928.main := by
  intro R _ J
  constructor
  · intro h
    refine le_antisymm (fun t ht => ?_) (le_ann_ann J)
    have := h (Ideal.span {t}) ⟨⟨t, rfl⟩⟩ ((Ideal.span_singleton_le_iff_mem _).2 ht)
    exact (Ideal.span_singleton_le_iff_mem _).1 this
  · intro h I _ hI
    rwa [h] at hI
