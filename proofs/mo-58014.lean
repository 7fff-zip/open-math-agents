import OMAStatements.S_mo_58014
import Mathlib

open OMA.S_mo_58014

theorem OMA.solution : type_of% @OMA.S_mo_58014.main := by
  classical
  intro P _ _
  constructor
  · let e := Fintype.equivFin P
    refine ⟨OrderEmbedding.ofMapLEIff (fun x => {i | e.symm i ≤ x}) ?_⟩
    intro x y
    change (∀ ⦃i⦄, e.symm i ≤ x → e.symm i ≤ y) ↔ x ≤ y
    constructor
    · intro h
      simpa using h (i := e x) (by simp)
    · intro h i hi
      exact hi.trans h
  intro k
  constructor
  · rintro ⟨e⟩
    refine ⟨fun i x => if i ∈ e x then 1 else 2, ?_⟩
    intro x y
    rw [← e.le_iff_le]
    change (¬ e x ⊆ e y) ↔ _
    simp
    exact not_congr e.le_iff_le.symm |>.trans Set.not_subset
  · rintro ⟨c,h⟩
    let f (x : P) : Set (Fin k) := {i | ∃ a, c i a = 1 ∧ a ≤ x}
    refine ⟨OrderEmbedding.ofMapLEIff f ?_⟩
    intro x y
    constructor
    · intro hxy
      by_contra hno
      obtain ⟨i,hix,hiy⟩ := (h x y).mp hno
      have hx : i ∈ f x := ⟨x,hix,le_rfl⟩
      obtain ⟨a,hia,hay⟩ := hxy hx
      exact (h a y).mpr ⟨i,hia,hiy⟩ hay
    · intro hxy i hi
      obtain ⟨a,ha,hax⟩ := hi
      exact ⟨a,ha,hax.trans hxy⟩
