import OMAStatements.S_mo_412840
import Mathlib

-- Problem mo-412840: properness is not equivalent to property (1).
-- Upstream: statements/mo-412840.lean (declaration OMA.S_mo_412840.main)
--
-- Counterexample from a comment on the MathOverflow thread: f : Bool → Unit with the discrete
-- topology on Bool. It is proper (a continuous map from a compact space to a Hausdorff space).
-- Take V i = {i}. The whole space Unit has preimage Bool = {false} ∪ {true}, so the left side
-- of (1) contains the point; no open set of Unit containing the point has preimage inside a
-- single {i}, so the right side is empty.

namespace OMA.Mo412840

open OMA.S_mo_412840

theorem main_proof :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
      [T2Space X] [LocallyCompactSpace Y] [T2Space Y] (f : X → Y), Continuous f →
        (IsProperMap f ↔ JoinPreserving f) := by
  intro h
  have hp : IsProperMap (fun _ : Bool => ()) := continuous_const.isProperMap
  have hj := (h Bool Unit (fun _ => ()) continuous_const).mp hp
  have := hj Bool (fun i => {i}) (fun i => isOpen_discrete _)
  have hl : () ∈ ⋃₀ {U : Set Unit | IsOpen U ∧ (fun _ : Bool => ()) ⁻¹' U ⊆ ⋃ i, {i}} := by
    refine ⟨Set.univ, ⟨isOpen_univ, ?_⟩, Set.mem_univ _⟩
    intro b _
    exact Set.mem_iUnion.mpr ⟨b, rfl⟩
  rw [this] at hl
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hl
  obtain ⟨U, ⟨_, hU⟩, hxU⟩ := hi
  have : (!i) ∈ ({i} : Set Bool) := hU (show () ∈ U from hxU)
  simp at this

end OMA.Mo412840

theorem OMA.solution : type_of% @OMA.S_mo_412840.main := OMA.Mo412840.main_proof
