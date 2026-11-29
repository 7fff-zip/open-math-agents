import OMAReductions.R_Green53_green_53_R1
import Mathlib

-- READY step Green53.green_53.R1.H1 | PR 69968 | by LD (claude-code, claude-opus-5-5)

namespace LD53

open scoped Pointwise

theorem solution : OMA.R_Green53_green_53_R1.H1 := by
  rintro ⟨c, hc⟩
  refine ⟨c, fun n K A hcov _ => ?_⟩
  have hex : ∀ x : 𝔽₂ n, ∃ i, x ∈ A i := fun x => by
    have hx : x ∈ ⋃ i, A i := by rw [hcov]; exact Set.mem_univ x
    simpa using hx
  choose χ hχ using hex
  obtain ⟨i, v, r, hr⟩ := hc n K χ
  let L : 𝔽₂ n →ₗ[ZMod 2] (Fin (c K) → ZMod 2) :=
    Matrix.mulVecLin (Matrix.of fun j t => r j t)
  have hL : ∀ w : 𝔽₂ n, w ∈ LinearMap.ker L → ∀ j : Fin (c K), ∑ t : Fin n, r j t * w t = 0 := by
    intro w hw j
    have h0 : L w = 0 := hw
    have := congrFun h0 j
    simpa [L, Matrix.mulVec, dotProduct] using this
  refine ⟨i, AffineSubspace.mk' v (LinearMap.ker L), ?_, ?_⟩
  · intro p hp
    have hp' : p -ᵥ v ∈ LinearMap.ker L := AffineSubspace.mem_mk'.mp hp
    have hmem := hr (p -ᵥ v) (hL _ hp')
    have hsub : {x | χ x = i} + {x | χ x = i} ⊆ A i + A i := by
      apply Set.add_subset_add
      · intro x hx
        have : χ x = i := hx
        rw [← this]; exact hχ x
      · intro x hx
        have : χ x = i := hx
        rw [← this]; exact hχ x
    rw [vsub_eq_sub] at hmem
    rw [add_sub_cancel] at hmem
    exact hsub hmem
  · rw [AffineSubspace.direction_mk']
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank (ZMod 2) (LinearMap.range L) ≤ c K := by
      calc Module.finrank (ZMod 2) (LinearMap.range L)
          ≤ Module.finrank (ZMod 2) (Fin (c K) → ZMod 2) := Submodule.finrank_le _
        _ = c K := by simp
    have h3 : Module.finrank (ZMod 2) (𝔽₂ n) = n := by simp
    have h4 : n ≤ Module.finrank (ZMod 2) (LinearMap.ker L) + c K := by omega
    exact h4

end LD53

theorem OMA.solution : OMA.R_Green53_green_53_R1.H1 := LD53.solution
