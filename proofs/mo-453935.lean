import OMAStatements.S_mo_453935
import Mathlib

open Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453935.main) := by
  intro hall
  let f : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.1
  have hfst := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt (x := ((0,0) : ℝ × ℝ))
  have hd : HasStrictFDerivAt f ((0 : ℝ →L[ℝ] ℝ).coprod 0) (0,0) := by
    have he : ((0 : ℝ →L[ℝ] ℝ).coprod (0 : ℝ →L[ℝ] ℝ)) = 0 := by apply ContinuousLinearMap.ext; intro z; change (0:ℝ) + 0 = 0; simp
    rw [he]
    simpa [f, Pi.mul_def] using hfst.mul hfst
  obtain ⟨s, P, _, _, _, _, _, hs, _⟩ :=
    hall ℝ ℝ ℝ le_rfl f 0 0 0 0 (by simp [f]) hd (fun _ ↦ ⟨0,rfl⟩)
  have hp : ∀ᶠ p in 𝓝[>] (0 : ℝ), f (p,s p) = 0 := hs.filter_mono nhdsWithin_le_nhds
  obtain ⟨p,hzero,hpos⟩ := (hp.and self_mem_nhdsWithin).exists
  exact (mul_pos (show 0 < p from hpos) hpos).ne' hzero
