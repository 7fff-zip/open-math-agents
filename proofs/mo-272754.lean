import OMAStatements.S_mo_272754

open scoped Manifold ContDiff

namespace OMA.P_mo_272754

/-- An element of the Jacobson radical vanishes at every point, because the kernel of the
evaluation at a point is a maximal ideal. -/
theorem vanishes (n : ℕ) (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯) (hf : f ∈ Ideal.jacobson (⊥ : Ideal C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯))
    (x : U) : f x = 0 := by
  let ev : C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
  have hmax : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev (fun r => ⟨ContMDiffMap.const r, rfl⟩)
  have hle : Ideal.jacobson (⊥ : Ideal C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯) ≤ RingHom.ker ev :=
    sInf_le ⟨bot_le, hmax⟩
  have h := hle hf
  rw [RingHom.mem_ker] at h
  exact h

end OMA.P_mo_272754

theorem OMA.solution : type_of% @OMA.S_mo_272754.main := by
  intro n U
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  ext x
  exact OMA.P_mo_272754.vanishes n U f hf x
