import OMAStatements.S_mo_195433

open OMA.S_mo_195433 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_195433.main := by
  intro h
  let A := ZMod 2
  let B := TrivSqZeroExt A (A × A)
  let : Finite B := show Finite (A × (A × A)) from inferInstance
  obtain ⟨θ, hθ⟩ := h A B B
  let b₁ : B := inr (1, 0)
  let b₂ : B := inr (0, 1)
  let φ : B →ₗ[A] A := (LinearMap.snd A A A).comp (sndHom A (A × A))
  have h₁ : homAAct φ b₁ = 0 := by
    ext x
    change (b₁ * x).snd.2 = 0
    rw [snd_mul]
    simp [b₁]
  have h₂ : homBAct (θ φ) b₁ = 0 := by
    simpa [h₁] using (hθ φ b₁).symm
  have hz : (θ φ 1).fst = 0 := by
    have hh := congrArg (fun f : B →ₗ[B] B => (f 1).snd.1) h₂
    change ((θ φ 1) * b₁).snd.1 = 0 at hh
    rw [snd_mul] at hh
    simpa [b₁] using hh
  have h₃ : homBAct (θ φ) b₂ = 0 := by
    apply LinearMap.ext
    intro x
    change (θ φ x) * b₂ = 0
    have hx : θ φ x = x * θ φ 1 := by
      simpa [smul_eq_mul] using (θ φ).map_smul x (1 : B)
    apply TrivSqZeroExt.ext
    · rw [fst_mul]
      simp [b₂]
    · rw [snd_mul]
      have hf : (θ φ x).fst = 0 := by rw [hx, fst_mul, hz, mul_zero]
      simp [b₂, hf]
  have h₄ : homAAct φ b₂ = 0 := θ.injective (by simp [hθ, h₃])
  have hh := congrArg (fun f : B →ₗ[A] A => f 1) h₄
  change (b₂ * 1).snd.2 = 0 at hh
  simp [b₂] at hh