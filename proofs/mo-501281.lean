import OMAStatements.S_mo_501281

namespace OMA.P_mo_501281

theorem key (F : Subfield ℂ) (e : F ≃+* ℝ) (hF : Module.finrank F ℂ = 2) :
    ∃ f : ℂ ≃+* ℂ, F = Complex.ofRealHom.fieldRange.map (f : ℂ →+* ℂ) := by
  let g : ℝ ≃+* F := e.symm
  let φ : ℝ →+* ℂ := F.subtype.comp (g : ℝ →+* F)
  have hφF : ∀ r : ℝ, φ r ∈ F := fun r => (g r).2
  have hI : Complex.I ∉ F := by
    intro hI
    have h1 : (⟨Complex.I, hI⟩ : F) * ⟨Complex.I, hI⟩ = -1 := by
      apply Subtype.ext
      simp
    have h2 := congrArg e h1
    rw [map_mul, map_neg, map_one] at h2
    nlinarith [mul_self_nonneg (e ⟨Complex.I, hI⟩)]
  have : FiniteDimensional F ℂ := Module.finite_of_finrank_eq_succ hF
  let L : (F × F) →ₗ[F] ℂ :=
    (LinearMap.fst F F F).smulRight (1 : ℂ) + (LinearMap.snd F F F).smulRight Complex.I
  have hL : ∀ p : F × F, L p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    intro p
    simp [L, Algebra.smul_def]
    rfl
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨u, v⟩ h
    rw [hL] at h
    by_cases hv : v = 0
    · subst hv
      simp at h
      ext <;> simp [h]
    · exfalso
      apply hI
      have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
      have : Complex.I = -(u : ℂ) / v := by
        field_simp
        linear_combination h
      rw [this]
      exact F.div_mem (F.neg_mem u.2) v.2
  have hLsurj : Function.Surjective L := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hLinj
    · rw [Module.finrank_prod, Module.finrank_self, hF]
  let h : ℂ →+* ℂ :=
    { toFun := fun z => φ z.re + φ z.im * Complex.I
      map_one' := by simp
      map_mul' := by
        intro z w
        simp only [Complex.mul_re, Complex.mul_im, map_sub, map_mul, map_add]
        linear_combination (-(φ z.im * φ w.im)) * Complex.I_sq
      map_zero' := by simp
      map_add' := by
        intro z w
        simp only [Complex.add_re, Complex.add_im, map_add]
        ring }
  have hh : ∀ z : ℂ, h z = φ z.re + φ z.im * Complex.I := fun _ => rfl
  have hsurj : Function.Surjective h := by
    intro y
    obtain ⟨⟨u, v⟩, huv⟩ := hLsurj y
    refine ⟨⟨e u, e v⟩, ?_⟩
    rw [hh, ← huv, hL]
    simp [φ, g]
  refine ⟨RingEquiv.ofBijective h ⟨h.injective, hsurj⟩, ?_⟩
  ext x
  simp only [Subfield.mem_map, RingHom.mem_fieldRange, Complex.ofRealHom_eq_coe]
  constructor
  · intro hx
    refine ⟨(e ⟨x, hx⟩ : ℂ), ⟨e ⟨x, hx⟩, rfl⟩, ?_⟩
    show h (e ⟨x, hx⟩ : ℂ) = x
    rw [hh]
    simp [φ, g]
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    show h (r : ℂ) ∈ F
    rw [hh]
    simpa using hφF r

end OMA.P_mo_501281

theorem OMA.solution : type_of% @OMA.S_mo_501281.main := by
  rintro F ⟨e⟩ hF
  exact OMA.P_mo_501281.key F e hF
