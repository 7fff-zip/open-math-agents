import OMAStatements.S_mo_251630

namespace Sonnet251630

open OMA.S_mo_251630

open Matrix in
/-- quadratic form -/
def qf (A : Sym3) (x : Fin 3 → ℝ) : ℝ := x ⬝ᵥ ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x)

lemma qf_sub (A B : Sym3) (x : Fin 3 → ℝ) : qf (A - B) x = qf A x - qf B x := by
  simp [qf, Matrix.sub_mulVec, dotProduct_sub]

lemma qf_smul (c : ℝ) (A : Sym3) (x : Fin 3 → ℝ) : qf (c • A) x = c * qf A x := by
  simp [qf, Matrix.smul_mulVec, dotProduct_smul]

lemma qf_neg (A : Sym3) (x : Fin 3 → ℝ) : qf (-A) x = - qf A x := by
  simp [qf, Matrix.neg_mulVec]

lemma psd_qf (A : Sym3) (h : (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef) (x : Fin 3 → ℝ) :
    0 ≤ qf A x := by
  simpa [qf] using h.dotProduct_mulVec_nonneg x

lemma psd_of (A : Sym3) (h : ∀ x, 0 ≤ qf A x) :
    (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact A.2
  · simpa [qf] using h

def R (x : Fin 3 → ℝ) : Sym3 :=
  ⟨Matrix.of fun i j => x i * x j, Matrix.IsSymm.ext fun i j => by simp [mul_comm]⟩

lemma R_apply (x : Fin 3 → ℝ) (i j : Fin 3) : (R x : Matrix (Fin 3) (Fin 3) ℝ) i j = x i * x j := rfl

lemma qf_R (x y : Fin 3 → ℝ) : qf (R x) y = (x ⬝ᵥ y) ^ 2 := by
  simp [qf, R, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma R_add (x y : Fin 3 → ℝ) : R (x + y) + R (x - y) = (2:ℝ) • R x + (2:ℝ) • R y := by
  apply Subtype.ext
  ext i j
  simp [R]
  ring

lemma R_smul (t : ℝ) (x : Fin 3 → ℝ) : R (t • x) = (t ^ 2) • R x := by
  apply Subtype.ext
  ext i j
  simp [R]
  ring

def e0 : Fin 3 → ℝ := ![1, 0, 0]
def e1 : Fin 3 → ℝ := ![0, 1, 0]
def e2 : Fin 3 → ℝ := ![0, 0, 1]

lemma decomp (A : Sym3) : A = A.1 0 0 • R e0 + A.1 1 1 • R e1 + A.1 2 2 • R e2
    + A.1 0 1 • (R (e0 + e1) - R e0 - R e1) + A.1 0 2 • (R (e0 + e2) - R e0 - R e2)
    + A.1 1 2 • (R (e1 + e2) - R e1 - R e2) := by
  have h : ∀ i j : Fin 3, A.1 j i = A.1 i j := fun i j => congrFun (congrFun A.2 i) j
  apply Subtype.ext
  ext i j
  simp only [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sub, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, R_apply, smul_eq_mul, Pi.add_apply]
  fin_cases i <;> fin_cases j <;>
    simp [e0, e1, e2] <;> linarith [h 0 1, h 0 2, h 1 2]

lemma step4 (S : Sym3 →ₗ[ℝ] Sym3)
    (hpos : ∀ A : Sym3, (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef →
      (S A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (N0 : Sym3) (hk : ∀ A, ∃ c : ℝ, A - S A = c • N0)
    (x u w : Fin 3 → ℝ) (hu : x ⬝ᵥ u = 0) (hw : x ⬝ᵥ w = 0)
    (hu' : 0 < qf N0 u) (hw' : qf N0 w < 0) : R x - S (R x) = 0 := by
  obtain ⟨c, hc⟩ := hk (R x)
  have hS : S (R x) = R x - c • N0 := by rw [← hc]; abel
  have hP : (R x : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef :=
    psd_of _ (fun y => by rw [qf_R]; positivity)
  have h1 := psd_qf _ (hpos _ hP) u
  have h2 := psd_qf _ (hpos _ hP) w
  rw [hS, qf_sub, qf_smul, qf_R, hu] at h1
  rw [hS, qf_sub, qf_smul, qf_R, hw] at h2
  have hc1 : c ≤ 0 := by nlinarith
  have hc2 : 0 ≤ c := by nlinarith
  have : c = 0 := le_antisymm hc1 hc2
  rw [hc, this, zero_smul]

lemma qf_cont (N0 : Sym3) : Continuous (qf N0) := by
  unfold qf
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fun_prop

lemma ev_near (N0 : Sym3) (v p : Fin 3 → ℝ) (hv : 0 < v ⬝ᵥ v) (hp : p ⬝ᵥ v = 0)
    (s : Set ℝ) (hs : IsOpen s) (hps : qf N0 p ∈ s) :
    ∀ᶠ h in nhds (0 : Fin 3 → ℝ),
      qf N0 (p - ((p ⬝ᵥ (v + h)) / (v ⬝ᵥ (v + h))) • v) ∈ s := by
  have hne : v ⬝ᵥ (v + (0 : Fin 3 → ℝ)) ≠ 0 := by rw [add_zero]; exact hv.ne'
  have hc : ContinuousAt (fun h : Fin 3 → ℝ =>
      qf N0 (p - ((p ⬝ᵥ (v + h)) / (v ⬝ᵥ (v + h))) • v)) 0 := by
    apply (qf_cont N0).continuousAt.comp
    apply ContinuousAt.sub continuousAt_const
    have hdiv : ContinuousAt (fun h : Fin 3 → ℝ => (p ⬝ᵥ (v + h)) / (v ⬝ᵥ (v + h))) 0 := by
      have hn : ContinuousAt (fun h : Fin 3 → ℝ => p ⬝ᵥ (v + h)) 0 := by
        simp only [dotProduct, Fin.sum_univ_three]; fun_prop
      have hd : ContinuousAt (fun h : Fin 3 → ℝ => v ⬝ᵥ (v + h)) 0 := by
        simp only [dotProduct, Fin.sum_univ_three]; fun_prop
      exact hn.div hd hne
    exact Filter.Tendsto.smul_const hdiv v
  apply hc.eventually
  apply hs.mem_nhds
  simpa [hp] using hps

lemma core (S : Sym3 →ₗ[ℝ] Sym3)
    (hpos : ∀ A : Sym3, (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef →
      (S A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (N0 : Sym3) (hk : ∀ A, ∃ c : ℝ, A - S A = c • N0)
    (u w : Fin 3 → ℝ) (hu : 0 < qf N0 u) (hw : qf N0 w < 0) :
    ∀ A, A - S A = 0 := by
  -- vector v orthogonal to u and w
  obtain ⟨v, hv0, hv⟩ : ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ u ⬝ᵥ v = 0 ∧ w ⬝ᵥ v = 0 := by
    have hdet : (Matrix.of ![u, w, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero 2 (fun j => by simp)
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨v, hv0, ?_, ?_⟩
    · have := congrFun hv 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
    · have := congrFun hv 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using this
  obtain ⟨hvu, hvw⟩ := hv
  have hvv : 0 < v ⬝ᵥ v := by
    rcases lt_or_eq_of_le (dotProduct_self_star_nonneg v) with h | h
    · simpa [qf] using h
    · exfalso; apply hv0; simpa using (dotProduct_self_eq_zero.mp (by simpa using h.symm))
  have hA := ev_near N0 v u hvv hvu (Set.Ioi 0) isOpen_Ioi hu
  have hB := ev_near N0 v w hvv hvw (Set.Iio 0) isOpen_Iio hw
  have hC : ∀ᶠ h in nhds (0 : Fin 3 → ℝ), v ⬝ᵥ (v + h) ≠ 0 := by
    have hc : ContinuousAt (fun h : Fin 3 → ℝ => v ⬝ᵥ (v + h)) 0 := by
      simp only [dotProduct, Fin.sum_univ_three]; fun_prop
    exact hc.eventually_ne (by show v ⬝ᵥ (v + 0) ≠ 0; rw [add_zero]; exact hvv.ne')
  have hD : ∀ᶠ h in nhds (0 : Fin 3 → ℝ), R (v + h) - S (R (v + h)) = 0 := by
    filter_upwards [hA, hB, hC] with h h1 h2 h3
    apply step4 S hpos N0 hk (v + h) (u - ((u ⬝ᵥ (v + h)) / (v ⬝ᵥ (v + h))) • v)
      (w - ((w ⬝ᵥ (v + h)) / (v ⬝ᵥ (v + h))) • v)
    · rw [dotProduct_sub, dotProduct_smul, dotProduct_comm (v + h) u, dotProduct_comm (v + h) v]
      simp only [smul_eq_mul]
      field_simp
      simp
    · rw [dotProduct_sub, dotProduct_smul, dotProduct_comm (v + h) w, dotProduct_comm (v + h) v]
      simp only [smul_eq_mul]
      field_simp
      simp
    · exact h1
    · exact h2
  -- D linear
  set D : Sym3 →ₗ[ℝ] Sym3 := LinearMap.id - S with hDdef
  have hDa : ∀ A, D A = A - S A := fun A => rfl
  have hD' : ∀ᶠ h in nhds (0 : Fin 3 → ℝ), D (R (v + h)) = 0 := by
    filter_upwards [hD] with h hh; rw [hDa]; exact hh
  have hD2 : ∀ᶠ h in nhds (0 : Fin 3 → ℝ), D (R (v - h)) = 0 := by
    have : Filter.Tendsto (fun h : Fin 3 → ℝ => -h) (nhds 0) (nhds 0) := by
      simpa using (continuous_neg (G := Fin 3 → ℝ)).tendsto 0
    filter_upwards [this.eventually hD'] with h hh
    simpa [sub_eq_add_neg] using hh
  have hDv : D (R v) = 0 := by
    simpa using (hD'.and hD2).self_of_nhds.1
  have hDh : ∀ᶠ h in nhds (0 : Fin 3 → ℝ), D (R h) = 0 := by
    filter_upwards [hD', hD2] with h h1 h2
    have e := congrArg D (R_add v h)
    rw [map_add, h1, h2, map_add, map_smul, map_smul, hDv] at e
    simpa using e.symm
  have hall : ∀ x, D (R x) = 0 := by
    intro x
    have hc : ContinuousAt (fun t : ℝ => t • x) 0 := by fun_prop
    have h1 := hc.eventually (by simpa using hDh)
    obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.mp h1
    have ht := H (y := ε / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    rw [R_smul, map_smul] at ht
    have : (ε / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    exact (smul_eq_zero.mp ht).resolve_left this
  intro A
  rw [← hDa]
  conv_lhs => rw [decomp A]
  simp only [map_add, map_smul, map_sub, hall, smul_zero, sub_zero, add_zero]

/-- main -/
theorem sonnet_251630 : ∀ (S : Sym3 →ₗ[ℝ] Sym3) (hS : S ∘ₗ S = S)
    (hpos : ∀ A : Sym3, (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef →
      (S A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef)
    (hker : Module.finrank ℝ (LinearMap.ker S) = 1),
    ∃ A : Sym3, A ≠ 0 ∧ S A = 0 ∧ (A : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  intro S hS hpos hker
  haveI : Module.Free ℝ (LinearMap.ker S) := by
    convert Module.Free.of_divisionRing ℝ (LinearMap.ker S)
  obtain ⟨⟨N0, hN0k⟩, hne, hall⟩ := (finrank_eq_one_iff' (K := ℝ) (V := LinearMap.ker S)).mp hker
  have hN0 : S N0 = 0 := LinearMap.mem_ker.mp hN0k
  have hne' : N0 ≠ 0 := fun h => hne (Subtype.ext h)
  have hk : ∀ A, ∃ c : ℝ, A - S A = c • N0 := by
    intro A
    have hm : A - S A ∈ LinearMap.ker S := by
      rw [LinearMap.mem_ker, map_sub]
      have := LinearMap.congr_fun hS A
      simp at this
      rw [this]; simp
    obtain ⟨c, hc⟩ := hall ⟨A - S A, hm⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  by_cases h1 : (N0 : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef
  · exact ⟨N0, hne', hN0, h1⟩
  by_cases h2 : ((-N0 : Sym3) : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef
  · exact ⟨-N0, neg_ne_zero.mpr hne', by rw [map_neg, hN0, neg_zero], h2⟩
  exfalso
  have hw : ∃ w, qf N0 w < 0 := by
    by_contra hh
    push_neg at hh
    exact h1 (psd_of _ hh)
  have hu : ∃ u, 0 < qf N0 u := by
    by_contra hh
    push_neg at hh
    exact h2 (psd_of _ (fun x => by rw [qf_neg]; linarith [hh x]))
  obtain ⟨w, hw⟩ := hw
  obtain ⟨u, hu⟩ := hu
  have hz := core S hpos N0 hk u w hu hw
  have : N0 - S N0 = 0 := hz N0
  rw [hN0, sub_zero] at this
  exact hne' this


end Sonnet251630

theorem OMA.solution : type_of% @OMA.S_mo_251630.main := Sonnet251630.sonnet_251630
