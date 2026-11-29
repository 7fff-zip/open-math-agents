import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
   Cylinder/Estimate, LocalEnergyCylinder, Packet/RestrictedBound and SectorFromPDE.
   The PDE witness is the corrected packet energy on the three-dimensional cylinder. -/
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
namespace OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def H1 : Prop := ∀ (n : ℕ) (s : Finset (Fin (n+2) → ℤ)) (c : (Fin (n+2) → ℤ) → ℂ),
  let ξ := fun (j : Fin (n+2) → ℤ) => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  let W := fun (c : (Fin (n+2) → ℤ) → ℂ) (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let out := fun c => eLpNorm (fun q : ℝ × _ => W c q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p
  let inp := fun c => eLpNorm (W c 0) ⊤ volume^(p-2)*eLpNorm (W c 0) 2 volume^(2:ℝ)
  out c = 0 ∨ ∃ c' Z, 0 < Z ∧ eLpNorm (W c' 0) ⊤ volume = 1 ∧ out c = ENNReal.ofReal Z * out c' ∧ ENNReal.ofReal Z * inp c' = inp c

def H2 : Prop := ∀ (n : ℕ), let V := EuclideanSpace ℝ (Option (Fin (n+1)))
  let k := fun y : V => (y none + ‖y‖)/√2
  let v := fun y : V => (k y)⁻¹ • (WithLp.toLp 2 (fun i => ((y (some i):ℝ):ℂ)) : EuclideanSpace ℂ (Fin (n+1)))
  ∀ K : Set V, IsCompact K → (∀ y ∈ K, 0 < k y) → (∀ y ∈ K, ‖v y‖ ≤ 1/40) → ∀ A : ℝ, 0 ≤ A →
  ∃ C D b : ℝ, 0 < C ∧ 1 ≤ D ∧ 0 < b ∧ b ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ b →
  let J := Fin (n+2) → ℤ
  let ξ := fun j : J => (2*π/100) • (WithLp.toLp 2 (fun i => (j i : ℝ)) : Space (n+2))
  ∀ (R : Space (n+2) ≃ₗᵢ[ℝ] Space (n+2)) (s : Finset J) (c : J → ℂ),
  let y := fun j => (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSuccEquiv (n+1)).symm).symm (R (h • ξ j))
  let l := 1+log h⁻¹
  (∀ j ∈ s, y j ∈ K ∧ √(D*l)*‖v (y j)‖ ≤ A) →
  let W := fun (t : ℝ) (x : UnitAddTorus (Fin (n+2))) => ∑ j ∈ s, Complex.exp (-Complex.I * ((t*‖ξ j‖:ℝ):ℂ)) * c j * UnitAddTorus.mFourier j x
  let p := 2*(((n:ℝ)+2)/(n+1))
  let a := h*(D*l)
  0 < a ∧ 4*a ≤ 1 ∧ (eLpNorm (W 0) ⊤ volume = 1 →
  let rad := fun x : Space 3 => √((x 1)^2+(x 2)^2)
  let U := {x | a < rad x ∧ rad x < 4}
  let z := fun t r θ : ℝ => (WithLp.toLp 2 ![t,r*cos θ,r*sin θ] : Space 3)
  let γ := fun p : ℝ × ℝ => z p.1 (2*a) p.2
  ∃ (f : Space 3 → ℝ) (δ M : ℝ) (q : ℝ → ℝ), Continuous q ∧
    (∀ t ∈ Icc (1:ℝ) 2, ∀ θ, q t ≤ f (γ (t,θ))) ∧ f (z 0 (4*a) 0) ≤ M ∧
    (∃ F : Space 3 → ℝ, ContDiffOn ℝ ∞ F U ∧ (∀ x ∈ U, 0 ≤ F x ∧ Δ F x ≤ 0) ∧
      (∀ x ∈ U, f x ≤ F x) ∧ ∀ x, F x ≤ f x + 4*δ) ∧
    eLpNorm (fun q : ℝ × _ => W q.1 q.2) (.ofReal p) ((volume.restrict (Icc (1:ℝ) 2)).prod volume)^p ≤ ENNReal.ofReal ((2*π)*(∫ t in (1:ℝ)..2, q t)) ∧
    ENNReal.ofReal ((1+|log (2*a)|)^3 * (M+4*δ)) ≤ ENNReal.ofReal (C*l^(p*(3*((n:ℝ)+5)/2))) * (eLpNorm (W 0) ⊤ volume^(p-2)*eLpNorm (W 0) 2 volume^(2:ℝ)))

theorem main : H1 → H2 → OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H2 := by
  intro hom unit n
  dsimp only
  intro K hK hk hv A hA
  obtain ⟨C,D,b,hC,hD,hb,hb1,step⟩ := unit n K hK hk hv A hA
  refine ⟨C,D,b,hC,hD,hb,hb1,?_⟩
  intro h hh hsmall R s c hf
  obtain ⟨ha,ha4,_⟩ := step h hh hsmall R s c hf
  refine ⟨ha,ha4,?_⟩
  rcases hom n s c with hz | ⟨c',Z,hZ,hunit,ho,hin⟩
  all_goals dsimp only at *
  · refine ⟨0,0,0,0,continuous_const,by simp,by simp,⟨0,contDiffOn_const,?_,by simp,by simp⟩,?_,?_⟩
    · intro x _
      have : (0 : Space 3 → ℝ) = fun _ => (0:ℝ) := rfl
      rw [this, InnerProductSpace.laplacian_const]; simp
    · rw [hz]; exact zero_le
    · simp
  obtain ⟨f,δ,M,q,hq,hl,hu,⟨G,hg,hg',hl',hu'⟩,hlo,hhi⟩ := (step h hh hsmall R s c' hf).2.2 hunit
  refine ⟨Z • f,Z*δ,Z*M,Z • q,continuous_const.smul hq,fun t ht θ => mul_le_mul_of_nonneg_left (hl t ht θ) hZ.le,mul_le_mul_of_nonneg_left hu hZ.le,⟨Z • G,contDiffOn_const.smul hg,?_,fun x hx => mul_le_mul_of_nonneg_left (hl' x hx) hZ.le,?_⟩,?_,?_⟩
  · intro x hx
    have hr : Continuous (fun x : Space 3 => √((x 1)^2+(x 2)^2)) := by fun_prop
    have hop : IsOpen {x : Space 3 | h * (D * (1 + log h⁻¹)) < √((x 1)^2+(x 2)^2) ∧ √((x 1)^2+(x 2)^2) < 4} :=
      (isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)
    rw [InnerProductSpace.laplacian_smul Z ((hg x hx).contDiffAt (hop.mem_nhds hx) |>.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))]
    exact ⟨mul_nonneg hZ.le (hg' x hx).1,mul_nonpos_of_nonneg_of_nonpos hZ.le (hg' x hx).2⟩
  · intro x
    change Z*G x ≤ Z*f x + 4*(Z*δ)
    linarith only [mul_le_mul_of_nonneg_left (hu' x) hZ.le]
  · rw [ho]
    refine (mul_le_mul_of_nonneg_left hlo (zero_le)).trans ?_
    rw [← ENNReal.ofReal_mul hZ.le]
    apply ENNReal.ofReal_le_ofReal
    simp only [Pi.smul_apply,smul_eq_mul, intervalIntegral.integral_const_mul]
    apply le_of_eq; ring
  · rw [← hin]
    calc
      _ = ENNReal.ofReal Z * _ := by rw [← ENNReal.ofReal_mul hZ.le]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hhi zero_le
      _ = _ := by ac_rfl

end OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2_H2_R1
