import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1

/-!
# Functoriality of restriction on the Tate–Shafarevich group `Ш(E/ℚ) → Ш(E/K)`

Step `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2.R1.H1`: for every number field `K`
and affine Weierstrass curve `E` over `ℚ`, with `φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)`,
there exists a bijective morphism of topological `G_K`-representations
`F : res φ.toMonoidHom E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`
whose induced map `H¹(G_ℚ, E(ℚ̄)) → H¹(G_K, E(K̄))` maps `E.tateShafarevich` into
`(E.baseChange K).toAffine.tateShafarevich`.

Proof outline:
1. Extract the embedding `g₀ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K` underlying
   `φ = Field.absoluteGaloisGroup.map (algebraMap ℚ K)`. Because `K/ℚ` is algebraic,
   `AlgebraicClosure K` is algebraic over `AlgebraicClosure ℚ`, so `g₀` is an isomorphism
   and induces a bijective `G_K`-equivariant morphism `F` on geometric points.
2. Unpack degree-one continuous cohomology via inhomogeneous 1-cocycles (following `DegreeOne`
   and `ShaBridge`) and prove conjugation invariance of vanishing under restriction along
   conjugate continuous homomorphisms `α₁, α₂ : H →ₜ* G_ℚ`.
3. Every infinite place `w` of `K` lies over `v := w.comap (algebraMap ℚ K)` with completion map
   `NumberField.LiesOver.completionMap : v.Completion →+* w.Completion`, and every finite place
   `w : HeightOneSpectrum (𝓞 K)` lies over `v := w.under (𝓞 ℚ)` with continuous completion map
   `v.adicCompletion ℚ →+* w.adicCompletion K` via `uniformContinuous_algebraMap_liesOver`.
   Any two embeddings `AlgebraicClosure ℚ →+* AlgebraicClosure W` automatically agree on `ℚ`,
   so they differ by an element `ρ ∈ G_ℚ`, yielding local triviality at every place of `K`.
-/

section ShaRestrictionFunctoriality

open CategoryTheory Limits ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine
  NumberField IsDedekindDomain TopRep ContRepresentation
open scoped Classical

namespace ShaResFunctorial

noncomputable section

section DegreeOne

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

private theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

private theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

private theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

private theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

section

variable (e' : K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)))
  (he' : CategoryStruct.comp (K.homologyπ (i + 1)) e'.hom =
    TopModuleCat.cokerπ (K.toCycles i (i + 1)))

include he' in
private theorem surj_aux : Function.Surjective (K.homologyπ (i + 1)) := by
  intro x
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (K.toCycles i (i + 1)) (e'.hom x)
  refine ⟨z, ?_⟩
  have h1 : e'.hom (K.homologyπ (i + 1) z) = e'.hom x := (ConcreteCategory.congr_hom he' z).trans hz
  calc K.homologyπ (i + 1) z = e'.inv (e'.hom (K.homologyπ (i + 1) z)) := by
        rw [← ConcreteCategory.comp_apply e'.hom, e'.hom_inv_id, ConcreteCategory.id_apply]
    _ = e'.inv (e'.hom x) := by rw [h1]
    _ = x := by rw [← ConcreteCategory.comp_apply, e'.hom_inv_id, ConcreteCategory.id_apply]

include he' in
private theorem zero_aux (z : K.cycles (i + 1)) (h : K.homologyπ (i + 1) z = 0) :
    ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = e'.hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom he' z).symm
  rw [h, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).mp h1

end

private def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

private theorem homologyπ_surjective : Function.Surjective (K.homologyπ (i + 1)) :=
  surj_aux K i _ (cokerIso_spec K i)

private theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z :=
  zero_aux K i _ (cokerIso_spec K i) z h

end Complex

section Rep

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

private theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

private theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

private theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]
  rfl

private theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]
  rfl

private def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

private theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp h2.symm

private theorem inhom_mul (z : cocycles X 1) (σ τ : G) :
    inhom X z (σ * τ) = inhom X z σ + X.ρ σ (inhom X z τ) := by
  have h1 := cochain_eq z σ (σ * τ)
  have h2 := inv₁ X ((homogeneousCochains X).iCycles 1 z) σ σ (σ * τ)
  rw [inv_mul_cancel, inv_mul_cancel_left] at h2
  rw [h1] at h2
  show _ = _ + X.ρ σ (((homogeneousCochains X).iCycles 1 z).1 1 τ)
  rw [h2]
  abel

private theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]
    exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

private theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _
    rw [h σ]
    abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g
    ext x
    show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext
    ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _
    rw [hf, hf]
    abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

private theorem π_one_surjective (X : TopRep k G) (x : continuousCohomology 1 X) :
    ∃ z : cocycles X 1, π X 1 z = x :=
  homologyπ_surjective (homogeneousCochains X) 0 x

private theorem map_π (φ : H →ₜ* G) (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

private theorem inhom_cocyclesMap (φ : H →ₜ* G) (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]
  rfl

private theorem inhom_of_map_eq_zero (φ : H →ₜ* G) (z : cocycles X 1)
    (h : ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0) :
    ∃ a : X, ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a := by
  rw [map_π] at h
  obtain ⟨a, ha⟩ := inhom_of_π_eq_zero _ h
  exact ⟨a, fun τ ↦ (inhom_cocyclesMap φ z τ).symm.trans (ha τ)⟩

private theorem crossed_conj {G' M : Type*} [Group G'] [AddCommGroup M] (act : G' → M →+ M)
    (hmul : ∀ a b m, act (a * b) m = act a (act b m)) (hone : ∀ m, act 1 m = m)
    (c : G' → M) (hc : ∀ a b, c (a * b) = c a + act a (c b))
    (t r s : G') (hrs : t * r = r * s) (Q : M) (hQ : c t = act t Q - Q) :
    c s = act s (act r⁻¹ (Q + c r)) - act r⁻¹ (Q + c r) := by
  have hs : s = r⁻¹ * (t * r) := by rw [hrs, inv_mul_cancel_left]
  have h1 : c 1 = 0 := by
    have := hc 1 1
    rw [mul_one, hone] at this
    exact left_eq_add.mp this
  have hinv : c r⁻¹ = -act r⁻¹ (c r) := by
    have := hc r⁻¹ r
    rw [inv_mul_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have h2 : act s (act r⁻¹ (Q + c r)) = act r⁻¹ (act t (Q + c r)) := by
    rw [← hmul, ← hmul, hs, mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
  rw [h2, hs, hc, hc, hinv, hQ]
  simp only [map_add, map_sub]
  abel

/-- Conjugation invariance of vanishing under restriction in `H¹`. -/
private theorem map_eq_zero_of_conj (α₁ α₂ : H →ₜ* G) (ρ : G)
    (hconj : ∀ τ : H, α₁ τ * ρ = ρ * α₂ τ)
    (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map α₁ (𝟙 (res (α₁ : H →* G) X)) 1).hom x = 0) :
    (ContinuousCohomology.map α₂ (𝟙 (res (α₂ : H →* G) X)) 1).hom x = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective X x
  obtain ⟨Q, hQ⟩ := inhom_of_map_eq_zero α₁ z hx
  rw [map_π]
  refine π_eq_zero_of_inhom _ (X.ρ ρ⁻¹ (Q + inhom X z ρ)) (fun τ ↦ ?_)
  rw [inhom_cocyclesMap α₂ z τ]
  exact crossed_conj (fun g ↦ (X.ρ g).toLinearMap.toAddMonoidHom)
    (fun a b m ↦ by rw [map_mul]; rfl)
    (fun m ↦ by rw [map_one]; rfl)
    (inhom X z) (fun a b ↦ inhom_mul z a b)
    (α₁ τ) ρ (α₂ τ) (hconj τ) Q (hQ τ)

private theorem inhom_cocyclesMap_general {Y : TopRep k H} (φ : H →ₜ* G)
    (f : res (φ : H →* G) X ⟶ Y) (z : cocycles X 1) (τ : H) :
    inhom Y (cocyclesMap φ f 1 z) τ = f.hom (inhom X z (φ τ)) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 1) z
  show ((homogeneousCochains Y).iCycles 1 (cocyclesMap φ f 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show f.hom (((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ)) = _
  rw [map_one]
  rfl

private theorem map_eq_zero_of_map_id_eq_zero
    {Y : TopRep k H} (α : H →ₜ* G) (f : res (α : H →* G) X ⟶ Y)
    (x : continuousCohomology 1 X)
    (hx : (ContinuousCohomology.map α (𝟙 (res (α : H →* G) X)) 1).hom x = 0) :
    (ContinuousCohomology.map α f 1).hom x = 0 := by
  obtain ⟨z, rfl⟩ := π_one_surjective X x
  obtain ⟨Q, hQ⟩ := inhom_of_map_eq_zero α z hx
  have hπ := ConcreteCategory.congr_hom (π_map α f 1) z
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  change (ContinuousCohomology.map α f 1).hom (π X 1 z) = π Y 1 (cocyclesMap α f 1 z) at hπ
  rw [hπ]
  refine π_eq_zero_of_inhom _ (f.hom Q) (fun τ ↦ ?_)
  rw [inhom_cocyclesMap_general α f z τ, hQ τ, map_sub]
  have hc : f.hom (X.ρ (α τ) Q) = Y.ρ τ (f.hom Q) := TopRep.hom_comm_apply f τ Q
  rw [hc]

end Rep

end DegreeOne

section AlgebraicClosureAndGalois

private theorem exists_algEquiv_of_ringHom {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Normal K L] (f g : L →+* M)
    (hfg : ∀ r : K, g (algebraMap K L r) = f (algebraMap K L r)) :
    ∃ ρ : L ≃ₐ[K] L, ∀ x, g x = f (ρ x) := by
  let _ : Algebra K M := (f.comp (algebraMap K L)).toAlgebra
  let f' : L →ₐ[K] M := { f with commutes' := fun _ ↦ rfl }
  let g' : L →ₐ[K] M := { g with commutes' := fun r ↦ hfg r }
  let e : L ≃ₐ[K] f'.fieldRange := AlgEquiv.ofInjectiveField f'
  have : Normal K f'.fieldRange := Normal.of_algEquiv e
  have hr : (g'.comp e.symm.toAlgHom).fieldRange = f'.fieldRange :=
    AlgHom.fieldRange_of_normal (E := f'.fieldRange) _
  have hmem (x : L) : g' x ∈ f'.range := by
    have h1 : g' x ∈ (g'.comp e.symm.toAlgHom).fieldRange := ⟨e x, by simp⟩
    rw [hr] at h1
    exact h1
  let ρ' : L →ₐ[K] L := e.symm.toAlgHom.comp
    ((g'.codRestrict f'.range hmem).comp (AlgHom.id K L))
  have hρ' (x : L) : f (ρ' x) = g x := by
    have h1 : e (ρ' x) = ⟨g' x, hmem x⟩ := e.apply_symm_apply ⟨g' x, hmem x⟩
    exact congrArg Subtype.val h1
  exact ⟨AlgEquiv.ofBijective ρ' (Algebra.IsAlgebraic.algHom_bijective ρ'), fun x ↦ (hρ' x).symm⟩

private theorem absoluteGaloisGroup_map_spec {K V : Type*} [Field K] [Field V] (f : K →+* V) :
    ∃ g₀ : AlgebraicClosure K →+* AlgebraicClosure V,
      (∀ r : K, g₀ (algebraMap K (AlgebraicClosure K) r) =
        algebraMap V (AlgebraicClosure V) (f r)) ∧
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        g₀ ((Field.absoluteGaloisGroup.map f τ).toAlgHom x) = τ.toAlgHom (g₀ x) := by
  let _ : Algebra K V := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := g.toAlgebra
  refine ⟨g, fun r ↦ g.commutes r, fun τ x ↦ ?_⟩
  exact AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x

/-- Any `ℚ`-algebra homomorphism `AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K` for a number field
`K` is bijective, since `AlgebraicClosure K` is algebraic over the algebraically closed field
`AlgebraicClosure ℚ`. -/
private theorem algHom_algClosure_bijective (K : Type) [Field K] [NumberField K]
    (g : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) : Function.Bijective g := by
  refine ⟨g.injective, fun y ↦ ?_⟩
  have hAlgQK : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  let _ : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := g.toRingHom.toAlgebra
  have hTower : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have hAlg : Algebra.IsAlgebraic (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
    Algebra.IsAlgebraic.tower_top (K := ℚ) (L := AlgebraicClosure ℚ) (A := AlgebraicClosure K)
  have hint : IsIntegral (AlgebraicClosure ℚ) y := (hAlg.isAlgebraic y).isIntegral
  have hirr : Irreducible (minpoly (AlgebraicClosure ℚ) y) := minpoly.irreducible hint
  have hdeg : (minpoly (AlgebraicClosure ℚ) y).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible (AlgebraicClosure ℚ) hirr)
  have hX : Polynomial.X - Polynomial.C (-(minpoly (AlgebraicClosure ℚ) y).coeff 0) =
      minpoly (AlgebraicClosure ℚ) y := by
    have hmon := minpoly.monic hint
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le,
      show (minpoly (AlgebraicClosure ℚ) y).coeff 1 = 1 by
        simpa [← hdeg] using hmon.leadingCoeff]
    simp [sub_eq_add_neg]
  refine ⟨-(minpoly (AlgebraicClosure ℚ) y).coeff 0, ?_⟩
  have hev : Polynomial.aeval y (minpoly (AlgebraicClosure ℚ) y) = 0 := minpoly.aeval _ y
  rw [← hX, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at hev
  exact (sub_eq_zero.mp hev).symm

/-- Construct the bijective morphism of topological `G_K`-representations
`res φ E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation`. -/
private theorem buildRepIso (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ) :
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ F : res φ.toMonoidHom E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation,
      Function.Bijective F.hom := by
  intro φ
  obtain ⟨g₀_ring, hg₀Q, hg₀_comm⟩ := absoluteGaloisGroup_map_spec (algebraMap ℚ K)
  let g₀ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { g₀_ring with
      commutes' := fun r ↦ by
        exact (hg₀Q r).trans (IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K) r).symm }
  let e_alg : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K :=
    AlgEquiv.ofBijective g₀ (algHom_algClosure_bijective K g₀)
  have hcurve : (E⁄(AlgebraicClosure K)) = ((E.baseChange K).toAffine)⁄(AlgebraicClosure K) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map,
      IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]
  let ptEq : (E⁄(AlgebraicClosure K)).Point ≃+
      (((E.baseChange K).toAffine)⁄(AlgebraicClosure K)).Point :=
    hcurve ▸ AddEquiv.refl _
  let e_pt : (E⁄(AlgebraicClosure ℚ)).Point ≃+
      (((E.baseChange K).toAffine)⁄(AlgebraicClosure K)).Point :=
    { toFun := fun P ↦ ptEq (Affine.Point.map (W' := E) e_alg.toAlgHom P)
      invFun := fun Q ↦ Affine.Point.map (W' := E) e_alg.symm.toAlgHom (ptEq.symm Q)
      left_inv := fun P ↦ by
        simp only [AddEquiv.symm_apply_apply, Affine.Point.map_map]
        have hcomp : e_alg.symm.toAlgHom.comp e_alg.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
          ext x; simp
        rw [hcomp, Affine.Point.map_id']
      right_inv := fun Q ↦ by
        dsimp only
        have hcomp : e_alg.toAlgHom.comp e_alg.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
          ext x; simp
        rw [Affine.Point.map_map, hcomp, Affine.Point.map_id', AddEquiv.apply_symm_apply]
      map_add' := fun P₁ P₂ ↦ by rw [map_add, map_add] }
  have hdisc : DiscreteTopology (res φ.toMonoidHom E.galoisRepresentation).V :=
    ⟨(res φ.toMonoidHom E.galoisRepresentation).hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  let clm : (res φ.toMonoidHom E.galoisRepresentation).V →L[ℤ]
      ((E.baseChange K).toAffine.galoisRepresentation).V :=
    { __ := e_pt.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  have hint (τ : Field.absoluteGaloisGroup K) :
      clm ∘L (res φ.toMonoidHom E.galoisRepresentation).ρ τ =
        ((E.baseChange K).toAffine.galoisRepresentation).ρ τ ∘L clm := by
    ext P
    let P' : (E⁄(AlgebraicClosure ℚ)).Point := P
    let σ : Gal(AlgebraicClosure ℚ/ℚ) := φ τ
    let τ_Q : Gal(AlgebraicClosure K/ℚ) := τ.restrictScalars ℚ
    change ptEq (Affine.Point.map (W' := E) e_alg.toAlgHom
        (Affine.Point.map (W' := E) σ.toAlgHom P')) =
      Affine.Point.map (W' := (E.baseChange K).toAffine) τ.toAlgHom
        (ptEq (Affine.Point.map (W' := E) e_alg.toAlgHom P'))
    have hptEq_map (R : (E⁄(AlgebraicClosure K)).Point) :
        Affine.Point.map (W' := (E.baseChange K).toAffine) τ.toAlgHom (ptEq R) =
          ptEq (Affine.Point.map (W' := E) τ_Q.toAlgHom R) := by
      cases R with
      | zero =>
        change Affine.Point.map _ (ptEq 0) = ptEq (Affine.Point.map _ 0)
        rw [map_zero, map_zero, map_zero, map_zero]
      | some x y h =>
        dsimp [ptEq]
        cases hcurve
        rfl
    rw [hptEq_map]
    congr 1
    rw [Affine.Point.map_map, Affine.Point.map_map]
    have hcomp : e_alg.toAlgHom.comp σ.toAlgHom = τ_Q.toAlgHom.comp e_alg.toAlgHom := by
      ext x
      exact hg₀_comm τ x
    rw [hcomp]
  let F : res φ.toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation :=
    ConcreteCategory.ofHom (C := TopRep ℤ (Field.absoluteGaloisGroup K))
      (X := res φ.toMonoidHom E.galoisRepresentation)
      (Y := (E.baseChange K).toAffine.galoisRepresentation)
      ({ __ := clm, isIntertwining' := hint } :
        (res φ.toMonoidHom E.galoisRepresentation).ρ →ⁱL
          ((E.baseChange K).toAffine.galoisRepresentation).ρ)
  exact ⟨F, e_pt.bijective⟩

end AlgebraicClosureAndGalois

section LocalTriviality

/-- If a completion `W` of `K` receives a ring homomorphism `ι : V →+* W` from a completion `V`
of `ℚ` at which `x ∈ H¹(G_ℚ, E(ℚ̄))` restricts to zero, then `(map φ F 1) x` restricts to zero
at `W`. -/
private theorem local_vanish_of_ringHom
    {K : Type} [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ)
    (F : res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)).toMonoidHom E.galoisRepresentation ⟶
      (E.baseChange K).toAffine.galoisRepresentation)
    (V W : Type) [Field V] [Algebra ℚ V] [Field W] [Algebra K W]
    (ι : V →+* W)
    (x : continuousCohomology 1 E.galoisRepresentation)
    (hxV : (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ V))
      (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K W))
      (𝟙 _) 1).hom ((ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
        F 1).hom x) = 0 := by
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let ψ_W := Field.absoluteGaloisGroup.map (algebraMap K W)
  let ψ_V := Field.absoluteGaloisGroup.map (algebraMap ℚ V)
  let ψ_VW := Field.absoluteGaloisGroup.map ι
  let α₁ : Field.absoluteGaloisGroup W →ₜ* Field.absoluteGaloisGroup ℚ := ψ_V.comp ψ_VW
  let α₂ : Field.absoluteGaloisGroup W →ₜ* Field.absoluteGaloisGroup ℚ := φ.comp ψ_W
  -- Step 1: `x` vanishes under `α₁ = ψ_V ∘ ψ_VW`.
  have hx_α₁ : (ContinuousCohomology.map α₁ (𝟙 _) 1).hom x = 0 := by
    obtain ⟨z, rfl⟩ := π_one_surjective _ x
    obtain ⟨Q, hQ⟩ := inhom_of_map_eq_zero ψ_V z hxV
    rw [map_π]
    refine π_eq_zero_of_inhom _ Q (fun τ ↦ ?_)
    rw [inhom_cocyclesMap α₁ z τ]
    exact hQ (ψ_VW τ)
  -- Step 2: `α₁` and `α₂` are conjugate in `G_ℚ`.
  obtain ⟨g_QV, _, h_QV⟩ := absoluteGaloisGroup_map_spec (algebraMap ℚ V)
  obtain ⟨g_VW, _, h_VW⟩ := absoluteGaloisGroup_map_spec ι
  obtain ⟨g_QK, _, h_QK⟩ := absoluteGaloisGroup_map_spec (algebraMap ℚ K)
  obtain ⟨g_KW, _, h_KW⟩ := absoluteGaloisGroup_map_spec (algebraMap K W)
  let j₁ : AlgebraicClosure ℚ →+* AlgebraicClosure W := g_VW.comp g_QV
  let j₂ : AlgebraicClosure ℚ →+* AlgebraicClosure W := g_KW.comp g_QK
  have hagree : ∀ r : ℚ, j₂ (algebraMap ℚ (AlgebraicClosure ℚ) r) =
      j₁ (algebraMap ℚ (AlgebraicClosure ℚ) r) := by
    intro r
    have hsub : j₂.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
        j₁.comp (algebraMap ℚ (AlgebraicClosure ℚ)) := Subsingleton.elim _ _
    exact RingHom.congr_fun hsub r
  have : Normal ℚ (AlgebraicClosure ℚ) :=
    { toIsAlgebraic := AlgebraicClosure.isAlgebraic ℚ
      splits' := fun x ↦ IsAlgClosed.splits _ }
  obtain ⟨ρ, hρ⟩ := exists_algEquiv_of_ringHom (K := ℚ) j₁ j₂ hagree
  let ρ' : Field.absoluteGaloisGroup ℚ := ρ
  have hconj (τ : Field.absoluteGaloisGroup W) : α₁ τ * ρ' = ρ' * α₂ τ := by
    apply AlgEquiv.ext
    intro u
    apply j₁.injective
    show j₁ ((α₁ τ).toAlgHom (ρ u)) = j₁ (ρ ((α₂ τ).toAlgHom u))
    have h1 : j₁ ((α₁ τ).toAlgHom (ρ u)) = τ.toAlgHom (j₁ (ρ u)) := by
      dsimp [j₁, α₁]
      rw [h_QV, h_VW]
    have h2 : j₂ ((α₂ τ).toAlgHom u) = τ.toAlgHom (j₂ u) := by
      dsimp [j₂, α₂]
      rw [h_QK, h_KW]
    rw [h1, ← hρ, ← hρ, h2]
  -- Step 3: `x` vanishes under `α₂ = φ ∘ ψ_W` by conjugation invariance.
  have hx_α₂ : (ContinuousCohomology.map α₂ (𝟙 _) 1).hom x = 0 :=
    map_eq_zero_of_conj α₁ α₂ ρ' hconj x hx_α₁
  -- Step 4: Factor `map φ F 1 ≫ map ψ_W (𝟙 _) 1` through `map α₂ (𝟙 _) 1`.
  have hfac₁ := ConcreteCategory.congr_hom (ContinuousCohomology.map_comp φ ψ_W F (𝟙 _) 1) x
  rw [ConcreteCategory.comp_apply] at hfac₁
  exact hfac₁.symm.trans (map_eq_zero_of_map_id_eq_zero α₂
    ((resFunctor ψ_W.toMonoidHom).map F ≫ 𝟙 _) x hx_α₂)

/-- For every finite place `w` of `K`, the completion `v.adicCompletion ℚ` at `v := w.under (𝓞 ℚ)`
embeds into `w.adicCompletion K`. -/
private def finiteCompletionMap (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    (w.under (𝓞 ℚ)).adicCompletion ℚ →+* w.adicCompletion K :=
  let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let hcont : Continuous (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K))) :=
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := ℚ) (L := K) v w).continuous
  (HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation ℚ)) (WithVal (w.valuation K))) hcont).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)

end LocalTriviality

end

end ShaResFunctorial

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1.H1 := by
  intro K _ _ E φ
  obtain ⟨F, hF_bij⟩ := ShaResFunctorial.buildRepIso K E
  refine ⟨F, hF_bij, fun x ↦ ?_⟩
  refine ⟨(ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_,
    (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mpr fun w ↦ ?_⟩
  · let v : InfinitePlace ℚ := w.comap (algebraMap ℚ K)
    have : w.LiesOver v := ⟨rfl⟩
    have hxV : (ContinuousCohomology.map
        (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion)) (𝟙 _) 1).hom x.val = 0 :=
      (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.property.1 v
    exact ShaResFunctorial.local_vanish_of_ringHom E F v.Completion w.Completion
      (NumberField.LiesOver.completionMap (v := v) (w := w)) x.val hxV
  · let v : HeightOneSpectrum (𝓞 ℚ) := w.under (𝓞 ℚ)
    have hxV : (ContinuousCohomology.map
        (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ))) (𝟙 _) 1).hom x.val = 0 :=
      (ContinuousCohomology.mem_tateShafarevich _ _ _ _).mp x.property.2 v
    exact ShaResFunctorial.local_vanish_of_ringHom E F (v.adicCompletion ℚ) (w.adicCompletion K)
      (ShaResFunctorial.finiteCompletionMap K w) x.val hxV

end ShaRestrictionFunctoriality
