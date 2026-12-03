import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Mathlib.Tactic

/-!
# Proof of `CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.R1.H2`

Weak approximation for global norms at a finite place `v`: for any finite Galois extension `N/D`
of number fields and completion embedding `f : D_v →+* N_t`, every local norm in `D_vˣ` from `N_tˣ`
belongs to the closure of the image of global norms `N_{N/D}(Nˣ)`.
-/

namespace WeakApproxGlobalNorms

open NumberField IsDedekindDomain Filter Set
open scoped Classical NumberField Topology WithZero WithZeroTopology ValuativeRel

/-- Right-coset decomposition of a product over a finite group `G` along an injective homomorphism
`r : L →* G`, choosing `1` as representative of the trivial coset. -/
private lemma prod_over_right_cosets {G L M : Type*} [Group G] [Fintype G] [Group L] [Fintype L]
    [CommMonoid M] (r : L →* G) (hr : Function.Injective r) (k : G → M) :
    let Q := G ⧸ r.range
    let q₀ : Q := QuotientGroup.mk 1
    let τ : Q → G := fun q => if q = q₀ then 1 else q.out⁻¹
    (∏ q : Q, ∏ s : L, k (r s * τ q)) = ∏ g : G, k g := by
  classical
  intro Q q₀ τ
  let eL : L ≃ r.range := Equiv.ofBijective r.rangeRestrict
    ⟨fun a b h => hr (congrArg Subtype.val h), r.rangeRestrict_surjective⟩
  have hτ_mk : ∀ q : Q, (QuotientGroup.mk (τ q)⁻¹ : Q) = q := fun q => by
    by_cases h1 : q = q₀
    · subst h1; simp [τ, q₀]
    · simp only [τ, if_neg h1, inv_inv, QuotientGroup.out_eq']
  let e1 : Q × L ≃ G :=
    { toFun := fun p => r p.2 * τ p.1
      invFun := fun g =>
        let q : Q := QuotientGroup.mk g⁻¹
        ⟨q, eL.symm ⟨g * (τ q)⁻¹, by
          have hmk : (QuotientGroup.mk (τ q)⁻¹ : Q) = QuotientGroup.mk g⁻¹ := hτ_mk q
          have hmem := (QuotientGroup.eq (s := r.range)).mp hmk.symm
          simpa [mul_assoc] using hmem⟩⟩
      left_inv := fun ⟨q, s⟩ => by
        have hq : (QuotientGroup.mk (r s * τ q)⁻¹ : Q) = q := by
          rw [mul_inv_rev]
          have hmem : (r s)⁻¹ ∈ r.range := r.range.inv_mem (MonoidHom.mem_range.mpr ⟨s, rfl⟩)
          have heq : (QuotientGroup.mk ((τ q)⁻¹ * (r s)⁻¹) : Q) = QuotientGroup.mk (τ q)⁻¹ := by
            rw [QuotientGroup.eq]
            simpa [mul_assoc] using hmem
          exact heq.trans (hτ_mk q)
        refine Prod.ext hq ?_
        apply eL.injective
        ext
        change (eL (eL.symm ⟨r s * τ q * (τ (QuotientGroup.mk (r s * τ q)⁻¹))⁻¹, _⟩)).1 = r s
        rw [Equiv.apply_symm_apply]
        dsimp only
        rw [hq, mul_inv_cancel_right]
      right_inv := fun g => by
        dsimp only
        have h := congrArg Subtype.val
          (eL.apply_symm_apply ⟨g * (τ (QuotientGroup.mk g⁻¹))⁻¹, by
            have hmk : (QuotientGroup.mk (τ (QuotientGroup.mk g⁻¹))⁻¹ : Q) =
                QuotientGroup.mk g⁻¹ := hτ_mk _
            simpa [mul_assoc] using (QuotientGroup.eq (s := r.range)).mp hmk.symm⟩)
        change r _ = g * (τ (QuotientGroup.mk g⁻¹))⁻¹ at h
        rw [h, mul_assoc, inv_mul_cancel, mul_one] }
  rw [← Fintype.prod_prod_type (fun p : Q × L => k (r p.2 * τ p.1))]
  exact Fintype.prod_equiv e1 (fun p => k (r p.2 * τ p.1)) k (fun _ => rfl)

/-- Continuity of `Algebra.norm V : W → V` for a finite-dimensional extension of normed fields. -/
private lemma continuous_algebraNorm {V W : Type*} [NontriviallyNormedField V] [CompleteSpace V]
    [Field W] [Algebra V W] [FiniteDimensional V W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul V W] [T2Space W] :
    Continuous (Algebra.norm V (S := W)) := by
  let b := Module.finBasis V W
  have hrep : Continuous (b.equivFun : W → (Fin (Module.finrank V W) → V)) :=
    b.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hmat : Continuous (fun w : W => LinearMap.toMatrix b b (Algebra.lmul V W w)) := by
    refine continuous_matrix fun i j => ?_
    have hmul : Continuous (fun w : W => w * b j) := by
      let L : W →ₗ[V] W :=
        { toFun := fun w => w * b j
          map_add' := fun x y => add_mul x y (b j)
          map_smul' := fun c x => by simp [Algebra.smul_mul_assoc] }
      exact L.continuous_of_finiteDimensional
    have hcoord : Continuous (fun w : W => b.equivFun (w * b j) i) :=
      (continuous_apply i).comp (hrep.comp hmul)
    simpa [LinearMap.toMatrix_apply] using hcoord
  have heq : (Algebra.norm V (S := W) : W → V) =
      fun w => Matrix.det (LinearMap.toMatrix b b (Algebra.lmul V W w)) := by
    funext w
    exact Algebra.norm_eq_matrix_det b w
  rw [heq]
  exact hmat.matrix_det

/-- If `g : Gal(N/D)` preserves the set `{x ∈ N | v_t(x) < 1}`, then `g` preserves `t.valuation N`
and extends by continuity to a `V`-automorphism of `W = t.adicCompletion N`. -/
private lemma mem_range_restrict_of_isEquiv {D N : Type} [Field D] [NumberField D]
    [Field N] [NumberField N] [Algebra D N] [FiniteDimensional D N] [IsGalois D N]
    (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)) [t.asIdeal.LiesOver v.asIdeal]
    (f : v.adicCompletion D →+* t.adicCompletion N) (hf : Continuous f)
    (hc : ∀ c : D, f (algebraMap D _ c) = algebraMap N _ (algebraMap D N c))
    (g : Gal(N/D))
    (hval : ∀ x : N, Valued.v (algebraMap N (t.adicCompletion N) (g x)) < 1 ↔
      Valued.v (algebraMap N (t.adicCompletion N) x) < 1) :
    letI : Algebra (v.adicCompletion D) (t.adicCompletion N) := f.toAlgebra
    letI : Algebra D (t.adicCompletion N) :=
      ((algebraMap N (t.adicCompletion N)).comp (algebraMap D N)).toAlgebra
    letI : IsScalarTower D (v.adicCompletion D) (t.adicCompletion N) :=
      IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
    letI : IsScalarTower D N (t.adicCompletion N) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    g ∈ ((AlgEquiv.restrictNormalHom (F := D) (K₁ := t.adicCompletion N) N).comp
      (AlgEquiv.restrictScalarsHom (R := D) (S := v.adicCompletion D)
        (A := t.adicCompletion N))).range := by
  let V := v.adicCompletion D
  let W := t.adicCompletion N
  let _ : Algebra V W := f.toAlgebra
  let _ : Algebra D W := ((algebraMap N W).comp (algebraMap D N)).toAlgebra
  let _ : IsScalarTower D V W := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  let _ : IsScalarTower D N W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j := algebraMap N W
  have hj_val : ∀ x : N, Valued.v (j x) = t.valuation N x := fun x => by
    change Valued.v (x : t.adicCompletion N) = t.valuation N x
    exact HeightOneSpectrum.adicCompletion.valued_coe N t x
  -- Show `g` maps `t.asIdeal` to `t.asIdeal`, hence preserves `t.valuation N`.
  have htv : ∀ x : N, t.valuation N (g x) = t.valuation N x := by
    let gO : 𝓞 N ≃+* 𝓞 N :=
      { toFun := fun a => ⟨g a.1, IsIntegral.map g.toAlgHom a.2⟩
        invFun := fun a => ⟨g.symm a.1, IsIntegral.map g.symm.toAlgHom a.2⟩
        left_inv := fun a => Subtype.ext (g.symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext (g.apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul g a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add g a.1 b.1) }
    have hprime : ∀ a : 𝓞 N, gO a ∈ t.asIdeal ↔ a ∈ t.asIdeal := by
      intro a
      have ha1 : a ∈ t.asIdeal ↔ Valued.v (j (a : N)) < 1 := by
        rw [hj_val, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]
      have ha2 : gO a ∈ t.asIdeal ↔ Valued.v (j (g (a : N))) < 1 := by
        change gO a ∈ t.asIdeal ↔ Valued.v (j ((gO a : 𝓞 N) : N)) < 1
        rw [hj_val, HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]
      exact ha2.trans ((hval a.1).trans ha1.symm)
    have hpow : ∀ (k : ℕ) (a : 𝓞 N), gO a ∈ t.asIdeal ^ k ↔ a ∈ t.asIdeal ^ k := by
      intro k
      have hideal : Ideal.comap gO.toRingHom t.asIdeal = t.asIdeal := by
        ext a; exact hprime a
      have hmap : Ideal.map gO.toRingHom t.asIdeal = t.asIdeal := by
        calc Ideal.map gO.toRingHom t.asIdeal
            = Ideal.map gO.toRingHom (Ideal.comap gO.toRingHom t.asIdeal) := by rw [hideal]
          _ = t.asIdeal := Ideal.map_comap_of_surjective gO.toRingHom gO.surjective t.asIdeal
      have hmapk : Ideal.map gO.toRingHom (t.asIdeal ^ k) = t.asIdeal ^ k := by
        rw [Ideal.map_pow, hmap]
      intro a
      conv_lhs => rw [← hmapk]
      rw [Ideal.mem_map_iff_of_surjective gO.toRingHom gO.surjective]
      exact ⟨fun ⟨b, hb, hba⟩ => gO.injective hba ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
    have hint : ∀ a : 𝓞 N, t.intValuation (gO a) = t.intValuation a := by
      intro a
      by_cases ha : a = 0
      · simp [ha]
      · have hga : gO a ≠ 0 := by simpa using ha
        have hle : ∀ k : ℕ, t.intValuation (gO a) ≤ WithZero.exp (-(k : ℤ)) ↔
            t.intValuation a ≤ WithZero.exp (-(k : ℤ)) := by
          intro k
          rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd,
            HeightOneSpectrum.intValuation_le_pow_iff_dvd,
            Ideal.dvd_span_singleton, Ideal.dvd_span_singleton]
          exact hpow k a
        rw [HeightOneSpectrum.intValuation_if_neg _ hga, HeightOneSpectrum.intValuation_if_neg _ ha]
        set m1 := (Associates.mk t.asIdeal).count (Associates.mk (Ideal.span {gO a})).factors
        set m2 := (Associates.mk t.asIdeal).count (Associates.mk (Ideal.span {a})).factors
        have h12 : m1 ≤ m2 := by
          have hm1 : t.intValuation (gO a) ≤ WithZero.exp (-(m1 : ℤ)) := by
            rw [HeightOneSpectrum.intValuation_if_neg _ hga]
          have hm2 := (hle m1).mp hm1
          rw [HeightOneSpectrum.intValuation_if_neg _ ha] at hm2
          have : -(m2 : ℤ) ≤ -(m1 : ℤ) := WithZero.exp_le_exp.mp hm2
          omega
        have h21 : m2 ≤ m1 := by
          have hm2 : t.intValuation a ≤ WithZero.exp (-(m2 : ℤ)) := by
            rw [HeightOneSpectrum.intValuation_if_neg _ ha]
          have hm1 := (hle m2).mpr hm2
          rw [HeightOneSpectrum.intValuation_if_neg _ hga] at hm1
          have : -(m1 : ℤ) ≤ -(m2 : ℤ) := WithZero.exp_le_exp.mp hm1
          omega
        rw [le_antisymm h12 h21]
    intro x
    obtain ⟨⟨a, b, hb⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 N)) x
    have hxeq : x = algebraMap (𝓞 N) N a / algebraMap (𝓞 N) N b := by
      rw [eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]
      exact hx
    rw [hxeq, map_div₀, map_div₀, map_div₀]
    have hga : g (algebraMap (𝓞 N) N a) = algebraMap (𝓞 N) N (gO a) := rfl
    have hgb : g (algebraMap (𝓞 N) N b) = algebraMap (𝓞 N) N (gO b) := rfl
    rw [hga, hgb, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.valuation_of_algebraMap, hint a, hint b]
  have htv_inv : ∀ x : N, t.valuation N (g.symm x) = t.valuation N x := fun x => by
    simpa using (htv (g.symm x)).symm
  let gW_hom : WithVal (t.valuation N) →+* WithVal (t.valuation N) :=
    (WithVal.equiv (t.valuation N)).symm.toRingHom.comp
      (g.toRingHom.comp (WithVal.equiv (t.valuation N)).toRingHom)
  let gW_inv : WithVal (t.valuation N) →+* WithVal (t.valuation N) :=
    (WithVal.equiv (t.valuation N)).symm.toRingHom.comp
      (g.symm.toRingHom.comp (WithVal.equiv (t.valuation N)).toRingHom)
  have huc_g : UniformContinuous gW_hom := by
    rw [UniformContinuous, (Valued.hasBasis_uniformity (R := WithVal (t.valuation N)) (Γ₀ := ℤᵐ⁰)).tendsto_iff
      (Valued.hasBasis_uniformity (R := WithVal (t.valuation N)) (Γ₀ := ℤᵐ⁰))]
    intro γ _
    refine ⟨γ, trivial, fun p hp => ?_⟩
    have hveq : (Valued.v (R := WithVal (t.valuation N)) (gW_hom p.2 - gW_hom p.1) : ℤᵐ⁰) =
        Valued.v (R := WithVal (t.valuation N)) (p.2 - p.1) := by
      change t.valuation N (g (WithVal.equiv _ p.2) - g (WithVal.equiv _ p.1)) =
        t.valuation N (WithVal.equiv _ p.2 - WithVal.equiv _ p.1)
      rw [← map_sub, htv]
    change Valued.v.restrict (gW_hom p.2 - gW_hom p.1) < ↑γ
    rw [Valuation.restrict_lt_iff_lt_embedding, hveq, ← Valuation.restrict_lt_iff_lt_embedding]
    exact hp
  have huc_gi : UniformContinuous gW_inv := by
    rw [UniformContinuous, (Valued.hasBasis_uniformity (R := WithVal (t.valuation N)) (Γ₀ := ℤᵐ⁰)).tendsto_iff
      (Valued.hasBasis_uniformity (R := WithVal (t.valuation N)) (Γ₀ := ℤᵐ⁰))]
    intro γ _
    refine ⟨γ, trivial, fun p hp => ?_⟩
    have hveq : (Valued.v (R := WithVal (t.valuation N)) (gW_inv p.2 - gW_inv p.1) : ℤᵐ⁰) =
        Valued.v (R := WithVal (t.valuation N)) (p.2 - p.1) := by
      change t.valuation N (g.symm (WithVal.equiv _ p.2) - g.symm (WithVal.equiv _ p.1)) =
        t.valuation N (WithVal.equiv _ p.2 - WithVal.equiv _ p.1)
      rw [← map_sub, htv_inv]
    change Valued.v.restrict (gW_inv p.2 - gW_inv p.1) < ↑γ
    rw [Valuation.restrict_lt_iff_lt_embedding, hveq, ← Valuation.restrict_lt_iff_lt_embedding]
    exact hp
  -- Lift `gW_hom` and `gW_inv` to `t.adicCompletion N` via `adicCompletion.equiv`
  let eW := HeightOneSpectrum.adicCompletion.equiv N t
  let sFun : W →+* W :=
    eW.symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom gW_hom huc_g.continuous).comp eW.toRingHom)
  let sInv : W →+* W :=
    eW.symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom gW_inv huc_gi.continuous).comp eW.toRingHom)
  have hs_coe : ∀ x : N, sFun (j x) = j (g x) := fun x => by
    apply HeightOneSpectrum.adicCompletion.ext
    change UniformSpace.Completion.mapRingHom gW_hom huc_g.continuous
      ((WithVal.equiv (t.valuation N)).symm x : (t.valuation N).Completion) = _
    rw [UniformSpace.Completion.mapRingHom_coe huc_g.continuous]
    rfl
  have hsi_coe : ∀ x : N, sInv (j x) = j (g.symm x) := fun x => by
    apply HeightOneSpectrum.adicCompletion.ext
    change UniformSpace.Completion.mapRingHom gW_inv huc_gi.continuous
      ((WithVal.equiv (t.valuation N)).symm x : (t.valuation N).Completion) = _
    rw [UniformSpace.Completion.mapRingHom_coe huc_gi.continuous]
    rfl
  have hscont : Continuous sFun :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion N t).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion N t))
  have hsicont : Continuous sInv :=
    (HeightOneSpectrum.adicCompletion.continuous_ofCompletion N t).comp
      (UniformSpace.Completion.continuous_map.comp
        (HeightOneSpectrum.adicCompletion.continuous_toCompletion N t))
  have hcomp1 : ∀ w : W, sFun (sInv w) = w := by
    intro w
    have heq := (t.denseRange_algebraMap N).equalizer (hscont.comp hsicont) continuous_id
    have hfun : (sFun ∘ sInv) ∘ algebraMap N W = id ∘ algebraMap N W := by
      funext x; simp only [Function.comp_apply, id_eq]
      exact (congrArg sFun (hsi_coe x)).trans ((hs_coe (g.symm x)).trans (by simp [j]))
    exact congrFun (heq hfun) w
  have hcomp2 : ∀ w : W, sInv (sFun w) = w := by
    intro w
    have heq := (t.denseRange_algebraMap N).equalizer (hsicont.comp hscont) continuous_id
    have hfun : (sInv ∘ sFun) ∘ algebraMap N W = id ∘ algebraMap N W := by
      funext x; simp only [Function.comp_apply, id_eq]
      exact (congrArg sInv (hs_coe x)).trans ((hsi_coe (g x)).trans (by simp [j]))
    exact congrFun (heq hfun) w
  have hfixV : ∀ c : V, sFun (algebraMap V W c) = algebraMap V W c := by
    intro c
    have heq := (v.denseRange_algebraMap D).equalizer (hscont.comp hf) hf
    have hfun : (sFun ∘ f) ∘ algebraMap D V = f ∘ algebraMap D V := by
      funext d
      change sFun (f (algebraMap D _ d)) = f (algebraMap D _ d)
      rw [hc d]
      change sFun (j (algebraMap D N d)) = j (algebraMap D N d)
      rw [hs_coe (algebraMap D N d), AlgEquiv.commutes]
    exact congrFun (heq hfun) c
  let s : Gal(W/V) :=
    { toFun := sFun
      invFun := sInv
      left_inv := hcomp2
      right_inv := hcomp1
      map_mul' := sFun.map_mul'
      map_add' := sFun.map_add'
      commutes' := hfixV }
  refine ⟨s, ?_⟩
  ext x
  apply (algebraMap N W).injective
  have h1 : algebraMap N W (((AlgEquiv.restrictNormalHom (F := D) (K₁ := W) N).comp
      (AlgEquiv.restrictScalarsHom (R := D) (S := V) (A := W))) s x) = s (algebraMap N W x) :=
    (s.restrictScalars D).restrictNormal_commutes N x
  exact h1.trans (hs_coe x)

theorem main_H2 :
    OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  intro D N _ _ _ _ _ _ _ v t _ f hf hc
  dsimp only
  let V := v.adicCompletion D
  let W := t.adicCompletion N
  let _ : NontriviallyNormedField V := Valued.toNontriviallyNormedField V ℤᵐ⁰
  let _ : NontriviallyNormedField W := Valued.toNontriviallyNormedField W ℤᵐ⁰
  let _ : Algebra V W := f.toAlgebra
  let _ : Algebra D W := ((algebraMap N W).comp (algebraMap D N)).toAlgebra
  let _ : IsScalarTower D V W := IsScalarTower.of_algebraMap_eq fun c => (hc c).symm
  let _ : IsScalarTower D N W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : ContinuousSMul V W := continuousSMul_of_algebraMap V W hf
  obtain ⟨hfin, hgal⟩ := TunnellDenseCompletions.fields v t f hf hc
  let _ : FiniteDimensional V W := hfin
  let _ : IsGalois V W := hgal
  let j := algebraMap N W
  let r : Gal(W/V) →* Gal(N/D) :=
    (AlgEquiv.restrictNormalHom (F := D) (K₁ := W) N).comp
      (AlgEquiv.restrictScalarsHom (R := D) (S := V) (A := W))
  have hres (s : Gal(W/V)) (b : N) : j (r s b) = s (j b) :=
    (s.restrictScalars D).restrictNormal_commutes N b
  have hr : Function.Injective r := by
    intro s z hz
    apply DFunLike.ext'
    apply (t.denseRange_algebraMap N).equalizer
      s.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
      z.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
    funext b
    exact (hres s b).symm.trans
      ((congrArg (fun k : Gal(N/D) => j (k b)) hz).trans (hres z b))
  let Q := Gal(N/D) ⧸ r.range
  let q₀ : Q := QuotientGroup.mk 1
  let τ : Q → Gal(N/D) := fun q => if q = q₀ then 1 else q.out⁻¹
  have hτ1 : τ q₀ = 1 := if_pos rfl
  let abvW : AbsoluteValue W ℝ :=
    { toFun := norm
      map_mul' := norm_mul
      nonneg' := norm_nonneg
      eq_zero' := fun _ => norm_eq_zero
      add_le' := norm_add_le }
  let abv (q : Q) : AbsoluteValue N ℝ :=
    abvW.comp (j.comp (τ q).toRingHom).injective
  have habv_nontriv : ∀ q : Q, (abv q).IsNontrivial := by
    intro q
    obtain ⟨π, hπmem, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot t.ne_bot
    let y : N := (τ q).symm (algebraMap (𝓞 N) N π)
    have hy0 : y ≠ 0 := by
      intro hy
      apply hπ0
      have h1 : algebraMap (𝓞 N) N π = 0 := by
        simpa [y] using congrArg (τ q) hy
      exact (IsFractionRing.injective (𝓞 N) N) (h1.trans (map_zero _).symm)
    have hlt1 : Valued.v (j (τ q y)) < 1 := by
      simp only [y, AlgEquiv.apply_symm_apply]
      change Valued.v ((algebraMap (𝓞 N) N π : N) : t.adicCompletion N) < 1
      rw [HeightOneSpectrum.adicCompletion.valued_coe,
        HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_dvd, Ideal.dvd_span_singleton]
      exact hπmem
    have hnorm_lt : ‖j (τ q y)‖ < 1 :=
      (Valued.toNormedField.norm_lt_one_iff (L := W) (Γ₀ := ℤᵐ⁰)).mpr hlt1
    exact ⟨y, hy0, ne_of_lt hnorm_lt⟩
  have habv_pair : Pairwise fun q₁ q₂ : Q => ¬ (abv q₁).IsEquiv (abv q₂) := by
    intro q₁ q₂ hne heqv
    let g : Gal(N/D) := τ q₁ * (τ q₂)⁻¹
    have hg_not : g ∉ r.range := by
      intro hg
      apply hne
      have h1 : ∀ q : Q, (QuotientGroup.mk (τ q)⁻¹ : Q) = q := fun q => by
        by_cases hq : q = q₀
        · subst hq; simp [τ, q₀]
        · simp only [τ, if_neg hq, inv_inv, QuotientGroup.out_eq']
      rw [← h1 q₁, ← h1 q₂, QuotientGroup.eq]
      simpa [g] using hg
    have hval : ∀ x : N, Valued.v (j (g x)) < 1 ↔ Valued.v (j x) < 1 := by
      intro x
      rw [← Valued.toNormedField.norm_lt_one_iff (L := W) (Γ₀ := ℤᵐ⁰),
        ← Valued.toNormedField.norm_lt_one_iff (L := W) (Γ₀ := ℤᵐ⁰)]
      have h := heqv.lt_one_iff (x := (τ q₂).symm x)
      change ‖j (τ q₁ ((τ q₂).symm x))‖ < 1 ↔ ‖j (τ q₂ ((τ q₂).symm x))‖ < 1 at h
      rw [AlgEquiv.apply_symm_apply] at h
      exact h
    exact hg_not (mem_range_restrict_of_isEquiv v t f hf hc g hval)
  have hdense := AbsoluteValue.denseRange_algebraMap_pi habv_nontriv habv_pair
  have hnorm_eq : ∀ a : N,
      Algebra.norm V (∏ q : Q, j (τ q a)) = algebraMap D V (Algebra.norm D a) := by
    intro a
    apply (algebraMap V W).injective
    calc
      algebraMap V W (Algebra.norm V (∏ q : Q, j (τ q a)))
          = ∏ s : Gal(W/V), s (∏ q : Q, j (τ q a)) := Algebra.norm_eq_prod_automorphisms V _
      _ = ∏ q : Q, ∏ s : Gal(W/V), s (j (τ q a)) := by
        simp only [map_prod]; exact Finset.prod_comm
      _ = ∏ q : Q, ∏ s : Gal(W/V), j ((r s * τ q) a) := by
        apply Finset.prod_congr rfl; intro q _
        apply Finset.prod_congr rfl; intro s _
        exact (hres s (τ q a)).symm
      _ = ∏ g : Gal(N/D), j (g a) := prod_over_right_cosets r hr (fun g => j (g a))
      _ = j (algebraMap D N (Algebra.norm D a)) := by
        rw [Algebra.norm_eq_prod_automorphisms, map_prod]
      _ = algebraMap V W (algebraMap D V (Algebra.norm D a)) := (hc _).symm
  intro x hx
  rcases hx with ⟨w, rfl⟩
  rw [mem_closure_iff_nhds]
  intro U hU
  have hcont_norm : Continuous (Algebra.norm V (S := W)) := continuous_algebraNorm
  have hU' : ∃ ε : ℝ, 0 < ε ∧ ∀ b : W, ‖b - (w : W)‖ < ε →
      ∃ hb : b ≠ 0, Units.map (Algebra.norm V (S := W)) (Units.mk0 b hb) ∈ U := by
    have hcont_val : ContinuousAt (fun b : W => Algebra.norm V b) (w : W) := hcont_norm.continuousAt
    have hU_sub : ∃ S : Set V, S ∈ 𝓝 (Algebra.norm V (w : W)) ∧
        ∀ u : Vˣ, (u : V) ∈ S → u ∈ U := by
      have hcont_inv : ContinuousAt (fun y : V => MulOpposite.op y⁻¹) (Algebra.norm V (w : W)) :=
        MulOpposite.continuous_op.continuousAt.comp (continuousAt_inv₀ (by
          change ((Units.map (Algebra.norm V (S := W)) w : Vˣ) : V) ≠ 0
          exact Units.ne_zero _))
      rw [Units.isInducing_embedProduct.nhds_eq_comap] at hU
      obtain ⟨T, hT, hTU⟩ := hU
      rw [nhds_prod_eq] at hT
      obtain ⟨S₁, hS₁, S₂, hS₂, hS⟩ := Filter.mem_prod_iff.mp hT
      have hS₂' : S₂ ∈ 𝓝 (MulOpposite.op (Algebra.norm V (w : W))⁻¹) := by
        simpa [Units.embedProduct] using hS₂
      refine ⟨S₁ ∩ (fun y : V => MulOpposite.op y⁻¹) ⁻¹' S₂,
        Filter.inter_mem hS₁ (hcont_inv hS₂'), fun u hu => ?_⟩
      exact hTU (hS ⟨hu.1, by simpa [Units.embedProduct] using hu.2⟩)
    obtain ⟨S, hS, hSU⟩ := hU_sub
    have hpre : (fun b : W => Algebra.norm V b) ⁻¹' S ∈ 𝓝 (w : W) := hcont_val hS
    have hne_nhds : {b : W | b ≠ 0} ∈ 𝓝 (w : W) :=
      isOpen_ne.mem_nhds w.ne_zero
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hpre hne_nhds)
    refine ⟨ε, hε, fun b hb => ?_⟩
    have hmem := hball (by simpa [dist_eq_norm] using hb)
    exact ⟨hmem.2, hSU _ hmem.1⟩
  obtain ⟨ε, hε, hεU⟩ := hU'
  let z0 : Q → W := fun q => if q = q₀ then (w : W) else 1
  have hz0_prod : (∏ q : Q, z0 q) = (w : W) := by
    rw [Finset.prod_eq_single q₀]
    · simp [z0]
    · intro q _ hq; simp [z0, hq]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hcont_prod : Continuous (fun z : Q → W => ∏ q : Q, z q) :=
    continuous_finsetProd _ fun q _ => continuous_apply q
  obtain ⟨δ, hδ, hδball⟩ := Metric.mem_nhds_iff.mp
    (hcont_prod.continuousAt.preimage_mem_nhds
      (by rw [hz0_prod]; exact Metric.ball_mem_nhds _ hε))
  obtain ⟨a₀, ha₀⟩ := Metric.denseRange_iff.mp (t.denseRange_algebraMap N) (w : W) (δ / 2)
    (half_pos hδ)
  let tgt : (q : Q) → WithAbs (abv q) := fun q =>
    (WithAbs.equiv (abv q)).symm (if q = q₀ then a₀ else 1)
  have hδ' : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hdense tgt (min (δ / 2) (1 / 2)) hδ'
  have ha_dist : ∀ q : Q, abv q (a - (if q = q₀ then a₀ else 1)) < min (δ / 2) (1 / 2) := by
    intro q
    have hq := (dist_pi_lt_iff hδ').mp ha q
    rw [dist_eq_norm] at hq
    have heq : tgt q - (algebraMap N ((q : Q) → WithAbs (abv q)) a) q =
        (WithAbs.equiv (abv q)).symm ((if q = q₀ then a₀ else 1) - a) := by
      simp [tgt, map_sub]
      rfl
    rw [heq, WithAbs.norm_toAbs_eq] at hq
    simpa [AbsoluteValue.map_sub] using hq
  have hprod_lt : ‖(∏ q : Q, j (τ q a)) - (w : W)‖ < ε := by
    have hmem : (fun q : Q => j (τ q a)) ∈ Metric.ball z0 δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro q
      rw [dist_eq_norm]
      by_cases hq : q = q₀
      · subst hq
        have h1 : ‖j a - j a₀‖ < δ / 2 := by
          have hlt := lt_of_lt_of_le (ha_dist q₀) (min_le_left _ _)
          rw [if_pos rfl] at hlt
          change ‖j (τ q₀ (a - a₀))‖ < δ / 2 at hlt
          rwa [hτ1, AlgEquiv.one_apply, map_sub] at hlt
        have h2 : ‖j a₀ - (w : W)‖ < δ / 2 := by
          simpa [dist_eq_norm, norm_sub_rev] using ha₀
        calc ‖j (τ q₀ a) - z0 q₀‖ = ‖(j a - j a₀) + (j a₀ - (w : W))‖ := by
              simp [hτ1, z0]
          _ ≤ ‖j a - j a₀‖ + ‖j a₀ - (w : W)‖ := norm_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      · have h1 := lt_of_lt_of_le (ha_dist q) (min_le_left _ _)
        rw [if_neg hq] at h1
        have h1' : ‖j (τ q a) - 1‖ < δ / 2 := by
          change ‖j (τ q (a - 1))‖ < δ / 2 at h1
          rwa [map_sub, map_one, map_sub, map_one] at h1
        simpa [z0, hq] using lt_trans h1' (half_lt_self hδ)
    have hb := hδball hmem
    simpa [Metric.mem_ball, dist_eq_norm] using hb
  obtain ⟨hb0, hbU⟩ := hεU (∏ q : Q, j (τ q a)) hprod_lt
  have ha0 : a ≠ 0 := by
    intro h
    apply hb0
    rw [h]
    exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp)
  refine ⟨Units.map (Algebra.norm V (S := W)) (Units.mk0 _ hb0), hbU,
    ⟨Units.mk0 a ha0, Units.ext ?_⟩⟩
  exact (hnorm_eq a).symm

end WeakApproxGlobalNorms

theorem OMA.solution :
    OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1.H2 :=
  WeakApproxGlobalNorms.main_H2
