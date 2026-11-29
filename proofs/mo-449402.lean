import OMAStatements.S_mo_449402

/-!
Disproof of `OMA.S_mo_449402.main`:
Take `G = Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`, `H = Multiplicative (ZMod 2)`,
and `φ : G →* H` projecting onto the first factor modulo 2.
Then `φ` is surjective and does not split.
However, every quadratic extension `K / ℚ` is linearly disjoint from at least one of the two
disjoint `C₄`-extensions `M₁ = ℚ(ζ₅)` and `M₂ = ℚ(ζ₁₆)⁺` (fixed field of `{±1}` in `ℚ(ζ₁₆)`),
so `L = K ⊔ Mᵢ` is Galois over `ℚ` with `Gal(L / ℚ) ≃* G` and `K ≤ L`.
-/

private def zmod5UnitsEquivZMod4 : (ZMod 5)ˣ ≃* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd (match u.val.val with
    | 1 => 0
    | 2 => 1
    | 4 => 2
    | _ => 3)
  invFun x := match x.toAdd.val with
    | 0 => 1
    | 1 => ⟨2, 3, by decide, by decide⟩
    | 2 => ⟨4, 4, by decide, by decide⟩
    | _ => ⟨3, 2, by decide, by decide⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

private def zmod16UnitsToZMod4 : (ZMod 16)ˣ →* Multiplicative (ZMod 4) where
  toFun u := Multiplicative.ofAdd (match u.val.val with
    | 1 | 15 => 0
    | 5 | 11 => 1
    | 9 | 7 => 2
    | _ => 3)
  map_one' := by decide
  map_mul' := by decide

private lemma zmod16UnitsToZMod4_surjective : Function.Surjective zmod16UnitsToZMod4 := by
  decide

private def zmod4ToZMod2 : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun a := Multiplicative.ofAdd (match a.toAdd.val with
    | 0 | 2 => 0
    | _ => 1)
  map_one' := by decide
  map_mul' := by decide

private lemma adjoin_primitiveRoot_isCyclotomic
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} [NeZero n] {ζ : E} (hζ : IsPrimitiveRoot ζ n) :
    IsCyclotomicExtension {n} F (IntermediateField.adjoin F {ζ}) := by
  have hint : IsIntegral F ζ :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne n), by
      simp [hζ.pow_eq_one]⟩
  change IsCyclotomicExtension {n} F (IntermediateField.adjoin F {ζ}).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
  exact hζ.adjoin_isCyclotomicExtension F

private lemma isGalois_lift {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K : IntermediateField F E) (M : IntermediateField F K) (hM : IsGalois F M) :
    IsGalois F (IntermediateField.lift M) :=
  IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv M)

private lemma isGalois_sup {F E : Type*} [Field F] [Field E] [Algebra F E]
    (A B : IntermediateField F E) (hA : IsGalois F A) (hB : IsGalois F B) :
    IsGalois F (A ⊔ B : IntermediateField F E) := by
  haveI : Algebra.IsSeparable F A := hA.to_isSeparable
  haveI : Algebra.IsSeparable F B := hB.to_isSeparable
  haveI : Normal F A := hA.to_normal
  haveI : Normal F B := hB.to_normal
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

private lemma sup_restrict_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    (A B : IntermediateField F E) :
    A.restrict (le_sup_left : A ≤ A ⊔ B) ⊔ B.restrict (le_sup_right : B ≤ A ⊔ B) = ⊤ :=
  IntermediateField.lift_injective (A ⊔ B) <| by
    rw [IntermediateField.lift_top, IntermediateField.lift_sup,
      IntermediateField.lift_restrict, IntermediateField.lift_restrict]

private lemma restrict_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    {A B : IntermediateField F E} (h : A ≤ B) :
    Module.finrank F (A.restrict h) = Module.finrank F A :=
  (IntermediateField.restrictAlgEquiv h).toLinearEquiv.finrank_eq.symm

private lemma gal_sup_iso_prod
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K M : IntermediateField F E)
    (hK : IsGalois F K) (hM : IsGalois F M)
    (hK_fd : FiniteDimensional F K) (hM_fd : FiniteDimensional F M)
    (hKM : K ⊓ M = ⊥) :
    Nonempty (((K ⊔ M : IntermediateField F E) ≃ₐ[F]
      (K ⊔ M : IntermediateField F E)) ≃*
      (K ≃ₐ[F] K) × (M ≃ₐ[F] M)) := by
  let L := K ⊔ M
  haveI : IsGalois F K := hK
  haveI : IsGalois F M := hM
  haveI : FiniteDimensional F K := hK_fd
  haveI : FiniteDimensional F M := hM_fd
  have hLD : K.LinearDisjoint M := IntermediateField.LinearDisjoint.of_inf_eq_bot hKM
  have hL_fin : Module.finrank F L = Module.finrank F K * Module.finrank F M := hLD.finrank_sup
  let K' : IntermediateField F L := K.restrict (le_sup_left : K ≤ L)
  let M' : IntermediateField F L := M.restrict (le_sup_right : M ≤ L)
  haveI : Normal F K' :=
    Normal.of_algEquiv (IntermediateField.restrictAlgEquiv (le_sup_left : K ≤ L))
  haveI : Normal F M' :=
    Normal.of_algEquiv (IntermediateField.restrictAlgEquiv (le_sup_right : M ≤ L))
  let Φ₀ : (L ≃ₐ[F] L) →* (K' ≃ₐ[F] K') × (M' ≃ₐ[F] M') :=
    MonoidHom.prod (AlgEquiv.restrictNormalHom K') (AlgEquiv.restrictNormalHom M')
  have hΦ₀_inj : Function.Injective Φ₀ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    have hKσ : σ ∈ K'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker K', MonoidHom.mem_ker]
      exact congr_arg Prod.fst hσ
    have hMσ : σ ∈ M'.fixingSubgroup := by
      rw [← IntermediateField.restrictNormalHom_ker M', MonoidHom.mem_ker]
      exact congr_arg Prod.snd hσ
    have hKM_top : K' ⊔ M' = ⊤ := sup_restrict_eq_top K M
    have hmem : σ ∈ (⊥ : Subgroup (L ≃ₐ[F] L)) := by
      rw [← IntermediateField.fixingSubgroup_top (F := F) (E := L), ← hKM_top,
        IntermediateField.fixingSubgroup_sup]
      exact ⟨hKσ, hMσ⟩
    exact Subgroup.mem_bot.mp hmem
  haveI hL_gal : IsGalois F L := isGalois_sup K M hK hM
  have hcardL : Nat.card (L ≃ₐ[F] L) = Module.finrank F L := IsGalois.card_aut_eq_finrank F L
  have hcardK : Nat.card (K ≃ₐ[F] K) = Module.finrank F K := IsGalois.card_aut_eq_finrank F K
  have hcardM : Nat.card (M ≃ₐ[F] M) = Module.finrank F M := IsGalois.card_aut_eq_finrank F M
  have eK : (K' ≃ₐ[F] K') ≃* (K ≃ₐ[F] K) :=
    AlgEquiv.autCongr (IntermediateField.restrictAlgEquiv (le_sup_left : K ≤ L)).symm
  have eM : (M' ≃ₐ[F] M') ≃* (M ≃ₐ[F] M) :=
    AlgEquiv.autCongr (IntermediateField.restrictAlgEquiv (le_sup_right : M ≤ L)).symm
  let Φ : (L ≃ₐ[F] L) →* (K ≃ₐ[F] K) × (M ≃ₐ[F] M) :=
    (eK.prodCongr eM).toMonoidHom.comp Φ₀
  have hΦ_inj : Function.Injective Φ := (eK.prodCongr eM).injective.comp hΦ₀_inj
  have hcard_eq : Nat.card (L ≃ₐ[F] L) = Nat.card ((K ≃ₐ[F] K) × (M ≃ₐ[F] M)) := by
    rw [Nat.card_prod, hcardL, hcardK, hcardM, hL_fin]
  have hΦ_bij : Function.Bijective Φ := by
    haveI : Finite (L ≃ₐ[F] L) := inferInstance
    haveI : Finite ((K ≃ₐ[F] K) × (M ≃ₐ[F] M)) := inferInstance
    exact hΦ_inj.bijective_of_nat_card_le hcard_eq.ge
  exact ⟨MulEquiv.ofBijective Φ hΦ_bij⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449402.main) := by
  intro hmain
  let G := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
  let H := Multiplicative (ZMod 2)
  let φ : G →* H := zmod4ToZMod2.comp (MonoidHom.fst _ _)
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨(Multiplicative.ofAdd (Multiplicative.toAdd y).val, 1), ?_⟩
    revert y
    decide
  have hnonsplit : ¬ ∃ σ : H →* G, φ.comp σ = MonoidHom.id H := by
    rintro ⟨σ, hσ⟩
    let c : H := Multiplicative.ofAdd (1 : ZMod 2)
    have hc2 : c ^ 2 = 1 := by decide
    have h1 : φ (σ c) = c := congr_fun (congr_arg DFunLike.coe hσ) c
    have h2 : (σ c) ^ 2 = 1 := by rw [← map_pow, hc2, map_one]
    rcases hsc : σ c with ⟨a, b⟩
    rw [hsc] at h1 h2
    have h1a : zmod4ToZMod2 a = Multiplicative.ofAdd (1 : ZMod 2) := h1
    have h2a : a ^ 2 = 1 := congr_arg Prod.fst h2
    clear hσ hsc σ hc2 h1 h2 b c
    revert a
    decide
  obtain ⟨K, hK_gal, ⟨hK_iso⟩, hK_no⟩ := hmain G H φ hsurj hnonsplit
  have : Finite (K ≃ₐ[ℚ] K) := Finite.of_equiv H hK_iso.toEquiv.symm
  have hK_fd : FiniteDimensional ℚ K := IsGalois.finiteDimensional_of_finite ℚ K
  have hK_card : Nat.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [Nat.card_congr hK_iso.toEquiv]
    change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_eq_fintype_card]
    decide
  have hK_finrank : Module.finrank ℚ K = 2 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ K, hK_card]
  obtain ⟨ζ5, hζ5_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5 (AlgebraicClosure ℚ))
    (Polynomial.degree_cyclotomic_pos 5 (AlgebraicClosure ℚ) (by norm_num)).ne.symm
  have hζ5 : IsPrimitiveRoot ζ5 5 := Polynomial.isRoot_cyclotomic_iff.mp hζ5_root
  let M1 : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ5}
  have hM1_cyc : IsCyclotomicExtension {5} ℚ M1 := adjoin_primitiveRoot_isCyclotomic hζ5
  have hM1_gal : IsGalois ℚ M1 := IsCyclotomicExtension.isGalois {5} ℚ M1
  have hM1_irr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hM1_finrank : Module.finrank ℚ M1 = 4 := by
    rw [IsCyclotomicExtension.finrank M1 hM1_irr]
    decide
  have hM1_fd : FiniteDimensional ℚ M1 :=
    Module.finite_of_finrank_pos (by omega)
  let e1 : (M1 ≃ₐ[ℚ] M1) ≃* Multiplicative (ZMod 4) :=
    (IsCyclotomicExtension.autEquivPow M1 hM1_irr).trans zmod5UnitsEquivZMod4
  obtain ⟨ζ16, hζ16_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 16 (AlgebraicClosure ℚ))
    (Polynomial.degree_cyclotomic_pos 16 (AlgebraicClosure ℚ) (by norm_num)).ne.symm
  have hζ16 : IsPrimitiveRoot ζ16 16 := Polynomial.isRoot_cyclotomic_iff.mp hζ16_root
  let E : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.adjoin ℚ {ζ16}
  have hE_cyc : IsCyclotomicExtension {16} ℚ E := adjoin_primitiveRoot_isCyclotomic hζ16
  have hE_gal : IsGalois ℚ E := IsCyclotomicExtension.isGalois {16} ℚ E
  have hE_irr : Irreducible (Polynomial.cyclotomic 16 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by norm_num)
  have hE_finrank : Module.finrank ℚ E = 8 := by
    rw [IsCyclotomicExtension.finrank E hE_irr]
    decide
  have hE_fd : FiniteDimensional ℚ E :=
    Module.finite_of_finrank_pos (by omega)
  let fE : (E ≃ₐ[ℚ] E) →* Multiplicative (ZMod 4) :=
    zmod16UnitsToZMod4.comp (IsCyclotomicExtension.autEquivPow E hE_irr).toMonoidHom
  have hfE_surj : Function.Surjective fE :=
    zmod16UnitsToZMod4_surjective.comp (IsCyclotomicExtension.autEquivPow E hE_irr).surjective
  let N : Subgroup (E ≃ₐ[ℚ] E) := fE.ker
  have : N.Normal := MonoidHom.normal_ker fE
  let M2_sub : IntermediateField ℚ E := IntermediateField.fixedField N
  have hM2_sub_gal : IsGalois ℚ M2_sub := IsGalois.of_fixedField_normal_subgroup N
  let M2 : IntermediateField ℚ (AlgebraicClosure ℚ) := IntermediateField.lift M2_sub
  have hM2_gal : IsGalois ℚ M2 := isGalois_lift E M2_sub hM2_sub_gal
  let e2 : (M2 ≃ₐ[ℚ] M2) ≃* Multiplicative (ZMod 4) :=
    (AlgEquiv.autCongr (IntermediateField.liftAlgEquiv M2_sub).symm).trans
      ((IsGalois.normalAutEquivQuotient N).symm.trans
        (QuotientGroup.quotientKerEquivOfSurjective fE hfE_surj))
  have hM2_fd : FiniteDimensional ℚ M2 :=
    Module.Finite.equiv (IntermediateField.liftAlgEquiv M2_sub).toLinearEquiv
  have hM2_finrank : Module.finrank ℚ M2 = 4 := by
    rw [← IsGalois.card_aut_eq_finrank ℚ M2, Nat.card_congr e2.toEquiv]
    change Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have hM2_le_E : M2 ≤ E := IntermediateField.lift_le M2_sub
  have hM1_inf_E : M1 ⊓ E = ⊥ := by
    let S : IntermediateField ℚ (AlgebraicClosure ℚ) := M1 ⊔ E
    have : FiniteDimensional ℚ S := inferInstance
    have hS_gal : IsGalois ℚ S := isGalois_sup M1 E hM1_gal hE_gal
    have hζ5_mem : ζ5 ∈ S :=
      (le_sup_left : M1 ≤ S) (IntermediateField.subset_adjoin ℚ {ζ5} rfl)
    have hζ16_mem : ζ16 ∈ S :=
      (le_sup_right : E ≤ S) (IntermediateField.subset_adjoin ℚ {ζ16} rfl)
    have hζ5_S : IsPrimitiveRoot (⟨ζ5, hζ5_mem⟩ : S) 5 := by
      simpa using hζ5.of_map_of_injective S.val.injective
    have hζ16_S : IsPrimitiveRoot (⟨ζ16, hζ16_mem⟩ : S) 16 := by
      simpa using hζ16.of_map_of_injective S.val.injective
    have hS_ge : 32 ≤ Module.finrank ℚ S := by
      have key := IsPrimitiveRoot.lcm_totient_le_finrank hζ5_S hζ16_S
        (Polynomial.cyclotomic.irreducible_rat (by norm_num))
      have htot : (Nat.lcm 5 16).totient = 32 := by decide
      rwa [htot] at key
    let M1' : IntermediateField ℚ S := M1.restrict le_sup_left
    let E' : IntermediateField ℚ S := E.restrict le_sup_right
    let H1 := M1'.fixingSubgroup
    let H2 := E'.fixingSubgroup
    have hH_inf : H1 ⊓ H2 = ⊥ := by
      have htop : M1' ⊔ E' = ⊤ := sup_restrict_eq_top M1 E
      rw [← IntermediateField.fixingSubgroup_top (F := ℚ) (E := S), ← htop,
        IntermediateField.fixingSubgroup_sup]
    let prodMap : H1 × H2 → (S ≃ₐ[ℚ] S) := fun p => p.1.1 * p.2.1
    have hprod_inj : Function.Injective prodMap := by
      rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩ heq
      dsimp [prodMap] at heq
      have h12 : a2⁻¹ * a1 = b2 * b1⁻¹ := by
        calc a2⁻¹ * a1 = a2⁻¹ * (a2 * b2) * b1⁻¹ := by rw [← heq]; group
          _ = b2 * b1⁻¹ := by group
      have hmem : a2⁻¹ * a1 ∈ H1 ⊓ H2 := ⟨H1.mul_mem (H1.inv_mem ha2) ha1,
        h12 ▸ H2.mul_mem hb2 (H2.inv_mem hb1)⟩
      rw [hH_inf, Subgroup.mem_bot] at hmem
      have ha : a1 = a2 := (eq_of_inv_mul_eq_one hmem).symm
      have hb : b1 = b2 := by
        have : b2 * b1⁻¹ = 1 := h12.symm.trans hmem
        exact (mul_inv_eq_one.mp this).symm
      subst ha hb
      rfl
    have hcard_le : Nat.card H1 * Nat.card H2 ≤ Nat.card (S ≃ₐ[ℚ] S) := by
      rw [← Nat.card_prod]
      exact Nat.card_le_card_of_injective prodMap hprod_inj
    have hcard1 : Nat.card H1 = Module.finrank M1' S :=
      IsGalois.card_fixingSubgroup_eq_finrank M1'
    have hcard2 : Nat.card H2 = Module.finrank E' S :=
      IsGalois.card_fixingSubgroup_eq_finrank E'
    have hcardS : Nat.card (S ≃ₐ[ℚ] S) = Module.finrank ℚ S :=
      IsGalois.card_aut_eq_finrank ℚ S
    rw [hcard1, hcard2, hcardS] at hcard_le
    have hmul1 : Module.finrank ℚ M1' * Module.finrank M1' S = Module.finrank ℚ S :=
      Module.finrank_mul_finrank ℚ M1' S
    have hmul2 : Module.finrank ℚ E' * Module.finrank E' S = Module.finrank ℚ S :=
      Module.finrank_mul_finrank ℚ E' S
    have hM1'_eq : Module.finrank ℚ M1' = 4 :=
      (restrict_finrank (le_sup_left : M1 ≤ S)).trans hM1_finrank
    have hE'_eq : Module.finrank ℚ E' = 8 :=
      (restrict_finrank (le_sup_right : E ≤ S)).trans hE_finrank
    have hS_le : Module.finrank ℚ S ≤ 32 := by
      nlinarith
    have hS_eq : Module.finrank ℚ S = Module.finrank ℚ M1 * Module.finrank ℚ E := by
      rw [hM1_finrank, hE_finrank]
      omega
    exact (IntermediateField.LinearDisjoint.of_finrank_sup hS_eq).inf_eq_bot
  have h_le_of_inf_ne_bot :
      ∀ (M : IntermediateField ℚ (AlgebraicClosure ℚ)), K ⊓ M ≠ ⊥ → K ≤ M := by
    intro M hne
    let J := K ⊓ M
    have hJK : J ≤ K := inf_le_left
    let J' : IntermediateField ℚ K := J.restrict hJK
    have hJ'_eq : Module.finrank ℚ J' = Module.finrank ℚ J := restrict_finrank hJK
    have hmul : Module.finrank ℚ J * Module.finrank J' K = 2 := by
      rw [← hJ'_eq, Module.finrank_mul_finrank ℚ J' K, hK_finrank]
    have hJ_pos : 0 < Module.finrank ℚ J := Module.finrank_pos
    have hJ_ne1 : Module.finrank ℚ J ≠ 1 := by
      intro h1
      exact hne (IntermediateField.finrank_eq_one_iff.mp h1)
    have hJ_eq2 : Module.finrank ℚ J = 2 := by
      have hdvd : Module.finrank ℚ J ∣ 2 := ⟨Module.finrank J' K, hmul.symm⟩
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hJK_eq : J = K := IntermediateField.eq_of_le_of_finrank_eq hJK (hJ_eq2.trans hK_finrank.symm)
    calc K = J := hJK_eq.symm
      _ ≤ M := inf_le_right
  have hK_disj : K ⊓ M1 = ⊥ ∨ K ⊓ M2 = ⊥ := by
    by_contra hcon
    push Not at hcon
    have hKM1 : K ≤ M1 := h_le_of_inf_ne_bot M1 hcon.1
    have hKM2 : K ≤ M2 := h_le_of_inf_ne_bot M2 hcon.2
    have hK_bot : K ≤ ⊥ := hM1_inf_E ▸ le_inf hKM1 (hKM2.trans hM2_le_E)
    have hK1 : Module.finrank ℚ K = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr (le_bot_iff.mp hK_bot)
    omega
  have hcontra : ∀ (M : IntermediateField ℚ (AlgebraicClosure ℚ)),
      IsGalois ℚ M → FiniteDimensional ℚ M →
      ((M ≃ₐ[ℚ] M) ≃* Multiplicative (ZMod 4)) → K ⊓ M = ⊥ → False := by
    intro M hM_gal hM_fd eM hKM
    let L := K ⊔ M
    have hL_gal : IsGalois ℚ L := isGalois_sup K M hK_gal hM_gal
    obtain ⟨eL_prod⟩ : Nonempty ((L ≃ₐ[ℚ] L) ≃* (K ≃ₐ[ℚ] K) × (M ≃ₐ[ℚ] M)) :=
      gal_sup_iso_prod (F := ℚ) (E := AlgebraicClosure ℚ) K M hK_gal hM_gal hK_fd hM_fd hKM
    let e1_prod : (K ≃ₐ[ℚ] K) × (M ≃ₐ[ℚ] M) ≃* H × Multiplicative (ZMod 4) :=
      hK_iso.prodCongr eM
    let e_comm : H × Multiplicative (ZMod 4) ≃* G :=
      MulEquiv.prodComm (M := H) (N := Multiplicative (ZMod 4))
    let eL : (L ≃ₐ[ℚ] L) ≃* G := eL_prod.trans (e1_prod.trans e_comm)
    exact (hK_no L hL_gal le_sup_left).false eL
  rcases hK_disj with hKM1 | hKM2
  · exact hcontra M1 hM1_gal hM1_fd e1 hKM1
  · exact hcontra M2 hM2_gal hM2_fd e2 hKM2
