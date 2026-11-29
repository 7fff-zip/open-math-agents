import OMAReductions.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1
import Mathlib

/-!
# Dedekind zeta bounds for the Artin tail

Adapted under Apache-2.0 from the merged proof
ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.ii.R1.H2.lean.

Adapted under Apache-2.0 from AxiomMath/DedekindZetaZeroFree at
15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4 and LeanPool/lean-pool at
68aa6ee63d20ad76bcc15f595adfc72949991f06. Port from the ERH H1 reference.
Copyright (c) 2026 The FLT Project. All rights reserved.
Authors: The FLT Project
Copyright (c) 2026 Imperial College London. All rights reserved.
-/

section

noncomputable section

open Finset MeasureTheory Module NumberField NumberField.InfinitePlace
 NumberField.Units Set dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable {K:Type*} [Field K] [NumberField K]

open scoped Classical in

abbrev unitFundamentalParamSet (K:Type*) [Field K] [NumberField K] :
   Set (realSpace K) :=
 Set.univ.pi fun w ↦ if w = w₀ then Set.univ else Set.Ico 0 1

theorem measurableSet_unitFundamentalParamSet :
   MeasurableSet (unitFundamentalParamSet K) := by
 classical
 refine MeasurableSet.univ_pi fun _ ↦ ?_
 split_ifs
 · simp
 · simp

theorem mem_unitFundamentalParamSet_iff
   (x:realSpace K) :
   x ∈ unitFundamentalParamSet K ↔
     ∀ w, w ≠ w₀ → x w ∈ Set.Ico 0 1 := by simp

open scoped Classical in

def unitFloor (x:realSpace K):InfinitePlace K → ℤ :=
 fun w ↦ if w = w₀ then 0 else ⌊x w⌋

open scoped Classical in

def unitCoordinateShift
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ):realSpace K :=
 fun w ↦ if hw:w = w₀ then 0 else z ⟨w, hw⟩

open scoped Classical in

def fundamentalUnitForShift
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ):(𝓞 K)ˣ :=
 ∏ i, fundSystem K (equivFinRank.symm i) ^ z i

theorem expMapBasis_add_unitCoordinateShift
   (x:realSpace K) (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   expMapBasis (x + unitCoordinateShift z) =
     (fun w ↦ w (fundamentalUnitForShift z)) * expMapBasis x := by
 classical
 ext w
 rw [expMapBasis_apply', expMapBasis_apply']
 simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
 have hradial :
     (x + unitCoordinateShift z) w₀ = x w₀ := by
   simp [unitCoordinateShift]
 have hcoord (i:{w:InfinitePlace K // w ≠ w₀}) :
     (x + unitCoordinateShift z) i = x i + (z i:ℝ) := by
   simp [unitCoordinateShift, i.prop]
 have hrpow (i:{w:InfinitePlace K // w ≠ w₀}) :
     w (fundSystem K (equivFinRank.symm i)) ^
         (x i + (z i:ℝ)) =
       w (fundSystem K (equivFinRank.symm i)) ^ x i *
         w (fundSystem K (equivFinRank.symm i)) ^ z i := by
   rw [Real.rpow_add_intCast]
   simp
 rw [hradial]
 simp_rw [hcoord, hrpow]
 rw [Finset.prod_mul_distrib]
 have hunit :
     w (fundamentalUnitForShift z) =
       ∏ i, w (fundSystem K (equivFinRank.symm i)) ^ z i := by
   rw [fundamentalUnitForShift, Units.coe_prod, map_prod, map_prod]
   apply Finset.prod_congr rfl
   intro i _
   cases z i <;> simp [zpow_negSucc, map_inv₀]
 grind

open scoped Classical in

def unitFundamentalTranslate
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ):Set (realSpace K) :=
 (fun x ↦ x - unitCoordinateShift z) ⁻¹' unitFundamentalParamSet K

theorem measurableSet_unitFundamentalTranslate
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   MeasurableSet (unitFundamentalTranslate z) :=
 (measurable_id.sub_const _)
   measurableSet_unitFundamentalParamSet

theorem mem_unitFundamentalTranslate_iff
   (x:realSpace K) (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   x ∈ unitFundamentalTranslate z ↔
     (fun i:{w:InfinitePlace K // w ≠ w₀} ↦ unitFloor x i) = z := by
 rw [unitFundamentalTranslate, Set.mem_preimage,
   mem_unitFundamentalParamSet_iff]
 constructor
 · intro hx
   funext i
   have hi := hx i i.prop
   have hi':x i - (z i:ℝ) ∈ Set.Ico 0 1 := by
     simpa [unitCoordinateShift, i.prop] using hi
   have hfloor :
       ⌊x i - (z i:ℝ)⌋ = 0 :=
     Int.floor_eq_zero_iff.mpr hi'
   simp only [Int.floor_sub_intCast] at hfloor
   simpa [unitFloor, i.prop] using sub_eq_zero.mp hfloor
 · intro hz w hw
   have hfloor := congr_fun hz ⟨w, hw⟩
   have hfloor':⌊x w⌋ = z ⟨w, hw⟩ := by
     simpa [unitFloor, hw] using hfloor
   have hshift :
       unitCoordinateShift z w = (z ⟨w, hw⟩:ℝ) := by
     simp [unitCoordinateShift, hw]
   simp only [Pi.sub_apply, hshift]
   rw [← hfloor']
   simpa only [Int.fract] using
     (show Int.fract (x w) ∈ Set.Ico (0:ℝ) 1 from
       ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

theorem pairwise_disjoint_unitFundamentalTranslate :
   Pairwise fun (z z':{w:InfinitePlace K // w ≠ w₀} → ℤ) ↦
     Disjoint (unitFundamentalTranslate z) (unitFundamentalTranslate z') := by
 intro z z' hne
 rw [Set.disjoint_left]
 intro x hx hx'
 have hz := (mem_unitFundamentalTranslate_iff x z).mp hx
 have hz' := (mem_unitFundamentalTranslate_iff x z').mp hx'
 simp_all

theorem iUnion_unitFundamentalTranslate :
   ⋃ z:{w:InfinitePlace K // w ≠ w₀} → ℤ,
     unitFundamentalTranslate z = Set.univ := by
 ext x
 simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
 exact ⟨fun i ↦ unitFloor x i,
   (mem_unitFundamentalTranslate_iff _ _).mpr rfl⟩

theorem unitFundamentalTranslate_eq_image
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   unitFundamentalTranslate z =
     (fun x ↦ x + unitCoordinateShift z) '' unitFundamentalParamSet K := by
 ext x
 constructor
 · intro hx
   refine ⟨x - unitCoordinateShift z, hx, ?_⟩
   simp
 · rintro ⟨y, hy, rfl⟩
   simpa [unitFundamentalTranslate] using hy

theorem setIntegral_unitFundamentalTranslate
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K → E)
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   (∫ x in unitFundamentalTranslate z, f x) =
     ∫ x in unitFundamentalParamSet K,
       f (x + unitCoordinateShift z) := by
 rw [unitFundamentalTranslate_eq_image]
 let e:realSpace K ≃ᵐ realSpace K :=
   MeasurableEquiv.addRight (unitCoordinateShift z)
 have he:MeasurePreserving e volume volume :=
   ⟨e.measurable, by
     simpa [e] using
       (map_add_right_eq_self volume (unitCoordinateShift z))⟩
 exact he.setIntegral_image_emb e.measurableEmbedding f
   (unitFundamentalParamSet K)

theorem integral_eq_tsum_setIntegral_unitFundamentalTranslate
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K → E) (hf:Integrable f) :
   (∫ x, f x) =
     ∑' z:{w:InfinitePlace K // w ≠ w₀} → ℤ,
       ∫ x in unitFundamentalTranslate z, f x := by
 calc
   (∫ x, f x) =
       ∫ x in ⋃ z:{w:InfinitePlace K // w ≠ w₀} → ℤ,
         unitFundamentalTranslate z, f x := by
     rw [iUnion_unitFundamentalTranslate, setIntegral_univ]
   _ = _ := integral_iUnion measurableSet_unitFundamentalTranslate
     pairwise_disjoint_unitFundamentalTranslate (by
       rw [iUnion_unitFundamentalTranslate]
       simp_all)

theorem integral_eq_tsum_setIntegral_add_unitCoordinateShift
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:realSpace K → E) (hf:Integrable f) :
   (∫ x, f x) =
     ∑' z:{w:InfinitePlace K // w ≠ w₀} → ℤ,
       ∫ x in unitFundamentalParamSet K,
         f (x + unitCoordinateShift z) := by
 rw [integral_eq_tsum_setIntegral_unitFundamentalTranslate f hf]
 congr 1
 funext z
 exact setIntegral_unitFundamentalTranslate f z

open scoped Classical in
theorem setIntegral_expMapBasis_image
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set (realSpace K)} (hs:MeasurableSet s)
   (f:realSpace K → E) :
   (∫ q in expMapBasis '' s, f q) =
     ∫ x in s,
       (Real.exp (x w₀ * Module.finrank ℚ K) *
         (∏ w:{w:InfinitePlace K // IsComplex w},
           expMapBasis x w.1)⁻¹ *
         2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
           f (expMapBasis x) := by
 rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
   (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
   (injective_expMapBasis K).injOn]
 apply setIntegral_congr_fun hs
 intro x _
 change |(fderiv_expMapBasis K x).det| • f (expMapBasis x) = _
 rw [abs_det_fderiv_expMapBasis]

open scoped Classical in
theorem integrableOn_expMapBasis_image_iff
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {s:Set (realSpace K)} (hs:MeasurableSet s)
   (f:realSpace K → E) :
   IntegrableOn f (expMapBasis '' s) ↔
     IntegrableOn
       (fun x ↦
         (Real.exp (x w₀ * Module.finrank ℚ K) *
           (∏ w:{w:InfinitePlace K // IsComplex w},
             expMapBasis x w.1)⁻¹ *
           2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
             f (expMapBasis x))
       s := by
 rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
   (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt)
   (injective_expMapBasis K).injOn]
 apply integrableOn_congr_fun _ hs
 intro x _
 dsimp only
 rw [abs_det_fderiv_expMapBasis]

end DedekindZetaZeroFree.Theta

end

end

section

noncomputable section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι:Type*}

def torusQuotientMap (x:ι → ℝ):UnitAddTorus ι :=
 fun i ↦ (x i:UnitAddCircle)

theorem isOpenQuotientMap_torusQuotientMap :
   IsOpenQuotientMap (torusQuotientMap:(ι → ℝ) → UnitAddTorus ι) := by
 change IsOpenQuotientMap
   (Pi.map fun _:ι ↦ ((↑):ℝ → UnitAddCircle))
 exact IsOpenQuotientMap.piMap fun _ ↦
   QuotientAddGroup.isOpenQuotientMap_mk

theorem surjective_torusQuotientMap :
   Function.Surjective
     (torusQuotientMap:(ι → ℝ) → UnitAddTorus ι) :=
 isOpenQuotientMap_torusQuotientMap.surjective

theorem exists_intPi_add_of_torusQuotientMap_eq
   {x y:ι → ℝ} (h:torusQuotientMap x = torusQuotientMap y) :
   ∃ n:ι → ℤ, y = x + fun i ↦ (n i:ℝ) := by
 classical
 have hi (i:ι) :
     ∃ n:ℤ, y i = x i + (n:ℝ) := by
   have hz:((y i - x i:ℝ):UnitAddCircle) = 0 := by
     change (y i:UnitAddCircle) - (x i:UnitAddCircle) = 0
     rw [sub_eq_zero]
     exact (congrFun h i).symm
   obtain ⟨n, hn⟩ :=
     (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
   grind
 choose n hn using hi
 exact ⟨n, funext hn⟩

theorem torusQuotientMap_add_intPi
   (x:ι → ℝ) (n:ι → ℤ) :
   torusQuotientMap (x + fun i ↦ (n i:ℝ)) =
     torusQuotientMap x := by
 ext i
 simp [torusQuotientMap]

noncomputable def intPeriodization (f:(ι → ℝ) → ℂ) (x:ι → ℝ):ℂ :=
 ∑' n:ι → ℤ, f (x + fun i ↦ (n i:ℝ))

theorem intPeriodization_add_intPi
   (f:(ι → ℝ) → ℂ) (x:ι → ℝ) (k:ι → ℤ) :
   intPeriodization f (x + fun i ↦ (k i:ℝ)) =
     intPeriodization f x := by
 unfold intPeriodization
 calc
   (∑' n:ι → ℤ,
       f ((x + fun i ↦ (k i:ℝ)) + fun i ↦ (n i:ℝ))) =
       ∑' n:ι → ℤ,
         f (x + fun i ↦ ((k + n) i:ℝ)) := by
     apply tsum_congr
     intro n
     congr 1
     funext i
     simp [add_assoc]
   _ = ∑' n:ι → ℤ, f (x + fun i ↦ (n i:ℝ)) :=
     Equiv.tsum_eq (Equiv.addLeft k)
       (fun n:ι → ℤ ↦ f (x + fun i ↦ (n i:ℝ)))

theorem intPeriodization_eq_of_torusQuotientMap_eq
   (f:(ι → ℝ) → ℂ) {x y:ι → ℝ}
   (h:torusQuotientMap x = torusQuotientMap y) :
   intPeriodization f x = intPeriodization f y := by
 obtain ⟨n, rfl⟩ := exists_intPi_add_of_torusQuotientMap_eq h
 exact (intPeriodization_add_intPi f x n).symm

noncomputable def torusLift {A:Type*} (f:(ι → ℝ) → A) :
   UnitAddTorus ι → A :=
 fun x ↦ f (Function.surjInv surjective_torusQuotientMap x)

theorem torusLift_comp_torusQuotientMap {A:Type*}
   (f:(ι → ℝ) → A)
   (hf:∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
   torusLift f ∘ torusQuotientMap = f := by
 funext x
 apply hf
 exact Function.rightInverse_surjInv
   surjective_torusQuotientMap (torusQuotientMap x)

theorem continuous_torusLift {A:Type*} [TopologicalSpace A]
   (f:(ι → ℝ) → A) (hfc:Continuous f)
   (hf:∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
   Continuous (torusLift f) := by
 apply isOpenQuotientMap_torusQuotientMap.continuous_comp_iff.mp
 simpa [torusLift_comp_torusQuotientMap f hf] using hfc

noncomputable def torusContinuousMap {A:Type*} [TopologicalSpace A]
   (f:(ι → ℝ) → A) (hfc:Continuous f)
   (hf:∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y) :
   C(UnitAddTorus ι, A) :=
 ⟨torusLift f, continuous_torusLift f hfc hf⟩

@[simp]
theorem torusContinuousMap_comp_torusQuotientMap
   {A:Type*} [TopologicalSpace A]
   (f:(ι → ℝ) → A) (hfc:Continuous f)
   (hf:∀ x y, torusQuotientMap x = torusQuotientMap y → f x = f y)
   (x:ι → ℝ) :
   torusContinuousMap f hfc hf (torusQuotientMap x) = f x :=
 congrFun (torusLift_comp_torusQuotientMap f hf) x

noncomputable def torusPeriodization
   (f:(ι → ℝ) → ℂ) (hf:Continuous (intPeriodization f)) :
   C(UnitAddTorus ι, ℂ) :=
 torusContinuousMap (intPeriodization f) hf
   (fun _x _y h ↦ intPeriodization_eq_of_torusQuotientMap_eq f h)

@[simp]
theorem torusPeriodization_apply_quotient
   (f:(ι → ℝ) → ℂ) (hf:Continuous (intPeriodization f))
   (x:ι → ℝ) :
   torusPeriodization f hf (torusQuotientMap x) =
     intPeriodization f x :=
 torusContinuousMap_comp_torusQuotientMap _ _ _ x

end DedekindZetaZeroFree.AbelianQuotient.Theta

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι:Type*} [Fintype ι]

theorem mFourier_torusQuotientMap
   (n:ι → ℤ) (x:ι → ℝ) :
   UnitAddTorus.mFourier n (torusQuotientMap x) =
     Complex.exp (2 * Real.pi * Complex.I *
       ∑ i, (n i:ℂ) * (x i:ℂ)) := by
 simp only [UnitAddTorus.mFourier, torusQuotientMap,
   ContinuousMap.coe_mk, fourier_coe_apply]
 rw [← Complex.exp_sum]
 push_cast
 rw [Finset.mul_sum]
 ring_nf

theorem mFourier_neg_torusQuotientMap
   (n:ι → ℤ) (x:ι → ℝ) :
   UnitAddTorus.mFourier (-n) (torusQuotientMap x) =
     Complex.exp (-2 * Real.pi * Complex.I *
       ∑ i, (n i:ℂ) * (x i:ℂ)) := by
 rw [mFourier_torusQuotientMap]
 simp

@[simp]
theorem norm_mFourier_torusQuotientMap
   (n:ι → ℤ) (x:ι → ℝ) :
   ‖UnitAddTorus.mFourier n (torusQuotientMap x)‖ = 1 := by
 simp only [UnitAddTorus.mFourier, torusQuotientMap,
   ContinuousMap.coe_mk, norm_prod, fourier_coe_apply]
 apply Finset.prod_eq_one
 intro i _
 rw [Complex.norm_exp]
 simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

section

open Module Submodule
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E]

theorem innerBilin_nondegenerate [InnerProductSpace ℝ E] :
   (innerₗ E).Nondegenerate := by
 constructor
 · intro x hx
   exact inner_self_eq_zero.mp (hx x)
 · intro x hx
   exact inner_self_eq_zero.mp (hx x)

noncomputable def dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   Basis ι ℝ E :=
 LinearMap.BilinForm.dualBasis (innerₗ E) innerBilin_nondegenerate
   (b.ofZLatticeBasis ℝ L)

theorem inner_dualRealBasis_apply [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L)
   (i:ι) (x:E) :
   inner ℝ (dualRealBasis L b i) x =
     (b.ofZLatticeBasis ℝ L).repr x i := by
 change (innerₗ E) (dualRealBasis L b i) x = _
 simp [dualRealBasis, LinearMap.BilinForm.dualBasis,
   Basis.coe_dualBasis]

noncomputable def dualLattice [InnerProductSpace ℝ E]
   (L:Submodule ℤ E):Submodule ℤ E :=
 LinearMap.BilinForm.dualSubmodule (innerₗ E) L

theorem mem_dualLattice_iff [InnerProductSpace ℝ E]
   (L:Submodule ℤ E) (y:E) :
   y ∈ dualLattice L ↔ ∀ x:L, ∃ n:ℤ, inner ℝ y (x:E) = n := by
 constructor
 · intro hy x
   obtain ⟨n, hn⟩ := Submodule.mem_one.mp (hy x x.2)
   exact ⟨n, hn.symm⟩
 · intro hy x hx
   obtain ⟨n, hn⟩ := hy ⟨x, hx⟩
   simp_all

theorem span_range_dualRealBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   span ℤ (Set.range (dualRealBasis L b)) = dualLattice L := by
 unfold dualLattice dualRealBasis
 calc
   span ℤ (Set.range (LinearMap.BilinForm.dualBasis (innerₗ E)
     innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L))) =
       LinearMap.BilinForm.dualSubmodule (innerₗ E)
         (span ℤ (Set.range (b.ofZLatticeBasis ℝ L))) :=
     (LinearMap.BilinForm.dualSubmodule_span_of_basis
       (innerₗ E) innerBilin_nondegenerate (b.ofZLatticeBasis ℝ L)).symm
   _ = LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
     rw [b.ofZLatticeBasis_span ℝ]

instance dualLattice.instDiscreteTopology [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
   DiscreteTopology (dualLattice L) := by
 classical
 rw [← span_range_dualRealBasis L (Free.chooseBasis ℤ L)]
 infer_instance

noncomputable def dualLatticeBasis [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L) :
   Basis ι ℤ (dualLattice L) :=
 ((dualRealBasis L b).restrictScalars ℤ).map
   (LinearEquiv.ofEq _ _ (span_range_dualRealBasis L b))

@[simp]
theorem dualLatticeBasis_apply_coe [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {ι:Type*} [Finite ι] [DecidableEq ι] (b:Basis ι ℤ L)
   (i:ι) :
   ((dualLatticeBasis L b i:dualLattice L):E) =
     dualRealBasis L b i := by
 rw [dualLatticeBasis, Basis.map_apply]
 simp

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Filter Asymptotics
open scoped Topology

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E]

noncomputable def latticeGaussian (a:ℝ) (x:E):ℂ :=
 Complex.exp (-(a:ℂ) * (‖x‖:ℂ) ^ 2)

theorem norm_latticeGaussian (a:ℝ) (x:E) :
   ‖latticeGaussian a x‖ = Real.exp (-a * ‖x‖ ^ 2) := by
 have hvalue :
     latticeGaussian a x =
       ((Real.exp (-a * ‖x‖ ^ 2):ℝ):ℂ) := by
   unfold latticeGaussian
   simp
 rw [hvalue, Complex.norm_real,
   Real.norm_of_nonneg (Real.exp_pos _).le]

theorem norm_latticeGaussian_add_le
   {a:ℝ} (ha:0 ≤ a) (y z:E) :
   ‖latticeGaussian a (y + z)‖ ≤
     Real.exp (a * ‖y‖ ^ 2) * ‖latticeGaussian (a / 2) z‖ := by
 rw [norm_latticeGaussian, norm_latticeGaussian, ← Real.exp_add]
 apply Real.exp_le_exp.mpr
 have htri:‖z‖ ≤ ‖y + z‖ + ‖y‖ := by
   calc
     ‖z‖ = ‖(y + z) - y‖ := by simp
     _ ≤ ‖y + z‖ + ‖y‖ := norm_sub_le _ _
 have hsquare :
     ‖z‖ ^ 2 ≤ 2 * ‖y + z‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
   nlinarith [sq_nonneg (‖y + z‖ - ‖y‖),
     norm_nonneg z, norm_nonneg (y + z), norm_nonneg y]
 nlinarith

theorem summable_latticeGaussian [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] {a:ℝ} (ha:0 < a) :
   Summable (fun x:L ↦ latticeGaussian a (x:E)) := by
 let r:ℝ := -(Module.finrank ℤ L + 1)
 have hr:r < -(Module.finrank ℤ L:ℝ) := by grind
 have hclosed:IsClosed (L:Set E) :=
   by
     change IsClosed (L.toAddSubgroup:Set E)
     exact AddSubgroup.isClosed_of_discrete
 have htend :
     Tendsto (norm ∘ ((↑):L → E)) cofinite atTop :=
   tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding
     hclosed.isClosedEmbedding_subtypeVal
 have hdecay :=
   (rexp_neg_quadratic_isLittleO_rpow_atTop
     (a := -a) (b := 0) (by grind) r).isBigO.comp_tendsto htend
 have hreal :
     Summable (fun x:L ↦ Real.exp (-a * ‖(x:E)‖ ^ 2)) := by
   obtain ⟨c, hc, hbound⟩ := hdecay.exists_pos
   apply ((ZLattice.summable_norm_rpow L r hr).mul_left c).of_norm_bounded_eventually
   filter_upwards [hbound.bound] with x hx
   simpa [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
     Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hx
 apply hreal.of_norm_bounded
 intro x
 rw [norm_latticeGaussian]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E]

noncomputable def latticeTheta
   (L:Submodule ℤ E) (a:ℝ):ℂ :=
 ∑' x:L, latticeGaussian a (x:E)

theorem latticeTheta_map_linearIsometryEquiv [NormedSpace ℝ E]
   (L:Submodule ℤ E) (e:E ≃ₗᵢ[ℝ] E) (a:ℝ) :
   latticeTheta
       (L.map (e.toLinearEquiv.restrictScalars ℤ).toLinearMap) a =
     latticeTheta L a := by
 let eZ:E ≃ₗ[ℤ] E := e.toLinearEquiv.restrictScalars ℤ
 let eL :
     L ≃ₗ[ℤ] L.map eZ.toLinearMap :=
   Submodule.equivMapOfInjective eZ.toLinearMap eZ.injective L
 rw [latticeTheta, latticeTheta, ← eL.toEquiv.tsum_eq]
 apply tsum_congr
 intro x
 unfold latticeGaussian
 rw [show ((eL.toEquiv x:L.map eZ.toLinearMap):E) = e x by rfl,
   e.norm_map]

theorem summable_latticeTheta [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] {a:ℝ} (ha:0 < a) :
   Summable (fun x:L ↦ latticeGaussian a (x:E)) :=
 summable_latticeGaussian L ha

noncomputable def dualLatticeTheta [InnerProductSpace ℝ E]
   (L:Submodule ℤ E) (a:ℝ):ℂ :=
 latticeTheta (dualLattice L) a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]

noncomputable def latticePoint (L:Submodule ℤ E) (b:Basis ι ℤ L) (n:ι → ℤ):E :=
 (b.equivFun.symm n:L)

noncomputable def dualLatticePoint [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) (n:ι → ℤ):E :=
 ((dualLatticeBasis L b).equivFun.symm n:dualLattice L)

theorem inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) (n:ι → ℤ) (x:ι → ℝ) :
   inner ℝ (dualLatticePoint L b n)
       ((b.ofZLatticeBasis ℝ L).equivFun.symm x) =
     ∑ i, (n i:ℝ) * x i := by
 rw [dualLatticePoint, Basis.equivFun_symm_apply]
 have hn :
     ((↑(∑ i, n i • dualLatticeBasis L b i) :
         dualLattice L):E) =
       ∑ i, (n i:ℝ) • dualRealBasis L b i := by
   change (dualLattice L).subtype
     (∑ i, n i • dualLatticeBasis L b i) = _
   rw [map_sum]
   apply Finset.sum_congr rfl
   intro i _
   rw [map_zsmul]
   have hd :
       (dualLattice L).subtype (dualLatticeBasis L b i) =
         dualRealBasis L b i :=
     dualLatticeBasis_apply_coe L b i
   rw [hd]
   exact (Int.cast_smul_eq_zsmul ℝ (n i)
     (dualRealBasis L b i)).symm
 rw [hn, sum_inner]
 have hrepr (i:ι) :
     (b.ofZLatticeBasis ℝ L).repr
         ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i := by
   change (b.ofZLatticeBasis ℝ L).equivFun
     ((b.ofZLatticeBasis ℝ L).equivFun.symm x) i = x i
   rw [LinearEquiv.apply_symm_apply]
 simp_rw [real_inner_smul_left,
   inner_dualRealBasis_apply, hrepr]

theorem latticeTheta_eq_tsum_coordinates
   (L:Submodule ℤ E) (b:Basis ι ℤ L) (a:ℝ) :
   latticeTheta L a =
     ∑' n:ι → ℤ, latticeGaussian a (latticePoint L b n) := by
 symm
 simpa [latticeTheta, latticePoint] using
   (Equiv.tsum_eq b.equivFun.toEquiv.symm
     (fun x:L ↦ latticeGaussian a (x:E)))

theorem dualLatticeTheta_eq_tsum_coordinates
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) (a:ℝ) :
   dualLatticeTheta L a =
     ∑' n:ι → ℤ, latticeGaussian a (dualLatticePoint L b n) := by
 symm
 simpa [dualLatticeTheta, latticeTheta, dualLatticePoint] using
   (Equiv.tsum_eq (dualLatticeBasis L b).equivFun.toEquiv.symm
     (fun x:dualLattice L ↦ latticeGaussian a (x:E)))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]

noncomputable def coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (x:ι → ℝ):ℂ :=
 latticeGaussian a ((b.ofZLatticeBasis ℝ L).equivFun.symm x)

noncomputable def coordinateBasisMap [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) :
   C(ι → ℝ, E) :=
 let e := LinearEquiv.toContinuousLinearEquiv
   (b.ofZLatticeBasis ℝ L).equivFun.symm
 ⟨e, e.continuous⟩

theorem continuous_coordinateGaussian [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) :
   Continuous (coordinateGaussian L b a) := by
 classical
 unfold coordinateGaussian latticeGaussian
 have hlin:Continuous fun x:ι → ℝ ↦
     (b.ofZLatticeBasis ℝ L).equivFun.symm x :=
   (LinearEquiv.toContinuousLinearEquiv
     (b.ofZLatticeBasis ℝ L).equivFun.symm).continuous
 fun_prop

theorem ofZLatticeBasis_equivFun_symm_intCast
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (n:ι → ℤ) :
   (b.ofZLatticeBasis ℝ L).equivFun.symm (fun i ↦ (n i:ℝ)) =
     latticePoint L b n := by
 rw [Basis.equivFun_symm_apply, latticePoint,
   Basis.equivFun_symm_apply]
 have hcoe :
     ((↑(∑ i, n i • b i):L):E) =
       ∑ i, n i • (b i:E) := by simp
 rw [hcoe]
 apply Finset.sum_congr rfl
 intro i _
 rw [Basis.ofZLatticeBasis_apply]
 exact Int.cast_smul_eq_zsmul ℝ (n i) (b i:E)

noncomputable def coordinateGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (n:ι → ℤ) :
   C(ι → ℝ, ℂ) :=
 ⟨fun x ↦ coordinateGaussian L b a
     (x + fun i ↦ (n i:ℝ)),
   (continuous_coordinateGaussian L b a).comp
     (continuous_id.add (continuous_pi fun _ ↦ continuous_const))⟩

theorem summable_norm_latticeGaussian_latticePoint
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   Summable (fun n:ι → ℤ ↦
     ‖latticeGaussian a (latticePoint L b n)‖) := by
 have hs := (Equiv.summable_iff
   (e := b.equivFun.toEquiv.symm)).mpr
     (summable_latticeGaussian L ha).norm
 simpa [Function.comp_def, latticePoint] using hs

theorem norm_coordinateGaussianTranslate_apply_le
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a)
   (x:ι → ℝ) (n:ι → ℤ) :
   ‖coordinateGaussianTranslate L b a n x‖ ≤
     Real.exp (a * ‖coordinateBasisMap L b x‖ ^ 2) *
       ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
 classical
 change ‖coordinateGaussian L b a
     (x + fun i ↦ (n i:ℝ))‖ ≤ _
 have hsplit :
     (b.ofZLatticeBasis ℝ L).equivFun.symm
         (x + fun i ↦ (n i:ℝ)) =
       coordinateBasisMap L b x + latticePoint L b n := by
   rw [map_add, ofZLatticeBasis_equivFun_symm_intCast]
   rfl
 rw [coordinateGaussian, hsplit]
 exact norm_latticeGaussian_add_le ha.le _ _

theorem norm_restrict_coordinateGaussianTranslate_le
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a)
   (K:TopologicalSpace.Compacts (ι → ℝ)) (n:ι → ℤ) :
   ‖(coordinateGaussianTranslate L b a n).restrict K‖ ≤
     Real.exp (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2) *
       ‖latticeGaussian (a / 2) (latticePoint L b n)‖ := by
 classical
 apply (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_pos _).le
   (norm_nonneg _))).2
 intro x
 refine (norm_coordinateGaussianTranslate_apply_le
   L b ha x n).trans ?_
 apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
 apply Real.exp_le_exp.mpr
 apply mul_le_mul_of_nonneg_left _ ha.le
 have hx := ContinuousMap.norm_coe_le_norm
   ((coordinateBasisMap L b).restrict K) x
 change ‖coordinateBasisMap L b (x:ι → ℝ)‖ ≤
   ‖(coordinateBasisMap L b).restrict K‖ at hx
 nlinarith [norm_nonneg (coordinateBasisMap L b x),
   norm_nonneg ((coordinateBasisMap L b).restrict K)]

theorem summable_norm_restrict_coordinateGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a)
   (K:TopologicalSpace.Compacts (ι → ℝ)) :
   Summable (fun n:ι → ℤ ↦
     ‖(coordinateGaussianTranslate L b a n).restrict K‖) := by
 classical
 let C := Real.exp
   (a * ‖(coordinateBasisMap L b).restrict K‖ ^ 2)
 have hbase := summable_norm_latticeGaussian_latticePoint
   L b (half_pos ha)
 apply (hbase.mul_left C).of_norm_bounded
 intro n
 rw [Real.norm_of_nonneg (norm_nonneg _)]
 exact norm_restrict_coordinateGaussianTranslate_le L b ha K n

private theorem summable_coordinateGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   Summable (coordinateGaussianTranslate L b a) := by
 classical
 apply ContinuousMap.summable_of_locally_summable_norm
 intro K
 exact summable_norm_restrict_coordinateGaussianTranslate L b ha K

theorem continuous_intPeriodization_coordinateGaussian
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   Continuous (intPeriodization (coordinateGaussian L b a)) := by
 classical
 let F := coordinateGaussianTranslate L b a
 have hF:Summable F :=
   summable_coordinateGaussianTranslate L b ha
 have hcontinuous:Continuous fun x:ι → ℝ ↦ (∑' n, F n) x :=
   (∑' n, F n).continuous
 have heval (x:ι → ℝ) :
     (∑' n, F n) x =
       intPeriodization (coordinateGaussian L b a) x := by
   calc
     (∑' n, F n) x = ∑' n, (F n) x :=
       (ContinuousMap.tsum_apply hF x).symm
     _ = intPeriodization (coordinateGaussian L b a) x := rfl
 simp_all

noncomputable def gaussianTorusPeriodization
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (ha:0 < a) :
   C(UnitAddTorus ι, ℂ) :=
 torusPeriodization (coordinateGaussian L b a)
   (continuous_intPeriodization_coordinateGaussian L b ha)

theorem gaussianTorusPeriodization_zero
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   gaussianTorusPeriodization L b a ha 0 = latticeTheta L a := by
 classical
 rw [show (0:UnitAddTorus ι) =
     torusQuotientMap (0:ι → ℝ) by rfl]
 rw [gaussianTorusPeriodization,
   torusPeriodization_apply_quotient]
 unfold intPeriodization coordinateGaussian
 simp_rw [zero_add,
   ofZLatticeBasis_equivFun_symm_intCast]
 exact (latticeTheta_eq_tsum_coordinates L b a).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module Submodule MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

noncomputable def coordinateIntLattice:Submodule ℤ (ι → ℝ) :=
 span ℤ (Set.range (Pi.basisFun ℝ ι))

noncomputable def coordinateIntBasis :
   Basis ι ℤ (coordinateIntLattice (ι := ι)) :=
 (Pi.basisFun ℝ ι).restrictScalars ℤ

noncomputable def coordinateIntPoint (n:ι → ℤ) :
   coordinateIntLattice (ι := ι) :=
 (coordinateIntBasis (ι := ι)).equivFun.symm n

omit [DecidableEq ι] in
@[simp]
theorem coordinateIntPoint_apply (n:ι → ℤ) (i:ι) :
   (coordinateIntPoint n:ι → ℝ) i = n i := by
 classical
 rw [coordinateIntPoint, Basis.equivFun_symm_apply]
 change (coordinateIntLattice (ι := ι)).subtype
   (∑ j, n j • coordinateIntBasis j) i = _
 rw [map_sum]
 simp_rw [map_zsmul]
 rw [Finset.sum_apply]
 have hb (j:ι) :
     (coordinateIntLattice (ι := ι)).subtype
       (coordinateIntBasis j) =
         Pi.basisFun ℝ ι j :=
   Basis.restrictScalars_apply ℤ (Pi.basisFun ℝ ι) j
 simp_rw [hb]
 simp only [Pi.basisFun_apply, Pi.smul_apply, zsmul_eq_mul]
 rw [Finset.sum_eq_single i]
 · simp
 · simp_all
 · simp

omit [DecidableEq ι] in
theorem pi_Ioc_ae_eq_pi_Ico :
   ({x:ι → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}:Set (ι → ℝ)) =ᵐ[volume]
     {x:ι → ℝ | ∀ i, x i ∈ Ico (0:ℝ) 1} := by
 have hioc :
     ({x:ι → ℝ | ∀ i, x i ∈ Ioc (0:ℝ) 1}:Set (ι → ℝ)) =
       Set.pi Set.univ fun _:ι ↦ Ioc (0:ℝ) 1 := by grind
 have hico :
     ({x:ι → ℝ | ∀ i, x i ∈ Ico (0:ℝ) 1}:Set (ι → ℝ)) =
       Set.pi Set.univ fun _:ι ↦ Ico (0:ℝ) 1 := by
   ext
   simp
 rw [hioc, hico, MeasureTheory.volume_pi]
 exact (Measure.pi_Ioc_ae_eq_pi_Icc.trans
   Measure.pi_Ico_ae_eq_pi_Icc.symm)

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ico
   {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   (f:(ι → ℝ) → A) (hf:Integrable f) :
   ∫ x, f x =
     ∑' n:ι → ℤ,
       ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ico 0 1},
         f ((fun i ↦ (n i:ℝ)) + x) := by
 classical
 let:VAddInvariantMeasure
     (span ℤ (Set.range (Pi.basisFun ℝ ι))) (ι → ℝ) volume :=
   ⟨fun c s _ ↦ measure_preimage_add volume (c:ι → ℝ) s⟩
 have hfund :=
   (ZSpan.isAddFundamentalDomain
     (Pi.basisFun ℝ ι) volume).integral_eq_tsum'' f hf
 rw [ZSpan.fundamentalDomain_pi_basisFun] at hfund
 have hset :
     (Set.pi Set.univ fun _:ι ↦ Ico (0:ℝ) 1) =
       {x:ι → ℝ | ∀ i, x i ∈ Ico 0 1} := by grind
 rw [hset] at hfund
 have hvadd
     (z:span ℤ (Set.range (Pi.basisFun ℝ ι)))
     (x:ι → ℝ) :
     z +ᵥ x = (z:ι → ℝ) + x := rfl
 simp_rw [hvadd] at hfund
 calc
   ∫ x, f x =
       ∑' z:coordinateIntLattice (ι := ι),
         ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ico 0 1},
           f ((z:ι → ℝ) + x) := by
     simpa [coordinateIntLattice] using hfund
   _ = ∑' n:ι → ℤ,
         ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ico 0 1},
           f ((coordinateIntPoint n:ι → ℝ) + x) := by
     exact (Equiv.tsum_eq
       (coordinateIntBasis (ι := ι)).equivFun.toEquiv.symm _).symm
   _ = _ := by
     apply tsum_congr
     intro n
     congr 1
     funext x
     congr 2
     funext i
     simp

omit [DecidableEq ι] in
theorem integral_eq_tsum_integral_pi_Ioc
   {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
   (f:(ι → ℝ) → A) (hf:Integrable f) :
   ∫ x, f x =
     ∑' n:ι → ℤ,
       ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
         f ((fun i ↦ (n i:ℝ)) + x) := by
 classical
 rw [integral_eq_tsum_integral_pi_Ico f hf]
 apply tsum_congr
 intro n
 exact setIntegral_congr_set pi_Ioc_ae_eq_pi_Ico.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory Set

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]

noncomputable def coordinateFourierCharacter
   (n:ι → ℤ) (x:ι → ℝ):ℂ :=
 UnitAddTorus.mFourier (-n) (torusQuotientMap x)

private theorem continuous_coordinateFourierCharacter (n:ι → ℤ) :
   Continuous (coordinateFourierCharacter n) := by
 unfold coordinateFourierCharacter
 exact (UnitAddTorus.mFourier (-n)).continuous.comp
   (continuous_pi fun i ↦
     continuous_quotient_mk'.comp (continuous_apply i))

theorem measurableSet_pi_Ioc {κ:Type*} [Finite κ] :
   MeasurableSet {x:κ → ℝ | ∀ i, x i ∈ Ioc 0 1} := by
 let := Fintype.ofFinite κ
 rw [ofPred_forall]
 apply MeasurableSet.iInter
 intro i
 have hi:Measurable (fun x:κ → ℝ ↦ x i) := measurable_pi_apply i
 exact measurableSet_Ioc.preimage hi

@[simp]
theorem norm_coordinateFourierCharacter
   (n:ι → ℤ) (x:ι → ℝ) :
   ‖coordinateFourierCharacter n x‖ = 1 :=
 norm_mFourier_torusQuotientMap (-n) x

noncomputable def coordinateFourierGaussian
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (n:ι → ℤ) (x:ι → ℝ):ℂ :=
 coordinateFourierCharacter n x * coordinateGaussian L b a x

noncomputable def coordinateFourierGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (n k:ι → ℤ)
   (x:ι → ℝ):ℂ :=
 coordinateFourierCharacter n x * coordinateGaussianTranslate L b a k x

theorem continuous_coordinateFourierGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (n k:ι → ℤ) :
   Continuous (coordinateFourierGaussianTranslate L b a n k) := by
 classical
 exact (continuous_coordinateFourierCharacter n).mul
   (coordinateGaussianTranslate L b a k).continuous

private theorem coordinateFourierCharacter_add_intPi
   (n k:ι → ℤ) (x:ι → ℝ) :
   coordinateFourierCharacter n ((fun i ↦ (k i:ℝ)) + x) =
     coordinateFourierCharacter n x := by
 unfold coordinateFourierCharacter
 congr 1
 rw [add_comm]
 exact torusQuotientMap_add_intPi x k

theorem coordinateFourierGaussian_add_intPi
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) (a:ℝ) (n k:ι → ℤ) (x:ι → ℝ) :
   coordinateFourierGaussian L b a n
       ((fun i ↦ (k i:ℝ)) + x) =
     coordinateFourierGaussianTranslate L b a n k x := by
 classical
 rw [coordinateFourierGaussian,
   coordinateFourierGaussianTranslate,
   coordinateFourierCharacter_add_intPi]
 congr 1
 exact congrArg (coordinateGaussian L b a) (add_comm _ _)

theorem summable_integral_norm_coordinateFourierGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι → ℤ) :
   Summable (fun k:ι → ℤ ↦
     ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
       ‖coordinateFourierGaussianTranslate L b a n k x‖) := by
 classical
 let S:Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
 let K:TopologicalSpace.Compacts (ι → ℝ) :=
   ⟨Icc (0:ι → ℝ) 1, isCompact_Icc⟩
 have hSK:S ⊆ K := by
   intro x hx
   exact ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
 have hS:MeasurableSet S := by
   dsimp [S]
   exact measurableSet_pi_Ioc
 have hKsum :=
   summable_norm_restrict_coordinateGaussianTranslate L b ha K
 have hmeasure:volume S < (⊤:ENNReal) :=
   lt_of_le_of_lt (measure_mono hSK) K.2.measure_lt_top
 have hbound (k:ι → ℤ) :
     ∫ x in S,
         ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
       volume.real S *
         ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
   have hInt :
       IntegrableOn
         (fun x ↦ ‖coordinateFourierGaussianTranslate L b a n k x‖)
         S := by
     exact ((continuous_coordinateFourierGaussianTranslate
       L b a n k).norm.integrableOn_Icc).mono_set hSK
   have hConst :
       IntegrableOn (fun _:ι → ℝ ↦
         ‖(coordinateGaussianTranslate L b a k).restrict K‖) S :=
     integrableOn_const (ne_of_lt hmeasure)
   calc
     ∫ x in S,
         ‖coordinateFourierGaussianTranslate L b a n k x‖ ≤
         ∫ _x in S,
           ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by
       apply integral_mono_ae hInt hConst
       filter_upwards [ae_restrict_mem hS] with x hx
       rw [coordinateFourierGaussianTranslate, norm_mul,
         norm_coordinateFourierCharacter, one_mul]
       exact ContinuousMap.norm_coe_le_norm
         ((coordinateGaussianTranslate L b a k).restrict K) ⟨x, hSK hx⟩
     _ = volume.real S *
         ‖(coordinateGaussianTranslate L b a k).restrict K‖ := by simp
 apply Summable.of_nonneg_of_le
     (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound
 exact hKsum.mul_left (volume.real S)

theorem integral_tsum_coordinateFourierGaussianTranslate
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι → ℤ) :
   ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
       ∑' k:ι → ℤ,
         coordinateFourierGaussianTranslate L b a n k x =
     ∑' k:ι → ℤ,
       ∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
         coordinateFourierGaussianTranslate L b a n k x := by
 classical
 symm
 apply integral_tsum_of_summable_integral_norm
 · intro k
   let S:Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc 0 1}
   let K:Set (ι → ℝ) := Icc 0 1
   have hSK:S ⊆ K := fun x hx ↦
     ⟨fun i ↦ (hx i).1.le, fun i ↦ (hx i).2⟩
   exact ((continuous_coordinateFourierGaussianTranslate
     L b a n k).integrableOn_Icc).mono_set hSK
 · exact summable_integral_norm_coordinateFourierGaussianTranslate
     L b ha n

theorem mFourierCoeff_gaussianTorusPeriodization
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι → ℤ)
   (hint:Integrable (coordinateFourierGaussian L b a n)) :
   UnitAddTorus.mFourierCoeff
       (gaussianTorusPeriodization L b a ha) n =
     ∫ x, coordinateFourierGaussian L b a n x := by
 classical
 rw [UnitAddTorus.mFourierCoeff_eq_integral _ n 0]
 simp only [Pi.zero_apply, zero_add]
 have hpoint (x:ι → ℝ) :
     UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
         gaussianTorusPeriodization L b a ha
           (torusQuotientMap x) =
       ∑' k:ι → ℤ,
         coordinateFourierGaussianTranslate L b a n k x := by
   rw [gaussianTorusPeriodization,
     torusPeriodization_apply_quotient]
   unfold intPeriodization coordinateFourierGaussianTranslate
     coordinateFourierCharacter
   rw [smul_eq_mul, tsum_mul_left]
   rfl
 change
   (∫ x in {x:ι → ℝ | ∀ i, x i ∈ Ioc 0 1},
     UnitAddTorus.mFourier (-n) (torusQuotientMap x) •
       gaussianTorusPeriodization L b a ha (torusQuotientMap x)) =
     ∫ x, coordinateFourierGaussian L b a n x
 simp_rw [hpoint]
 rw [integral_tsum_coordinateFourierGaussianTranslate L b ha n]
 rw [integral_eq_tsum_integral_pi_Ioc
   (coordinateFourierGaussian L b a n) hint]
 apply tsum_congr
 intro k
 apply setIntegral_congr_fun measurableSet_pi_Ioc
 intro x hx
 exact (coordinateFourierGaussian_add_intPi L b a n k x).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
 (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
 {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem map_ofZLatticeBasis_equivFun_symm_volume
   (b:Basis ι ℤ L) :
   Measure.map (b.ofZLatticeBasis ℝ L).equivFun.symm volume =
     (b.ofZLatticeBasis ℝ L).addHaar := by
 classical
 let e:(ι → ℝ) ≃L[ℝ] E :=
   LinearEquiv.toContinuousLinearEquiv
     (b.ofZLatticeBasis ℝ L).equivFun.symm
 have hcoord:(Pi.basisFun ℝ ι).addHaar =
     (volume:Measure (ι → ℝ)) := by
   rw [Basis.addHaar_def, Basis.parallelepiped_basisFun,
     addHaarMeasure_eq_volume_pi]
 rw [← hcoord]
 change Measure.map e (Pi.basisFun ℝ ι).addHaar =
   (b.ofZLatticeBasis ℝ L).addHaar
 rw [Basis.map_addHaar (Pi.basisFun ℝ ι) e]
 congr 1
 ext i
 simp [e]

omit [DecidableEq ι] in
theorem covolume_eq_volumeReal_parallelepiped
   (b:Basis ι ℤ L) :
   ZLattice.covolume L =
     volume.real
       ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E) := by
 classical
 rw [ZLattice.covolume_eq_det_mul_measureReal L volume b
   (b.ofZLatticeBasis ℝ L)]
 have hfun :
     ((fun x:L ↦ (x:E)) ∘ b) =
       (b.ofZLatticeBasis ℝ L:ι → E) := by
   funext i
   simp
 rw [hfun, Basis.det_self, abs_one, one_mul]
 exact measureReal_congr
   (ZSpan.fundamentalDomain_ae_parallelepiped
     (b.ofZLatticeBasis ℝ L) volume)

omit [DecidableEq ι] in
theorem volume_parallelepiped_ofZLatticeBasis
   (b:Basis ι ℤ L) :
   volume ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E) =
     ENNReal.ofReal (ZLattice.covolume L) := by
 classical
 have hfinite :
     volume ((b.ofZLatticeBasis ℝ L).parallelepiped:Set E) < ⊤ :=
   (b.ofZLatticeBasis ℝ L).parallelepiped.isCompact.measure_lt_top
 rw [covolume_eq_volumeReal_parallelepiped L b]
 exact (ENNReal.ofReal_toReal hfinite.ne).symm

omit [DecidableEq ι] in
theorem addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume
   (b:Basis ι ℤ L) :
   (b.ofZLatticeBasis ℝ L).addHaar =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ • volume := by
 classical
 rw [Basis.addHaar_eq_iff]
 rw [Measure.smul_apply,
   volume_parallelepiped_ofZLatticeBasis L b]
 have hc:Real.toNNReal (ZLattice.covolume L) ≠ 0 := by
   rw [ne_eq, Real.toNNReal_eq_zero]
   exact not_le_of_gt (ZLattice.covolume_pos L)
 change
   (↑((Real.toNNReal (ZLattice.covolume L))⁻¹):ENNReal) *
       ENNReal.ofReal (ZLattice.covolume L) = 1
 rw [ENNReal.coe_inv hc, ENNReal.ofNNReal_toNNReal]
 exact ENNReal.inv_mul_cancel
   (ENNReal.ofReal_ne_zero_iff.mpr (ZLattice.covolume_pos L))
   ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
theorem integral_comp_ofZLatticeBasis_equivFun_symm
   (b:Basis ι ℤ L) (f:E → ℂ) :
   (∫ x:ι → ℝ,
       f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       ∫ y:E, f y := by
 classical
 let e:(ι → ℝ) ≃ᵐ E :=
   (LinearEquiv.toContinuousLinearEquiv
     (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
 change (∫ x:ι → ℝ, f (e x)) = _
 rw [← integral_map_equiv (μ := volume) e f]
 change (∫ y:E, f y ∂Measure.map
   (b.ofZLatticeBasis ℝ L).equivFun.symm volume) = _
 rw [map_ofZLatticeBasis_equivFun_symm_volume L b,
   addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b,
   integral_smul_nnreal_measure]

omit [DecidableEq ι] in
theorem integrable_comp_ofZLatticeBasis_equivFun_symm
   (b:Basis ι ℤ L) {f:E → ℂ} (hf:Integrable f) :
   Integrable
     (fun x:ι → ℝ ↦
       f ((b.ofZLatticeBasis ℝ L).equivFun.symm x)) := by
 classical
 let e:(ι → ℝ) ≃ᵐ E :=
   (LinearEquiv.toContinuousLinearEquiv
     (b.ofZLatticeBasis ℝ L).equivFun.symm).toHomeomorph.toMeasurableEquiv
 change Integrable (f ∘ e)
 rw [← integrable_map_equiv e f]
 change Integrable f (Measure.map
   (b.ofZLatticeBasis ℝ L).equivFun.symm volume)
 rw [
   map_ofZLatticeBasis_equivFun_symm_volume L b,
   addHaar_ofZLatticeBasis_eq_inv_covolume_smul_volume L b]
 exact hf.smul_measure_nnreal

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory
open scoped RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] {ι:Type*} [Fintype ι]

noncomputable def ambientFourierGaussian [InnerProductSpace ℝ E]
   (a:ℝ) (w y:E):ℂ :=
 Complex.exp
   (-(a:ℂ) * (‖y‖:ℂ) ^ 2 +
     (-2 * (Real.pi:ℂ) * Complex.I) * (inner ℝ w y:ℂ))

theorem integrable_ambientFourierGaussian
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   {a:ℝ} (ha:0 < a) (w:E) :
   Integrable (ambientFourierGaussian a w) := by
 have h :=
   GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
     (b := (a:ℂ)) (by simp_all) (-2 * (Real.pi:ℂ) * Complex.I) w
 convert h using 1 with y
 unfold ambientFourierGaussian
 simp

theorem coordinateFourierGaussian_eq_ambient
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) (a:ℝ) (n:ι → ℤ) (x:ι → ℝ) :
   coordinateFourierGaussian L b a n x =
     ambientFourierGaussian a (dualLatticePoint L b n)
       ((b.ofZLatticeBasis ℝ L).equivFun.symm x) := by
 rw [coordinateFourierGaussian, coordinateFourierCharacter,
   mFourier_neg_torusQuotientMap]
 unfold coordinateGaussian latticeGaussian ambientFourierGaussian
 rw [← Complex.exp_add]
 rw [inner_dualLatticePoint_ofZLatticeBasis_equivFun_symm L b n x]
 push_cast
 ring_nf

theorem integrable_coordinateFourierGaussian
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι → ℤ) :
   Integrable (coordinateFourierGaussian L b a n) := by
 classical
 have h := integrable_comp_ofZLatticeBasis_equivFun_symm L b
   (integrable_ambientFourierGaussian
     (E := E) ha (dualLatticePoint L b n))
 apply h.congr
 filter_upwards with x
 exact (coordinateFourierGaussian_eq_ambient L b a n x).symm

theorem integral_ambientFourierGaussian
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   {a:ℝ} (ha:0 < a) (w:E) :
   (∫ y:E, ambientFourierGaussian a w y) =
     ((Real.pi:ℂ) / a) ^
         (Module.finrank ℝ E / 2:ℂ) *
       Complex.exp
         (-(Real.pi:ℂ) ^ 2 * (‖w‖:ℂ) ^ 2 / a) := by
 rw [← fourier_gaussian_innerProductSpace (b := (a:ℂ))
   (by simp_all) w]
 rw [Real.fourier_eq']
 apply integral_congr_ae
 filter_upwards with y
 unfold ambientFourierGaussian
 rw [smul_eq_mul, ← Complex.exp_add]
 push_cast
 rw [real_inner_comm y w]
 ring_nf

theorem mFourierCoeff_gaussianTorusPeriodization_eq
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [DecidableEq ι]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) (n:ι → ℤ) :
   UnitAddTorus.mFourierCoeff
       (gaussianTorusPeriodization L b a ha) n =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       (((Real.pi:ℂ) / a) ^
           (Module.finrank ℝ E / 2:ℂ) *
         Complex.exp
           (-(Real.pi:ℂ) ^ 2 *
             (‖dualLatticePoint L b n‖:ℂ) ^ 2 / a)) := by
 rw [mFourierCoeff_gaussianTorusPeriodization L b ha n
   (integrable_coordinateFourierGaussian L b ha n)]
 simp_rw [coordinateFourierGaussian_eq_ambient L b a n]
 rw [integral_comp_ofZLatticeBasis_equivFun_symm L b,
   integral_ambientFourierGaussian ha]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Module MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable {E:Type*} [NormedAddCommGroup E] {ι:Type*}

theorem exp_fourierGaussian_eq_latticeGaussian
   {a:ℝ} (_ha:0 < a) (w:E) :
   Complex.exp
       (-(Real.pi:ℂ) ^ 2 * (‖w‖:ℂ) ^ 2 / a) =
     latticeGaussian (Real.pi ^ 2 / a) w := by
 unfold latticeGaussian
 push_cast
 grind

theorem summable_mFourierCoeff_gaussianTorusPeriodization
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Fintype ι]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   Summable
     (UnitAddTorus.mFourierCoeff
       (gaussianTorusPeriodization L b a ha)) := by
 classical
 have hp:0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
 have hdual :
     Summable (fun n:ι → ℤ ↦
       latticeGaussian (Real.pi ^ 2 / a)
         (dualLatticePoint L b n)) := by
   have hs := (Equiv.summable_iff
     (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
       (summable_latticeGaussian (dualLattice L) hp)
   simpa [Function.comp_def, dualLatticePoint] using hs
 let C:ℂ :=
   (Real.toNNReal (ZLattice.covolume L))⁻¹ •
     (((Real.pi:ℂ) / a) ^
       (Module.finrank ℝ E / 2:ℂ))
 have hscaled:Summable (fun n:ι → ℤ ↦
     C * latticeGaussian (Real.pi ^ 2 / a)
       (dualLatticePoint L b n)) :=
   hdual.mul_left C
 apply hscaled.congr
 intro n
 rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha n,
   exp_fourierGaussian_eq_latticeGaussian ha]
 dsimp [C]
 simp

theorem latticeGaussian_poissonSummation_of_basis
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] [Finite ι]
   (b:Basis ι ℤ L) {a:ℝ} (ha:0 < a) :
   latticeTheta L a =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       (((Real.pi:ℂ) / a) ^
           (Module.finrank ℝ E / 2:ℂ) *
         dualLatticeTheta L (Real.pi ^ 2 / a)) := by
 classical
 let := Fintype.ofFinite ι
 have hsummable :=
   summable_mFourierCoeff_gaussianTorusPeriodization L b ha
 have hseries :=
   UnitAddTorus.hasSum_mFourier_series_apply_of_summable
     hsummable (0:UnitAddTorus ι)
 have hsum :
     (∑' n:ι → ℤ,
         UnitAddTorus.mFourierCoeff
           (gaussianTorusPeriodization L b a ha) n) =
       gaussianTorusPeriodization L b a ha 0 := by
   rw [← hseries.tsum_eq]
   apply tsum_congr
   intro n
   simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
     Pi.zero_apply, fourier_eval_zero, Finset.prod_const_one,
     smul_eq_mul, mul_one]
 rw [← gaussianTorusPeriodization_zero L b ha, ← hsum]
 simp_rw [mFourierCoeff_gaussianTorusPeriodization_eq L b ha,
   exp_fourierGaussian_eq_latticeGaussian ha]
 have hp:0 < Real.pi ^ 2 / a := div_pos (sq_pos_of_pos Real.pi_pos) ha
 have hdual :
     Summable (fun n:ι → ℤ ↦
       latticeGaussian (Real.pi ^ 2 / a)
         (dualLatticePoint L b n)) := by
   have hs := (Equiv.summable_iff
     (e := (dualLatticeBasis L b).equivFun.toEquiv.symm)).mpr
       (summable_latticeGaussian (dualLattice L) hp)
   simpa [Function.comp_def, dualLatticePoint] using hs
 have hinner := hdual.mul_left
   (((Real.pi:ℂ) / a) ^
     (Module.finrank ℝ E / 2:ℂ))
 let c:NNReal :=
   (Real.toNNReal (ZLattice.covolume L volume))⁻¹
 change
   (∑' n:ι → ℤ,
     c • (((Real.pi:ℂ) / a) ^
       (Module.finrank ℝ E / 2:ℂ) *
       latticeGaussian (Real.pi ^ 2 / a)
         (dualLatticePoint L b n))) =
     c • (((Real.pi:ℂ) / a) ^
       (Module.finrank ℝ E / 2:ℂ) *
       dualLatticeTheta L (Real.pi ^ 2 / a))
 rw [hinner.tsum_const_smul c]
 rw [tsum_mul_left]
 rw [← dualLatticeTheta_eq_tsum_coordinates L b]

theorem latticeGaussian_poissonSummation
   [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   {a:ℝ} (ha:0 < a) :
   latticeTheta L a =
     (Real.toNNReal (ZLattice.covolume L))⁻¹ •
       (((Real.pi:ℂ) / a) ^
           (Module.finrank ℝ E / 2:ℂ) *
         dualLatticeTheta L (Real.pi ^ 2 / a)) := by
 let b := Free.chooseBasis ℤ L
 exact latticeGaussian_poissonSummation_of_basis L b ha

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end

section

namespace DedekindZetaZeroFree


end DedekindZetaZeroFree

end

section

noncomputable section

open scoped ContDiff

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz



end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

section

noncomputable section

open scoped nonZeroDivisors

open NumberField

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

noncomputable def traceDualIdealUnit
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
 Units.mk0
   (FractionalIdeal.dual ℤ ℚ
     (I:FractionalIdeal (𝓞 K)⁰ K))
   (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

@[simp]
theorem coe_traceDualIdealUnit
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   (traceDualIdealUnit K I:FractionalIdeal (𝓞 K)⁰ K) =
     FractionalIdeal.dual ℤ ℚ
       (I:FractionalIdeal (𝓞 K)⁰ K) :=
 rfl

@[simp]
theorem traceDualIdealUnit_traceDualIdealUnit
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   traceDualIdealUnit K (traceDualIdealUnit K I) = I := by
 ext
 simp

theorem coe_traceDualIdealUnit_eq_dual_one_mul_inv
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   (traceDualIdealUnit K I:FractionalIdeal (𝓞 K)⁰ K) =
     FractionalIdeal.dual ℤ ℚ
         (1:FractionalIdeal (𝓞 K)⁰ K) *
       (I:FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
 rw [coe_traceDualIdealUnit,
   FractionalIdeal.dual_eq_mul_inv]

theorem absNorm_traceDualIdealUnit
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   FractionalIdeal.absNorm
       (traceDualIdealUnit K I :
         FractionalIdeal (𝓞 K)⁰ K) =
     FractionalIdeal.absNorm
         (FractionalIdeal.dual ℤ ℚ
           (1:FractionalIdeal (𝓞 K)⁰ K)) *
       (FractionalIdeal.absNorm
         (I:FractionalIdeal (𝓞 K)⁰ K))⁻¹ := by
 rw [coe_traceDualIdealUnit_eq_dual_one_mul_inv,
   map_mul, map_inv₀]

theorem absNorm_traceDual_one :
   FractionalIdeal.absNorm
       (FractionalIdeal.dual ℤ ℚ
         (1:FractionalIdeal (𝓞 K)⁰ K)) =
     ((|(discr K:ℤ)|:ℚ))⁻¹ := by
 have hdifferent :=
   congrArg FractionalIdeal.absNorm
     (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K))
 rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm,
   NumberField.absNorm_differentIdeal K] at hdifferent
 simp_all

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def euclideanIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
 ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
   (mixedEmbedding.euclidean.toMixed K).toLinearMap

open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   DiscreteTopology (euclideanIdealLattice K I) := by
 unfold euclideanIdealLattice
 infer_instance

open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   IsZLattice ℝ (euclideanIdealLattice K I) := by
 unfold euclideanIdealLattice
 infer_instance

open Classical in
theorem covolume_euclideanIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   ZLattice.covolume (euclideanIdealLattice K I) =
     FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K) *
       (2⁻¹) ^ nrComplexPlaces K * √|discr K| := by
 rw [euclideanIdealLattice,
   ZLattice.covolume_comap (mixedEmbedding.idealLattice K I)
     MeasureTheory.volume MeasureTheory.volume
     (mixedEmbedding.euclidean.volumePreserving_toMixed K),
   mixedEmbedding.covolume_idealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped ComplexConjugate

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def mixedTracePairing
   (x y:mixedEmbedding.mixedSpace K):ℝ :=
 (∑ w:{w:InfinitePlace K // IsReal w}, x.1 w * y.1 w) +
   ∑ w:{w:InfinitePlace K // IsComplex w},
     2 * (x.2 w * y.2 w).re

open Classical in
private theorem sum_embeddings_eq_sum_places (z:K) :
   (∑ φ:K →+* ℂ, φ z) =
     (∑ w:{w:InfinitePlace K // IsReal w},
         ((embedding_of_isReal w.2 z:ℝ):ℂ)) +
       ∑ w:{w:InfinitePlace K // IsComplex w},
         (w.1.embedding z + conj (w.1.embedding z)) := by
 have hfiber (w:InfinitePlace K) :
     ∑ φ ∈ (Finset.univ.filter fun φ:K →+* ℂ ↦
       InfinitePlace.mk φ = w), φ z =
       if hw:IsReal w then
         w.embedding z
       else
         w.embedding z + conj (w.embedding z) := by
   have hmk (φ:K →+* ℂ) :
       InfinitePlace.mk φ = w ↔
         φ = w.embedding ∨
           ComplexEmbedding.conjugate φ = w.embedding := by
     constructor
     · intro h
       apply mk_eq_iff.mp
       simp_all
     · intro h
       exact (mk_eq_iff.mpr h).trans (mk_embedding w)
   by_cases hw:IsReal w
   · have hconj :
         ComplexEmbedding.conjugate w.embedding = w.embedding :=
       ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
     have hfilter :
         Finset.univ.filter (fun φ:K →+* ℂ ↦
           InfinitePlace.mk φ = w) =
           {w.embedding} := by
       ext φ
       simp only [Finset.mem_filter, Finset.mem_univ, true_and,
         Finset.mem_singleton]
       rw [hmk]
       constructor
       · rintro (h | h)
         · simp_all
         · have hc := congrArg ComplexEmbedding.conjugate h
           simpa [hconj] using hc
       · simp_all
     simp_all
   · have hne :
         ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
       rwa [Ne, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
     have hfilter :
         Finset.univ.filter (fun φ:K →+* ℂ ↦
           InfinitePlace.mk φ = w) =
           {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
       ext φ
       simp only [Finset.mem_filter, Finset.mem_univ, true_and,
         Finset.mem_insert, Finset.mem_singleton]
       rw [hmk]
       constructor
       · rintro (rfl | h)
         · simp
         · right
           have hc := congrArg ComplexEmbedding.conjugate h
           simpa using hc
       · rintro (rfl | rfl) <;> simp
     simp [hfilter, hne.symm, hw,
       ComplexEmbedding.conjugate_coe_eq]
 rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk
   (fun φ:K →+* ℂ ↦ φ z)]
 simp_rw [hfiber]
 rw [← Fintype.sum_subtype_add_sum_subtype
   (p := fun w:InfinitePlace K ↦ IsReal w)]
 apply congrArg₂
 · apply Finset.sum_congr rfl
   simp_all
 · rw [Fintype.sum_equiv
     (Equiv.subtypeEquivRight
       (fun w:InfinitePlace K ↦ not_isReal_iff_isComplex))]
   simp_all

open Classical in
theorem mixedTracePairing_mixedEmbedding (x y:K) :
   mixedTracePairing K (mixedEmbedding K x) (mixedEmbedding K y) =
     Algebra.trace ℚ K (x * y) := by
 have hemb :
     (∑ σ:K →ₐ[ℚ] ℂ, σ (x * y)) =
       ∑ φ:K →+* ℂ, φ (x * y) := by
   rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)]
   simp
 have htrace :
     ((Algebra.trace ℚ K (x * y):ℚ):ℂ) =
       (∑ w:{w:InfinitePlace K // IsReal w},
           ((embedding_of_isReal w.2 (x * y):ℝ):ℂ)) +
         ∑ w:{w:InfinitePlace K // IsComplex w},
           (w.1.embedding (x * y) +
             conj (w.1.embedding (x * y))) := by
   rw [← sum_embeddings_eq_sum_places K (x * y), ← hemb]
   exact trace_eq_sum_embeddings
     (K := ℚ) (L := K) (E := ℂ) (x := x * y)
 have hre :
     Algebra.trace ℚ K (x * y) =
       (∑ w:{w:InfinitePlace K // IsReal w},
           embedding_of_isReal w.2 (x * y)) +
         ∑ w:{w:InfinitePlace K // IsComplex w},
           (w.1.embedding (x * y) +
             conj (w.1.embedding (x * y))).re := by
   simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re,
     Complex.ratCast_re] using congrArg Complex.re htrace
 have hreal (w:{w:InfinitePlace K // IsReal w}) :
     embedding_of_isReal w.2 (x * y) =
       embedding_of_isReal w.2 x * embedding_of_isReal w.2 y := by simp
 have hcomplex (w:{w:InfinitePlace K // IsComplex w}) :
     (w.1.embedding (x * y) + conj (w.1.embedding (x * y))).re =
       2 * (w.1.embedding x * w.1.embedding y).re := by
   rw [map_mul]
   simp only [Complex.add_re, Complex.conj_re]
   ring
 simp_rw [hreal, hcomplex] at hre
 simpa only [mixedTracePairing, mixedEmbedding.mixedEmbedding_apply_isReal,
   mixedEmbedding.mixedEmbedding_apply_isComplex] using hre.symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def divideBySqrtTwo:ℂ ≃L[ℝ] ℂ :=
   ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
     (Units.mk0 (Real.sqrt 2)⁻¹
       (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))))

open Classical in
@[simp]
theorem divideBySqrtTwo_symm_apply (z:ℂ) :
   divideBySqrtTwo.symm z = Real.sqrt 2 • z := by
 apply divideBySqrtTwo.injective
 rw [ContinuousLinearEquiv.apply_symm_apply]
 change z = ((Real.sqrt 2)⁻¹:ℝ) • (Real.sqrt 2 • z)
 simp

open Classical in

noncomputable def unscaleComplexCoordinates :
   ({w:InfinitePlace K // IsComplex w} → ℂ) ≃L[ℝ]
     ({w:InfinitePlace K // IsComplex w} → ℂ) :=
 ContinuousLinearEquiv.piCongrRight fun _ ↦ divideBySqrtTwo

open Classical in

noncomputable def traceToMixed :
   mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
     mixedEmbedding.mixedSpace K :=
 (mixedEmbedding.euclidean.toMixed K).trans
   ((ContinuousLinearEquiv.refl ℝ
     ({w:InfinitePlace K // IsReal w} → ℝ)).prodCongr
       (unscaleComplexCoordinates K))

open Classical in

noncomputable def traceEmbedding (x:K) :
   mixedEmbedding.euclidean.mixedSpace K :=
 (traceToMixed K).symm (mixedEmbedding K x)

open Classical in

noncomputable def traceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
 ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
   (traceToMixed K).toLinearMap

open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   DiscreteTopology (traceIdealLattice K I) := by
 unfold traceIdealLattice
 infer_instance

open Classical in
instance (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   IsZLattice ℝ (traceIdealLattice K I) := by
 unfold traceIdealLattice
 infer_instance

open Classical in
theorem traceEmbedding_mem_traceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) {x:K} :
   traceEmbedding K x ∈ traceIdealLattice K I ↔
     x ∈ (I:FractionalIdeal (𝓞 K)⁰ K) := by
 change
   traceToMixed K (traceEmbedding K x) ∈
       mixedEmbedding.idealLattice K I ↔ _
 rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply,
   mixedEmbedding.mem_idealLattice]
 constructor
 · rintro ⟨y, hy, hxy⟩
   exact (mixedEmbedding_injective K hxy).symm ▸ hy
 · intro hx
   exact ⟨x, hx, rfl⟩

open Classical in
theorem exists_traceEmbedding_eq_of_mem_traceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   {v:mixedEmbedding.euclidean.mixedSpace K}
   (hv:v ∈ traceIdealLattice K I) :
   ∃ x ∈ (I:FractionalIdeal (𝓞 K)⁰ K),
     traceEmbedding K x = v := by
 change traceToMixed K v ∈ mixedEmbedding.idealLattice K I at hv
 rw [mixedEmbedding.mem_idealLattice] at hv
 obtain ⟨x, hx, hvx⟩ := hv
 refine ⟨x, hx, ?_⟩
 apply (traceToMixed K).injective
 rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply]
 simp_all

open Classical in

noncomputable def traceConjugation :
   mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ]
     mixedEmbedding.euclidean.mixedSpace K :=
 LinearIsometryEquiv.withLpProdCongr 2
   (LinearIsometryEquiv.refl ℝ
     (EuclideanSpace ℝ {w:InfinitePlace K // IsReal w}))
   (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Complex.conjLIE)

open Classical in
@[simp]
theorem traceConjugation_involutive
   (x:mixedEmbedding.euclidean.mixedSpace K) :
   traceConjugation K (traceConjugation K x) = x := by

 apply WithLp.ofLp_injective
 apply Prod.ext
 · rfl
 · apply WithLp.ofLp_injective
   funext w
   simp [traceConjugation]

open Classical in
theorem inner_traceEmbedding_traceConjugation (x y:K) :
   inner ℝ (traceEmbedding K x)
       (traceConjugation K (traceEmbedding K y)) =
     Algebra.trace ℚ K (x * y) := by
 rw [← mixedTracePairing_mixedEmbedding K x y]
 suffices
   (∑ w:{w:InfinitePlace K // IsReal w},
       embedding_of_isReal w.2 y * embedding_of_isReal w.2 x) +
     ((∑ w:{w:InfinitePlace K // IsComplex w},
         Real.sqrt 2 * (w.1.embedding y).re *
           (Real.sqrt 2 * (w.1.embedding x).re)) -
       ∑ w:{w:InfinitePlace K // IsComplex w},
         Real.sqrt 2 * (w.1.embedding y).im *
           (Real.sqrt 2 * (w.1.embedding x).im)) =
     (∑ w:{w:InfinitePlace K // IsReal w},
         embedding_of_isReal w.2 x * embedding_of_isReal w.2 y) +
       ∑ w:{w:InfinitePlace K // IsComplex w},
         2 * ((w.1.embedding x).re * (w.1.embedding y).re -
           (w.1.embedding x).im * (w.1.embedding y).im) by

   simpa [traceEmbedding, traceToMixed, unscaleComplexCoordinates,
     mixedEmbedding.euclidean.toMixed, traceConjugation, mixedTracePairing,
     WithLp.prod_inner_apply, PiLp.inner_apply,
     LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.piCongrRight_symm_apply,
     mixedEmbedding.mixedEmbedding_apply_isReal,
     mixedEmbedding.mixedEmbedding_apply_isComplex]
 have hmul (a b:ℝ) :
     Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := by grind
 simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
 grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace Submodule
open scoped nonZeroDivisors RealInnerProductSpace

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceIdealRealBasis
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   Basis (Free.ChooseBasisIndex ℤ I) ℝ
     (mixedEmbedding.euclidean.mixedSpace K) :=
 (mixedEmbedding.fractionalIdealLatticeBasis K I).map
   (traceToMixed K).symm.toLinearEquiv

open Classical in
@[simp]
theorem traceIdealRealBasis_apply
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (i:Free.ChooseBasisIndex ℤ I) :
   traceIdealRealBasis K I i =
     traceEmbedding K (basisOfFractionalIdeal K I i) := by
 rw [traceIdealRealBasis, Basis.map_apply,
   mixedEmbedding.fractionalIdealLatticeBasis_apply]
 rfl

open Classical in
theorem span_traceIdealRealBasis
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   span ℤ (Set.range (traceIdealRealBasis K I)) =
     traceIdealLattice K I := by
 rw [traceIdealLattice]
 let eZ :
     mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
       mixedEmbedding.mixedSpace K :=
   (traceToMixed K).toLinearEquiv.restrictScalars ℤ
 have hrange :
     Set.range (traceIdealRealBasis K I) =
       eZ.symm '' Set.range
         (mixedEmbedding.fractionalIdealLatticeBasis K I) := by
   ext x
   simp [eZ, traceIdealRealBasis]
 calc
   span ℤ (Set.range (traceIdealRealBasis K I)) =
       (span ℤ
         (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I))).map
           eZ.symm.toLinearMap := by simp_all
   _ = (mixedEmbedding.idealLattice K I).map
         eZ.symm.toLinearMap := by
     rw [mixedEmbedding.span_idealLatticeBasis]
   _ = ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
         (traceToMixed K).toLinearMap := by
     change (mixedEmbedding.idealLattice K I).map eZ.symm.toLinearMap =
       (mixedEmbedding.idealLattice K I).comap eZ.toLinearMap
     exact Submodule.map_equiv_eq_comap_symm eZ.symm _

open Classical in
theorem innerDualBasis_traceIdealRealBasis_apply
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (i:Free.ChooseBasisIndex ℤ I) :
   LinearMap.BilinForm.dualBasis
       (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
       innerBilin_nondegenerate (traceIdealRealBasis K I) i =
     traceConjugation K
       (traceEmbedding K
         ((basisOfFractionalIdeal K I).traceDual i)) := by
 have h :
     LinearMap.BilinForm.dualBasis
         (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
         innerBilin_nondegenerate (traceIdealRealBasis K I) =
       fun i ↦ traceConjugation K
         (traceEmbedding K
           ((basisOfFractionalIdeal K I).traceDual i)) := by
   rw [LinearMap.BilinForm.dualBasis_eq_iff]
   intro a b
   rw [traceIdealRealBasis_apply]
   change inner ℝ
     (traceConjugation K
       (traceEmbedding K
         ((basisOfFractionalIdeal K I).traceDual a)))
     (traceEmbedding K (basisOfFractionalIdeal K I b)) = _
   rw [real_inner_comm,
     inner_traceEmbedding_traceConjugation K]
   rw [Module.Basis.trace_mul_traceDual]
   split_ifs <;> norm_num
 exact congrFun h i

open Classical in
theorem span_traceDual_basisOfFractionalIdeal
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   span ℤ (Set.range
       (basisOfFractionalIdeal K I).traceDual) =
     ((traceDualIdealUnit K I :
         FractionalIdeal (𝓞 K)⁰ K) :
       Submodule (𝓞 K) K).restrictScalars ℤ := by
 rw [coe_traceDualIdealUnit,
   FractionalIdeal.coe_dual (A := ℤ) (K := ℚ)
     (Units.ne_zero I)]
 symm
 apply Submodule.traceDual_span_of_basis ℤ
 ext x
 exact (mem_span_basisOfFractionalIdeal K).symm

open Classical in

noncomputable def traceEmbeddingIntLinearMap :
   K →ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K :=
 ((traceToMixed K).symm.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
   (mixedEmbedding K).toIntAlgHom.toLinearMap

open Classical in
@[simp]
theorem traceEmbeddingIntLinearMap_apply (x:K) :
   traceEmbeddingIntLinearMap K x = traceEmbedding K x :=
 rfl

open Classical in

noncomputable def conjugateTraceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
 (traceIdealLattice K I).map
   ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem map_traceEmbeddingIntLinearMap_fractionalIdeal
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   ((I:Submodule (𝓞 K) K).restrictScalars ℤ).map
       (traceEmbeddingIntLinearMap K) =
     traceIdealLattice K I := by
 ext v
 constructor
 · rintro ⟨x, hx, rfl⟩
   exact (traceEmbedding_mem_traceIdealLattice K I).2 hx
 · intro hv
   obtain ⟨x, hx, hxv⟩ :=
     exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
   exact ⟨x, hx, by simpa using hxv⟩

open Classical in
theorem span_conjugate_traceDual_basisOfFractionalIdeal
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   span ℤ (Set.range fun i:Free.ChooseBasisIndex ℤ I ↦
       traceConjugation K
         (traceEmbedding K
           ((basisOfFractionalIdeal K I).traceDual i))) =
     conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
 let cZ :
     mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ]
     mixedEmbedding.euclidean.mixedSpace K :=
   (traceConjugation K).toLinearEquiv.restrictScalars ℤ
 have hrange :
     Set.range (fun i:Free.ChooseBasisIndex ℤ I ↦
       traceConjugation K
         (traceEmbedding K
           ((basisOfFractionalIdeal K I).traceDual i))) =
       (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) ''
         Set.range (basisOfFractionalIdeal K I).traceDual := by
   ext x
   simp [cZ]
 calc
   span ℤ (Set.range fun i:Free.ChooseBasisIndex ℤ I ↦
       traceConjugation K
         (traceEmbedding K
           ((basisOfFractionalIdeal K I).traceDual i))) =
       (span ℤ (Set.range
         (basisOfFractionalIdeal K I).traceDual)).map
           (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
     rw [hrange, Submodule.map_span]
   _ = (((traceDualIdealUnit K I :
         FractionalIdeal (𝓞 K)⁰ K) :
       Submodule (𝓞 K) K).restrictScalars ℤ).map
           (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
     rw [span_traceDual_basisOfFractionalIdeal]
   _ = conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
     rw [Submodule.map_comp, map_traceEmbeddingIntLinearMap_fractionalIdeal]
     rfl

open Classical in
theorem dualLattice_traceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   dualLattice (traceIdealLattice K I) =
     conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
 rw [dualLattice, ← span_traceIdealRealBasis K I]
 rw [LinearMap.BilinForm.dualSubmodule_span_of_basis
   (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
   innerBilin_nondegenerate (traceIdealRealBasis K I)]
 rw [show Set.range
     (LinearMap.BilinForm.dualBasis
       (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
       innerBilin_nondegenerate (traceIdealRealBasis K I)) =
     Set.range (fun i:Free.ChooseBasisIndex ℤ I ↦
       traceConjugation K
         (traceEmbedding K
           ((basisOfFractionalIdeal K I).traceDual i))) by
   congr 1
   funext i
   exact innerDualBasis_traceIdealRealBasis_apply K I i]
 exact span_conjugate_traceDual_basisOfFractionalIdeal K I

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end

section

noncomputable section

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def traceToEuclidean :
   mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
     mixedEmbedding.euclidean.mixedSpace K :=
 (traceToMixed K).trans (mixedEmbedding.euclidean.toMixed K).symm

open Classical in
theorem traceIdealLattice_eq_comap_euclideanIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   traceIdealLattice K I =
     ZLattice.comap ℝ (euclideanIdealLattice K I)
       (traceToEuclidean K).toLinearMap := by
 rfl

open Classical in
private theorem divideBySqrtTwo_toLinearMap :
   (divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap =
     (Real.sqrt 2)⁻¹ • LinearMap.id := by
 rfl

open Classical in
private theorem det_divideBySqrtTwo :
   LinearMap.det (divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap = 2⁻¹ := by
 rw [divideBySqrtTwo_toLinearMap, LinearMap.det_smul]
 simp

omit [NumberField K] in
open Classical in
private theorem unscaleComplexCoordinates_toLinearMap :
   (unscaleComplexCoordinates K).toLinearMap =
     LinearMap.pi (fun w ↦
       (divideBySqrtTwo:ℂ ≃L[ℝ] ℂ).toLinearMap.comp
         (LinearMap.proj w)) := by
 apply LinearMap.ext
 intro z
 funext w
 simp [unscaleComplexCoordinates]

open Classical in
private theorem det_unscaleComplexCoordinates :
   LinearMap.det (unscaleComplexCoordinates K).toLinearMap =
     (2⁻¹) ^ nrComplexPlaces K := by
 rw [unscaleComplexCoordinates_toLinearMap, LinearMap.det_pi]
 simp [det_divideBySqrtTwo]

open Classical in
private theorem det_traceToEuclidean :
   LinearMap.det (traceToEuclidean K).toLinearMap =
     (2⁻¹) ^ nrComplexPlaces K := by
 let u :=
   (ContinuousLinearEquiv.refl ℝ
     ({w:InfinitePlace K // IsReal w} → ℝ)).prodCongr
       (unscaleComplexCoordinates K)
 have hmap :
     (traceToEuclidean K).toLinearMap =
       (mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
         (u.toLinearMap.comp
           (mixedEmbedding.euclidean.toMixed K).toLinearMap) := by
   rfl
 rw [hmap]
 rw [show LinearMap.det
     ((mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.comp
       (u.toLinearMap.comp
         (mixedEmbedding.euclidean.toMixed K).toLinearMap)) =
     LinearMap.det u.toLinearMap by
       exact LinearMap.det_conj u.toLinearMap
         (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv]
 change LinearMap.det
     (LinearMap.prodMap
       (LinearMap.id (R := ℝ)
         (M := {w:InfinitePlace K // IsReal w} → ℝ))
       (unscaleComplexCoordinates K).toLinearMap) = _
 rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul,
   det_unscaleComplexCoordinates]

open Classical in
theorem covolume_comap_continuousLinearEquiv
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
   (L:Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
   (μ:MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
   (e:E ≃L[ℝ] E) :
   ZLattice.covolume
       (ZLattice.comap ℝ L e.toLinearMap) μ =
     |LinearMap.det e.toLinearMap|⁻¹ *
       ZLattice.covolume L μ := by
 let b := Free.chooseBasis ℤ L
 have hfund :
     ZSpan.fundamentalDomain
         ((b.ofZLatticeComap ℝ L e.toLinearEquiv).ofZLatticeBasis
           ℝ (ZLattice.comap ℝ L e.toLinearMap)) =
       e ⁻¹'
         ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
   rw [← e.image_symm_eq_preimage, ← e.symm.coe_toLinearEquiv,
     ZSpan.map_fundamentalDomain]
   congr 1
   ext
   simp
 have hmeasure :
     μ (e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) =
       ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
         μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) := by
   exact MeasureTheory.Measure.addHaar_preimage_linearMap
     μ (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero _
 rw [ZLattice.covolume_eq_measure_fundamentalDomain _
     μ
     (ZLattice.isAddFundamentalDomain
       (b.ofZLatticeComap ℝ L e.toLinearEquiv)
       μ),
   ZLattice.covolume_eq_measure_fundamentalDomain L
     μ (ZLattice.isAddFundamentalDomain b μ),
   hfund, MeasureTheory.measureReal_def,
   MeasureTheory.measureReal_def,
   hmeasure,
   ENNReal.toReal_mul,
   ENNReal.toReal_ofReal (abs_nonneg _)]
 simp

open Classical in
theorem covolume_traceIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   ZLattice.covolume (traceIdealLattice K I) =
     FractionalIdeal.absNorm
         (I:FractionalIdeal (𝓞 K)⁰ K) *
       √|discr K| := by
 rw [traceIdealLattice_eq_comap_euclideanIdealLattice K I,
   covolume_comap_continuousLinearEquiv
     (euclideanIdealLattice K I) MeasureTheory.volume
     (traceToEuclidean K),
   det_traceToEuclidean,
   covolume_euclideanIdealLattice]
 have hpos:0 < (2⁻¹:ℝ) ^ nrComplexPlaces K := by positivity
 grind

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def radialMixedSpaceUnit
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   (mixedSpace K)ˣ where
 val := mixedSpaceOfRealSpace q
 inv := mixedSpaceOfRealSpace fun w ↦ (q w)⁻¹
 val_inv := by
   rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
   apply Prod.ext
   · funext w
     simp [hq w.1]
   · funext w
     simp_all
 inv_val := by
   rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
   apply Prod.ext
   · funext w
     simp [hq w.1]
   · funext w
     simp_all

omit [NumberField K] in
open Classical in
@[simp]
theorem radialMixedSpaceUnit_val
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   (radialMixedSpaceUnit K q hq:mixedSpace K) =
     mixedSpaceOfRealSpace q :=
 rfl

open Classical in

noncomputable def traceRadialScale
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ]
     mixedEmbedding.euclidean.mixedSpace K :=
 ((traceToMixed K).toLinearEquiv.trans
     ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K))).trans
   (traceToMixed K).symm.toLinearEquiv |>.toContinuousLinearEquiv

open Classical in
theorem traceToMixed_traceRadialScale
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   traceToMixed K (traceRadialScale K q hq v) =
     mixedSpaceOfRealSpace q * traceToMixed K v := by
 rw [traceRadialScale]
 simp

open Classical in
theorem inner_traceRadialScale
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v z:mixedEmbedding.euclidean.mixedSpace K) :
   inner ℝ (traceRadialScale K q hq v) z =
     inner ℝ v (traceRadialScale K q hq z) := by
 suffices
   (∑ w:{w:InfinitePlace K // IsReal w},
       (WithLp.fst z).ofLp w * (q w.1 * (WithLp.fst v).ofLp w)) +
     ∑ w:{w:InfinitePlace K // IsComplex w},
       (((WithLp.snd z).ofLp w).re *
           (Real.sqrt 2 *
             (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).re) +
         ((WithLp.snd z).ofLp w).im *
           (Real.sqrt 2 *
             (q w.1 * divideBySqrtTwo ((WithLp.snd v).ofLp w)).im)) =
     (∑ w:{w:InfinitePlace K // IsReal w},
         q w.1 * (WithLp.fst z).ofLp w * (WithLp.fst v).ofLp w) +
       ∑ w:{w:InfinitePlace K // IsComplex w},
         (Real.sqrt 2 *
             (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).re *
             ((WithLp.snd v).ofLp w).re +
           Real.sqrt 2 *
             (q w.1 * divideBySqrtTwo ((WithLp.snd z).ofLp w)).im *
             ((WithLp.snd v).ofLp w).im) by
   simpa [traceRadialScale, traceToMixed, unscaleComplexCoordinates,
     mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
     radialMixedSpaceUnit, WithLp.prod_inner_apply, PiLp.inner_apply,
     LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.piCongrRight_symm_apply]
 apply congrArg₂ (· + ·)
 · grind
 · apply Finset.sum_congr rfl
   intro w _
   simp [divideBySqrtTwo]
   ring

open Classical in
theorem traceRadialScale_symm_apply
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   (traceRadialScale K q hq).symm v =
     traceRadialScale K (fun w ↦ (q w)⁻¹)
       (fun w ↦ inv_ne_zero (hq w)) v := by
 apply (traceToMixed K).injective
 rw [traceToMixed_traceRadialScale]
 have h := traceToMixed_traceRadialScale K q hq
   ((traceRadialScale K q hq).symm v)
 rw [ContinuousLinearEquiv.apply_symm_apply] at h
 rw [mixedSpaceOfRealSpace_apply]
 apply Prod.ext
 · funext w
   have hw := congrFun (congrArg Prod.fst h) w
   change (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w =
     (q w.1)⁻¹ * (traceToMixed K v).1 w
   change (traceToMixed K v).1 w =
     q w.1 * (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w at hw
   rw [hw]
   simp_all
 · funext w
   have hw := congrFun (congrArg Prod.snd h) w
   change (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w =
     ((↑((q w.1)⁻¹):ℂ) * (traceToMixed K v).2 w)
   change (traceToMixed K v).2 w =
     (q w.1:ℂ) *
       (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w at hw
   rw [hw]
   simp_all

open Classical in
theorem traceConjugation_traceRadialScale
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   traceConjugation K (traceRadialScale K q hq v) =
     traceRadialScale K q hq (traceConjugation K v) := by
 suffices
   (fun w ↦ (Real.sqrt 2:ℂ) *
       ((q w.1:ℂ) *
         starRingEnd ℂ (divideBySqrtTwo ((WithLp.snd v).ofLp w)))) =
     (ContinuousLinearEquiv.piCongrRight
       (fun _ ↦ divideBySqrtTwo)).symm
         ((fun w ↦ (q w.1:ℂ)) *
           (ContinuousLinearEquiv.piCongrRight
             (fun _ ↦ divideBySqrtTwo))
               (fun w ↦ starRingEnd ℂ ((WithLp.snd v).ofLp w))) by
   simpa [traceConjugation, traceRadialScale, traceToMixed,
     unscaleComplexCoordinates, mixedEmbedding.euclidean.toMixed,
     mixedSpaceOfRealSpace_apply, radialMixedSpaceUnit,
     LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply,
     ContinuousLinearEquiv.piCongrRight_symm_apply]
 funext w
 rw [ContinuousLinearEquiv.piCongrRight_symm_apply,
   divideBySqrtTwo_symm_apply]
 simp [divideBySqrtTwo]

open Classical in

noncomputable def shapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
 ZLattice.comap ℝ (traceIdealLattice K I)
   (traceRadialScale K q hq).symm.toLinearMap

open Classical in
instance
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   DiscreteTopology (shapeIdealLattice K I q hq) := by
 unfold shapeIdealLattice
 infer_instance

open Classical in
instance
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   IsZLattice ℝ (shapeIdealLattice K I q hq) := by
 unfold shapeIdealLattice
 infer_instance

open Classical in

noncomputable def conjugateShapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
 (shapeIdealLattice K I q hq).map
   ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

open Classical in
theorem mem_conjugateShapeIdealLattice_iff
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   v ∈ conjugateShapeIdealLattice K I q hq ↔
     traceConjugation K v ∈ shapeIdealLattice K I q hq := by
 constructor
 · rintro ⟨x, hx, rfl⟩
   simpa using hx
 · intro hv
   refine ⟨traceConjugation K v, hv, ?_⟩
   simp

open Classical in
theorem mem_conjugateTraceIdealLattice_iff
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   v ∈ conjugateTraceIdealLattice K I ↔
     traceConjugation K v ∈ traceIdealLattice K I := by
 constructor
 · rintro ⟨x, hx, rfl⟩
   simpa using hx
 · intro hv
   refine ⟨traceConjugation K v, hv, ?_⟩
   simp

open Classical in
theorem mem_dualLattice_shapeIdealLattice_iff
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (v:mixedEmbedding.euclidean.mixedSpace K) :
   v ∈ dualLattice (shapeIdealLattice K I q hq) ↔
     traceRadialScale K q hq v ∈ dualLattice (traceIdealLattice K I) := by
 rw [mem_dualLattice_iff, mem_dualLattice_iff]
 constructor
 · intro hv x
   have hx :
       traceRadialScale K q hq (x:mixedEmbedding.euclidean.mixedSpace K) ∈
         shapeIdealLattice K I q hq := by
     change
       (traceRadialScale K q hq).symm
           (traceRadialScale K q hq
             (x:mixedEmbedding.euclidean.mixedSpace K)) ∈
         traceIdealLattice K I
     simp
   obtain ⟨n, hn⟩ := hv
     ⟨traceRadialScale K q hq
       (x:mixedEmbedding.euclidean.mixedSpace K), hx⟩
   exact ⟨n, (inner_traceRadialScale K q hq v x).trans hn⟩
 · intro hv z
   have hz :
       (traceRadialScale K q hq).symm
           (z:mixedEmbedding.euclidean.mixedSpace K) ∈
         traceIdealLattice K I :=
     z.prop
   obtain ⟨n, hn⟩ := hv
     ⟨(traceRadialScale K q hq).symm
       (z:mixedEmbedding.euclidean.mixedSpace K), hz⟩
   refine ⟨n, ?_⟩
   rw [inner_traceRadialScale K q hq,
     ContinuousLinearEquiv.apply_symm_apply] at hn
   simp_all

open Classical in
theorem dualLattice_shapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   dualLattice (shapeIdealLattice K I q hq) =
     conjugateShapeIdealLattice K (traceDualIdealUnit K I)
       (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
 ext v
 rw [mem_dualLattice_shapeIdealLattice_iff,
   dualLattice_traceIdealLattice,
   mem_conjugateTraceIdealLattice_iff,
   mem_conjugateShapeIdealLattice_iff]
 change
   traceConjugation K (traceRadialScale K q hq v) ∈
       traceIdealLattice K (traceDualIdealUnit K I) ↔
     (traceRadialScale K (fun w ↦ (q w)⁻¹)
       (fun w ↦ inv_ne_zero (hq w))).symm (traceConjugation K v) ∈
       traceIdealLattice K (traceDualIdealUnit K I)
 rw [traceRadialScale_symm_apply,
   traceConjugation_traceRadialScale]
 simp

open Classical in
theorem traceRadialScale_traceEmbedding_mem_shapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) (x:K) :
   traceRadialScale K q hq (traceEmbedding K x) ∈
       shapeIdealLattice K I q hq ↔
     x ∈ (I:FractionalIdeal (𝓞 K)⁰ K) := by
 change
   (traceRadialScale K q hq).symm
       (traceRadialScale K q hq (traceEmbedding K x)) ∈
         traceIdealLattice K I ↔ _
 rw [ContinuousLinearEquiv.symm_apply_apply,
   traceEmbedding_mem_traceIdealLattice]

open Classical in
theorem dualLatticeTheta_shapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   dualLatticeTheta (shapeIdealLattice K I q hq) Real.pi =
     latticeTheta
       (shapeIdealLattice K (traceDualIdealUnit K I)
         (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w))) Real.pi := by
 rw [dualLatticeTheta, dualLattice_shapeIdealLattice,
   conjugateShapeIdealLattice]
 exact latticeTheta_map_linearIsometryEquiv
   (shapeIdealLattice K (traceDualIdealUnit K I)
     (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)))
   (traceConjugation K) Real.pi

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding

variable (K:Type*) [Field K] [NumberField K]

omit [NumberField K] in
open Classical in
private theorem radialMixedSpaceUnit_toLinearMap
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
       (mixedSpace K)).toLinearMap =
     LinearMap.prodMap
       (LinearMap.pi (fun w ↦
         (q w.1 • LinearMap.id).comp (LinearMap.proj w)))
       (LinearMap.pi (fun w ↦
         (q w.1 • LinearMap.id).comp (LinearMap.proj w))) := by
 apply LinearMap.ext
 intro x
 apply Prod.ext
 · funext w
   simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]
 · funext w
   simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply]

open Classical in
theorem det_radialMixedSpaceUnit
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   LinearMap.det
       ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
         (mixedSpace K)).toLinearMap =
     (∏ w:{w:InfinitePlace K // IsReal w}, q w.1) *
       ∏ w:{w:InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
 rw [radialMixedSpaceUnit_toLinearMap,
   LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
 simp [LinearMap.det_smul]

open Classical in
theorem det_traceRadialScale
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   LinearMap.det (traceRadialScale K q hq).toLinearMap =
     (∏ w:{w:InfinitePlace K // IsReal w}, q w.1) *
       ∏ w:{w:InfinitePlace K // IsComplex w}, (q w.1) ^ 2 := by
 let r :=
   ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
     (mixedSpace K)).toLinearMap
 have hdet :
     LinearMap.det (traceRadialScale K q hq).toLinearMap =
       LinearMap.det r := by
   exact LinearMap.det_conj r (traceToMixed K).symm.toLinearEquiv
 rw [hdet]
 exact det_radialMixedSpaceUnit K q hq

open Classical in
theorem covolume_shapeIdealLattice
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   ZLattice.covolume (shapeIdealLattice K I q hq) =
     |(∏ w:{w:InfinitePlace K // IsReal w}, q w.1) *
       ∏ w:{w:InfinitePlace K // IsComplex w}, (q w.1) ^ 2| *
       (FractionalIdeal.absNorm
         (I:FractionalIdeal (𝓞 K)⁰ K) * √|discr K|) := by
 have hsymm :
     LinearMap.det (traceRadialScale K q hq).symm.toLinearMap =
       (LinearMap.det (traceRadialScale K q hq).toLinearMap)⁻¹ :=
   LinearEquiv.det_coe_symm (traceRadialScale K q hq).toLinearEquiv
 rw [shapeIdealLattice,
   covolume_comap_continuousLinearEquiv
     (traceIdealLattice K I) MeasureTheory.volume
     (traceRadialScale K q hq).symm,
   hsymm,
   det_traceRadialScale, abs_inv, inv_inv,
   covolume_traceIdealLattice]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

open Complex NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

noncomputable def fractionalIdealElementShapeMap
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (x:↥((I:FractionalIdeal (𝓞 K)⁰ K) :
     Submodule (𝓞 K) K)) :
   shapeIdealLattice K I q hq :=
 ⟨traceRadialScale K q hq (traceEmbedding K (x:K)),
   (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
     K I q hq _).2 x.prop⟩

open Classical in
theorem fractionalIdealElementShapeMap_bijective
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   Function.Bijective (fractionalIdealElementShapeMap K I q hq) := by
 constructor
 · intro x y hxy
   have htrace :
       traceEmbedding K (x:K) = traceEmbedding K (y:K) :=
     (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
   apply Subtype.ext
   apply mixedEmbedding_injective K
   simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
 · intro v
   have hv :
       (traceRadialScale K q hq).symm
           (v:mixedEmbedding.euclidean.mixedSpace K) ∈
         traceIdealLattice K I :=
     v.prop
   obtain ⟨x, hx, hxv⟩ :=
     exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
   refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
   change traceRadialScale K q hq (traceEmbedding K x) = v
   simp_all

open Classical in

noncomputable def fractionalIdealElementShapeEquiv
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   ↥((I:FractionalIdeal (𝓞 K)⁰ K) :
     Submodule (𝓞 K) K) ≃ shapeIdealLattice K I q hq :=
 Equiv.ofBijective (fractionalIdealElementShapeMap K I q hq)
   (fractionalIdealElementShapeMap_bijective K I q hq)

open Classical in
@[simp]
theorem fractionalIdealElementShapeEquiv_coe
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (x:↥((I:FractionalIdeal (𝓞 K)⁰ K) :
     Submodule (𝓞 K) K)) :
   ((fractionalIdealElementShapeEquiv K I q hq x :
       shapeIdealLattice K I q hq) :
     mixedEmbedding.euclidean.mixedSpace K) =
     traceRadialScale K q hq (traceEmbedding K (x:K)) :=
 rfl

open Classical in

noncomputable def fractionalShapeIdealTheta
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0):ℂ :=
 latticeTheta (shapeIdealLattice K I q hq) Real.pi

open Classical in
theorem fractionalShapeIdealTheta_poissonSummation
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   fractionalShapeIdealTheta K I q hq =
     (Real.toNNReal
       (ZLattice.covolume (shapeIdealLattice K I q hq)))⁻¹ •
       fractionalShapeIdealTheta K (traceDualIdealUnit K I)
         (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
 rw [fractionalShapeIdealTheta,
   latticeGaussian_poissonSummation
     (shapeIdealLattice K I q hq) Real.pi_pos]
 have hpi:((Real.pi:ℂ) / Real.pi) = 1 := by simp
 have hparam:Real.pi ^ 2 / Real.pi = Real.pi := by grind
 rw [hpi, one_cpow, one_mul, hparam,
   dualLatticeTheta_shapeIdealLattice]
 rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

end

section

noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.mixedEmbedding

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

theorem mixed_norm_sq
   (K:Type*) [Field K] [NumberField K]
   (q:InfinitePlace K → ℝ) (hq:∀ v, q v ≠ 0) (x:K) :
   ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
     ∑ v:InfinitePlace K, (v.mult:ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
 rw [← real_inner_self_eq_norm_sq]
 simp [traceRadialScale, traceEmbedding, traceToMixed, unscaleComplexCoordinates,
   mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply,
   radialMixedSpaceUnit, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
   ContinuousLinearEquiv.prodCongr_symm, ContinuousLinearEquiv.prodCongr_apply]
 simp only [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
   WithLp.fst, WithLp.snd, ContinuousLinearEquiv.piCongrRight_symm_apply, divideBySqrtTwo_symm_apply,
   Pi.mul_apply, mixedEmbedding.mixedEmbedding_apply_isReal,
   mixedEmbedding.mixedEmbedding_apply_isComplex, _root_.norm_smul, Real.norm_eq_abs,
   mul_pow, sq_abs, Real.sq_sqrt (by norm_num:(0:ℝ) ≤ 2)]
 rw [sum_eq_sum_add_sum]
 simp
 have hreal (w:{w:InfinitePlace K // IsReal w}) :
     (embedding_of_isReal w.2 x) ^ 2 = (w.1 x) ^ 2 := by
   rw [← norm_embedding_of_isReal w.2 x, Real.norm_eq_abs, sq_abs]
 simp_rw [hreal, mul_pow, sq_abs, norm_embedding_eq, mul_assoc]

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

theorem tsum_fractionalIdeal_mul_unit
   (K:Type*) [Field K] [NumberField K]
   (I:FractionalIdeal (𝓞 K)⁰ K) (u:(𝓞 K)ˣ) (f:K → ℂ) :
   (∑' x:↥(I:Submodule (𝓞 K) K),
     f ((algebraMap (𝓞 K) K (u:𝓞 K)) * (x:K))) =
     ∑' x:↥(I:Submodule (𝓞 K) K), f (x:K) := by

 let e:↥(I:Submodule (𝓞 K) K) ≃ ↥(I:Submodule (𝓞 K) K) :=
   { toFun := fun x =>
       ⟨algebraMap (𝓞 K) K (u:𝓞 K) * (x:K), by
         rw [← Algebra.smul_def]
         exact Submodule.smul_mem _ _ x.2⟩
     invFun := fun x =>
       ⟨algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K) * (x:K), by
         rw [← Algebra.smul_def]
         exact Submodule.smul_mem _ _ x.2⟩
     left_inv := fun x => by
       apply Subtype.ext
       show algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K) *
           (algebraMap (𝓞 K) K (u:𝓞 K) * (x:K)) = (x:K)
       rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
     right_inv := fun x => by
       apply Subtype.ext
       show algebraMap (𝓞 K) K (u:𝓞 K) *
           (algebraMap (𝓞 K) K ((u⁻¹:(𝓞 K)ˣ):𝓞 K) * (x:K)) = (x:K)
       rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul] }

 exact Equiv.tsum_eq e (fun x:↥(I:Submodule (𝓞 K) K) => f (x:K))

end DedekindZetaZeroFree.AbelianQuotient.Theta.GaussianSchwartz

end

end

section

noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open Classical in

def mixedGaussian (x:K) (q:InfinitePlace K → ℝ):ℂ :=
 Complex.exp (-(Real.pi:ℂ) *
   ((∑ v:InfinitePlace K, (v.mult:ℝ) * (q v) ^ 2 * (v x) ^ 2:ℝ):ℂ))

theorem norm_sq_traceRadialScale_traceEmbedding
   (q:InfinitePlace K → ℝ) (hq:∀ v, q v ≠ 0) (x:K) :
   ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
     ∑ v:InfinitePlace K, (v.mult:ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
 exact GaussianSchwartz.mixed_norm_sq K q hq x

theorem mixedGaussian_eq_latticeGaussian
   (x:K) (q:InfinitePlace K → ℝ) (hq:∀ v, q v ≠ 0) :
   mixedGaussian K x q =
     latticeGaussian Real.pi (traceRadialScale K q hq (traceEmbedding K x)) := by
 simp only [mixedGaussian, latticeGaussian, ← Complex.ofReal_pow,
   norm_sq_traceRadialScale_traceEmbedding K q hq]

theorem fractionalShapeIdealTheta_eq_tsum_mixedGaussian
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ v, q v ≠ 0) :
   fractionalShapeIdealTheta K I q hq =
     ∑' x:↥((I:FractionalIdeal (𝓞 K)⁰ K):Submodule (𝓞 K) K),
       mixedGaussian K (x:K) q := by
 unfold fractionalShapeIdealTheta latticeTheta
 rw [← (fractionalIdealElementShapeEquiv K I q hq).tsum_eq]
 apply tsum_congr
 intro x
 rw [fractionalIdealElementShapeEquiv_coe, mixedGaussian_eq_latticeGaussian]

theorem mixedGaussian_mul_unit
   (u:(𝓞 K)ˣ) (x:K) (q:InfinitePlace K → ℝ) :
   mixedGaussian K ((algebraMap (𝓞 K) K (u:𝓞 K)) * x) q =
     mixedGaussian K x
       (fun v ↦ v (algebraMap (𝓞 K) K (u:𝓞 K)) * q v) := by
 unfold mixedGaussian
 congr 3
 apply Finset.sum_congr rfl
 intro v _
 rw [map_mul]
 ring

theorem fractionalShapeIdealTheta_expMapBasis_add_unitCoordinateShift
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (x:realSpace K)
   (z:{w:InfinitePlace K // w ≠ Units.dirichletUnitTheorem.w₀} → ℤ) :
   fractionalShapeIdealTheta K I
       (expMapBasis (x + unitCoordinateShift z))
       (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) =
     fractionalShapeIdealTheta K I (expMapBasis x)
       (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) := by
 have heq:expMapBasis (x + unitCoordinateShift z) =
     (fun w ↦ w (algebraMap (𝓞 K) K
       (fundamentalUnitForShift z:𝓞 K)) * expMapBasis x w) := by
   funext w
   exact congrFun (expMapBasis_add_unitCoordinateShift x z) w
 rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
   fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
 simp_rw [heq, ← mixedGaussian_mul_unit]
 exact GaussianSchwartz.tsum_fractionalIdeal_mul_unit K
   (I:FractionalIdeal (𝓞 K)⁰ K) (fundamentalUnitForShift z)
   (fun y ↦ mixedGaussian K y (expMapBasis x))

def traceCoordinates :
   euclidean.mixedSpace K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (mixedEmbedding.index K) :=
 (euclidean.stdOrthonormalBasis K).repr

def traceCoordinateCLM (i:mixedEmbedding.index K) :
   euclidean.mixedSpace K →L[ℝ] ℝ :=
 (PiLp.proj 2 (fun _:mixedEmbedding.index K ↦ ℝ) i).comp
   (traceCoordinates K).toContinuousLinearEquiv.toContinuousLinearMap


def traceRealCoordinateCLM (w:{v:InfinitePlace K // IsReal v}) :
   euclidean.mixedSpace K →L[ℝ] ℝ :=
 traceCoordinateCLM K (Sum.inl w)






end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open NumberField NumberField.InfinitePlace NumberField.Units
 dirichletUnitTheorem

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding.fundamentalCone

variable (K:Type*) [Field K] [NumberField K]

open scoped Classical in

def unitExponentReindex :
   (Fin (rank K) → ℤ) ≃
     ({w:InfinitePlace K // w ≠ w₀} → ℤ) where
 toFun f i := f (equivFinRank.symm i)
 invFun z i := z (equivFinRank i)
 left_inv f := by
   simp
 right_inv z := by
   simp

theorem fundamentalUnitForShift_unitExponentReindex
   (f:Fin (rank K) → ℤ) :
   fundamentalUnitForShift (unitExponentReindex K f) =
     ∏ i, fundSystem K i ^ f i := by
 classical
 exact (Fintype.prod_equiv
   (mixedEmbedding.fundamentalCone.equivFinRank (K := K))
   (fun i ↦ fundSystem K i ^ f i)
   (fun w ↦ fundSystem K (equivFinRank.symm w) ^
     unitExponentReindex K f w)
   (fun _ ↦ by simp [unitExponentReindex])).symm

noncomputable def unitDecompositionMap :
   torsion K × ({w:InfinitePlace K // w ≠ w₀} → ℤ) →
     (𝓞 K)ˣ :=
 fun p ↦ p.1 * fundamentalUnitForShift p.2

theorem bijective_unitDecompositionMap :
   Function.Bijective (unitDecompositionMap K) := by
 classical
 constructor
 · rintro ⟨ζ, z⟩ ⟨ζ', z'⟩ h
   let f := (unitExponentReindex K).symm z
   let f' := (unitExponentReindex K).symm z'
   have hfund:fundamentalUnitForShift z =
       ∏ i, fundSystem K i ^ f i := by
     rw [← fundamentalUnitForShift_unitExponentReindex K f]
     simp [f]
   have hfund':fundamentalUnitForShift z' =
       ∏ i, fundSystem K i ^ f' i := by
     rw [← fundamentalUnitForShift_unitExponentReindex K f']
     simp [f']
   have hu := exist_unique_eq_mul_prod K (unitDecompositionMap K (ζ, z))
   have h₁:unitDecompositionMap K (ζ, z) =
       ζ * ∏ i, fundSystem K i ^ f i := by
     rw [unitDecompositionMap, hfund]
   have h₂:unitDecompositionMap K (ζ, z) =
       ζ' * ∏ i, fundSystem K i ^ f' i := by
     calc
       unitDecompositionMap K (ζ, z) =
           unitDecompositionMap K (ζ', z') := h
       _ = ζ' * ∏ i, fundSystem K i ^ f' i := by
         rw [unitDecompositionMap, hfund']
   have hp:(ζ, f) = (ζ', f') := hu.unique h₁ h₂
   apply Prod.ext
   · simp_all
   · apply (unitExponentReindex K).symm.injective
     grind
 · intro u
   obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
   refine ⟨(ζ, unitExponentReindex K f), ?_⟩
   rw [unitDecompositionMap,
     fundamentalUnitForShift_unitExponentReindex]
   simp_all

open scoped Classical in

def unitDecompositionEquiv :
   torsion K × ({w:InfinitePlace K // w ≠ w₀} → ℤ) ≃
     (𝓞 K)ˣ :=
 Equiv.ofBijective (unitDecompositionMap K)
   (bijective_unitDecompositionMap K)

@[simp]
theorem unitDecompositionEquiv_apply
   (p:torsion K × ({w:InfinitePlace K // w ≠ w₀} → ℤ)) :
   unitDecompositionEquiv K p =
     p.1 * fundamentalUnitForShift p.2 :=
 rfl

@[simp]
theorem fundamentalUnitForShift_zero :
   fundamentalUnitForShift (K := K) 0 = 1 := by
 classical
 simp [fundamentalUnitForShift]

theorem fundamentalUnitForShift_add
   (z z':{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   fundamentalUnitForShift (z + z') =
     fundamentalUnitForShift z * fundamentalUnitForShift z' := by
 classical
 simp [fundamentalUnitForShift, zpow_add, Finset.prod_mul_distrib]

@[simp]
theorem fundamentalUnitForShift_neg
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   fundamentalUnitForShift (-z) = (fundamentalUnitForShift z)⁻¹ := by
 classical
 simp [fundamentalUnitForShift, Finset.prod_inv_distrib]

@[simp]
theorem unitDecompositionEquiv_symm_apply_mul
   (ζ:torsion K) (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   (unitDecompositionEquiv K).symm (ζ * fundamentalUnitForShift z) =
     (ζ, z) := by
 exact (unitDecompositionEquiv K).symm_apply_apply (ζ, z)

@[simp]
theorem unitDecompositionEquiv_symm_apply_fundamentalUnitForShift
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   (unitDecompositionEquiv K).symm (fundamentalUnitForShift z) = (1, z) := by
 simpa using unitDecompositionEquiv_symm_apply_mul K 1 z

theorem unitDecompositionEquiv_mul
   (p q:torsion K × ({w:InfinitePlace K // w ≠ w₀} → ℤ)) :
   unitDecompositionEquiv K (p.1 * q.1, p.2 + q.2) =
     unitDecompositionEquiv K p * unitDecompositionEquiv K q := by
 simp only [unitDecompositionEquiv_apply, fundamentalUnitForShift_add,
   Subgroup.coe_mul]
 ac_rfl

@[simp]
theorem unitDecompositionEquiv_symm_mul (u v:(𝓞 K)ˣ) :
   (unitDecompositionEquiv K).symm (u * v) =
     (((unitDecompositionEquiv K).symm u).1 *
       ((unitDecompositionEquiv K).symm v).1,
      ((unitDecompositionEquiv K).symm u).2 +
       ((unitDecompositionEquiv K).symm v).2) := by
 apply (unitDecompositionEquiv K).injective
 simp only [Equiv.apply_symm_apply, unitDecompositionEquiv_mul]

end DedekindZetaZeroFree.Theta

end

end

section

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.Units
 NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Theta

open mixedEmbedding mixedEmbedding.fundamentalCone

variable (K:Type*) [Field K] [NumberField K]

def idealSetIntNorm (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):ℕ :=
 intNorm (idealSetEquiv K J a).val

noncomputable def idealSetElement
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):K :=
 (preimageOfMemIntegerSet (idealSetEquiv K J a).val:𝓞 K)

theorem idealSetElement_ne_zero
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   idealSetElement K J a ≠ 0 := by
 rw [idealSetElement]
 simp

theorem absNorm_idealSetElement
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   (((|Algebra.norm ℚ (idealSetElement K J a)|:ℚ):ℝ)) =
     idealSetIntNorm K J a := by
 calc
   (((|Algebra.norm ℚ (idealSetElement K J a)|:ℚ):ℝ)) =
       mixedEmbedding.norm (mixedEmbedding K (idealSetElement K J a)) := by simp
   _ = mixedEmbedding.norm (a:mixedSpace K) := by
     rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]
   _ = idealSetIntNorm K J a := by
     rw [idealSetIntNorm, intNorm_idealSetEquiv_apply]

theorem idealSetElement_injective (J:(Ideal (𝓞 K))⁰) :
   Function.Injective (idealSetElement K J) := by
 intro a b hab
 apply Subtype.ext
 calc
   (a:mixedSpace K) =
       mixedEmbedding K (idealSetElement K J a) := by
     rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]
   _ = mixedEmbedding K (idealSetElement K J b) := congrArg _ hab
   _ = (b:mixedSpace K) := by
     rw [idealSetElement, mixedEmbedding_preimageOfMemIntegerSet,
       idealSetEquiv_apply]

open Classical in

abbrev unitShiftIndex :=
 {w:InfinitePlace K // w ≠ w₀} → ℤ

open Classical in

abbrev nonzeroIdealElement (J:(Ideal (𝓞 K))⁰) :=
 {x:𝓞 K // (x:𝓞 K) ∈ (J:Ideal (𝓞 K)) ∧ x ≠ 0}

open Classical in

noncomputable def idealSetInteger
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):𝓞 K :=
 preimageOfMemIntegerSet (idealSetEquiv K J a).val

open Classical in
theorem idealSetInteger_mem
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   idealSetInteger K J a ∈ (J:Ideal (𝓞 K)) := by
 exact (idealSetEquiv K J a).prop

open Classical in
theorem idealSetInteger_ne_zero
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   idealSetInteger K J a ≠ 0 := by
 exact mem_nonZeroDivisors_iff_ne_zero.mp
   (preimageOfMemIntegerSet (idealSetEquiv K J a).val).2

open Classical in
theorem idealSetInteger_injective (J:(Ideal (𝓞 K))⁰) :
   Function.Injective (idealSetInteger K J) := by
 intro a b hab
 apply idealSetElement_injective K J
 exact congrArg (fun x:𝓞 K ↦ (x:K)) hab

open Classical in

noncomputable def idealElementDecompositionMap
   (J:(Ideal (𝓞 K))⁰) :
   idealSet K J × unitShiftIndex K → nonzeroIdealElement K J :=
 fun p ↦
   ⟨((fundamentalUnitForShift p.2)⁻¹:(𝓞 K)ˣ) *
       idealSetInteger K J p.1,
     (J:Ideal (𝓞 K)).mul_mem_left _
       (idealSetInteger_mem K J p.1),
     mul_ne_zero (Units.ne_zero _) (idealSetInteger_ne_zero K J p.1)⟩

open Classical in
@[simp]
theorem idealElementDecompositionMap_coe
   (J:(Ideal (𝓞 K))⁰) (p:idealSet K J × unitShiftIndex K) :
   ((idealElementDecompositionMap K J p:𝓞 K):K) =
     (((fundamentalUnitForShift p.2)⁻¹:(𝓞 K)ˣ):K) *
       idealSetElement K J p.1 := by
 rfl

open Classical in
theorem injective_idealElementDecompositionMap
   (J:(Ideal (𝓞 K))⁰) :
   Function.Injective (idealElementDecompositionMap K J) := by
 rintro ⟨a, z⟩ ⟨a', z'⟩ h
 have hval := congrArg
   (fun t:nonzeroIdealElement K J ↦ (t:𝓞 K)) h
 change
   ((fundamentalUnitForShift z)⁻¹:(𝓞 K)ˣ) *
       idealSetInteger K J a =
     ((fundamentalUnitForShift z')⁻¹:(𝓞 K)ˣ) *
       idealSetInteger K J a' at hval
 let v:(𝓞 K)ˣ :=
   fundamentalUnitForShift z' * (fundamentalUnitForShift z)⁻¹
 have haeq :
     (v:𝓞 K) * idealSetInteger K J a =
       idealSetInteger K J a' := by
   calc
     (v:𝓞 K) * idealSetInteger K J a =
         (fundamentalUnitForShift z':𝓞 K) *
           (((fundamentalUnitForShift z)⁻¹:(𝓞 K)ˣ) *
             idealSetInteger K J a) := by
       simp only [v, Units.val_mul]
       ring
     _ = (fundamentalUnitForShift z':𝓞 K) *
           (((fundamentalUnitForShift z')⁻¹:(𝓞 K)ˣ) *
             idealSetInteger K J a') := congrArg _ hval
     _ = idealSetInteger K J a' := by simp
 have haembed :
     mixedEmbedding K ((idealSetInteger K J a:𝓞 K):K) =
       (a:mixedSpace K) := by
   rw [idealSetInteger,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 have haembed' :
     mixedEmbedding K ((idealSetInteger K J a':𝓞 K):K) =
       (a':mixedSpace K) := by
   rw [idealSetInteger,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 have hsmul:v • (a:mixedSpace K) = (a':mixedSpace K) := by
   rw [unitSMul_smul]
   grind
 have hv:v ∈ torsion K :=
   (unit_smul_mem_iff_mem_torsion a.prop.1 v).mp
     (hsmul ▸ a'.prop.1)
 have hvshift :
     v = fundamentalUnitForShift (z' + -z) := by
   rw [fundamentalUnitForShift_add,
     fundamentalUnitForShift_neg]
 have hp :
     ((⟨v, hv⟩:torsion K), (0:unitShiftIndex K)) =
       (1, z' + -z) := by
   apply (unitDecompositionEquiv K).injective
   simp_all
 have:z' = z := by grind
 subst z'
 apply Prod.ext
 · apply idealSetInteger_injective K J
   exact mul_left_cancel₀ (Units.ne_zero _) hval
 · simp

open Classical in
theorem surjective_idealElementDecompositionMap
   (J:(Ideal (𝓞 K))⁰) :
   Function.Surjective (idealElementDecompositionMap K J) := by
 intro x
 have hxemb :
     mixedEmbedding K ((x:𝓞 K):K) ≠ 0 := by
   exact (map_ne_zero_iff (mixedEmbedding K)
     (mixedEmbedding_injective K)).mpr
       (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
 have hxnorm :
     mixedEmbedding.norm
         (mixedEmbedding K ((x:𝓞 K):K)) ≠ 0 :=
   (norm_eq_zero_iff'
     (Set.mem_range_self ((x:𝓞 K):K))).not.mpr hxemb
 obtain ⟨u, hu⟩ :=
   exists_unit_smul_mem hxnorm
 let a:idealSet K J :=
   ⟨u • mixedEmbedding K ((x:𝓞 K):K),
     mem_idealSet.mpr
       ⟨hu, ⟨(u:𝓞 K) * x,
         (J:Ideal (𝓞 K)).mul_mem_left _ x.prop.1, by
           simp⟩⟩⟩
 have haInteger :
     idealSetInteger K J a = (u:𝓞 K) * x := by
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   rw [idealSetInteger,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
   change u • mixedEmbedding K ((x:𝓞 K):K) =
     mixedEmbedding K (((u:𝓞 K) * x:𝓞 K):K)
   simp
 let p := (unitDecompositionEquiv K).symm u
 let ζ:torsion K := p.1
 let z:unitShiftIndex K := p.2
 have huDecomp :
     (ζ:(𝓞 K)ˣ) * fundamentalUnitForShift z = u := by
   have hp := (unitDecompositionEquiv K).apply_symm_apply u
   change unitDecompositionEquiv K (ζ, z) = u at hp
   simp_all
 have hζinv:((ζ:(𝓞 K)ˣ)⁻¹) ∈ torsion K :=
   (torsion K).inv_mem ζ.prop
 let b:idealSet K J :=
   ⟨((ζ:(𝓞 K)ˣ)⁻¹) • (a:mixedSpace K),
     mem_idealSet.mpr
       ⟨torsion_smul_mem_of_mem a.prop.1 hζinv,
         ⟨(↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
             idealSetInteger K J a,
           (J:Ideal (𝓞 K)).mul_mem_left _
             (idealSetInteger_mem K J a), by
             rw [unitSMul_smul]
             push_cast
             rw [map_mul]
             rw [idealSetInteger,
               mixedEmbedding_preimageOfMemIntegerSet,
               idealSetEquiv_apply]⟩⟩⟩
 have hbInteger :
     idealSetInteger K J b =
       (↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         idealSetInteger K J a := by
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   rw [idealSetInteger,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
   change ((ζ:(𝓞 K)ˣ)⁻¹) • (a:mixedSpace K) =
     mixedEmbedding K
       ((((↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         idealSetInteger K J a:𝓞 K):K))
   rw [unitSMul_smul]
   push_cast
   rw [map_mul]
   rw [idealSetInteger,
     mixedEmbedding_preimageOfMemIntegerSet,
     idealSetEquiv_apply]
 refine ⟨(b, z), ?_⟩
 apply Subtype.ext
 change
   ((fundamentalUnitForShift z)⁻¹:(𝓞 K)ˣ) *
       idealSetInteger K J b = x
 rw [hbInteger, haInteger, ← huDecomp]
 calc
   (↑((fundamentalUnitForShift z)⁻¹):𝓞 K) *
       ((↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         (((ζ:(𝓞 K)ˣ):𝓞 K) *
           (fundamentalUnitForShift z:𝓞 K) * x)) =
     ((↑((fundamentalUnitForShift z)⁻¹):𝓞 K) *
         (↑((ζ:(𝓞 K)ˣ)⁻¹):𝓞 K) *
         ((ζ:(𝓞 K)ˣ):𝓞 K) *
         (fundamentalUnitForShift z:𝓞 K)) * x := by ring
   _ = x := by simp

open Classical in

noncomputable def idealElementDecompositionEquiv
   (J:(Ideal (𝓞 K))⁰) :
   idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
 Equiv.ofBijective (idealElementDecompositionMap K J)
   ⟨injective_idealElementDecompositionMap K J,
     surjective_idealElementDecompositionMap K J⟩

open Classical in
@[simp]
theorem idealElementDecompositionEquiv_apply
   (J:(Ideal (𝓞 K))⁰)
   (p:idealSet K J × unitShiftIndex K) :
   idealElementDecompositionEquiv K J p =
     idealElementDecompositionMap K J p := by
 rfl

open Classical in

def unitShiftNegEquiv:unitShiftIndex K ≃ unitShiftIndex K where
 toFun z := -z
 invFun z := -z
 left_inv z := neg_neg z
 right_inv z := neg_neg z

open Classical in

noncomputable def idealElementMulDecompositionEquiv
   (J:(Ideal (𝓞 K))⁰) :
   idealSet K J × unitShiftIndex K ≃ nonzeroIdealElement K J :=
 (Equiv.prodCongr (Equiv.refl _) (unitShiftNegEquiv K)).trans
   (idealElementDecompositionEquiv K J)

open Classical in
@[simp]
theorem idealElementMulDecompositionEquiv_coe
   (J:(Ideal (𝓞 K))⁰)
   (p:idealSet K J × unitShiftIndex K) :
   (((idealElementMulDecompositionEquiv K J p :
       nonzeroIdealElement K J):𝓞 K):K) =
     ((fundamentalUnitForShift p.2:(𝓞 K)ˣ):K) *
       idealSetElement K J p.1 := by
 change
   (((idealElementDecompositionEquiv K J (p.1, -p.2) :
       nonzeroIdealElement K J):𝓞 K):K) = _
 simp

theorem countable_idealSet (J:(Ideal (𝓞 K))⁰):Countable (idealSet K J) := by
 have:Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
 have:Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
 exact (idealSetInteger_injective K J).countable

theorem countable_nonzeroIdealElement (J:(Ideal (𝓞 K))⁰) :
   Countable (nonzeroIdealElement K J) := by
 have:Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
 have:Countable (𝓞 K) := RingOfIntegers.coe_injective.countable
 infer_instance

end DedekindZetaZeroFree.Theta

end

end

section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units Set
 dirichletUnitTheorem

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open DedekindZetaZeroFree.Theta
open mixedEmbedding

variable {K:Type*} [Field K] [NumberField K]

open Classical in

noncomputable def unitCoordinateShiftHom :
   ({w:InfinitePlace K // w ≠ w₀} → ℤ) →+
     mixedEmbedding.realSpace K where
 toFun := unitCoordinateShift
 map_zero' := by
   ext w
   by_cases hw:w = w₀ <;> simp [unitCoordinateShift, hw]
 map_add' z z' := by
   ext w
   by_cases hw:w = w₀ <;> simp [unitCoordinateShift, hw]

open Classical in
@[simp]
theorem unitCoordinateShiftHom_apply
   (z:{w:InfinitePlace K // w ≠ w₀} → ℤ) :
   unitCoordinateShiftHom (K := K) z = unitCoordinateShift z :=
 rfl

open Classical in

def unitAngularParamSet (K:Type*) [Field K] [NumberField K] :
   Set ({w:InfinitePlace K // w ≠ w₀} → ℝ) :=
 Set.univ.pi fun _ ↦ Ico 0 1

open Classical in
theorem measurableSet_unitAngularParamSet :
   MeasurableSet (unitAngularParamSet K) :=
 MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

open Classical in

def unitRadialAngularEquiv :
   mixedEmbedding.realSpace K ≃ᵐ
     (ℝ × ({w:InfinitePlace K // w ≠ w₀} → ℝ)) where
 toFun y := (y w₀, fun w ↦ y w)
 invFun p w := if hw:w = w₀ then p.1 else p.2 ⟨w, hw⟩
 left_inv y := by
   ext w
   by_cases hw:w = w₀ <;> simp [hw]
 right_inv p := by
   rcases p with ⟨a, u⟩
   apply Prod.ext
   · simp
   · funext w
     simp [w.prop]
 measurable_toFun :=
   (measurable_pi_apply w₀).prodMk (measurable_pi_lambda _ fun w ↦ measurable_pi_apply w.val)
 measurable_invFun := by
   apply measurable_pi_lambda
   intro w
   change Measurable (fun p:ℝ × ({w:InfinitePlace K // w ≠ w₀} → ℝ) ↦
     if hw:w = w₀ then p.1 else p.2 ⟨w, hw⟩)
   by_cases hw:w = w₀
   · simpa [hw] using
       (measurable_fst:Measurable (fun p:ℝ × ({w:InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.1))
   · simpa only [dif_neg hw, Function.comp_def] using
       ((measurable_pi_apply (⟨w, hw⟩:{w:InfinitePlace K // w ≠ w₀})).comp
         (measurable_snd:Measurable (fun p:ℝ × ({w:InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.2)))

open Classical in

def unitSlabCoordinates (a:ℝ) (u:{w:InfinitePlace K // w ≠ w₀} → ℝ) :
   mixedEmbedding.realSpace K :=
 (unitRadialAngularEquiv (K := K)).symm (a, u)

open Classical in
@[simp] theorem unitSlabCoordinates_apply_w₀
   (a:ℝ) (u:{w:InfinitePlace K // w ≠ w₀} → ℝ) :
   unitSlabCoordinates a u w₀ = a := by
 simp [unitSlabCoordinates, unitRadialAngularEquiv]

open Classical in
@[simp] theorem unitSlabCoordinates_apply_ne
   (a:ℝ) (u:{w:InfinitePlace K // w ≠ w₀} → ℝ)
   (w:{w:InfinitePlace K // w ≠ w₀}) :
   unitSlabCoordinates a u w = u w := by
 simp [unitSlabCoordinates, unitRadialAngularEquiv, w.prop]

open Classical in
theorem measurePreserving_unitRadialAngularEquiv :
   MeasurePreserving (unitRadialAngularEquiv (K := K)) volume
     ((volume:Measure ℝ).prod
       (volume:Measure ({w:InfinitePlace K // w ≠ w₀} → ℝ))) := by
 let:Fintype {w:InfinitePlace K // w = w₀} := Unique.fintype
 let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _:InfinitePlace K ↦ ℝ)
   (fun w ↦ w = w₀)
 have he := volume_preserving_piEquivPiSubtypeProd (fun _:InfinitePlace K ↦ ℝ)
   (fun w ↦ w = w₀)
 rw [Measure.volume_eq_prod] at he
 have hf := (volume_preserving_funUnique {w:InfinitePlace K // w = w₀} ℝ).prod
   (MeasurePreserving.id (volume:Measure ({w:InfinitePlace K // w ≠ w₀} → ℝ)))
 have he':MeasurePreserving e volume
     ((volume:Measure ({w:InfinitePlace K // w = w₀} → ℝ)).prod
       (volume:Measure ({w:InfinitePlace K // w ≠ w₀} → ℝ))) := by
   convert he using 1 <;> congr 4; exact Subsingleton.elim _ _
 have hdefault:(default:{w:InfinitePlace K // w = w₀}).val = w₀ :=
   (default:{w:InfinitePlace K // w = w₀}).prop
 simpa [unitRadialAngularEquiv, e, Function.comp_def,
   MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.funUnique,
   MeasurableEquiv.piUnique, Equiv.piEquivPiSubtypeProd, Prod.map, hdefault] using hf.comp he'

open Classical in
theorem unitRadialAngularEquiv_image_radialSlab (s:Set ℝ) :
   (unitRadialAngularEquiv (K := K)) ''
     (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
       s ×ˢ unitAngularParamSet K := by
 rw [MeasurableEquiv.image_eq_preimage_symm]
 ext p
 simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
 change ((unitSlabCoordinates p.1 p.2 ∈ unitFundamentalParamSet K) ∧
   unitSlabCoordinates p.1 p.2 w₀ ∈ s) ↔ _
 rw [unitSlabCoordinates_apply_w₀, mem_unitFundamentalParamSet_iff]
 have hunit:(∀ w:InfinitePlace K, w ≠ w₀ →
     unitSlabCoordinates p.1 p.2 w ∈ Ico (0:ℝ) 1) ↔ p.2 ∈ unitAngularParamSet K := by
   constructor
   · intro h
     change ∀ w ∈ Set.univ, p.2 w ∈ Ico (0:ℝ) 1
     intro w _
     simpa using h w w.prop
   · intro h w hw
     have h':∀ i:{w:InfinitePlace K // w ≠ w₀}, p.2 i ∈ Ico (0:ℝ) 1 := by
       simpa [unitAngularParamSet] using h
     simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using h' ⟨w, hw⟩
 rw [hunit, and_comm]

open Classical in

theorem integrableOn_radialSlab_iff
   {E:Type*} [NormedAddCommGroup E]
   (f:mixedEmbedding.realSpace K → E) (s:Set ℝ) :
   IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) ↔
     IntegrableOn (fun p ↦ unitSlabCoordinates (K := K) p.1 p.2 |> f)
       (s ×ˢ unitAngularParamSet K)
       ((volume:Measure ℝ).prod
         (volume:Measure ({w:InfinitePlace K // w ≠ w₀} → ℝ))) := by
 let e := unitRadialAngularEquiv (K := K)
 have he := measurePreserving_unitRadialAngularEquiv (K := K)
 have hpre:e.symm ⁻¹' (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
     s ×ˢ unitAngularParamSet K := by
   rw [← MeasurableEquiv.image_eq_preimage_symm]
   exact unitRadialAngularEquiv_image_radialSlab s
 have h := (he.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding
   (f := f) (s := unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
 rw [hpre] at h
 exact h.symm

open Classical in

theorem setIntegral_radialSlab_eq_radialAngular
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:mixedEmbedding.realSpace K → E) (s:Set ℝ)
   (hf:IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})) :
   (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f y) =
     ∫ a in s, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
 let e := unitRadialAngularEquiv (K := K)
 have he := measurePreserving_unitRadialAngularEquiv (K := K)
 have hchange := he.setIntegral_image_emb e.measurableEmbedding
   (fun p ↦ f (e.symm p)) (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
 rw [unitRadialAngularEquiv_image_radialSlab] at hchange
 change (∫ p in s ×ˢ unitAngularParamSet K, f (e.symm p)
   ∂(volume:Measure ℝ).prod (volume:Measure ({w:InfinitePlace K // w ≠ w₀} → ℝ))) =
   (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f (e.symm (e y))) at hchange
 simp only [MeasurableEquiv.symm_apply_apply] at hchange
 rw [← hchange]
 exact setIntegral_prod (fun p ↦ f (e.symm p)) ((integrableOn_radialSlab_iff f s).mp hf)

open Classical in

theorem setIntegral_unitFundamentalParamSet_eq_radialAngular
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:mixedEmbedding.realSpace K → E)
   (hf:IntegrableOn f (unitFundamentalParamSet K)) :
   (∫ y in unitFundamentalParamSet K, f y) =
     ∫ a:ℝ, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
 simpa using setIntegral_radialSlab_eq_radialAngular f Set.univ (by simpa using hf)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical MeasureTheory NumberField NumberField.InfinitePlace
 NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

abbrev Angular := {v:InfinitePlace K // v ≠ w₀} → ℝ

def angularLift (u:Angular K):mixedEmbedding.realSpace K :=
 fun v ↦ if h:v = w₀ then 0 else u ⟨v, h⟩

def radialLift (a:ℝ):mixedEmbedding.realSpace K :=
 fun v ↦ if v = w₀ then a else 0

def angularCube:Set (Angular K) :=
 Set.univ.pi (fun _ ↦ Set.Ico (0:ℝ) 1)

def mixedThetaCovolume (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ):ℝ :=
 (FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K):ℝ) *
   Real.sqrt |(discr K:ℝ)|

def mixedThetaShape (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (u:Angular K):InfinitePlace K → ℝ :=
 expMapBasis (angularLift K u +
   radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
     (Module.finrank ℚ K:ℝ)))

def mixedRadialTheta (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (u:Angular K):ℂ :=
 fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
   (fun v ↦ ne_of_gt (expMapBasis_pos _ v))

def mixedAngularAverage (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ):ℂ :=
 ∫ u in angularCube K, mixedRadialTheta K I t u

def mixedNegAngularAverage (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ):ℂ :=
 ∫ u in angularCube K, mixedRadialTheta K I t (-u)

def alpha:ℝ :=
 (2:ℝ) ^ (nrRealPlaces K + nrComplexPlaces K) * regulator K /
   (torsionOrder K:ℝ)

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

namespace DedekindZetaZeroFree

theorem thetaTranslateGap
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   [FiniteDimensional ℝ E] (L:Submodule ℤ E) [DiscreteTopology L] (z:E) :
   ∃ η:ℝ, 0 < η ∧ ∀ ℓ:L, z + (ℓ:E) ≠ 0 → η ≤ ‖z + (ℓ:E)‖ := by
 have:ProperSpace E := FiniteDimensional.proper ℝ E
 have hdisc:IsDiscrete ((L:Set E)) := DiscreteTopology.isDiscrete
 have hclosed:IsClosed ((L:Set E)) :=
   AddSubgroup.isClosed_of_discrete (H := L.toAddSubgroup)

 have hbdd:Bornology.IsBounded (Metric.closedBall (0:E) (1 + ‖z‖)) :=
   Metric.isBounded_closedBall
 have hSfin:Set.Finite ({x:E | x ∈ (L:Set E) ∧ ‖z + x‖ ≤ 1}) := by
   refine (Metric.finite_isBounded_inter_isClosed hdisc hbdd hclosed).subset ?_
   intro x hx
   refine ⟨?_, hx.1⟩
   rw [Metric.mem_closedBall, dist_zero_right]
   have h1:‖x‖ ≤ ‖z + x‖ + ‖z‖ := by
     have := norm_sub_le (z + x) z
     simpa using this
   linarith [hx.2]
 have hfin:Set.Finite ({ℓ:L | ‖z + (ℓ:E)‖ ≤ 1}:Set L) :=
   (hSfin.preimage_embedding (Function.Embedding.subtype (· ∈ (L:Set E)))).subset
     (by intro ℓ hℓ; exact ⟨ℓ.2, hℓ⟩)
 rcases Set.eq_empty_or_nonempty
     ({ℓ:L | z + (ℓ:E) ≠ 0 ∧ ‖z + (ℓ:E)‖ ≤ 1}:Set L) with hempty | hne
 ·
   refine ⟨1, one_pos, fun ℓ hℓ => ?_⟩
   by_contra hcon
   have h2:‖z + (ℓ:E)‖ ≤ 1 := le_of_lt (not_le.mp hcon)
   have hmem:ℓ ∈ ({ℓ:L | z + (ℓ:E) ≠ 0 ∧ ‖z + (ℓ:E)‖ ≤ 1}:Set L) := ⟨hℓ, h2⟩
   rw [hempty] at hmem
   exact hmem
 · have hfin':({ℓ:L | z + (ℓ:E) ≠ 0 ∧ ‖z + (ℓ:E)‖ ≤ 1}:Set L).Finite :=
     hfin.subset (by intro ℓ hℓ; exact hℓ.2)
   obtain ⟨b, hb, hmin⟩ :=
     Set.exists_min_image _ (fun ℓ:L => ‖z + (ℓ:E)‖) hfin' hne
   refine ⟨min 1 ‖z + (b:E)‖, lt_min one_pos (norm_pos_iff.mpr hb.1), fun ℓ hℓ => ?_⟩
   by_cases h2:‖z + (ℓ:E)‖ ≤ 1
   · have hmem:ℓ ∈ ({ℓ:L | z + (ℓ:E) ≠ 0 ∧ ‖z + (ℓ:E)‖ ≤ 1}:Set L) :=
       ⟨hℓ, h2⟩
     exact (min_le_right _ _).trans (hmin ℓ hmem)
   · exact (min_le_left _ _).trans (le_of_lt (not_le.mp h2))

end DedekindZetaZeroFree

end

section

namespace DedekindZetaZeroFree

theorem thetaUniformGaussianTail
   {ι:Type*} [Countable ι]
   {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   {H:Type*} (x:ι → E) (S:Set H) (F:ℝ → H → ι → ℂ)
   (P c p η:ℝ) (hP:0 < P) (hc:0 < c) (hp:0 < p) (hη:0 < η)
   (hgap:∀ i, η ≤ ‖x i‖)
   (hsum:Summable (fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2)))
   (hbound:∀ t:ℝ, 1 ≤ t → ∀ h ∈ S, ∀ i,
     ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2)) :
   ∃ A:ℝ, 0 < A ∧ ∀ t:ℝ, 1 ≤ t → ∀ h ∈ S,
     Summable (F t h) ∧
       ‖∑' i, F t h i‖ ≤ A * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by
 set G:ι → ℝ := fun i => Real.exp (-(c / 2) * ‖x i‖ ^ 2) with hG
 have hGsum:Summable G := by simpa only [hG] using hsum
 have hGnonneg:∀ i, 0 ≤ G i := fun i => by rw [hG]; exact Real.exp_nonneg _
 have hGtsum:0 ≤ ∑' i, G i := tsum_nonneg hGnonneg
 have hc2:0 ≤ c / 2 := by positivity
 refine ⟨P * (1 + ∑' i, G i), mul_pos hP (by linarith), ?_⟩
 intro t ht h hh
 have htp:1 ≤ t ^ p := Real.one_le_rpow ht hp.le
 set E':ℝ := Real.exp (-(c * η ^ 2 / 2) * t ^ p) with hE'
 have hE'pos:0 < E' := Real.exp_pos _
 have hpoint:∀ i, ‖F t h i‖ ≤ (P * E') * G i := by
   intro i
   have hxnonneg:0 ≤ ‖x i‖ := norm_nonneg _
   have hη2:η ^ 2 ≤ ‖x i‖ ^ 2 := by nlinarith [hη.le, hgap i, hxnonneg]
   have hexp_eq:Real.exp (-c * t ^ p * ‖x i‖ ^ 2)
       = Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2)
         * Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) := by
     rw [← Real.exp_add]
     congr 1
     ring
   have hle1:Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ E' := by
     rw [hE', Real.exp_le_exp]
     have hmul:(c / 2) * t ^ p * η ^ 2 ≤ (c / 2) * t ^ p * ‖x i‖ ^ 2 :=
       mul_le_mul_of_nonneg_left hη2 (by positivity)
     have heq:(c * η ^ 2 / 2) * t ^ p = (c / 2) * t ^ p * η ^ 2 := by ring
     linarith [hmul, heq]
   have hle2:Real.exp (-(c / 2) * t ^ p * ‖x i‖ ^ 2) ≤ G i := by
     rw [hG, Real.exp_le_exp]
     have hA:0 ≤ (c / 2) * ‖x i‖ ^ 2 := mul_nonneg hc2 (sq_nonneg _)
     have h1:(c / 2) * ‖x i‖ ^ 2 * (t ^ p - 1) ≥ 0 :=
       mul_nonneg hA (by linarith)
     nlinarith [h1]
   have hprod:Real.exp (-c * t ^ p * ‖x i‖ ^ 2) ≤ E' * G i := by
     rw [hexp_eq]
     exact mul_le_mul hle1 hle2 (Real.exp_nonneg _) hE'pos.le
   calc ‖F t h i‖ ≤ P * Real.exp (-c * t ^ p * ‖x i‖ ^ 2) := hbound t ht h hh i
     _ ≤ P * (E' * G i) := mul_le_mul_of_nonneg_left hprod hP.le
     _ = (P * E') * G i := by ring
 have hsumPE:Summable (fun i => (P * E') * G i) := hGsum.mul_left (P * E')
 have hnormsum:Summable (fun i => ‖F t h i‖) :=
   Summable.of_norm_bounded hsumPE fun i => by simpa using hpoint i
 have hFsum:Summable (F t h) := hnormsum.of_norm
 refine ⟨hFsum, ?_⟩
 have step1:‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := norm_tsum_le_tsum_norm hnormsum
 have step2:∑' i, ‖F t h i‖ ≤ ∑' i, (P * E') * G i :=
   hnormsum.tsum_le_tsum hpoint hsumPE
 have step3:∑' i, (P * E') * G i = (P * E') * ∑' i, G i := tsum_mul_left
 have step4:(P * E') * ∑' i, G i ≤ (P * (1 + ∑' i, G i)) * E' := by
   have hPE:0 ≤ P * E' := mul_nonneg hP.le hE'pos.le
   nlinarith [hPE]
 calc ‖∑' i, F t h i‖ ≤ ∑' i, ‖F t h i‖ := step1
   _ ≤ ∑' i, (P * E') * G i := step2
   _ = (P * E') * ∑' i, G i := step3
   _ ≤ (P * (1 + ∑' i, G i)) * E' := step4
   _ = (P * (1 + ∑' i, G i)) * Real.exp (-(c * η ^ 2 / 2) * t ^ p) := by rw [hE']

end DedekindZetaZeroFree

end

section

noncomputable section

open Classical NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

private theorem continuous_angularLift:Continuous (angularLift K) := by
 apply continuous_pi
 intro v
 by_cases h:v = NumberField.Units.dirichletUnitTheorem.w₀
 · simpa [angularLift, h] using (continuous_const:Continuous (fun _:Angular K => (0:ℝ)))
 · simpa [angularLift, h] using (continuous_apply (⟨v,h⟩:{v:InfinitePlace K // v ≠ NumberField.Units.dirichletUnitTheorem.w₀}))
private theorem continuous_radialLift:Continuous (radialLift K) := by
 apply continuous_pi
 intro v
 by_cases h:v = NumberField.Units.dirichletUnitTheorem.w₀
 · change Continuous (fun x:ℝ => if v = NumberField.Units.dirichletUnitTheorem.w₀ then x else 0)
   simp only [if_pos h]
   fun_prop
 · simpa [radialLift, h] using (continuous_const:Continuous (fun _:ℝ => (0:ℝ)))
private theorem continuousOn_shape (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
 ContinuousOn (fun p:ℝ × Angular K => mixedThetaShape K I p.1 p.2)
   (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
 apply (continuous_expMapBasis K).comp_continuousOn
 apply ((continuous_angularLift K).comp continuous_snd).continuousOn.add
 apply (continuous_radialLift K).comp_continuousOn
 apply ContinuousOn.div_const
 apply ContinuousOn.sub _ continuousOn_const
 apply Real.continuousOn_log.comp continuous_fst.continuousOn
 intro p hp
 exact ne_of_gt hp.1
private theorem continuous_scale_family :
 Continuous (fun p:(InfinitePlace K → ℝ) × NumberField.mixedEmbedding.euclidean.mixedSpace K =>
   (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)) := by
 apply (traceToMixed K).symm.continuous.comp
 apply Continuous.mul _ ((traceToMixed K).continuous.comp continuous_snd)
 exact (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (K := K)).continuous.comp continuous_fst
private theorem uniform_lower_scale
   (T:Set (InfinitePlace K → ℝ)) (hT:IsCompact T)
   (hpos:∀ q ∈ T, ∀ v, q v ≠ 0) :
   ∃ d:ℝ, 0 < d ∧ ∀ q, ∀ hq:q ∈ T, ∀ x:NumberField.mixedEmbedding.euclidean.mixedSpace K,
     d * ‖x‖ ≤ ‖traceRadialScale K q (hpos q hq) x‖ := by
 let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
 let F:(InfinitePlace K → ℝ) × E → E := fun p =>
   (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace p.1 * traceToMixed K p.2)
 have hc:IsCompact (T ×ˢ Metric.sphere (0:E) 1) := hT.prod (isCompact_sphere _ _)
 obtain ⟨d, hd, hbound⟩ := hc.exists_forall_le' (continuous_scale_family K).norm.continuousOn (a := 0) (by
   intro p hp
   have heq:F p = traceRadialScale K p.1 (hpos _ hp.1) p.2 := by
     apply (traceToMixed K).injective
     simp [F, traceToMixed_traceRadialScale]
   change 0 < ‖F p‖
   rw [heq, norm_pos_iff]
   intro hz
   have:p.2 = 0 := (traceRadialScale K p.1 (hpos _ hp.1)).injective (by simpa using hz)
   have hs:dist p.2 0 = 1 := hp.2
   rw [this, dist_self] at hs
   norm_num at hs)
 refine ⟨d, hd, ?_⟩
 intro q hq x
 by_cases hx:x = 0
 · simp [hx]
 have hnorm:0 < ‖x‖ := norm_pos_iff.mpr hx
 have hy:‖(‖x‖⁻¹:ℝ) • x‖ = 1 := by
   rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnorm.ne']
 have hb := hbound (q, (‖x‖⁻¹:ℝ) • x) ⟨hq, by simpa [Metric.mem_sphere, dist_eq_norm] using hy⟩
 have heq:F (q, (‖x‖⁻¹:ℝ) • x) = traceRadialScale K q (hpos q hq) ((‖x‖⁻¹:ℝ) • x) := by
   apply (traceToMixed K).injective
   simp [F, traceToMixed_traceRadialScale]
 change d ≤ ‖F (q, (‖x‖⁻¹:ℝ) • x)‖ at hb
 rw [heq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))] at hb
 calc
   d * ‖x‖ ≤ (‖x‖⁻¹ * ‖traceRadialScale K q (hpos q hq) x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg _)
   _ = _ := by field_simp
private theorem theta_tsum_fixed (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (q:InfinitePlace K → ℝ) (hq:∀ v, q v ≠ 0) :
   fractionalShapeIdealTheta K I q hq =
     ∑' x:traceIdealLattice K I, latticeGaussian Real.pi (traceRadialScale K q hq x) := by
 let e:traceIdealLattice K I ≃ shapeIdealLattice K I q hq := {
   toFun := fun x => ⟨traceRadialScale K q hq x, by
     change (traceRadialScale K q hq).symm (traceRadialScale K q hq x) ∈ traceIdealLattice K I
     simp [x.prop]⟩
   invFun := fun x => ⟨(traceRadialScale K q hq).symm x, x.prop⟩
   left_inv := fun x => by ext; simp
   right_inv := fun x => by ext; simp }
 exact (e.tsum_eq (fun x => latticeGaussian Real.pi (x:NumberField.mixedEmbedding.euclidean.mixedSpace K))).symm

private theorem shape_radial (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (ht:0 < t) (u:Angular K) :
   mixedThetaShape K I t u = t ^ (1 / (Module.finrank ℚ K:ℝ)) • mixedThetaShape K I 1 u := by
 let n:ℝ := Module.finrank ℚ K
 have hshape (s:ℝ):mixedThetaShape K I s u =
     Real.exp ((Real.log s - Real.log (mixedThetaCovolume K I)) / n) • expMapBasis (angularLift K u) := by
   rw [mixedThetaShape, expMapBasis_apply'']
   congr 1
   · simp [angularLift, radialLift, n]
   · congr 1
     funext v
     by_cases hv:v = NumberField.Units.dirichletUnitTheorem.w₀
     · simp [angularLift, hv]
     · simp [angularLift, radialLift, hv]
 rw [hshape t, hshape 1, smul_smul, Real.rpow_def_of_pos ht, ← Real.exp_add]
 congr 2
 simp only [Real.log_one]
 ring
set_option maxHeartbeats 800000 in
private theorem scale_shape_radial (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (ht:0 < t) (u:Angular K)
   (x:NumberField.mixedEmbedding.euclidean.mixedSpace K) :
   traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x =
   t ^ (1 / (Module.finrank ℚ K:ℝ)) •
     traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x := by
 apply (traceToMixed K).injective
 simp only [traceToMixed_traceRadialScale, map_smul]
 rw [shape_radial K I t ht u, map_smul, smul_mul_assoc]

set_option maxHeartbeats 3000000 in

theorem mixedRadialTheta_uniform_exponential_tail
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (S:Set (Angular K)) (hS:IsCompact S) :
   ∃ B b:ℝ, 0 < B ∧ 0 < b ∧
     ∀ t:ℝ, 1 ≤ t → ∀ u ∈ S,
       ‖mixedRadialTheta K I t u - 1‖ ≤
         B * Real.exp (-b * t ^ (2 / (Module.finrank ℚ K:ℝ))) := by
 let L := traceIdealLattice K I
 let E := NumberField.mixedEmbedding.euclidean.mixedSpace K
 let X := {x:L // x ≠ 0}
 let T := (mixedThetaShape K I 1) '' S
 have hT:IsCompact T := by
   apply hS.image_of_continuousOn
   change ContinuousOn (fun u => expMapBasis (angularLift K u + radialLift K ((Real.log 1 - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K:ℝ)))) S
   exact ((continuous_expMapBasis K).comp ((continuous_angularLift K).add continuous_const)).continuousOn
 have hn:∀ q ∈ T, ∀ v, q v ≠ 0 := by
   intro q hq v
   obtain ⟨u, hu, rfl⟩ := hq
   exact ne_of_gt (expMapBasis_pos _ _)
 obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
 obtain ⟨η, hη, hgap⟩ := DedekindZetaZeroFree.thetaTranslateGap L (0:E)
 let c := Real.pi * d ^ 2
 let p := 2 / (Module.finrank ℚ K:ℝ)
 have hc:0 < c := mul_pos Real.pi_pos (sq_pos_of_pos hd)
 have hp:0 < p := div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))
 let F:ℝ → Angular K → X → ℂ := fun t u x => latticeGaussian Real.pi
   (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val:E))
 have hs:Summable (fun x:X => Real.exp (-(c / 2) * ‖(x.val:E)‖ ^ 2)) := by
   have hh := ((summable_latticeGaussian L (half_pos hc)).norm).subtype (fun x => x ≠ 0)
   change Summable (fun x:{x:L // x ≠ 0} => Real.exp (-(c / 2) * ‖(x.val:E)‖ ^ 2))
   simpa only [Function.comp_def, norm_latticeGaussian] using hh
 have hg:∀ x:X, η ≤ ‖(x.val:E)‖ := by
   intro x
   have hxx:(x.val:E) ≠ 0 := fun hz => x.prop (Subtype.ext hz)
   have hgg := hgap x.val (by simpa only [zero_add] using hxx)
   simpa only [zero_add] using hgg
 have hbound:∀ t:ℝ, 1 ≤ t → ∀ u ∈ S, ∀ x:X,
     ‖F t u x‖ ≤ 1 * Real.exp (-c * t ^ p * ‖(x.val:E)‖ ^ 2) := by
   intro t ht u hu x
   have ht0:0 < t := lt_of_lt_of_le zero_lt_one ht
   change ‖latticeGaussian Real.pi _‖ ≤ _
   rw [norm_latticeGaussian, scale_shape_radial K I t ht0 u, norm_smul,
     Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _), mul_pow, one_mul]
   have hpow:(t ^ (1 / (Module.finrank ℚ K:ℝ))) ^ 2 = t ^ p := by
     rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ht0.le]
     congr 1
     dsimp [p]
     ring
   rw [hpow]
   apply Real.exp_le_exp.mpr
   have hh := hb _ ⟨u, hu, rfl⟩ (x.val:E)
   have hh2:d ^ 2 * ‖(x.val:E)‖ ^ 2 ≤
       ‖traceRadialScale K (mixedThetaShape K I 1 u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val:E)‖ ^ 2 := by
     simpa only [mul_pow] using (sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg _)) (norm_nonneg _)).mpr hh
   have hmm := mul_le_mul_of_nonneg_left hh2 (mul_nonneg Real.pi_pos.le (Real.rpow_nonneg ht0.le p))
   dsimp [c]
   nlinarith [hmm]
 obtain ⟨B, hB, hres⟩ := DedekindZetaZeroFree.thetaUniformGaussianTail
   (fun x:X => (x.val:E)) S F 1 c p η one_pos hc hp hη hg hs hbound
 refine ⟨B, c * η ^ 2 / 2, hB, div_pos (mul_pos hc (sq_pos_of_pos hη)) (by norm_num), ?_⟩
 intro t ht u hu
 have hres' := hres t ht u hu
 have hfull:Summable (fun x:L => latticeGaussian Real.pi
     (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x:E))) := by
   let e:L ≃ shapeIdealLattice K I (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) := {
     toFun := fun x => ⟨traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x, by
       change (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) ∈ traceIdealLattice K I
       rw [ContinuousLinearEquiv.symm_apply_apply]
       exact x.prop⟩
     invFun := fun x => ⟨(traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v))).symm x, x.prop⟩
     left_inv := fun x => by ext; simp
     right_inv := fun x => by ext; simp }
   exact e.summable_iff.mpr (summable_latticeGaussian _ Real.pi_pos)
 have heq:mixedRadialTheta K I t u - 1 = ∑' x:X, F t u x := by
   rw [mixedRadialTheta, theta_tsum_fixed]
   have hh := hfull.tsum_subtype_add_tsum_subtype_compl ({0}:Set L)
   have hsingle:(∑' x:↥({0}:Set L), latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val:E))) = latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0:L)) :=
     tsum_singleton (0:L) (fun x:L => latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x:E)))
   rw [hsingle] at hh
   have hz:latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (0:L)) = 1 := by
     simp [latticeGaussian]
   rw [hz] at hh
   have he:(∑' x:↥({0}:Set L)ᶜ, latticeGaussian Real.pi (traceRadialScale K (mixedThetaShape K I t u) (fun v => ne_of_gt (expMapBasis_pos _ v)) (x.val:E))) = ∑' x:X, F t u x := by
     rfl
   rw [he] at hh
   exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hh.symm)
 rw [heq]
 exact hres'.2

theorem mixedRadialTheta_hasSumUniformlyOn
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (a b':ℝ) (ha:0 < a) (_hab:a ≤ b')
   (S:Set (Angular K)) (hS:IsCompact S) :
   HasSumUniformlyOn
     (fun (x:↥(traceIdealLattice K I)) (p:ℝ × Angular K) ↦
       latticeGaussian Real.pi
         (traceRadialScale K (mixedThetaShape K I p.1 p.2)
           (fun v ↦ ne_of_gt (expMapBasis_pos _ v))
           (x:NumberField.mixedEmbedding.euclidean.mixedSpace K)))
     (fun p:ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
     (Set.Icc a b' ×ˢ S) := by
 let C := Set.Icc a b' ×ˢ S
 have hC:IsCompact C := isCompact_Icc.prod hS
 have hsub:C ⊆ Set.Ioi (0:ℝ) ×ˢ Set.univ := fun p hp => ⟨lt_of_lt_of_le ha hp.1.1, Set.mem_univ _⟩
 have hc := (continuousOn_shape K I).mono hsub
 let T := (fun p:ℝ × Angular K => mixedThetaShape K I p.1 p.2) '' C
 have hT:IsCompact T := hC.image_of_continuousOn hc
 have hn:∀ q ∈ T, ∀ v, q v ≠ 0 := by
   intro q hq v
   obtain ⟨p, hp, rfl⟩ := hq
   exact ne_of_gt (expMapBasis_pos _ _)
 obtain ⟨d, hd, hb⟩ := uniform_lower_scale K T hT hn
 have hs := (summable_latticeGaussian (traceIdealLattice K I) (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm
 have heq:(fun p:ℝ × Angular K => mixedRadialTheta K I p.1 p.2) =
   (fun p => ∑' x:traceIdealLattice K I, latticeGaussian Real.pi
     (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x)) := by
   funext p
   exact theta_tsum_fixed K I _ _
 rw [heq]
 apply HasSumUniformlyOn.of_norm_le_summable hs
 intro x p hp
 rw [norm_latticeGaussian, norm_latticeGaussian]
 apply Real.exp_le_exp.mpr
 have hb' := hb _ ⟨p, hp, rfl⟩ x
 have hsquare:d ^ 2 * ‖(x:NumberField.mixedEmbedding.euclidean.mixedSpace K)‖ ^ 2 ≤
   ‖traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x‖ ^ 2 := by
   have hh := sq_le_sq₀ (mul_nonneg hd.le (norm_nonneg (x:NumberField.mixedEmbedding.euclidean.mixedSpace K))) (norm_nonneg (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
   simpa only [mul_pow] using hh.mpr hb'
 nlinarith [Real.pi_pos]

private theorem continuousOn_summand (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (x:traceIdealLattice K I):ContinuousOn
     (fun p:ℝ × Angular K => latticeGaussian Real.pi
       (traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x))
     (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
 have heq:(fun p:ℝ × Angular K => traceRadialScale K (mixedThetaShape K I p.1 p.2) (fun v => ne_of_gt (expMapBasis_pos _ v)) x) =
   (fun p => (traceToMixed K).symm (NumberField.mixedEmbedding.mixedSpaceOfRealSpace (mixedThetaShape K I p.1 p.2) * traceToMixed K x)) := by
   funext p
   apply (traceToMixed K).injective
   simp [traceToMixed_traceRadialScale]
 have hgauss:Continuous (latticeGaussian Real.pi (E := NumberField.mixedEmbedding.euclidean.mixedSpace K)) := by
   unfold latticeGaussian
   fun_prop
 apply hgauss.comp_continuousOn
 rw [heq]
 apply (traceToMixed K).symm.continuous.comp_continuousOn
 apply ContinuousOn.mul _ continuousOn_const
 exact NumberField.mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp_continuousOn (continuousOn_shape K I)

theorem continuousOn_mixedRadialTheta
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   ContinuousOn (fun p:ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2)
     (Set.Ioi (0:ℝ) ×ˢ (Set.univ:Set (Angular K))) := by
 intro p hp
 have hpp:0 < p.1 := hp.1
 let a := p.1 / 2
 let b := p.1 + 1
 let S := Metric.closedBall p.2 1
 have ha:0 < a := half_pos hp.1
 have hab:a ≤ b := by dsimp [a, b]; linarith [hpp]
 have hc:ContinuousOn (fun p:ℝ × Angular K => mixedRadialTheta K I p.1 p.2) (Set.Icc a b ×ˢ S) := by
   apply (mixedRadialTheta_hasSumUniformlyOn K I a b ha hab S (isCompact_closedBall _ _)).tendstoUniformlyOn.continuousOn
   apply Filter.Eventually.frequently
   apply Filter.Eventually.of_forall
   intro n
   apply continuousOn_finsetSum
   intro x hx
   apply (continuousOn_summand K I x).mono
   intro q hq
   exact ⟨lt_of_lt_of_le ha hq.1.1, Set.mem_univ _⟩
 apply (hc.continuousAt ?_).continuousWithinAt
 rw [show p = (p.1, p.2) from rfl, nhds_prod_eq]
 exact Filter.Eventually.prod_mk (Icc_mem_nhds (by dsimp [a]; linarith [hpp]) (by dsimp [b]; linarith)) (Metric.closedBall_mem_nhds _ (by norm_num:(0:ℝ) < 1))

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical MeasureTheory NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

def angularBox:Set (Angular K) :=
 Set.univ.pi (fun _ ↦ Set.Icc (0:ℝ) 1)

private theorem compact_angularBox:IsCompact (angularBox K) :=
 isCompact_univ_pi (fun _ ↦ isCompact_Icc)

private theorem cube_subset_box:angularCube K ⊆ angularBox K := by
 intro u hu i hi
 exact ⟨(hu i hi).1, (hu i hi).2.le⟩

private theorem measurable_cube:MeasurableSet (angularCube K) :=
 MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

private theorem volume_cube:volume (angularCube K) = 1 := by
 simp [angularCube, Real.volume_pi_Ico]

private theorem continuous_slice (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (ht:0 < t):Continuous (mixedRadialTheta K I t) := by
 change Continuous ((fun p:ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
   (fun u:Angular K ↦ (t, u)))
 exact (continuousOn_mixedRadialTheta K I).comp_continuous
   (show Continuous (fun u:Angular K ↦ (t, u)) from
     continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

theorem integrableOn_mixedRadialTheta
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) :
   IntegrableOn (fun u ↦ mixedRadialTheta K I t u) (angularCube K) := by
 exact ((continuous_slice K I t ht).continuousOn.integrableOn_compact
   (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integrableOn_mixedRadialTheta_neg
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) :
   IntegrableOn (fun u ↦ mixedRadialTheta K I t (-u)) (angularCube K) := by
 exact (((continuous_slice K I t ht).comp continuous_neg).continuousOn.integrableOn_compact
   (compact_angularBox K)).mono_set (cube_subset_box K)

theorem integral_one_angularCube :
   (∫ _u in angularCube K, (1:ℂ)) = 1 := by
 simp [volume_cube K, Measure.real]

theorem mixedAngularAverage_sub_one
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) :
   mixedAngularAverage K I t - 1 =
     ∫ u in angularCube K, (mixedRadialTheta K I t u - 1) := by
 rw [integral_sub (integrableOn_mixedRadialTheta K I t ht)
   (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
 rfl

theorem mixedNegAngularAverage_sub_one
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) :
   mixedNegAngularAverage K I t - 1 =
     ∫ u in angularCube K, (mixedRadialTheta K I t (-u) - 1) := by
 rw [integral_sub (integrableOn_mixedRadialTheta_neg K I t ht)
   (integrableOn_const (by simp [volume_cube K])), integral_one_angularCube]
 rfl

theorem continuousOn_average
   (f:ℝ × Angular K → ℂ)
   (hf:ContinuousOn f (Set.Ioi (0:ℝ) ×ˢ Set.univ)) :
   ContinuousOn (fun t ↦ ∫ u in angularCube K, f (t, u)) (Set.Ioi (0:ℝ)) := by
 intro t ht
 change 0 < t at ht
 have hslice:∀ x:ℝ, 0 < x → Continuous (fun u:Angular K ↦ f (x, u)) := by
   intro x hx
   change Continuous (f ∘ (fun u:Angular K ↦ (x, u)))
   exact hf.comp_continuous (continuous_const.prodMk continuous_id)
     (fun _ ↦ ⟨hx, Set.mem_univ _⟩)
 have hcp := (isCompact_Icc:IsCompact (Set.Icc (t / 2) (t + 1))).prod
   (compact_angularBox K)
 have hsub:Set.Icc (t / 2) (t + 1) ×ˢ angularBox K ⊆ Set.Ioi (0:ℝ) ×ˢ Set.univ := by
   intro p hp
   exact ⟨lt_of_lt_of_le (by linarith) hp.1.1, Set.mem_univ _⟩
 obtain ⟨M, hM⟩ := hcp.bddAbove_image (hf.mono hsub).norm
 have hnb:Set.Ioo (t / 2) (t + 1) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
 have hc:ContinuousAt (fun x ↦ ∫ u in angularCube K, f (x, u)) t := by
   apply continuousAt_of_dominated (bound := fun _ ↦ M)
   · filter_upwards [hnb] with x hx
     exact (hslice x (by have := hx.1; linarith)).aestronglyMeasurable
   · filter_upwards [hnb] with x hx
     filter_upwards [ae_restrict_mem (measurable_cube K)] with u hu
     exact hM (Set.mem_image_of_mem _ ⟨⟨hx.1.le, hx.2.le⟩, cube_subset_box K hu⟩)
   · exact integrableOn_const (by simp [volume_cube K])
   · filter_upwards with u
     have hrad:ContinuousOn (fun x ↦ f (x, u)) (Set.Ioi (0:ℝ)) := by
       change ContinuousOn (f ∘ (fun x:ℝ ↦ (x, u))) _
       exact hf.comp (continuous_id.prodMk continuous_const).continuousOn
         (fun x hx ↦ ⟨hx, Set.mem_univ _⟩)
     exact hrad.continuousAt (isOpen_Ioi.mem_nhds ht)
 exact hc.continuousWithinAt

theorem locallyIntegrableOn_mixedAngularAverage
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   LocallyIntegrableOn (mixedAngularAverage K I) (Set.Ioi (0:ℝ)) := by
 exact (continuousOn_average K _ (continuousOn_mixedRadialTheta K I)).locallyIntegrableOn
   measurableSet_Ioi

theorem locallyIntegrableOn_mixedNegAngularAverage
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   LocallyIntegrableOn (mixedNegAngularAverage K I) (Set.Ioi (0:ℝ)) := by
 have hf:ContinuousOn (fun p:ℝ × Angular K ↦ mixedRadialTheta K I p.1 (-p.2))
     (Set.Ioi (0:ℝ) ×ˢ Set.univ) := by
   change ContinuousOn ((fun p:ℝ × Angular K ↦ mixedRadialTheta K I p.1 p.2) ∘
     (fun p:ℝ × Angular K ↦ (p.1, -p.2))) _
   exact (continuousOn_mixedRadialTheta K I).comp
     (continuous_fst.prodMk continuous_snd.neg).continuousOn (fun p hp ↦ ⟨hp.1, trivial⟩)
 exact (continuousOn_average K _ hf).locallyIntegrableOn measurableSet_Ioi

private theorem exp_rpow_isBigO (b p r:ℝ) (hb:0 < b) (hp:0 < p) :
   Asymptotics.IsBigO Filter.atTop (fun t:ℝ ↦ Real.exp (-b * t ^ p))
     (fun t:ℝ ↦ t ^ r) := by
 have h := ((isLittleO_exp_neg_mul_rpow_atTop hb (r / p)).comp_tendsto
   (tendsto_rpow_atTop hp)).isBigO
 apply h.congr' (Filter.Eventually.of_forall (fun _ ↦ rfl))
 filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht
 change (t ^ p) ^ (r / p) = t ^ r
 rw [← Real.rpow_mul ht, mul_div_cancel₀ r hp.ne']

private theorem integral_centered_isBigO
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (q:Angular K → Angular K)
   (hq:Continuous q) (r:ℝ) :
   Asymptotics.IsBigO Filter.atTop
     (fun t:ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
     (fun t:ℝ ↦ t ^ r) := by
 obtain ⟨B, b, hB, hb, htail⟩ := mixedRadialTheta_uniform_exponential_tail K I
   (q '' angularBox K) ((compact_angularBox K).image hq)
 have hbound:Asymptotics.IsBigO Filter.atTop
     (fun t:ℝ ↦ ∫ u in angularCube K, (mixedRadialTheta K I t (q u) - 1))
     (fun t:ℝ ↦ Real.exp (-b * t ^ (2 / (Module.finrank ℚ K:ℝ)))) := by
   apply Asymptotics.IsBigO.of_bound B
   filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with t ht
   have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (by simp [volume_cube K])
     (fun u hu ↦ htail t ht (q u) (Set.mem_image_of_mem q (cube_subset_box K hu)))
   simpa [Measure.real, volume_cube K, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using h
 exact hbound.trans (exp_rpow_isBigO b _ r hb
   (div_pos (by norm_num) (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K)))))

theorem mixedAngularAverage_isBigO_rpow
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (r:ℝ) :
   Asymptotics.IsBigO Filter.atTop
     (fun t:ℝ ↦ mixedAngularAverage K I t - 1)
     (fun t:ℝ ↦ t ^ r) := by
 apply (integral_centered_isBigO K I id continuous_id r).congr'
   _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
 filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
 exact (mixedAngularAverage_sub_one K I t ht).symm

theorem mixedNegAngularAverage_isBigO_rpow
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (r:ℝ) :
   Asymptotics.IsBigO Filter.atTop
     (fun t:ℝ ↦ mixedNegAngularAverage K I t - 1)
     (fun t:ℝ ↦ t ^ r) := by
 apply (integral_centered_isBigO K I (fun u ↦ -u) continuous_neg r).congr'
   _ (Filter.Eventually.of_forall (fun _ ↦ rfl))
 filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with t ht
 exact (mixedNegAngularAverage_sub_one K I t ht).symm

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

namespace DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def zetaGammaFactor (K:Type) [Field K] [NumberField K] (s:ℂ):ℂ :=
 (((|NumberField.discr K|:ℤ):ℂ) ^ (s / 2)) *
   Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
   Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K

end

end DedekindZetaZeroFree.AbelianQuotient

end

section

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

theorem tsum_sigma_of_summable {β E:Type*} [AddCommMonoid E] [TopologicalSpace E]
   [ContinuousAdd E] [T3Space E]
   {γ:β → Type*} (w:(Σ b, γ b) → E)
   (hfiber:∀ b, Summable (fun x:γ b ↦ w ⟨b, x⟩))
   (hw:Summable w) :
   (∑' x, w x) = ∑' b, ∑' x, w ⟨b, x⟩ :=
 Summable.tsum_sigma' hfiber hw

theorem hasSum_inversePower_eq_lSeries_fiberCard
   {α:Type*} (ν:α → ℕ) [∀ n, Finite {a:α // ν a = n}]
   (hν:∀ a, ν a ≠ 0) {s:ℂ}
   (hsum:Summable (fun a ↦ ((ν a:ℂ) ^ (-s)))) :
   HasSum (fun a ↦ ((ν a:ℂ) ^ (-s)))
     (LSeries (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s) := by
 let e := Equiv.sigmaFiberEquiv ν
 apply e.hasSum_iff.mp
 have hsigma :
     Summable (fun x:Σ n, {a:α // ν a = n} ↦
       ((ν x.2.1:ℂ) ^ (-s))) :=
   hsum.comp_injective e.injective
 have hfiber (n:ℕ) :
     Summable (fun a:{a:α // ν a = n} ↦
       ((ν a.1:ℂ) ^ (-s))) :=
   Summable.of_finite
 have hfiberSum (n:ℕ) :
     (∑' a:{a:α // ν a = n}, ((ν a.1:ℂ) ^ (-s))) =
       LSeries.term
         (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s n := by
   by_cases hn:n = 0
   · subst n
     have:IsEmpty {a:α // ν a = 0} :=
       ⟨fun a ↦ (hν a.1) a.2⟩
     simp
   · let:Fintype {a:α // ν a = n} := Fintype.ofFinite _
     rw [tsum_fintype, LSeries.term_of_ne_zero hn]
     simp_rw [show ∀ a:{a:α // ν a = n}, ν a.1 = n from fun a ↦ a.2]
     rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
       Finset.card_univ, Complex.cpow_neg, div_eq_mul_inv]
 have heq :
     (∑' x:Σ n, {a:α // ν a = n},
       ((ν x.2.1:ℂ) ^ (-s))) =
       LSeries (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s := by
   calc
     _ = ∑' n, ∑' a:{a:α // ν a = n},
         ((ν a.1:ℂ) ^ (-s)) :=
       tsum_sigma_of_summable
         (fun x:Σ n, {a:α // ν a = n} ↦
           ((ν x.2.1:ℂ) ^ (-s))) hfiber hsigma
     _ = ∑' n, LSeries.term
         (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s n := by simp_all
     _ = LSeries (fun n ↦
         (Nat.card {a:α // ν a = n}:ℂ)) s := rfl
 exact heq ▸ hsigma.hasSum

theorem summable_inversePower_of_lSeriesSummable_fiberCard
   {α:Type*} (ν:α → ℕ) [∀ n, Finite {a:α // ν a = n}]
   (hν:∀ a, ν a ≠ 0) {s:ℂ}
   (hsum :
     LSeriesSummable
       (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s) :
   Summable (fun a ↦ ((ν a:ℂ) ^ (-s))) := by
 rw [← summable_norm_iff]
 let e := Equiv.sigmaFiberEquiv ν
 apply e.summable_iff.mp
 change Summable (fun x:Σ n, {a:α // ν a = n} ↦
   ‖((ν x.2.1:ℂ) ^ (-s))‖)
 apply (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr
 constructor
 · intro n
   exact Summable.of_finite
 · have houter :
       (fun n ↦
         ∑' a:{a:α // ν a = n},
           ‖((ν a.1:ℂ) ^ (-s))‖) =
       (fun n ↦
         ‖LSeries.term
           (fun n ↦ (Nat.card {a:α // ν a = n}:ℂ)) s n‖) := by
     funext n
     by_cases hn:n = 0
     · subst n
       have:IsEmpty {a:α // ν a = 0} :=
         ⟨fun a ↦ (hν a.1) a.2⟩
       simp
     · let:Fintype {a:α // ν a = n} := Fintype.ofFinite _
       rw [tsum_fintype, LSeries.term_of_ne_zero hn]
       simp_rw [show ∀ a:{a:α // ν a = n}, ν a.1 = n from
         fun a ↦ a.2]
       rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
         Finset.card_univ, norm_div, Complex.norm_natCast,
         Complex.cpow_neg, norm_inv, div_eq_mul_inv]
   rw [houter]
   exact hsum.norm

end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

noncomputable def idealNormCount (n:ℕ):ℕ :=
 Nat.card {I:Ideal (𝓞 K) // absNorm I = n}

lemma dedekindZeta_eq_LSeries_idealNormCount (s:ℂ) :
   NumberField.dedekindZeta K s = LSeries (fun n ↦ (idealNormCount K n:ℂ)) s :=
 rfl

end DedekindZetaZeroFree.Odlyzko

end

section

noncomputable section

open Filter Ideal Set Topology

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

theorem tendsto_sum_idealNormCount_div :
   Tendsto
     (fun n:ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (idealNormCount K k:ℝ)) / n)
     atTop (𝓝 (NumberField.dedekindZeta_residue K)) := by
 rw [NumberField.dedekindZeta_residue_def]
 refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp
   tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
 simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
 congr 1
 norm_cast
 simp only [idealNormCount]
 rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
   show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
   show 1 = Nat.card {I:Ideal (𝓞 K) // absNorm I = 0} by
     simp [Ideal.absNorm_eq_zero_iff],
   Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
   ← Finset.card_preimage_eq_sum_card_image_eq
     (fun k _ ↦ Ideal.finite_setOfPred_absNorm_eq k)]
 simp [Set.coe_eq_subtype]

theorem lSeriesSummable_idealNormCount {s:ℂ} (hs:1 < s.re) :
   LSeriesSummable (fun n ↦ (idealNormCount K n:ℂ)) s := by
 refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_
   (fun n ↦ by positivity) zero_le_one hs
 exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
   (by simpa using tendsto_sum_idealNormCount_div K)

end DedekindZetaZeroFree.Odlyzko

end

end

section

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

noncomputable def inverseNormPower (q:ℕ) (s:ℂ):ℂ :=
 (q:ℂ) ^ (-s)

lemma norm_inverseNormPower (q:ℕ) (hq:0 < q) (s:ℂ) :
   ‖inverseNormPower q s‖ = (q:ℝ) ^ (-s.re) := by
 simp [inverseNormPower, Complex.norm_natCast_cpow_of_pos hq]

end DedekindZetaZeroFree.Odlyzko

end

section

noncomputable section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

theorem summable_ideal_absNorm_rpow {σ:ℝ} (hσ:1 < σ) :
   Summable (fun I:Ideal (𝓞 K) ↦ (absNorm I:ℝ) ^ (-σ)) := by
 let e := Equiv.sigmaFiberEquiv (absNorm:Ideal (𝓞 K) → ℕ)
 rw [← e.summable_iff]
 apply (summable_sigma_of_nonneg (fun x ↦
   Real.rpow_nonneg (Nat.cast_nonneg (absNorm (e x))) _)).2
 constructor
 · intro n
   let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
     (Ideal.finite_setOfPred_absNorm_eq n).fintype
   exact Summable.of_finite
 · have hseries :=
     (lSeriesSummable_idealNormCount K (s := (σ:ℂ)) (by simpa using hσ)).norm
   convert hseries using 1
   ext n
   simp only [e, Equiv.sigmaFiberEquiv_apply, LSeries.norm_term_eq]
   split_ifs with hn
   · subst n
     have hzero :
         (fun y:{I:Ideal (𝓞 K) // absNorm I = 0} ↦
           (absNorm (y:Ideal (𝓞 K)):ℝ) ^ (-σ)) = 0 := by
       funext y
       rw [y.2]
       simp [ne_of_gt (zero_lt_one.trans hσ)]
     rw [hzero]
     change (∑' _:{I:Ideal (𝓞 K) // absNorm I = 0}, (0:ℝ)) = 0
     simp
   · have hconst :
         (fun y:{I:Ideal (𝓞 K) // absNorm I = n} ↦
           (absNorm (y:Ideal (𝓞 K)):ℝ) ^ (-σ)) =
           fun _ ↦ (n:ℝ) ^ (-σ) := by grind
     rw [hconst, tsum_const]
     simp only [idealNormCount, nsmul_eq_mul, norm_natCast]
     rw [Real.rpow_neg (Nat.cast_nonneg n)]
     simp [div_eq_mul_inv]

end DedekindZetaZeroFree.Odlyzko

end

end

section

noncomputable section

section

open Complex Nat

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

noncomputable def dedekindZetaSummand (s:ℂ) (n:ℕ):ℂ :=
 LSeries.term (fun m ↦ (idealNormCount K m:ℂ)) s n


end DedekindZetaZeroFree.Odlyzko

end

section

open Ideal IsDedekindDomain

open NumberField

namespace DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

noncomputable def idealInverseNormPower (s:ℂ) (I:Ideal (𝓞 K)):ℂ :=
 if I = 0 then 0 else ((absNorm I:ℂ) ^ (-s))

lemma idealInverseNormPower_of_ne_zero (s:ℂ) {I:Ideal (𝓞 K)}
   (hI:I ≠ 0) :
   idealInverseNormPower K s I = ((absNorm I:ℂ) ^ (-s)) := by
 unfold idealInverseNormPower
 simp_all

theorem summable_norm_idealInverseNormPower {s:ℂ} (hs:1 < s.re) :
   Summable (fun I:Ideal (𝓞 K) ↦ ‖idealInverseNormPower K s I‖) := by
 apply (summable_ideal_absNorm_rpow K hs).congr
 intro I
 by_cases hI:I = 0
 · subst I
   simp [idealInverseNormPower, ne_of_gt (zero_lt_one.trans hs)]
 · rw [idealInverseNormPower_of_ne_zero K s hI,
     show ((absNorm I:ℂ) ^ (-s)) =
       inverseNormPower (absNorm I) s by rfl,
     norm_inverseNormPower]
   exact Nat.pos_of_ne_zero (by
     simpa [Ideal.absNorm_eq_zero_iff] using hI)

theorem summable_idealInverseNormPower {s:ℂ} (hs:1 < s.re) :
   Summable (idealInverseNormPower K s) :=
 (summable_norm_idealInverseNormPower K hs).of_norm

end DedekindZetaZeroFree.Odlyzko

end

end

end

section

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.Units Submodule
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open mixedEmbedding fundamentalCone
open DedekindZetaZeroFree.Odlyzko

variable (K:Type*) [Field K] [NumberField K]

abbrev idealSetIntNorm (J:(Ideal (𝓞 K))⁰) (a:idealSet K J):ℕ :=
 DedekindZetaZeroFree.Theta.idealSetIntNorm K J a

def principalIdealNormCount (J:(Ideal (𝓞 K))⁰) (n:ℕ):ℕ :=
 Nat.card {I:(Ideal (𝓞 K))⁰ //
   (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
     absNorm (I:Ideal (𝓞 K)) = n}

def fundamentalConeNormCount (J:(Ideal (𝓞 K))⁰) (n:ℕ):ℕ :=
 Nat.card {a:idealSet K J //
   mixedEmbedding.norm (a:mixedSpace K) = n}

theorem idealSetIntNorm_eq_norm
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   ((idealSetIntNorm K J a:ℝ)) = mixedEmbedding.norm (a:mixedSpace K) :=
 intNorm_idealSetEquiv_apply a

noncomputable def idealSetIntNormFiberEquiv
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   {a:idealSet K J // idealSetIntNorm K J a = n} ≃
     {a:idealSet K J //
       mixedEmbedding.norm (a:mixedSpace K) = n} :=
 Equiv.subtypeEquivRight fun a ↦ by
   rw [← idealSetIntNorm_eq_norm K J a]
   exact_mod_cast Iff.rfl

private theorem finite_idealSetIntNorm_fiber
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   Finite {a:idealSet K J // idealSetIntNorm K J a = n} := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} →
       {I:Ideal (𝓞 K) // absNorm I = n} :=
   fun I ↦ ⟨I.1.1, I.2.2.2⟩
 have hf:Function.Injective f := fun I I' h ↦ by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   ((idealSetEquivNorm K J n).symm.trans
     (idealSetIntNormFiberEquiv K J n).symm)

theorem fundamentalConeNormCount_eq_natCard_idealSetIntNorm
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   fundamentalConeNormCount K J n =
     Nat.card {a:idealSet K J // idealSetIntNorm K J a = n} := by
 rw [fundamentalConeNormCount]
 exact (Nat.card_congr (idealSetIntNormFiberEquiv K J n)).symm

theorem idealSetIntNorm_ne_zero
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J) :
   idealSetIntNorm K J a ≠ 0 := by
 have hpos := fundamentalCone.norm_pos_of_mem a.prop.1
 rw [← idealSetIntNorm_eq_norm K J a] at hpos
 intro h
 rw [h] at hpos
 exact absurd hpos (by norm_num)

theorem fundamentalConeNormCount_eq_torsion_mul
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   fundamentalConeNormCount K J n =
     principalIdealNormCount K J n * torsionOrder K := by
 rw [fundamentalConeNormCount, principalIdealNormCount, torsionOrder,
   ← Nat.card_prod]
 exact Nat.card_congr (idealSetEquivNorm K J n)

theorem principalIdealNormCount_le_idealNormCount
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   principalIdealNormCount K J n ≤ idealNormCount K n := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 rw [principalIdealNormCount, idealNormCount]
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} →
       {I:Ideal (𝓞 K) // absNorm I = n} :=
   fun I ↦ ⟨I.1.1, I.2.2.2⟩
 exact Nat.card_le_card_of_injective f fun I I' h ↦ by
   grind

def principalIdealZeta (J:(Ideal (𝓞 K))⁰) (s:ℂ):ℂ :=
 LSeries (fun n ↦ (principalIdealNormCount K J n:ℂ)) s

def fundamentalConeZeta (J:(Ideal (𝓞 K))⁰) (s:ℂ):ℂ :=
 LSeries (fun n ↦ (fundamentalConeNormCount K J n:ℂ)) s

theorem lSeriesSummable_principalIdealNormCount
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   LSeriesSummable (fun n ↦ (principalIdealNormCount K J n:ℂ)) s := by
 rw [LSeriesSummable]
 refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
 intro n
 rcases n.eq_zero_or_pos with rfl | hn
 · simp
 simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
   Complex.norm_natCast]
 exact div_le_div_of_nonneg_right
   (by exact_mod_cast principalIdealNormCount_le_idealNormCount K J n)
   (norm_nonneg _)

theorem lSeriesSummable_fundamentalConeNormCount
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   LSeriesSummable (fun n ↦ (fundamentalConeNormCount K J n:ℂ)) s := by
 have hcoeff :
     (fun n ↦ (fundamentalConeNormCount K J n:ℂ)) =
       (torsionOrder K:ℂ) •
         (fun n ↦ (principalIdealNormCount K J n:ℂ)) := by
   funext n
   rw [fundamentalConeNormCount_eq_torsion_mul]
   simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
 rw [hcoeff]
 exact (lSeriesSummable_principalIdealNormCount K J hs).smul _

theorem summable_idealSet_inverseNormPower
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   Summable (fun a:idealSet K J ↦
     ((idealSetIntNorm K J a:ℂ) ^ (-s))) := by
 let (n:ℕ) :
     Finite {a:idealSet K J // idealSetIntNorm K J a = n} :=
   finite_idealSetIntNorm_fiber K J n
 apply summable_inversePower_of_lSeriesSummable_fiberCard
   (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
 convert lSeriesSummable_fundamentalConeNormCount K J hs using 1
 funext n
 rw [fundamentalConeNormCount_eq_natCard_idealSetIntNorm]

theorem hasSum_idealSet_inverseNormPower
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   HasSum (fun a:idealSet K J ↦
     ((idealSetIntNorm K J a:ℂ) ^ (-s)))
     (fundamentalConeZeta K J s) := by
 let (n:ℕ) :
     Finite {a:idealSet K J // idealSetIntNorm K J a = n} :=
   finite_idealSetIntNorm_fiber K J n
 have h := hasSum_inversePower_eq_lSeries_fiberCard
   (idealSetIntNorm K J) (idealSetIntNorm_ne_zero K J)
   (summable_idealSet_inverseNormPower K J hs)
 simpa only [fundamentalConeZeta,
   ← fundamentalConeNormCount_eq_natCard_idealSetIntNorm] using h

theorem fundamentalConeZeta_eq_torsion_mul_principalIdealZeta
   (J:(Ideal (𝓞 K))⁰) (s:ℂ) :
   fundamentalConeZeta K J s =
     (torsionOrder K:ℂ) * principalIdealZeta K J s := by
 have hcoeff :
     (fun n ↦ (fundamentalConeNormCount K J n:ℂ)) =
       (torsionOrder K:ℂ) •
         (fun n ↦ (principalIdealNormCount K J n:ℂ)) := by
   funext n
   rw [fundamentalConeNormCount_eq_torsion_mul]
   simp [Pi.smul_apply, Nat.cast_mul, mul_comm]
 rw [fundamentalConeZeta, hcoeff, LSeries_smul, principalIdealZeta]

open Classical in

def classIdealNormCount (C:ClassGroup (𝓞 K)) (n:ℕ):ℕ :=
 Nat.card {I:(Ideal (𝓞 K))⁰ //
   ClassGroup.mk0 I = C ∧ absNorm (I:Ideal (𝓞 K)) = n}

open Classical in

def partialDedekindZeta (C:ClassGroup (𝓞 K)) (s:ℂ):ℂ :=
 LSeries (fun n ↦ (classIdealNormCount K C n:ℂ)) s

open Classical in
noncomputable def idealNormFiberEquivNonzero
   {n:ℕ} (hn:n ≠ 0) :
   {I:Ideal (𝓞 K) // absNorm I = n} ≃
     {I:(Ideal (𝓞 K))⁰ // absNorm (I:Ideal (𝓞 K)) = n} where
 toFun I :=
   ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr fun hI ↦
     hn <| I.2.symm.trans (Ideal.absNorm_eq_zero_iff.mpr hI)⟩, I.2⟩
 invFun I := ⟨I.1.1, I.2⟩
 left_inv I := by simp
 right_inv I := by
   simp

open Classical in

theorem sum_classIdealNormCount {n:ℕ} (hn:n ≠ 0) :
   ∑ C:ClassGroup (𝓞 K), classIdealNormCount K C n =
     idealNormCount K n := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let:Fintype {I:(Ideal (𝓞 K))⁰ //
     absNorm (I:Ideal (𝓞 K)) = n} :=
   Fintype.ofEquiv _ (idealNormFiberEquivNonzero K hn)
 let e := fun C:ClassGroup (𝓞 K) ↦
   (Equiv.subtypeSubtypeEquivSubtypeInter
     (fun I:(Ideal (𝓞 K))⁰ ↦ absNorm (I:Ideal (𝓞 K)) = n)
     (fun I ↦ ClassGroup.mk0 I = C)).trans
     (Equiv.subtypeEquivRight fun _ ↦ and_comm)
 calc
   _ = ∑ C:ClassGroup (𝓞 K),
       Nat.card {I:{I:(Ideal (𝓞 K))⁰ //
         absNorm (I:Ideal (𝓞 K)) = n} //
           ClassGroup.mk0 I.1 = C} := by
     apply Finset.sum_congr rfl
     intro C _
     exact (Nat.card_congr (e C)).symm
   _ = Nat.card
       (Σ C:ClassGroup (𝓞 K),
         {I:{I:(Ideal (𝓞 K))⁰ //
           absNorm (I:Ideal (𝓞 K)) = n} //
             ClassGroup.mk0 I.1 = C}) := Nat.card_sigma.symm
   _ = Nat.card {I:(Ideal (𝓞 K))⁰ //
       absNorm (I:Ideal (𝓞 K)) = n} :=
     Nat.card_congr
       (Equiv.sigmaFiberEquiv
         (fun I:{I:(Ideal (𝓞 K))⁰ //
           absNorm (I:Ideal (𝓞 K)) = n} ↦ ClassGroup.mk0 I.1))
   _ = idealNormCount K n := by
     rw [idealNormCount]
     exact Nat.card_congr (idealNormFiberEquivNonzero K hn).symm

open Classical in

theorem classIdealNormCount_le_idealNormCount
   (C:ClassGroup (𝓞 K)) (n:ℕ) :
   classIdealNormCount K C n ≤ idealNormCount K n := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 rw [classIdealNormCount, idealNormCount]
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I = C ∧ absNorm (I:Ideal (𝓞 K)) = n} →
       {I:Ideal (𝓞 K) // absNorm I = n} :=
   fun I ↦ ⟨I.1.1, I.2.2⟩
 exact Nat.card_le_card_of_injective f fun I I' h ↦ by
   grind

open Classical in

theorem lSeriesSummable_classIdealNormCount
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   LSeriesSummable (fun n ↦ (classIdealNormCount K C n:ℂ)) s := by
 rw [LSeriesSummable]
 refine Summable.of_norm_bounded (lSeriesSummable_idealNormCount K hs).norm ?_
 intro n
 rcases n.eq_zero_or_pos with rfl | hn
 · simp
 simp only [LSeries.term_of_ne_zero hn.ne', norm_div,
   Complex.norm_natCast]
 exact div_le_div_of_nonneg_right
   (by exact_mod_cast classIdealNormCount_le_idealNormCount K C n)
   (norm_nonneg _)

open Classical in
def classIdealNormFiberEquiv
   (C:ClassGroup (𝓞 K)) (n:ℕ) :
   {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
     absNorm (I.1:Ideal (𝓞 K)) = n} ≃
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I = C ∧ absNorm (I:Ideal (𝓞 K)) = n} :=
 Equiv.subtypeSubtypeEquivSubtypeInter
   (fun I:(Ideal (𝓞 K))⁰ ↦ ClassGroup.mk0 I = C)
   (fun I ↦ absNorm (I:Ideal (𝓞 K)) = n)

noncomputable instance finite_classIdealNormFiber
   (C:ClassGroup (𝓞 K)) (n:ℕ) :
   Finite
     {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
       absNorm (I.1:Ideal (𝓞 K)) = n} := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I = C ∧ absNorm (I:Ideal (𝓞 K)) = n} →
       {I:Ideal (𝓞 K) // absNorm I = n} :=
   fun I ↦ ⟨I.1.1, I.2.2⟩
 have hf:Function.Injective f := fun I I' h ↦ by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       ClassGroup.mk0 I = C ∧ absNorm (I:Ideal (𝓞 K)) = n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   (classIdealNormFiberEquiv K C n).symm

open Classical in
private theorem summable_inverseNormPower_inverseIdealClass
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   Summable
     (fun I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
       ((absNorm (I.1:Ideal (𝓞 K)):ℂ) ^ (-s))) :=
 by
   let f :
       {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} →
         Ideal (𝓞 K) :=
     fun I ↦ I.1.1
   have hf:Function.Injective f := fun I I' h ↦ by
     grind
   have hsum :=
     (summable_idealInverseNormPower K hs).comp_injective hf
   apply hsum.congr
   intro I
   change idealInverseNormPower K s (f I) =
     ((absNorm (I.1:Ideal (𝓞 K)):ℂ) ^ (-s))
   rw [idealInverseNormPower_of_ne_zero K s]
   change (I.1:Ideal (𝓞 K)) ≠ 0
   exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in

theorem hasSum_inverseIdealClass_inverseNormPower
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   HasSum
     (fun I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
       ((absNorm (I.1:Ideal (𝓞 K)):ℂ) ^ (-s)))
     (partialDedekindZeta K C s) := by
 let ν :
     {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} → ℕ :=
   fun I ↦ absNorm (I.1:Ideal (𝓞 K))
 have hν (I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C}) :
     ν I ≠ 0 :=
   absNorm_ne_zero_of_nonZeroDivisors I.1
 have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
   (summable_inverseNormPower_inverseIdealClass K C hs)
 have hcoeff :
     (fun n ↦
       (Nat.card
         {I:{I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} //
           ν I = n}:ℂ)) =
       (fun n ↦ (classIdealNormCount K C n:ℂ)) := by
   funext n
   norm_cast
   exact Nat.card_congr (classIdealNormFiberEquiv K C n)
 rw [hcoeff] at h
 exact h

open Classical in

theorem sum_partialDedekindZeta {s:ℂ} (hs:1 < s.re) :
   ∑ C:ClassGroup (𝓞 K), partialDedekindZeta K C s =
     NumberField.dedekindZeta K s := by
 simp_rw [partialDedekindZeta]
 rw [dedekindZeta_eq_LSeries_idealNormCount]
 rw [← LSeries_sum (fun C _ ↦ lSeriesSummable_classIdealNormCount K C hs)]
 apply LSeries_congr
 intro n hn
 simp only [Finset.sum_apply]
 exact_mod_cast sum_classIdealNormCount K hn

open Classical in

abbrev PrincipalIdealAbove (J:(Ideal (𝓞 K))⁰) :=
 {I:(Ideal (𝓞 K))⁰ //
   (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K))}

open Classical in

abbrev InverseIdealClass (J:(Ideal (𝓞 K))⁰) :=
 {I:(Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹}

open Classical in
noncomputable def inverseIdealClassEquivPrincipalIdealAbove
   (J:(Ideal (𝓞 K))⁰) :
   InverseIdealClass K J ≃ PrincipalIdealAbove K J := by
 let e₁ :
     InverseIdealClass K J ≃
       {I:{I:(Ideal (𝓞 K))⁰ // J ∣ I} //
         IsPrincipal (I.1:Ideal (𝓞 K))} :=
   (Equiv.dvd J).subtypeEquiv fun I ↦ by
     rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
     simp only [Equiv.dvd_apply]
     change ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ↔
       ClassGroup.mk0 (J * I) = 1
     rw [_root_.map_mul]
     constructor
     · simp_all
     · exact mul_eq_one_iff_eq_inv'.mp
 let e₂ :
     {I:{I:(Ideal (𝓞 K))⁰ // J ∣ I} //
         IsPrincipal (I.1:Ideal (𝓞 K))} ≃
       {I:(Ideal (𝓞 K))⁰ // J ∣ I ∧
         IsPrincipal (I:Ideal (𝓞 K))} :=
   Equiv.subtypeSubtypeEquivSubtypeInter
     (fun I:(Ideal (𝓞 K))⁰ ↦ J ∣ I)
     (fun I ↦ IsPrincipal (I:Ideal (𝓞 K)))
 let e₃ :
     {I:(Ideal (𝓞 K))⁰ // J ∣ I ∧
         IsPrincipal (I:Ideal (𝓞 K))} ≃
       PrincipalIdealAbove K J :=
   Equiv.subtypeEquivRight fun I ↦ by
     rw [nonZeroDivisors_dvd_iff_dvd_coe]
 exact e₁.trans (e₂.trans e₃)

open Classical in
private theorem absNorm_inverseIdealClassEquivPrincipalIdealAbove
   (J:(Ideal (𝓞 K))⁰) (I:InverseIdealClass K J) :
   absNorm (inverseIdealClassEquivPrincipalIdealAbove K J I).1.1 =
     absNorm (J:Ideal (𝓞 K)) *
       absNorm I.1.1 := by
 simp [inverseIdealClassEquivPrincipalIdealAbove, Equiv.dvd_apply,
   map_mul]

open Classical in
def principalIdealAboveNormFiberEquiv
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   {I:PrincipalIdealAbove K J //
     absNorm I.1.1 = n} ≃
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} := by
 refine (Equiv.subtypeSubtypeEquivSubtypeInter
   (fun I:(Ideal (𝓞 K))⁰ ↦
     (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)))
   (fun I ↦ absNorm (I:Ideal (𝓞 K)) = n)).trans ?_
 exact Equiv.subtypeEquivRight fun _ ↦ by
   grind

noncomputable instance finite_principalIdealAboveNormFiber
   (J:(Ideal (𝓞 K))⁰) (n:ℕ) :
   Finite {I:PrincipalIdealAbove K J //
     absNorm I.1.1 = n} := by
 let:Fintype {I:Ideal (𝓞 K) // absNorm I = n} :=
   (Ideal.finite_setOfPred_absNorm_eq n).fintype
 let f :
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} →
       {I:Ideal (𝓞 K) // absNorm I = n} :=
   fun I ↦ ⟨I.1.1, I.2.2.2⟩
 have hf:Function.Injective f := fun I I' h ↦ by
   grind
 let:Finite
     {I:(Ideal (𝓞 K))⁰ //
       (J:Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I:Ideal (𝓞 K)) ∧
         absNorm (I:Ideal (𝓞 K)) = n} :=
   Finite.of_injective f hf
 exact Finite.of_equiv _
   (principalIdealAboveNormFiberEquiv K J n).symm

open Classical in
private theorem summable_inverseNormPower_principalIdealAbove
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   Summable
     (fun I:PrincipalIdealAbove K J ↦
       ((absNorm I.1.1:ℂ) ^ (-s))) := by
 let f:PrincipalIdealAbove K J → Ideal (𝓞 K) := fun I ↦ I.1.1
 have hf:Function.Injective f := fun I I' h ↦ by
   grind
 have hsum := (summable_idealInverseNormPower K hs).comp_injective hf
 apply hsum.congr
 intro I
 change idealInverseNormPower K s (f I) =
   ((absNorm I.1.1:ℂ) ^ (-s))
 rw [idealInverseNormPower_of_ne_zero K s]
 change I.1.1 ≠ 0
 exact mem_nonZeroDivisors_iff_ne_zero.mp I.1.2

open Classical in
private theorem hasSum_principalIdealAbove_inverseNormPower
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   HasSum
     (fun I:PrincipalIdealAbove K J ↦
       ((absNorm I.1.1:ℂ) ^ (-s)))
     (principalIdealZeta K J s) := by
 let ν:PrincipalIdealAbove K J → ℕ :=
   fun I ↦ absNorm I.1.1
 have hν (I:PrincipalIdealAbove K J):ν I ≠ 0 :=
   absNorm_ne_zero_of_nonZeroDivisors I.1
 have h := hasSum_inversePower_eq_lSeries_fiberCard ν hν
   (summable_inverseNormPower_principalIdealAbove K J hs)
 have hcoeff :
     (fun n ↦
       (Nat.card {I:PrincipalIdealAbove K J // ν I = n}:ℂ)) =
       (fun n ↦ (principalIdealNormCount K J n:ℂ)) := by
   funext n
   norm_cast
   exact Nat.card_congr (principalIdealAboveNormFiberEquiv K J n)
 rw [hcoeff] at h
 exact h

open Classical in

theorem principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   principalIdealZeta K J s =
     ((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
       partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s := by
 let e := inverseIdealClassEquivPrincipalIdealAbove K J
 have hclass := hasSum_inverseIdealClass_inverseNormPower K
   (ClassGroup.mk0 J)⁻¹ hs
 have hscaled :
     HasSum
       (fun I:InverseIdealClass K J ↦
         ((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
           ((absNorm I.1.1:ℂ) ^ (-s)))
       (((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
         partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) :=
   hclass.mul_left ((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s))
 have habove :
     HasSum
       (fun I:PrincipalIdealAbove K J ↦
         ((absNorm I.1.1:ℂ) ^ (-s)))
       (((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
         partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) := by
   apply e.hasSum_iff.mp
   change HasSum
     (fun I:InverseIdealClass K J ↦
       ((absNorm (e I).1.1:ℂ) ^ (-s)))
     (((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
       partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s)
   have hfun :
       (fun I:InverseIdealClass K J ↦
         ((absNorm (e I).1.1:ℂ) ^ (-s))) =
       (fun I:InverseIdealClass K J ↦
         ((absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s)) *
           ((absNorm I.1.1:ℂ) ^ (-s))) := by
     funext I
     rw [show e I = inverseIdealClassEquivPrincipalIdealAbove K J I from rfl,
       absNorm_inverseIdealClassEquivPrincipalIdealAbove]
     rw [Nat.cast_mul]
     exact Complex.mul_cpow_ofReal_nonneg
       (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)
   simp_all
 exact (hasSum_principalIdealAbove_inverseNormPower K J hs).unique habove

open Classical in

def inverseClassIdealRepresentative
   (C:ClassGroup (𝓞 K)):(Ideal (𝓞 K))⁰ :=
 Classical.choose
   (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

@[simp] theorem mk0_inverseClassIdealRepresentative
   (C:ClassGroup (𝓞 K)) :
   ClassGroup.mk0 (inverseClassIdealRepresentative K C) = C⁻¹ :=
 Classical.choose_spec
   (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0
   (C:ClassGroup (𝓞 K)) (J:(Ideal (𝓞 K))⁰)
   (hJ:ClassGroup.mk0 J = C⁻¹) {s:ℂ} (hs:1 < s.re) :
   partialDedekindZeta K C s =
     (torsionOrder K:ℂ)⁻¹ *
       (absNorm (J:Ideal (𝓞 K)):ℂ) ^ s *
       fundamentalConeZeta K J s := by
 have hcone :=
   fundamentalConeZeta_eq_torsion_mul_principalIdealZeta K J s
 have hprincipal :=
   principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta K J hs
 have hclass:(ClassGroup.mk0 J)⁻¹ = C := by simp_all
 rw [hprincipal, hclass] at hcone
 have ht:(torsionOrder K:ℂ) ≠ 0 := by
   exact_mod_cast torsionOrder_ne_zero K
 have hnNat :
     absNorm (J:Ideal (𝓞 K)) ≠ 0 :=
   absNorm_ne_zero_of_nonZeroDivisors J
 have hn:(absNorm (J:Ideal (𝓞 K)):ℂ) ≠ 0 := by simp_all
 have hpow :
     (absNorm (J:Ideal (𝓞 K)):ℂ) ^ s *
         (absNorm (J:Ideal (𝓞 K)):ℂ) ^ (-s) = 1 := by
   rw [← Complex.cpow_add s (-s) hn]
   simp
 grind

open Classical in

theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   partialDedekindZeta K C s =
     (torsionOrder K:ℂ)⁻¹ *
       (absNorm
         (inverseClassIdealRepresentative K C:Ideal (𝓞 K)):ℂ) ^ s *
       fundamentalConeZeta K (inverseClassIdealRepresentative K C) s :=
 partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0 K C
   (inverseClassIdealRepresentative K C)
   (mk0_inverseClassIdealRepresentative K C) hs

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

namespace DedekindZetaZeroFree.AbelianQuotient

open MeasureTheory

private theorem integrable_square_gaussian {s:ℂ} (hs:0 < s.re)
   {r:ℝ} (hr:0 < r) :
   IntegrableOn (fun x:ℝ =>
     (x:ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2:ℝ):ℂ)))
     (Set.Ioi 0) := by
 have hbase:MellinConvergent (fun t:ℝ => Complex.exp (-(t:ℂ))) s := by
   rw [MellinConvergent]
   convert Complex.GammaIntegral_convergent hs using 1
   ext t
   simp [mul_comm]
 have hscaled:MellinConvergent
     (fun t:ℝ => Complex.exp (-((r * t:ℝ):ℂ))) s := by
   simpa only [Complex.ofReal_mul] using
     (MellinConvergent.comp_mul_left (f :=
       fun t:ℝ => Complex.exp (-(t:ℂ))) (s := s) hr).2 hbase
 have hsquare:MellinConvergent
     (fun t:ℝ => Complex.exp (-((r * t ^ 2:ℝ):ℂ))) (2 * s) := by
   have h := (MellinConvergent.comp_rpow
     (f := fun t:ℝ => Complex.exp (-((r * t:ℝ):ℂ)))
     (s := 2 * s) (a := 2) (by norm_num)).2
   simp_all
 simpa only [MellinConvergent, smul_eq_mul] using hsquare

private theorem integral_square_gaussian {s:ℂ} (hs:0 < s.re)
   {r:ℝ} (hr:0 < r) :
   (∫ x:ℝ in Set.Ioi 0,
     (x:ℂ) ^ (2 * s - 1) * Complex.exp (-((r * x ^ 2:ℝ):ℂ))) =
     (2:ℂ)⁻¹ * (1 / r:ℂ) ^ s * Complex.Gamma s := by
 have hsq := mellin_comp_rpow
   (f := fun t:ℝ => Complex.exp (-(r * t))) (2 * s) 2
 rw [show (2 * s) / (2:ℝ) = s by norm_num] at hsq
 have hgamma := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
 rw [mellin] at hsq
 rw [mellin] at hsq
 simp only [smul_eq_mul, Complex.real_smul] at hsq
 rw [hgamma] at hsq
 have htwo:|(2:ℝ)| = 2 := abs_of_pos (by norm_num)
 simpa only [htwo, Complex.ofReal_inv, Complex.ofReal_ofNat,
   Complex.ofReal_pow, Complex.ofReal_mul, one_div, Real.rpow_two, mul_assoc] using hsq

private theorem inverse_cpow {r:ℝ} (hr:0 < r) (s:ℂ) :
   (1 / r:ℂ) ^ s = (r:ℂ) ^ (-s) := by
 rw [one_div, Complex.inv_cpow _ _ (by
   rw [Complex.arg_ofReal_of_nonneg hr.le]
   exact Real.pi_ne_zero.symm), Complex.cpow_neg]

theorem integrableOn_gaussian_real_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   IntegrableOn (fun q:ℝ =>
     (q:ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2:ℝ):ℂ)))
     (Set.Ioi 0) := by
 have hs':0 < (s / 2).re := by simpa using half_pos hs
 have htwo:(2:ℂ) * (s / 2) = s := by ring
 simpa only [htwo] using integrable_square_gaussian hs' (mul_pos Real.pi_pos ha)

theorem gaussian_real_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   (∫ q:ℝ in Set.Ioi 0,
     (q:ℂ) ^ (s - 1) * Complex.exp (-((Real.pi * a * q ^ 2:ℝ):ℂ))) =
     (2:ℂ)⁻¹ * (a:ℂ) ^ (-s / 2) * Complex.Gammaℝ s := by
 have hs':0 < (s / 2).re := by simpa using half_pos hs
 have h := integral_square_gaussian hs' (mul_pos Real.pi_pos ha)
 simp only [mul_div_cancel₀ _ (by norm_num:(2:ℂ) ≠ 0)] at h
 rw [h, inverse_cpow (mul_pos Real.pi_pos ha), Complex.ofReal_mul,
   Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le ha.le, Complex.Gammaℝ]
 rw [neg_div]
 ring

theorem integrableOn_gaussian_complex_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   IntegrableOn (fun q:ℝ =>
     (q:ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2:ℝ):ℂ)))
     (Set.Ioi 0) := by
 exact integrable_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha)

theorem gaussian_complex_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   (∫ q:ℝ in Set.Ioi 0,
     (q:ℂ) ^ (2 * s - 1) * Complex.exp (-((2 * Real.pi * a * q ^ 2:ℝ):ℂ))) =
     (4:ℂ)⁻¹ * (a:ℂ) ^ (-s) * Complex.Gammaℂ s := by
 rw [integral_square_gaussian hs (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
   inverse_cpow (mul_pos (mul_pos (by norm_num) Real.pi_pos) ha),
   Complex.ofReal_mul,
   Complex.mul_cpow_ofReal_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) ha.le,
   Complex.Gammaℂ, Complex.ofReal_mul, Complex.ofReal_ofNat]
 ring

end DedekindZetaZeroFree.AbelianQuotient

end

section

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

open MeasureTheory

private theorem square_cpow (a:ℝ) (ha:0 < a) (z:ℂ) :
   ((a ^ 2:ℝ):ℂ) ^ z = (a:ℂ) ^ (2 * z) := by
 rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le ha.le,
   ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
 congr 1
 ring

theorem integrableOn_gaussian_real_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   IntegrableOn (fun q:ℝ ↦
     (q:ℂ) ^ (s - 1) *
       Complex.exp (-((Real.pi * a ^ 2:ℝ):ℂ) * (q:ℂ) ^ 2))
     (Set.Ioi 0) := by
 simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
   AbelianQuotient.integrableOn_gaussian_real_place_mellin s (a ^ 2) hs
     (sq_pos_of_pos ha)

theorem gaussian_real_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   (∫ q:ℝ in Set.Ioi 0,
     (q:ℂ) ^ (s - 1) *
       Complex.exp (-((Real.pi * a ^ 2:ℝ):ℂ) * (q:ℂ) ^ 2)) =
     (1 / 2:ℂ) * (a:ℂ) ^ (-s) * Complex.Gammaℝ s := by
 have h := AbelianQuotient.gaussian_real_place_mellin s (a ^ 2) hs
   (sq_pos_of_pos ha)
 rw [square_cpow a ha, show (2:ℂ) * (-s / 2) = -s by ring] at h
 simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

theorem integrableOn_gaussian_complex_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   IntegrableOn (fun q:ℝ ↦
     (q:ℂ) ^ (2 * s - 1) *
       Complex.exp (-((2 * Real.pi * a ^ 2:ℝ):ℂ) * (q:ℂ) ^ 2))
     (Set.Ioi 0) := by
 simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul] using
   AbelianQuotient.integrableOn_gaussian_complex_place_mellin s (a ^ 2) hs
     (sq_pos_of_pos ha)

theorem gaussian_complex_place_mellin (s:ℂ) (a:ℝ)
   (hs:0 < s.re) (ha:0 < a) :
   (∫ q:ℝ in Set.Ioi 0,
     (q:ℂ) ^ (2 * s - 1) *
       Complex.exp (-((2 * Real.pi * a ^ 2:ℝ):ℂ) * (q:ℂ) ^ 2)) =
     (1 / 4:ℂ) * (a:ℂ) ^ (-2 * s) * Complex.Gammaℂ s := by
 have h := AbelianQuotient.gaussian_complex_place_mellin s (a ^ 2) hs
   (sq_pos_of_pos ha)
 rw [square_cpow a ha, show (2:ℂ) * (-s) = -2 * s by ring] at h
 simpa only [Complex.ofReal_mul, Complex.ofReal_pow, neg_mul, one_div] using h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

section

noncomputable section

open Classical NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

def mixedMellinGaussian (x:K) (s:ℂ) (q:InfinitePlace K → ℝ):ℂ :=
 ∏ v:InfinitePlace K,
   (q v:ℂ) ^ ((v.mult:ℂ) * s - 1) *
     Complex.exp (-(Real.pi:ℂ) * (v.mult:ℂ) *
       (q v:ℂ) ^ 2 * (v x:ℂ) ^ 2)

def mixedRadialJacobian (y:realSpace K):ℝ :=
 Real.exp ((Module.finrank ℚ K:ℝ) * y Units.dirichletUnitTheorem.w₀) *
   (∏ v:{v:InfinitePlace K // IsComplex v}, expMapBasis y v.1)⁻¹ *
     (2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) * regulator K

private theorem radialJacobian_eq_prod (y:realSpace K) :
   mixedRadialJacobian K y = (∏ v, expMapBasis y v) *
     ((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) * regulator K) := by
 have hp:Real.exp ((Module.finrank ℚ K:ℝ) * y dirichletUnitTheorem.w₀) =
     (∏ v, expMapBasis y v) *
       (∏ v:{v:InfinitePlace K // IsComplex v}, expMapBasis y v.1) := by
   rw [Real.exp_nat_mul, ← prod_expMapBasis_pow,
     prod_eq_prod_mul_prod, prod_eq_prod_mul_prod (fun v ↦ expMapBasis y v)]
   simp only [mult_isReal, mult_isComplex, pow_one, Finset.prod_pow]
   ring
 unfold mixedRadialJacobian
 rw [hp]
 have hn:(∏ v:{v:InfinitePlace K // IsComplex v}, expMapBasis y v.1) ≠ 0 :=
   Finset.prod_ne_zero_iff.mpr fun v _ ↦ (expMapBasis_pos y v.1).ne'
 field_simp

private theorem weighted_log_sum (y:realSpace K) :
   ∑ v:InfinitePlace K, (v.mult:ℝ) * Real.log (expMapBasis y v) =
     (Module.finrank ℚ K:ℝ) * y dirichletUnitTheorem.w₀ := by
 have h := congrArg Real.log (prod_expMapBasis_pow y)
 rw [Real.log_prod (fun v _ ↦ pow_ne_zero _ (expMapBasis_pos y v).ne'),
   Real.log_pow, Real.log_exp] at h
 simpa only [Real.log_pow] using h

theorem mixedRadialJacobian_mul_mixedMellinGaussian
   (y:realSpace K) (x:K) (s:ℂ) :
   (mixedRadialJacobian K y:ℂ) *
       mixedMellinGaussian K x s (expMapBasis y) =
     (((2:ℝ)⁻¹ ^ nrComplexPlaces K *
         (Module.finrank ℚ K:ℝ) * regulator K:ℝ):ℂ) *
       Complex.exp ((Module.finrank ℚ K:ℂ) * s *
         (y Units.dirichletUnitTheorem.w₀:ℂ)) *
       mixedGaussian K x (expMapBasis y) := by
 have hp:(∏ v:InfinitePlace K, (expMapBasis y v:ℂ)) *
     (∏ v:InfinitePlace K, (expMapBasis y v:ℂ) ^ ((v.mult:ℂ) * s - 1)) =
     Complex.exp ((Module.finrank ℚ K:ℂ) * s *
       (y dirichletUnitTheorem.w₀:ℂ)) := by
   rw [← Finset.prod_mul_distrib]
   have he:∀ v:InfinitePlace K,
       (expMapBasis y v:ℂ) * (expMapBasis y v:ℂ) ^ ((v.mult:ℂ) * s - 1) =
       Complex.exp (((v.mult:ℂ) * (Real.log (expMapBasis y v):ℂ)) * s) := by
     intro v
     have hn:(expMapBasis y v:ℂ) ≠ 0 :=
       Complex.ofReal_ne_zero.mpr (expMapBasis_pos y v).ne'
     rw [Complex.cpow_sub _ _ hn, Complex.cpow_one, mul_div_cancel₀ _ hn,
       Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (expMapBasis_pos y v).le]
     congr 1
     ring
   simp_rw [he]
   rw [← Complex.exp_sum]
   rw [← Finset.sum_mul]
   have hs:(∑ v:InfinitePlace K,
       (v.mult:ℂ) * (Real.log (expMapBasis y v):ℂ)) =
       (Module.finrank ℚ K:ℂ) * (y dirichletUnitTheorem.w₀:ℂ) := by
     exact_mod_cast weighted_log_sum K y
   rw [hs]
   congr 1
   ring
 have hg:(∏ v:InfinitePlace K,
     Complex.exp (-(Real.pi:ℂ) * (v.mult:ℂ) *
       (expMapBasis y v:ℂ) ^ 2 * (v x:ℂ) ^ 2)) =
     mixedGaussian K x (expMapBasis y) := by
   rw [← Complex.exp_sum]
   unfold mixedGaussian
   congr 1
   simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
     Complex.ofReal_natCast]
   rw [Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro v hv
   ring
 rw [radialJacobian_eq_prod, mixedMellinGaussian, Finset.prod_mul_distrib]
 push_cast
 rw [← mul_assoc, mul_right_comm (∏ v:InfinitePlace K, (expMapBasis y v:ℂ)),
   mul_assoc, hp, hg]
 ring

theorem norm_mixedMellinGaussian
   (x:K) (s:ℂ) (q:InfinitePlace K → ℝ) (hq:∀ v, 0 < q v) :
   ‖mixedMellinGaussian K x s q‖ =
     ∏ v:InfinitePlace K,
       (q v) ^ ((v.mult:ℝ) * s.re - 1) *
         Real.exp (-Real.pi * (v.mult:ℝ) * (q v) ^ 2 * (v x) ^ 2) := by
 unfold mixedMellinGaussian
 rw [norm_prod]
 apply Finset.prod_congr rfl
 intro v hv
 rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hq v), Complex.norm_exp]
 congr 2 <;> simp [Complex.mul_re, ← Complex.ofReal_pow]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical NumberField NumberField.InfinitePlace MeasureTheory

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

private theorem positive_prod_cpow {ι:Type*} (t:Finset ι) (a:ι → ℝ)
   (ha:∀ i ∈ t, 0 ≤ a i) (s:ℂ) :
   (∏ i ∈ t, (a i:ℂ) ^ s) = ((∏ i ∈ t, a i:ℝ):ℂ) ^ s := by
 classical
 induction t using Finset.induction_on with
 | empty => simp
 | @insert i t hi ih =>
   rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul,
     Complex.mul_cpow_ofReal_nonneg (ha i (Finset.mem_insert_self _ _))
       (Finset.prod_nonneg (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))),
     ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))]

omit [NumberField K] in
private theorem place_integral (x:K) (hx:x ≠ 0) (s:ℂ) (hs:0 < s.re)
   (v:InfinitePlace K) :
   (∫ q:ℝ in Set.Ioi 0,
     (q:ℂ) ^ ((v.mult:ℂ) * s - 1) *
       Complex.exp (-(Real.pi:ℂ) * (v.mult:ℂ) * (q:ℂ) ^ 2 * (v x:ℂ) ^ 2)) =
     (if IsReal v then (1 / 2:ℂ) * Complex.Gammaℝ s
       else (1 / 4:ℂ) * Complex.Gammaℂ s) *
     ((v x ^ v.mult:ℝ):ℂ) ^ (-s) := by
 classical
 have ha:0 < v x := pos_iff.mpr hx
 have hp:((v x ^ v.mult:ℝ):ℂ) ^ (-s) =
     (v x:ℂ) ^ ((v.mult:ℂ) * (-s)) := by
   rw [← Real.rpow_natCast, ← Complex.cpow_mul_ofReal_nonneg ha.le]
   simp
 rw [hp]
 rcases isReal_or_isComplex v with hv | hv
 · rw [if_pos hv, hv.mult_eq_one]
   simp only [Nat.cast_one, one_mul]
   convert gaussian_real_place_mellin s (v x) hs ha using 1
   · push_cast
     congr! 2
     ring_nf
   · ring
 · rw [if_neg (not_isReal_iff_isComplex.mpr hv), hv.mult_eq_two]
   simp only [Nat.cast_ofNat]
   convert gaussian_complex_place_mellin s (v x) hs ha using 1
   · push_cast
     congr! 2
     ring_nf
   · ring_nf

theorem integrable_mixedMellinGaussian (x:K) (hx:x ≠ 0)
   (s:ℂ) (hs:0 < s.re) :
   Integrable (mixedMellinGaussian K x s)
     (Measure.pi (fun _v:InfinitePlace K ↦
       (volume:Measure ℝ).restrict (Set.Ioi 0))) := by
 classical
 unfold mixedMellinGaussian
 apply Integrable.fintype_prod (f := fun (v:InfinitePlace K) (q:ℝ) ↦
   (q:ℂ) ^ ((v.mult:ℂ) * s - 1) *
     Complex.exp (-(Real.pi:ℂ) * (v.mult:ℂ) * (q:ℂ) ^ 2 * (v x:ℂ) ^ 2))
 intro v
 have ha:0 < v x := pos_iff.mpr hx
 rcases isReal_or_isComplex v with hv | hv
 · convert integrableOn_gaussian_real_place_mellin s (v x) hs ha using 1
   simp only [hv.mult_eq_one, Nat.cast_one, one_mul, Complex.ofReal_mul,
     Complex.ofReal_pow, IntegrableOn]
   congr! 2
   ring_nf
 · convert integrableOn_gaussian_complex_place_mellin s (v x) hs ha using 1
   simp only [hv.mult_eq_two, Nat.cast_ofNat, Complex.ofReal_mul,
     Complex.ofReal_pow, IntegrableOn]
   congr! 2
   push_cast
   ring_nf

theorem integral_mixedMellinGaussian (x:K) (hx:x ≠ 0)
   (s:ℂ) (hs:0 < s.re) :
   (∫ q:InfinitePlace K → ℝ, mixedMellinGaussian K x s q
     ∂Measure.pi (fun _v:InfinitePlace K ↦
       (volume:Measure ℝ).restrict (Set.Ioi 0))) =
     (1 / 2:ℂ) ^ nrRealPlaces K *
       (1 / 4:ℂ) ^ nrComplexPlaces K *
       Complex.Gammaℝ s ^ nrRealPlaces K *
       Complex.Gammaℂ s ^ nrComplexPlaces K *
       ((|Algebra.norm ℚ x|:ℚ):ℂ) ^ (-s) := by
 classical
 unfold mixedMellinGaussian
 rw [integral_fintype_prod_eq_prod (fun (v:InfinitePlace K) (q:ℝ) ↦
   (q:ℂ) ^ ((v.mult:ℂ) * s - 1) *
     Complex.exp (-(Real.pi:ℂ) * (v.mult:ℂ) * (q:ℂ) ^ 2 * (v x:ℂ) ^ 2))]
 simp_rw [place_integral K x hx s hs]
 rw [Finset.prod_mul_distrib, positive_prod_cpow]
 · rw [prod_eq_abs_norm]
   have hc:(∏ v:InfinitePlace K,
       if IsReal v then (1 / 2:ℂ) * Complex.Gammaℝ s
         else (1 / 4:ℂ) * Complex.Gammaℂ s) =
       ((1 / 2:ℂ) * Complex.Gammaℝ s) ^ nrRealPlaces K *
         ((1 / 4:ℂ) * Complex.Gammaℂ s) ^ nrComplexPlaces K := by
     rw [prod_eq_prod_mul_prod]
     have hr (v:{v:InfinitePlace K // IsReal v}):IsReal v.val := v.property
     have hi (v:{v:InfinitePlace K // IsComplex v}):¬IsReal v.val :=
       not_isReal_iff_isComplex.mpr v.property
     simp only [hr, hi, if_true, if_false, Finset.prod_const, Finset.card_univ,
       nrRealPlaces, nrComplexPlaces]
   rw [hc, Rat.cast_abs]
   norm_cast
   ring
 · intro v hv
   exact pow_nonneg (AbsoluteValue.nonneg _ _) _

theorem norm_mixedMellinGaussian_eq_realPart (x:K) (s:ℂ)
   (q:InfinitePlace K → ℝ) (hq:∀ v, 0 < q v) :
   ‖mixedMellinGaussian K x s q‖ =
     ‖mixedMellinGaussian K x (s.re:ℂ) q‖ := by
 rw [norm_mixedMellinGaussian K x s q hq,
   norm_mixedMellinGaussian K x (s.re:ℂ) q hq]
 simp

private theorem kernel_real_norm (x:K) (σ:ℝ) (q:InfinitePlace K → ℝ)
   (hq:∀ v, 0 < q v) :
   mixedMellinGaussian K x (σ:ℂ) q =
     (‖mixedMellinGaussian K x (σ:ℂ) q‖:ℂ) := by
 rw [norm_mixedMellinGaussian K x (σ:ℂ) q hq]
 unfold mixedMellinGaussian
 simp only [Complex.ofReal_re, Complex.ofReal_prod, Complex.ofReal_mul,
   Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
   Complex.ofReal_natCast]
 apply Finset.prod_congr rfl
 intro v hv
 rw [Complex.ofReal_cpow (hq v).le]
 push_cast
 ring_nf

private theorem positive_coordinates_ae :
   ∀ᵐ q:InfinitePlace K → ℝ ∂Measure.pi (fun _v:InfinitePlace K ↦
     (volume:Measure ℝ).restrict (Set.Ioi 0)), ∀ v, 0 < q v := by
 apply Filter.eventually_all.mpr
 intro v
 exact (MeasureTheory.Measure.tendsto_eval_ae_ae (i := v)).eventually
   (ae_restrict_mem measurableSet_Ioi)

theorem integral_norm_mixedMellinGaussian (x:K) (hx:x ≠ 0)
   (s:ℂ) (hs:0 < s.re) :
   (∫ q:InfinitePlace K → ℝ, ‖mixedMellinGaussian K x s q‖
     ∂Measure.pi (fun _v:InfinitePlace K ↦
       (volume:Measure ℝ).restrict (Set.Ioi 0))) =
     (1 / 2:ℝ) ^ nrRealPlaces K *
       (1 / 4:ℝ) ^ nrComplexPlaces K *
       ‖Complex.Gammaℝ (s.re:ℂ)‖ ^ nrRealPlaces K *
       ‖Complex.Gammaℂ (s.re:ℂ)‖ ^ nrComplexPlaces K *
       ((|Algebra.norm ℚ x|:ℚ):ℝ) ^ (-s.re) := by
 let μ := Measure.pi (fun _v:InfinitePlace K ↦
   (volume:Measure ℝ).restrict (Set.Ioi 0))
 have heq:(∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) =
     ∫ q, ‖mixedMellinGaussian K x (s.re:ℂ) q‖ ∂μ := by
   apply integral_congr_ae
   exact (positive_coordinates_ae K).mono fun q hq ↦
     norm_mixedMellinGaussian_eq_realPart K x s q hq
 have hi:(∫ q, mixedMellinGaussian K x (s.re:ℂ) q ∂μ) =
     (((∫ q, ‖mixedMellinGaussian K x (s.re:ℂ) q‖ ∂μ):ℝ):ℂ) := by
   rw [← integral_complex_ofReal]
   apply integral_congr_ae
   exact (positive_coordinates_ae K).mono fun q hq ↦ kernel_real_norm K x s.re q hq
 have hn:‖∫ q, mixedMellinGaussian K x (s.re:ℂ) q ∂μ‖ =
     ∫ q, ‖mixedMellinGaussian K x (s.re:ℂ) q‖ ∂μ := by
   rw [hi, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun q ↦ norm_nonneg _)]
 change (∫ q, ‖mixedMellinGaussian K x s q‖ ∂μ) = _
 rw [heq, ← hn]
 change ‖∫ q, mixedMellinGaussian K x (s.re:ℂ) q
   ∂Measure.pi (fun _v:InfinitePlace K ↦
     (volume:Measure ℝ).restrict (Set.Ioi 0))‖ = _
 rw [integral_mixedMellinGaussian K x hx (s.re:ℂ) (by simpa using hs)]
 simp only [norm_mul, norm_pow]
 have hnorm:0 < ((|Algebra.norm ℚ x|:ℚ):ℝ) := by
   have hprod:0 < ∏ v:InfinitePlace K, v x ^ v.mult :=
     Finset.prod_pos fun v hv ↦ pow_pos (pos_iff.mpr hx) _
   rwa [prod_eq_abs_norm] at hprod
 rw [show (-(s.re:ℂ)) = ((-s.re:ℝ):ℂ) by simp,
   ← Complex.ofReal_ratCast, Complex.norm_cpow_eq_rpow_re_of_pos hnorm]
 norm_num

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

theorem summable_integral_norm_mixedMellinGaussian_idealSet
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   Summable (fun a:idealSet K J ↦
     ∫ q:InfinitePlace K → ℝ,
       ‖mixedMellinGaussian K (idealSetElement K J a) s q‖
       ∂Measure.pi (fun _v:InfinitePlace K ↦
         (volume:Measure ℝ).restrict (Set.Ioi 0))) := by
 have hbase := (summable_idealSet_inverseNormPower K J (s := (s.re:ℂ)) hs).norm
 refine (hbase.mul_left ((1 / 2:ℝ) ^ nrRealPlaces K *
   (1 / 4:ℝ) ^ nrComplexPlaces K *
   ‖Complex.Gammaℝ (s.re:ℂ)‖ ^ nrRealPlaces K *
   ‖Complex.Gammaℂ (s.re:ℂ)‖ ^ nrComplexPlaces K)).congr fun a ↦ ?_
 rw [integral_norm_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
   (lt_trans zero_lt_one hs)]
 rw [absNorm_idealSetElement K J a]
 rw [← Complex.ofReal_natCast]
 rw [Complex.norm_cpow_eq_rpow_re_of_pos
   (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (idealSetIntNorm_ne_zero K J a)))]
 simp

theorem hasSum_integral_mixedMellinGaussian_idealSet
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   HasSum (fun a:idealSet K J ↦
     ∫ q:InfinitePlace K → ℝ,
       mixedMellinGaussian K (idealSetElement K J a) s q
       ∂Measure.pi (fun _v:InfinitePlace K ↦
         (volume:Measure ℝ).restrict (Set.Ioi 0)))
     (((1 / 2:ℂ) ^ nrRealPlaces K *
         (1 / 4:ℂ) ^ nrComplexPlaces K *
         Complex.Gammaℝ s ^ nrRealPlaces K *
         Complex.Gammaℂ s ^ nrComplexPlaces K) *
       fundamentalConeZeta K J s) := by
 have h := (hasSum_idealSet_inverseNormPower K J hs).mul_left
   ((1 / 2:ℂ) ^ nrRealPlaces K *
     (1 / 4:ℂ) ^ nrComplexPlaces K *
     Complex.Gammaℝ s ^ nrRealPlaces K *
     Complex.Gammaℂ s ^ nrComplexPlaces K)
 refine h.congr_fun fun a ↦ ?_
 rw [integral_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
   (lt_trans zero_lt_one hs)]
 congr 2
 exact_mod_cast absNorm_idealSetElement K J a

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open NumberField NumberField.InfinitePlace MeasureTheory
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.Theta
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

def mixedConeRadialKernel (x:K) (s:ℂ) (y:realSpace K):ℂ :=
 (mixedRadialJacobian K y:ℂ) * mixedMellinGaussian K x s (expMapBasis y)

private theorem mixedCone_expMapBasis_image_univ :
   expMapBasis '' (Set.univ:Set (realSpace K)) =
     Set.univ.pi (fun _:InfinitePlace K ↦ Set.Ioi (0:ℝ)) := by
 ext q
 constructor
 · rintro ⟨x, -, rfl⟩
   exact Set.mem_univ_pi.mpr fun w ↦ expMapBasis_pos x w
 · intro hq
   have htarget:q ∈ expMapBasis.target := hq
   exact ⟨expMapBasis.symm q, Set.mem_univ _, expMapBasis.right_inv htarget⟩

private theorem mixedCone_pi_restrict :
   Measure.pi (fun _:InfinitePlace K ↦ (volume:Measure ℝ).restrict (Set.Ioi 0)) =
     (volume:Measure (realSpace K)).restrict
       (Set.univ.pi (fun _:InfinitePlace K ↦ Set.Ioi (0:ℝ))) := by
 rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

theorem integral_mixedConeRadialKernel (x:K) (s:ℂ) :
   (∫ y:realSpace K, mixedConeRadialKernel K x s y) =
     ∫ q:realSpace K, mixedMellinGaussian K x s q
       ∂Measure.pi (fun _:InfinitePlace K ↦
         (volume:Measure ℝ).restrict (Set.Ioi 0)) := by
 rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
 symm
 convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
   (mixedMellinGaussian K x s) using 1
 simp only [MeasureTheory.setIntegral_univ, mixedConeRadialKernel,
   mixedRadialJacobian, Complex.real_smul,
   mul_comm (b := (Module.finrank ℚ K:ℝ))]

theorem integrable_mixedConeRadialKernel {x:K} (hx:x ≠ 0)
   {s:ℂ} (hs:0 < s.re):Integrable (mixedConeRadialKernel K x s) := by
 have h := integrable_mixedMellinGaussian K x hx s hs
 rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ] at h
 have h' := (integrableOn_expMapBasis_image_iff (K := K) MeasurableSet.univ
   (mixedMellinGaussian K x s)).mp h
 change Integrable (fun y ↦ (mixedRadialJacobian K y:ℂ) *
   mixedMellinGaussian K x s (expMapBasis y))
 simpa only [integrableOn_univ, mixedConeRadialKernel, mixedRadialJacobian,
   smul_eq_mul, Complex.real_smul, mul_comm (b := (Module.finrank ℚ K:ℝ))] using h'

theorem integral_norm_mixedConeRadialKernel (x:K) (s:ℂ) :
   (∫ y:realSpace K, ‖mixedConeRadialKernel K x s y‖) =
     ∫ q:realSpace K, ‖mixedMellinGaussian K x s q‖
       ∂Measure.pi (fun _:InfinitePlace K ↦
         (volume:Measure ℝ).restrict (Set.Ioi 0)) := by
 classical
 rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
 symm
 convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
   (fun q ↦ ‖mixedMellinGaussian K x s q‖) using 1
 simp only [setIntegral_univ]
 apply integral_congr_ae
 filter_upwards with y
 have hprod:0 < ∏ v:{v:InfinitePlace K // IsComplex v}, expMapBasis y v.1 :=
   Finset.prod_pos fun _ _ ↦ expMapBasis_pos _ _
 have hreg := Units.regulator_pos K
 have hpos:0 ≤ mixedRadialJacobian K y := by
   unfold mixedRadialJacobian
   positivity
 rw [mixedConeRadialKernel, norm_mul, Complex.norm_real,
   Real.norm_of_nonneg hpos]
 simp only [smul_eq_mul, mixedRadialJacobian,
   mul_comm (b := (Module.finrank ℚ K:ℝ))]

theorem mixedConeRadialKernel_add_unitCoordinateShift
   (x:K) (s:ℂ) (y:realSpace K) (z:unitShiftIndex K) :
   mixedConeRadialKernel K x s (y + unitCoordinateShift z) =
     mixedConeRadialKernel K
       (((fundamentalUnitForShift z:(𝓞 K)ˣ):K) * x) s y := by
 simp only [mixedConeRadialKernel, mixedRadialJacobian_mul_mixedMellinGaussian]
 have hrad:(y + unitCoordinateShift z) Units.dirichletUnitTheorem.w₀ =
     y Units.dirichletUnitTheorem.w₀ := by
   simp [unitCoordinateShift]
 rw [hrad, expMapBasis_add_unitCoordinateShift, mixedGaussian_mul_unit]
 rfl

theorem hasSum_integral_norm_mixedConeRadialKernel_unitSlab
   (J:(Ideal (𝓞 K))⁰) (a:idealSet K J)
   {s:ℂ} (hs:0 < s.re) :
   HasSum (fun z:unitShiftIndex K ↦
     ∫ y in unitFundamentalParamSet K,
       ‖mixedConeRadialKernel K
         (((fundamentalUnitForShift z:(𝓞 K)ˣ):K) * idealSetElement K J a) s y‖)
     (∫ y:realSpace K, ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖) := by
 classical
 let f:realSpace K → ℝ := fun y ↦
   ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖
 have hf:Integrable f :=
   (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a) hs).norm
 have hp := hasSum_integral_iUnion (f := f)
   (fun z:unitShiftIndex K ↦ measurableSet_unitFundamentalTranslate z)
   pairwise_disjoint_unitFundamentalTranslate (by
     rw [iUnion_unitFundamentalTranslate]
     simpa only [integrableOn_univ] using hf)
 have hp':HasSum (fun z:unitShiftIndex K ↦
     ∫ y in unitFundamentalTranslate z, f y) (∫ y, f y) := by
   simpa only [iUnion_unitFundamentalTranslate, setIntegral_univ] using hp
 refine hp'.congr_fun fun z ↦ ?_
 rw [setIntegral_unitFundamentalTranslate f z]
 apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
 intro y _
 exact congrArg norm (mixedConeRadialKernel_add_unitCoordinateShift K
   (idealSetElement K J a) s y z).symm

theorem summable_prod_integral_norm_mixedConeRadialKernel_unitSlab
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   Summable (fun p:idealSet K J × unitShiftIndex K ↦
     ∫ y in unitFundamentalParamSet K,
       ‖mixedConeRadialKernel K
         (((fundamentalUnitForShift p.2:(𝓞 K)ˣ):K) * idealSetElement K J p.1) s y‖) := by
 classical
 apply (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr
 constructor
 · intro a
   exact (hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
     (lt_trans zero_lt_one hs)).summable
 · refine (summable_integral_norm_mixedMellinGaussian_idealSet K J hs).congr fun a ↦ ?_
   rw [(hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
     (lt_trans zero_lt_one hs)).tsum_eq, integral_norm_mixedConeRadialKernel]

theorem integral_mixedConeRadialKernel_eq_tsum_unitSlab
   {x:K} (hx:x ≠ 0) {s:ℂ} (hs:0 < s.re) :
   (∫ y:realSpace K, mixedConeRadialKernel K x s y) =
     ∑' z:unitShiftIndex K, ∫ y in unitFundamentalParamSet K,
       mixedConeRadialKernel K (((fundamentalUnitForShift z:(𝓞 K)ˣ):K) * x) s y := by
 rw [integral_eq_tsum_setIntegral_add_unitCoordinateShift _
   (integrable_mixedConeRadialKernel K hx hs)]
 apply tsum_congr
 intro z
 apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
 intro y _
 exact mixedConeRadialKernel_add_unitCoordinateShift K x s y z

open Classical in
noncomputable def coneIdealElementShapeMap
   (J:(Ideal (𝓞 K))⁰)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (x:↥(J:Ideal (𝓞 K))) :
   shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
 ⟨traceRadialScale K q hq
     (traceEmbedding K (((x:𝓞 K):K))),
     (traceRadialScale_traceEmbedding_mem_shapeIdealLattice
       K (FractionalIdeal.mk0 K J) q hq _).2 (by
         rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
         exact ⟨x, x.prop, rfl⟩)⟩

theorem coneIdealElementShapeMap_bijective
   (J:(Ideal (𝓞 K))⁰)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   Function.Bijective (coneIdealElementShapeMap K J q hq) := by
 constructor
 · intro x y hxy
   have htrace :
       traceEmbedding K (((x:𝓞 K):K)) =
         traceEmbedding K (((y:𝓞 K):K)) :=
     (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
   apply Subtype.ext
   apply RingOfIntegers.coe_injective
   apply mixedEmbedding_injective K
   simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
 · intro v
   have hv :
       (traceRadialScale K q hq).symm (v:mixedEmbedding.euclidean.mixedSpace K) ∈
         traceIdealLattice K (FractionalIdeal.mk0 K J) :=
     v.prop
   obtain ⟨x, hx, hxv⟩ :=
     exists_traceEmbedding_eq_of_mem_traceIdealLattice
       K (FractionalIdeal.mk0 K J) hv
   rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at hx
   obtain ⟨y, hy, hyx⟩ := hx
   refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
   change traceRadialScale K q hq (traceEmbedding K ((y:𝓞 K):K)) = v
   simp_all

noncomputable def coneIdealElementShapeEquiv
   (J:(Ideal (𝓞 K))⁰)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   ↥(J:Ideal (𝓞 K)) ≃
     shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq :=
 Equiv.ofBijective (coneIdealElementShapeMap K J q hq)
   (coneIdealElementShapeMap_bijective K J q hq)

@[simp]
theorem coneIdealElementShapeEquiv_coe
   (J:(Ideal (𝓞 K))⁰)
   (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0)
   (x:↥(J:Ideal (𝓞 K))) :
   ((coneIdealElementShapeEquiv K J q hq x :
       shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) :
     mixedEmbedding.euclidean.mixedSpace K) =
     traceRadialScale K q hq
       (traceEmbedding K (((x:𝓞 K):K))) :=
 by rfl

open Classical in
def coneNonzeroEquivSingletonCompl
   (J:(Ideal (𝓞 K))⁰) :
   nonzeroIdealElement K J ≃
     {x:↥(J:Ideal (𝓞 K)) // x ∉ ({0}:Finset ↥(J:Ideal (𝓞 K)))} where
 toFun x :=
   ⟨⟨x.1, x.2.1⟩, by
     simp only [Finset.mem_singleton]
     intro hx
     exact x.2.2 (congrArg Subtype.val hx)⟩
 invFun x :=
   ⟨x.1.1, x.1.2, by
     intro hx
     apply x.2
     simp_all⟩
 left_inv x := by
   simp
 right_inv x := by
   apply Subtype.ext
   simp

private theorem coneTheta_eq_one_add_nonzero
   (J:(Ideal (𝓞 K))⁰) (q:InfinitePlace K → ℝ) (hq:∀ w, q w ≠ 0) :
   fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq =
     1 + ∑' x:nonzeroIdealElement K J, mixedGaussian K (((x:𝓞 K):K)) q := by
 classical
 let f:↥(J:Ideal (𝓞 K)) → ℂ := fun x ↦ mixedGaussian K (((x:𝓞 K):K)) q
 have hsL := summable_latticeTheta
   (shapeIdealLattice K (FractionalIdeal.mk0 K J) q hq) Real.pi_pos
 have hs:Summable f := by
   have h := (Equiv.summable_iff (coneIdealElementShapeEquiv K J q hq)).mpr hsL
   exact h.congr fun x ↦ by
     dsimp only [Function.comp_apply, f]
     rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
 have heq:fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq = ∑' x, f x := by
   rw [fractionalShapeIdealTheta, latticeTheta,
     ← (coneIdealElementShapeEquiv K J q hq).tsum_eq]
   apply tsum_congr
   intro x
   rw [coneIdealElementShapeEquiv_coe, ← mixedGaussian_eq_latticeGaussian]
 rw [heq, ← hs.sum_add_tsum_subtype_compl ({0}:Finset ↥(J:Ideal (𝓞 K)))]
 simp only [Finset.sum_singleton]
 have hz:f 0 = 1 := by simp [f, mixedGaussian]
 rw [hz, ← (coneNonzeroEquivSingletonCompl K J).tsum_eq]
 rfl

private theorem coneRadialConstant_ne_zero :
   ((((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) *
     Units.regulator K):ℝ):ℂ) ≠ 0 := by
 apply Complex.ofReal_ne_zero.mpr
 have hn:0 < (Module.finrank ℚ K:ℝ) := by exact_mod_cast Module.finrank_pos
 exact (mul_pos (mul_pos (by positivity) hn) (Units.regulator_pos K)).ne'

private theorem cone_tsum_radialKernel
   (J:(Ideal (𝓞 K))⁰) (s:ℂ) (y:realSpace K) :
   (∑' x:nonzeroIdealElement K J, mixedConeRadialKernel K (((x:𝓞 K):K)) s y) =
     (((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) *
       Units.regulator K:ℝ):ℂ) *
     (Complex.exp ((Module.finrank ℚ K:ℂ) * s *
       (y Units.dirichletUnitTheorem.w₀:ℂ)) *
     (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
       (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) := by
 rw [coneTheta_eq_one_add_nonzero]
 simp only [add_sub_cancel_left]
 rw [← mul_assoc, ← tsum_mul_left]
 apply tsum_congr
 intro x
 exact mixedRadialJacobian_mul_mixedMellinGaussian K y (((x:𝓞 K):K)) s

private theorem cone_summable_integral_norm
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   Summable (fun x:nonzeroIdealElement K J ↦ ∫ y in unitFundamentalParamSet K,
     ‖mixedConeRadialKernel K (((x:𝓞 K):K)) s y‖) := by
 rw [← (idealElementMulDecompositionEquiv K J).summable_iff]
 convert summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs using 1
 funext p
 apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
 intro y _
 rw [idealElementMulDecompositionEquiv_coe]

private theorem cone_integrable_tsum {α ι:Type*} [MeasurableSpace α]
   {μ:Measure α} [Countable ι] {F:ι → α → ℂ}
   (hF_int:∀ i, Integrable (F i) μ)
   (hF_sum:Summable fun i ↦ ∫ a, ‖F i a‖ ∂μ) :
   Integrable (fun a ↦ ∑' i, F i a) μ := by
 let G:ι → α →₁[μ] ℂ := fun i ↦ (hF_int i).toL1 (F i)
 have hnorm (i:ι):‖G i‖ = ∫ a, ‖F i a‖ ∂μ := by
   rw [show G i = (hF_int i).toL1 (F i) by rfl,
     Integrable.norm_toL1, integral_norm_eq_lintegral_enorm
       (hF_int i).aestronglyMeasurable]
   simp only [edist_zero_right]
 have hG_norm:Summable fun i ↦ ‖G i‖ := hF_sum.congr fun i ↦ (hnorm i).symm
 have hG_enorm:∑' i, ‖G i‖ₑ ≠ ⊤ := tsum_enorm_ne_top_iff_summable_norm.mpr hG_norm
 have hcoe:(⇑(∑' i, G i):α → ℂ) =ᵐ[μ] fun a ↦ ∑' i, F i a := by
   filter_upwards [Lp.coeFn_tsum hG_enorm,
     ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with a hsum hterm
   exact hsum.trans (tsum_congr fun i ↦ hterm i)
 exact (L1.integrable_coeFn (∑' i, G i)).congr hcoe

theorem integrableOn_fractionalShapeIdealTheta_logMellin
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   IntegrableOn
     (fun y:realSpace K ↦
       Complex.exp ((Module.finrank ℚ K:ℂ) * s *
         (y Units.dirichletUnitTheorem.w₀:ℂ)) *
         (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
           (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1))
     (unitFundamentalParamSet K) := by
 classical
 let := countable_nonzeroIdealElement K J
 have hi (x:nonzeroIdealElement K J):IntegrableOn
     (mixedConeRadialKernel K (((x:𝓞 K):K)) s) (unitFundamentalParamSet K) :=
   (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
     (lt_trans zero_lt_one hs)).integrableOn
 have ht := cone_integrable_tsum hi (cone_summable_integral_norm K J hs)
 have hscaled := ht.const_mul (
   ((((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) *
     Units.regulator K):ℝ):ℂ)⁻¹)
 apply IntegrableOn.congr_fun hscaled _ measurableSet_unitFundamentalParamSet
 intro y _
 dsimp only
 rw [cone_tsum_radialKernel, ← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul]

private theorem cone_integral_tsum_radialKernel
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   (∫ y in unitFundamentalParamSet K,
     ∑' x:nonzeroIdealElement K J, mixedConeRadialKernel K (((x:𝓞 K):K)) s y) =
     ((1 / 2:ℂ) ^ nrRealPlaces K * (1 / 4:ℂ) ^ nrComplexPlaces K *
       Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
         fundamentalConeZeta K J s := by
 classical
 let := countable_nonzeroIdealElement K J
 let := countable_idealSet K J
 have hi (x:nonzeroIdealElement K J):IntegrableOn
     (mixedConeRadialKernel K (((x:𝓞 K):K)) s) (unitFundamentalParamSet K) :=
   (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.2)
     (lt_trans zero_lt_one hs)).integrableOn
 rw [← integral_tsum_of_summable_integral_norm hi (cone_summable_integral_norm K J hs),
   ← (idealElementMulDecompositionEquiv K J).tsum_eq]
 have hp:Summable (fun p:idealSet K J × unitShiftIndex K ↦
     ∫ y in unitFundamentalParamSet K,
       mixedConeRadialKernel K
         (((fundamentalUnitForShift p.2:(𝓞 K)ˣ):K) * idealSetElement K J p.1) s y) := by
   apply Summable.of_norm_bounded
     (summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs)
   intro p
   exact norm_integral_le_integral_norm _
 have hrewrite:(fun p:idealSet K J × unitShiftIndex K ↦
   ∫ y in unitFundamentalParamSet K,
     mixedConeRadialKernel K (((idealElementMulDecompositionEquiv K J p:𝓞 K):K)) s y) =
   (fun p:idealSet K J × unitShiftIndex K ↦
   ∫ y in unitFundamentalParamSet K,
     mixedConeRadialKernel K
       (((fundamentalUnitForShift p.2:(𝓞 K)ˣ):K) * idealSetElement K J p.1) s y) := by
   funext p
   apply setIntegral_congr_fun measurableSet_unitFundamentalParamSet
   intro y _
   rw [idealElementMulDecompositionEquiv_coe]
 rw [hrewrite, hp.tsum_prod]
 have hin:(fun a:idealSet K J ↦ ∑' z:unitShiftIndex K,
     ∫ y in unitFundamentalParamSet K,
       mixedConeRadialKernel K
         (((fundamentalUnitForShift z:(𝓞 K)ˣ):K) * idealSetElement K J a) s y) =
     (fun a:idealSet K J ↦ ∫ q:realSpace K,
       mixedMellinGaussian K (idealSetElement K J a) s q
       ∂Measure.pi (fun _:InfinitePlace K ↦
         (volume:Measure ℝ).restrict (Set.Ioi 0))) := by
   funext a
   rw [← integral_mixedConeRadialKernel_eq_tsum_unitSlab K
     (idealSetElement_ne_zero K J a) (lt_trans zero_lt_one hs),
     integral_mixedConeRadialKernel]
 rw [hin]
 exact (hasSum_integral_mixedMellinGaussian_idealSet K J hs).tsum_eq

private theorem cone_normalizingCoefficient :
   ((((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) *
     Units.regulator K):ℝ):ℂ)⁻¹ *
     ((1 / 2:ℂ) ^ nrRealPlaces K * (1 / 4:ℂ) ^ nrComplexPlaces K) =
   (2:ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K):ℤ)) /
     ((Module.finrank ℚ K:ℂ) * (Units.regulator K:ℂ)) := by
 push_cast
 rw [zpow_neg, zpow_add₀ (by norm_num:(2:ℂ) ≠ 0)]
 simp only [zpow_natCast]
 have hfour:(1 / 4:ℂ) = (2:ℂ)⁻¹ ^ 2 := by norm_num
 rw [hfour, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul]
 simp only [mul_inv_rev, inv_inv, inv_pow]
 field_simp

theorem setIntegral_fractionalShapeIdealTheta_logMellin
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   (∫ y:realSpace K in unitFundamentalParamSet K,
     Complex.exp ((Module.finrank ℚ K:ℂ) * s *
       (y Units.dirichletUnitTheorem.w₀:ℂ)) *
       (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J)
         (expMapBasis y) (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) =
     (2:ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K):ℤ)) /
       ((Module.finrank ℚ K:ℂ) * (Units.regulator K:ℂ)) *
       Complex.Gammaℝ s ^ nrRealPlaces K *
       Complex.Gammaℂ s ^ nrComplexPlaces K *
       fundamentalConeZeta K J s := by
 have hi := cone_integral_tsum_radialKernel K J hs
 simp_rw [cone_tsum_radialKernel] at hi
 rw [integral_const_mul] at hi
 have hi' := congrArg
   (fun z:ℂ ↦
     ((((2:ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K:ℝ) *
       Units.regulator K):ℝ):ℂ)⁻¹ * z) hi
 rw [← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul] at hi'
 calc
   _ = _ := hi'
   _ = _ := by
     rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
       cone_normalizingCoefficient]

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem exp_weight (s:ℂ) (x:ℝ) :
   (Real.exp x:ℂ) * (Real.exp x:ℂ) ^ (s - 1) = Complex.exp (s * x) := by
 rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos x).ne'),
   ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp, Complex.ofReal_exp,
   ← Complex.exp_add]
 congr 1
 ring
private theorem log_mellin (f:ℝ → ℂ) (s:ℂ) {c n:ℝ} (hc:0 < c) (hn:0 < n)
   (hi:Integrable (fun a:ℝ ↦ Complex.exp ((n:ℂ) * s * a) * f (c * Real.exp (n * a)))) :
   HasMellin f s ((n:ℂ) * (c:ℂ) ^ s *
     ∫ a:ℝ, Complex.exp ((n:ℂ) * s * a) * f (c * Real.exp (n * a))) := by
 let h := fun a:ℝ ↦ Complex.exp ((n:ℂ) * s * a) * f (c * Real.exp (n * a))
 let g := fun t:ℝ ↦ (t:ℂ) ^ (s - 1) * f t
 have heq (x:ℝ):Real.exp x • g (Real.exp x) =
     (c:ℂ) ^ s * h ((x - Real.log c) / n) := by
   have ha:n * ((x - Real.log c) / n) = x - Real.log c := by field_simp
   have ht:c * Real.exp (n * ((x - Real.log c) / n)) = Real.exp x := by
     rw [ha, Real.exp_sub, Real.exp_log hc]
     field_simp
   dsimp [g, h]
   rw [ht, ← mul_assoc, exp_weight,
     Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
     ← Complex.ofReal_log hc.le, ← mul_assoc, ← Complex.exp_add]
   congr 2
   push_cast
   field_simp [Complex.ofReal_ne_zero.mpr hn.ne']
   ring
 have hj:Integrable (fun x:ℝ ↦ h ((x - Real.log c) / n)) :=
   (hi.comp_div hn.ne').comp_sub_right (Real.log c)
 -- Change variables on all of the positive line, as in the independent Mellin proof.
 have hr:Real.exp '' Set.univ = Set.Ioi 0 := by rw [Set.image_univ, Real.range_exp]
 have habs (x:ℝ):|Real.exp x| = Real.exp x := abs_of_pos (Real.exp_pos x)
 constructor
 · change IntegrableOn g (Set.Ioi 0)
   rw [← hr, integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
     (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn,
     integrableOn_univ]
   simpa only [habs, heq] using hj.const_mul ((c:ℂ) ^ s)
 change (∫ t in Set.Ioi 0, g t) = _
 rw [← hr, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
   (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn, setIntegral_univ]
 simp_rw [habs, heq]
 rw [integral_const_mul, integral_sub_right_eq_self (fun x:ℝ ↦ h (x / n))]
 rw [Measure.integral_comp_div]
 simp only [abs_of_pos hn, Complex.real_smul]
 dsimp [h]
 ring
private theorem slab_coords (K:Type*) [Field K] [NumberField K]
   (a:ℝ) (u:Angular K) :
   unitSlabCoordinates (K := K) a u = angularLift K u + radialLift K a := by
 classical
 ext w
 by_cases hw:w = w₀ <;> simp [unitSlabCoordinates, unitRadialAngularEquiv,
   angularLift, radialLift, hw]

private theorem cov_pos (K:Type*) [Field K] [NumberField K]
   (J:(Ideal (𝓞 K))⁰):0 < mixedThetaCovolume K (FractionalIdeal.mk0 K J) := by
 unfold mixedThetaCovolume
 rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
 have hJ := Ideal.absNorm_ne_zero_of_nonZeroDivisors J
 have hd:(discr K:ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
 positivity

private theorem class_centered_mellin (K:Type) [Field K] [NumberField K]
   (J:(Ideal (𝓞 K))⁰) {s:ℂ} (hs:1 < s.re) :
   HasMellin (fun t:ℝ ↦ mixedAngularAverage K (FractionalIdeal.mk0 K J) t - 1) s
     ((Module.finrank ℚ K:ℂ) *
       (mixedThetaCovolume K (FractionalIdeal.mk0 K J):ℂ) ^ s *
       ((2:ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K):ℤ)) /
         ((Module.finrank ℚ K:ℂ) * (Units.regulator K:ℂ)) *
         Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
         fundamentalConeZeta K J s)) := by
 classical
 let I := FractionalIdeal.mk0 K J
 let n:ℝ := Module.finrank ℚ K
 let c := mixedThetaCovolume K I
 let F := fun y:realSpace K ↦ Complex.exp ((n:ℂ) * s * (y w₀:ℂ)) *
   (fractionalShapeIdealTheta K I (NumberField.mixedEmbedding.fundamentalCone.expMapBasis y)
     (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) - 1)
 have hn:0 < n := by dsimp [n]; exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
 have hc:0 < c := cov_pos K J
 have hi:IntegrableOn F (DedekindZetaZeroFree.Theta.unitFundamentalParamSet K) :=
   integrableOn_fractionalShapeIdealTheta_logMellin K J hs
 have hip:Integrable (fun p:ℝ × Angular K ↦ F (unitSlabCoordinates p.1 p.2))
     ((volume:Measure ℝ).prod ((volume:Measure (Angular K)).restrict (angularCube K))) := by
   have h := (integrableOn_radialSlab_iff F Set.univ).mp (by simpa using hi)
   unfold IntegrableOn at h
   rw [← Measure.prod_restrict, Measure.restrict_univ] at h
   exact h
 have hcoord (a:ℝ) (u:Angular K) :
     fractionalShapeIdealTheta K I
       (NumberField.mixedEmbedding.fundamentalCone.expMapBasis (unitSlabCoordinates a u))
       (fun w ↦ ne_of_gt (NumberField.mixedEmbedding.fundamentalCone.expMapBasis_pos _ w)) =
       mixedRadialTheta K I (c * Real.exp (n * a)) u := by
   have ht:(Real.log (c * Real.exp (n * a)) - Real.log c) / n = a := by
     rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
     field_simp
     ring
   unfold mixedRadialTheta
   congr 1
   unfold mixedThetaShape
   change _ = NumberField.mixedEmbedding.fundamentalCone.expMapBasis
     (angularLift K u + radialLift K ((Real.log (c * Real.exp (n * a)) - Real.log c) / n))
   rw [ht, slab_coords]
 have hinner (a:ℝ):(∫ u in angularCube K, F (unitSlabCoordinates a u)) =
     Complex.exp ((n:ℂ) * s * a) * (mixedAngularAverage K I (c * Real.exp (n * a)) - 1) := by
   have ht:0 < c * Real.exp (n * a) := mul_pos hc (Real.exp_pos _)
   rw [mixedAngularAverage_sub_one K I _ ht, ← integral_const_mul]
   apply setIntegral_congr_fun (measurableSet_unitAngularParamSet (K := K))
   intro u hu
   dsimp [F]
   rw [unitSlabCoordinates_apply_w₀, hcoord]
 have havg := hip.integral_prod_left
 have hi':Integrable (fun a:ℝ ↦ Complex.exp ((n:ℂ) * s * a) *
     (mixedAngularAverage K I (c * Real.exp (n * a)) - 1)) := by
   simpa only [hinner] using havg
 have hm := log_mellin (fun t ↦ mixedAngularAverage K I t - 1) s hc hn hi'
 have hint := setIntegral_unitFundamentalParamSet_eq_radialAngular F hi
 change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) =
   ∫ a:ℝ, ∫ u in angularCube K, F (unitSlabCoordinates a u) at hint
 simp only [hinner] at hint
 rw [← hint] at hm
 have hcone := setIntegral_fractionalShapeIdealTheta_logMellin K J hs
 change (∫ y in DedekindZetaZeroFree.Theta.unitFundamentalParamSet K, F y) = _ at hcone
 rw [hcone] at hm
 exact hm
private theorem cov_cpow (K:Type) [Field K] [NumberField K]
   (J:(Ideal (𝓞 K))⁰) (s:ℂ) :
   (mixedThetaCovolume K (FractionalIdeal.mk0 K J):ℂ) ^ s =
     (Ideal.absNorm (J:Ideal (𝓞 K)):ℂ) ^ s *
       (((|discr K|:ℤ):ℂ) ^ (s / 2)) := by
 have hN:0 < (Ideal.absNorm (J:Ideal (𝓞 K)):ℝ) := by
   exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors J)
 have hD:0 < |(discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
 unfold mixedThetaCovolume
 rw [FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm]
 rw [Complex.ofReal_mul, Rat.cast_natCast]
 change (((Ideal.absNorm (J:Ideal (𝓞 K)):ℝ):ℂ) *
   (Real.sqrt |(discr K:ℝ)|:ℂ)) ^ s = _
 rw [Complex.mul_cpow_ofReal_nonneg hN.le (Real.sqrt_nonneg _)]
 congr 1
 rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hD).ne'),
   ← Complex.ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt hD.le]
 have hd:((|discr K|:ℤ):ℂ) = Complex.ofReal |(discr K:ℝ)| := by norm_cast
 rw [hd, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'),
   ← Complex.ofReal_log hD.le]
 congr 1
 push_cast
 ring

private theorem normalized_calibration (K:Type) [Field K] [NumberField K]
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   (alpha K:ℂ) *
     ((Module.finrank ℚ K:ℂ) *
       (mixedThetaCovolume K (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)):ℂ) ^ s *
       ((2:ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K):ℤ)) /
         ((Module.finrank ℚ K:ℂ) * (Units.regulator K:ℂ)) *
         Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
         fundamentalConeZeta K (inverseClassIdealRepresentative K C) s)) =
       zetaGammaFactor K s * partialDedekindZeta K C s := by
 have hn:(Module.finrank ℚ K:ℂ) ≠ 0 := by
   exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
 have hr:(Units.regulator K:ℂ) ≠ 0 := by
   exact_mod_cast (Units.regulator_pos K).ne'
 have hw:(Units.torsionOrder K:ℂ) ≠ 0 := by
   exact_mod_cast Units.torsionOrder_ne_zero K
 rw [partialDedekindZeta_eq_normalized_fundamentalConeZeta K C hs,
   cov_cpow K _ s]
 unfold alpha zetaGammaFactor
 push_cast
 rw [← Nat.cast_add (R := ℤ), zpow_neg, zpow_natCast]
 field_simp [hn, hr, hw]

theorem hasMellin_classTheta (K:Type) [Field K] [NumberField K]
   (C:ClassGroup (𝓞 K)) {s:ℂ} (hs:1 < s.re) :
   HasMellin
     (fun t:ℝ ↦ (alpha K:ℂ) *
       (mixedAngularAverage K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
     s (zetaGammaFactor K s * partialDedekindZeta K C s) := by
 have hm := class_centered_mellin K (inverseClassIdealRepresentative K C) hs
 have hscalar := hasMellin_const_smul hm.1 (alpha K:ℂ)
 change HasMellin _ s ((alpha K:ℂ) * _) at hscalar
 rw [hm.2, normalized_calibration K C hs] at hscalar
 exact hscalar

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical MeasureTheory NumberField
open NumberField.mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type*) [Field K] [NumberField K]

open NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem

private theorem centeredCovolume_pos (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   0 < mixedThetaCovolume K I := by
 have hI:0 < FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K) :=
   lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm
     (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
 have hd:0 < |(discr K:ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
 exact mul_pos (by exact_mod_cast hI) (Real.sqrt_pos.mpr hd)

private theorem centeredShape_prod (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (ht:0 < t) (u:Angular K) :
   (∏ w:{w:InfinitePlace K // IsReal w}, mixedThetaShape K I t u w.1) *
     ∏ w:{w:InfinitePlace K // IsComplex w}, (mixedThetaShape K I t u w.1)^2 =
       t / mixedThetaCovolume K I := by
 have hn:(Module.finrank ℚ K:ℝ) ≠ 0 := by
   exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K)).ne'
 have hp := prod_expMapBasis_pow (angularLift K u +
   radialLift K ((Real.log t - Real.log (mixedThetaCovolume K I)) /
     (Module.finrank ℚ K:ℝ)))
 rw [prod_eq_prod_mul_prod] at hp
 simp only [mult_isReal, mult_isComplex, pow_one] at hp
 change _ = _ at hp
 rw [show (angularLift K u + radialLift K
     ((Real.log t - Real.log (mixedThetaCovolume K I)) /
       (Module.finrank ℚ K:ℝ))) w₀ =
     (Real.log t - Real.log (mixedThetaCovolume K I)) /
       (Module.finrank ℚ K:ℝ) by simp [angularLift, radialLift]] at hp
 rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn, Real.exp_sub,
   Real.exp_log ht, Real.exp_log (centeredCovolume_pos K I)] at hp
 exact hp

theorem covolume_shapeIdealLattice_mixedThetaShape
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:Angular K) :
   ZLattice.covolume
     (shapeIdealLattice K I (mixedThetaShape K I t u)
       (fun v ↦ ne_of_gt (expMapBasis_pos _ v))) volume = t := by
 rw [covolume_shapeIdealLattice, centeredShape_prod K I t ht u,
   abs_of_pos (div_pos ht (centeredCovolume_pos K I))]
 exact div_mul_cancel₀ t (ne_of_gt (centeredCovolume_pos K I))

private theorem centeredCovolume_dual (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) :
   mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
 have hI:(FractionalIdeal.absNorm (I:FractionalIdeal (𝓞 K)⁰ K):ℝ) ≠ 0 := by
   exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
 have hd:|(discr K:ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
 have hs := Real.sq_sqrt (abs_nonneg (discr K:ℝ))
 have hs0:Real.sqrt |(discr K:ℝ)| ≠ 0 := by
   exact ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hd)))
 unfold mixedThetaCovolume
 rw [absNorm_traceDualIdealUnit, absNorm_traceDual_one]
 push_cast
 rw [mul_inv_rev]
 field_simp
 nlinarith [hs]

private theorem centeredShape_inverse (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ)
   (t:ℝ) (u:Angular K) :
   (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
     mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
 have hx:angularLift K (-u) + radialLift K
     ((Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
       (Module.finrank ℚ K:ℝ)) =
     -(angularLift K u + radialLift K
       ((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) /
         (Module.finrank ℚ K:ℝ))) := by
   rw [centeredCovolume_dual, one_div, Real.log_inv, Real.log_inv]
   ext w
   simp only [Pi.add_apply, Pi.neg_apply, angularLift, radialLift]
   split_ifs <;> simp; ring
 unfold mixedThetaShape
 rw [hx, expMapBasis_apply, expMapBasis_apply, map_neg]
 ext w
 simp [expMap_apply, Real.exp_neg]

theorem mixedRadialTheta_poisson
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) (u:Angular K) :
   mixedRadialTheta K I (1 / t) u =
     (t:ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
 unfold mixedRadialTheta
 rw [fractionalShapeIdealTheta_poissonSummation,
   covolume_shapeIdealLattice_mixedThetaShape K I (1 / t) (one_div_pos.mpr ht) u]
 have hq := centeredShape_inverse K I t u
 simp_rw [hq]
 simp [NNReal.smul_def, max_eq_left (le_of_lt (inv_pos.mpr ht))]

theorem mixedAngularAverage_poisson
   (I:(FractionalIdeal (𝓞 K)⁰ K)ˣ) (t:ℝ) (ht:0 < t) :
   mixedAngularAverage K I (1 / t) =
     (t:ℂ) * mixedNegAngularAverage K (traceDualIdealUnit K I) t := by
 unfold mixedAngularAverage mixedNegAngularAverage
 simp_rw [mixedRadialTheta_poisson K I t ht]
 exact integral_const_mul _ _

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

theorem mixedThetaPair_primal_integrable (K:Type) [Field K] [NumberField K] :
   MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K:ℂ) *
     ∑ C:ClassGroup (𝓞 K), mixedAngularAverage K
       (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t) (Set.Ioi 0) := by
 apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
 intro s hs hsc
 apply MeasureTheory.Integrable.const_mul
 apply MeasureTheory.integrable_finsetSum
 intro C _
 exact (locallyIntegrableOn_mixedAngularAverage K
   (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))).integrableOn_compact_subset
     hs hsc

theorem mixedThetaPair_dual_integrable (K:Type) [Field K] [NumberField K] :
   MeasureTheory.LocallyIntegrableOn (fun t ↦ (alpha K:ℂ) *
     ∑ C:ClassGroup (𝓞 K), mixedNegAngularAverage K
       (traceDualIdealUnit K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t) (Set.Ioi 0) := by
 apply (MeasureTheory.locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
 intro s hs hsc
 apply MeasureTheory.Integrable.const_mul
 apply MeasureTheory.integrable_finsetSum
 intro C _
 exact (locallyIntegrableOn_mixedNegAngularAverage K
   (traceDualIdealUnit K
     (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)))).integrableOn_compact_subset
       hs hsc

def mixedThetaPair (K:Type) [Field K] [NumberField K]:WeakFEPair ℂ where
 f := fun t ↦ (alpha K:ℂ) *
   ∑ C:ClassGroup (𝓞 K),
     mixedAngularAverage K
       (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t
 g := fun t ↦ (alpha K:ℂ) *
   ∑ C:ClassGroup (𝓞 K),
     mixedNegAngularAverage K
       (traceDualIdealUnit K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) t
 k := 1
 ε := 1
 f₀ := (alpha K:ℂ) * (Fintype.card (ClassGroup (𝓞 K)):ℂ)
 g₀ := (alpha K:ℂ) * (Fintype.card (ClassGroup (𝓞 K)):ℂ)
 hk := by norm_num
 hε := by norm_num
 hf_int := mixedThetaPair_primal_integrable K
 hg_int := mixedThetaPair_dual_integrable K
 h_feq := by
   intro x hx
   simp only [Real.rpow_one, one_mul, smul_eq_mul]
   simp_rw [mixedAngularAverage_poisson K _ x hx]
   rw [← Finset.mul_sum]
   ring
 hf_top := by
   intro r
   have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
     (fun C _ ↦ mixedAngularAverage_isBigO_rpow K
       (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) r)).const_mul_left
         (alpha K:ℂ)
   simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
     Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h
 hg_top := by
   intro r
   have h := (Asymptotics.IsBigO.sum (s := Finset.univ)
     (fun C _ ↦ mixedNegAngularAverage_isBigO_rpow K
       (traceDualIdealUnit K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C))) r)).const_mul_left
           (alpha K:ℂ)
   simpa only [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
     Finset.card_univ, nsmul_eq_mul, mul_one, mul_sub] using h

@[simp] theorem mixedThetaPair_k (K:Type) [Field K] [NumberField K] :
   (mixedThetaPair K).k = 1 := rfl

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

noncomputable section

open Classical NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.AbelianQuotient.Theta

private lemma mixedThetaPair_f (K:Type) [Field K] [NumberField K] :
   (mixedThetaPair K).f = fun t => (alpha K:ℂ) *
     ∑ C:ClassGroup (𝓞 K),
       mixedAngularAverage K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t := rfl

private lemma mixedThetaPair_f0 (K:Type) [Field K] [NumberField K] :
   (mixedThetaPair K).f₀ = (alpha K:ℂ) * (Fintype.card (ClassGroup (𝓞 K)):ℂ) := rfl

private lemma hasMellin_finset_sum {s:ℂ} {ι:Type*} (t:Finset ι)
   (f:ι → ℝ → ℂ) (m:ι → ℂ)
   (h:∀ i ∈ t, HasMellin (f i) s (m i)) :
   HasMellin (fun x => ∑ i ∈ t, f i x) s (∑ i ∈ t, m i) := by
 classical
 induction t using Finset.induction with
 | empty =>
     constructor
     · show MeasureTheory.IntegrableOn (fun t:ℝ => (t:ℂ) ^ (s - 1) • (0:ℂ)) (Set.Ioi 0)
       simp
     · simp [mellin]
 | insert a t ha ih =>
     have hfa := h a (Finset.mem_insert_self a t)
     have hft:∀ i ∈ t, HasMellin (f i) s (m i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
     have ih' := ih hft
     have hadd := hasMellin_add hfa.1 ih'.1
     rw [hfa.2, ih'.2] at hadd
     convert hadd using 2
     · exact Finset.sum_insert ha
     · exact Finset.sum_insert ha

theorem hasMellin_mixedThetaPair (K:Type) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re) :
   HasMellin (fun t:ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀)
     s (zetaGammaFactor K s * NumberField.dedekindZeta K s) := by

 have hfun:(fun t:ℝ ↦ (mixedThetaPair K).f t - (mixedThetaPair K).f₀) =
     (fun t => ∑ C:ClassGroup (𝓞 K), (alpha K:ℂ) *
       (mixedAngularAverage K
         (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1)) := by
   rw [mixedThetaPair_f, mixedThetaPair_f0]
   funext t
   conv_rhs => rw [← Finset.mul_sum, Finset.sum_sub_distrib]
   rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
   ring
 rw [hfun]

 have h := hasMellin_finset_sum (Finset.univ:Finset (ClassGroup (𝓞 K)))
   (fun C t => (alpha K:ℂ) *
     (mixedAngularAverage K
       (FractionalIdeal.mk0 K (inverseClassIdealRepresentative K C)) t - 1))
   (fun C => zetaGammaFactor K s * partialDedekindZeta K C s)
   (fun C _ => hasMellin_classTheta K C hs)

 rw [show (∑ C:ClassGroup (𝓞 K), zetaGammaFactor K s * partialDedekindZeta K C s)
     = zetaGammaFactor K s * NumberField.dedekindZeta K s by
   rw [← Finset.mul_sum, sum_partialDedekindZeta K hs]] at h
 exact h

end DedekindZetaZeroFree.AbelianQuotient.Theta

end

end

section

open MeasureTheory

namespace DedekindZetaZeroFree.Hecke

theorem periodicCubeIntegral_translation {ι:Type*} [Fintype ι]
   (f:(ι → ℝ) → ℂ) (_hf:Continuous f)
   (hperiodic:∀ (z:ι → ℤ) (u:ι → ℝ),
     f (u + fun i => (z i:ℝ)) = f u) :
   ∀ d:ι → ℝ,
     (∫ u in Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1), f (u + d)) =
       ∫ u in Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1), f u := by
 intro d
 classical
 let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
 let Q := Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1)
 have hQ:IsAddFundamentalDomain L Q volume := by
   simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
     ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume:Measure (ι → ℝ))
 let:VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
   (measurePreserving_add_left volume (g:ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
 have hf:∀ (g:L) u, f (g +ᵥ u) = f u := by
   intro g u
   have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
   choose z hz using hg
   have heq:(g:ι → ℝ) = fun i => (z i:ℝ) := by
     ext i
     simpa using (hz i).symm
   change f ((g:ι → ℝ) + u) = f u
   rw [heq, add_comm]
   exact hperiodic z u
 let e:(ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.addRight d
 have he:MeasurePreserving e volume volume :=
   ⟨e.measurable, by simpa [e] using map_add_right_eq_self volume d⟩
 have hT:IsAddFundamentalDomain L (e '' Q) volume := by
   apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.refl L) ?_
   · exact (measurePreserving_add_right volume (-d)).quasiMeasurePreserving
   · intro g x
     change ((g:ι → ℝ) + x) + d = (g:ι → ℝ) + (x + d)
     exact add_assoc _ _ _
 calc
   _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
   _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

theorem periodicCubeIntegral_negation {ι:Type*} [Fintype ι]
   (f:(ι → ℝ) → ℂ) (_hf:Continuous f)
   (hperiodic:∀ (z:ι → ℤ) (u:ι → ℝ),
     f (u + fun i => (z i:ℝ)) = f u) :
   (∫ u in Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1), f (-u)) =
     ∫ u in Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1), f u := by
 classical
 let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))
 let Q := Set.univ.pi (fun _:ι => Set.Ico (0:ℝ) 1)
 have hQ:IsAddFundamentalDomain L Q volume := by
   simpa [L, Q, ZSpan.fundamentalDomain_pi_basisFun] using
     ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) (volume:Measure (ι → ℝ))
 let:VAddInvariantMeasure L (ι → ℝ) volume := ⟨fun g s hs =>
   (measurePreserving_add_left volume (g:ι → ℝ)).measure_preimage hs.nullMeasurableSet⟩
 have hf:∀ (g:L) u, f (g +ᵥ u) = f u := by
   intro g u
   have hg := ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ g).mp g.prop
   choose z hz using hg
   have heq:(g:ι → ℝ) = fun i => (z i:ℝ) := by
     ext i
     simpa using (hz i).symm
   change f ((g:ι → ℝ) + u) = f u
   rw [heq, add_comm]
   exact hperiodic z u
 let e:(ι → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.neg (ι → ℝ)
 have he:MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
 have hT:IsAddFundamentalDomain L (e '' Q) volume := by
   apply hQ.image_of_equiv e.toEquiv ?_ (Equiv.neg L) ?_
   · exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving
   · intro g x
     change -(-(g:ι → ℝ) + x) = (g:ι → ℝ) + -x
     simp [add_comm]
 calc
   _ = ∫ u in e '' Q, f u := (he.setIntegral_image_emb e.measurableEmbedding f Q).symm
   _ = ∫ u in Q, f u := hT.setIntegral_eq hQ hf

end DedekindZetaZeroFree.Hecke

end

section

open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open Classical NumberField.InfinitePlace NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding.fundamentalCone
open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem covariance_exp_add {F:Type} [Field F] [NumberField F]
   (x y:mixedEmbedding.realSpace F) :
   expMapBasis (x + y) = expMapBasis x * expMapBasis y := by
 simp only [expMapBasis_apply, map_add, expMap_add]

private theorem covariance_covolume_pos {F:Type} [Field F] [NumberField F]
   (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ):0 < mixedThetaCovolume F I := by
 apply mul_pos
 · exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
     (Ne.symm (fun h => Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)))
 · apply Real.sqrt_pos.mpr
   exact abs_pos.mpr (by exact_mod_cast discr_ne_zero F)

private theorem covariance_reindex {F:Type} [Field F] [NumberField F]
   (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (a:Fˣ)
   (hJ:(J:FractionalIdeal (𝓞 F)⁰ F) =
     FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F) * (I:FractionalIdeal (𝓞 F)⁰ F))
   (f:F → ℂ) :
   (∑' x:↥((J:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F), f (x:F)) =
   ∑' x:↥((I:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F), f ((a:F) * x) := by
 have h := FractionalIdeal.eq_spanSingleton_mul.mp hJ
 let m:↥((I:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F) →
     ↥((J:FractionalIdeal (𝓞 F)⁰ F):Submodule (𝓞 F) F) :=
   fun x => ⟨(a:F) * x, h.2 x x.2⟩
 have hm:Function.Bijective m := by
   constructor
   · intro x y hxy
     apply Subtype.ext
     exact mul_left_cancel₀ (Units.ne_zero a) (congrArg Subtype.val hxy)
   · intro y
     obtain ⟨x, hx, he⟩ := h.1 y y.2
     exact ⟨⟨x, hx⟩, Subtype.ext he⟩
 exact ((Equiv.ofBijective m hm).tsum_eq (fun x => f (x:F))).symm

theorem principalCenteredShapeCovariance (F:Type) [Field F] [NumberField F]
   (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (a:Fˣ)
   (hJ:(J:FractionalIdeal (𝓞 F)⁰ F) =
     FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F) *
       (I:FractionalIdeal (𝓞 F)⁰ F)) :
   ∃ d:DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
     ∀ t:ℝ, 0 < t →
       ∀ u:DedekindZetaZeroFree.AbelianQuotient.Theta.Angular F,
         DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F J t u =
           DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta F I t (u + d) := by
 classical
 let A:mixedEmbedding.realSpace F := fun v => v (a:F)
 let L:mixedEmbedding.realSpace F := expMapBasis.symm A
 have hA:∀ v, 0 < A v := by
   intro v
   exact InfinitePlace.pos_iff.mpr (Units.ne_zero a)
 have hL:expMapBasis L = A := by
   apply expMapBasis.right_inv
   change A ∈ expMap.target
   rw [expMap_target]
   exact Set.mem_univ_pi.mpr hA
 let N:ℝ := (|(Algebra.norm ℚ) (a:F)|:ℚ)
 have hN:0 < N := by
   dsimp [N]
   exact_mod_cast (abs_pos.mpr
     (show (Algebra.norm ℚ) (a:F) ≠ 0 from Algebra.norm_ne_zero_iff.mpr (Units.ne_zero a)))
 have hrad:L w₀ = Real.log N / (Module.finrank ℚ F:ℝ) := by
   have hp := prod_expMapBasis_pow L
   rw [hL, prod_eq_abs_norm] at hp
   have hl := congrArg Real.log hp
   rw [Real.log_pow, Real.log_exp] at hl
   dsimp [N]
   exact (eq_div_iff (by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne')).mpr
     (by linarith)
 have hc:mixedThetaCovolume F J = N * mixedThetaCovolume F I := by
   unfold mixedThetaCovolume
   rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton]
   dsimp [N]
   push_cast
   ring
 let d:Angular F := fun v => L v
 refine ⟨d, ?_⟩
 intro t ht u
 have hcoords :
     angularLift F (u + d) + radialLift F
         ((Real.log t - Real.log (mixedThetaCovolume F I)) / (Module.finrank ℚ F:ℝ)) =
     (angularLift F u + radialLift F
         ((Real.log t - Real.log (mixedThetaCovolume F J)) / (Module.finrank ℚ F:ℝ))) + L := by
   have hlog:Real.log (mixedThetaCovolume F J) =
       Real.log N + Real.log (mixedThetaCovolume F I) := by
     rw [hc, Real.log_mul hN.ne' (covariance_covolume_pos I).ne']
   funext v
   by_cases hv:v = w₀
   · subst v
     simp only [Pi.add_apply, angularLift, radialLift, dite_true, ite_true]
     rw [hlog, hrad]
     ring
   · simp only [Pi.add_apply, angularLift, radialLift, dif_neg hv, if_neg hv,
       add_zero, d]
 have hs:mixedThetaShape F I t (u + d) =
     (fun v => mixedThetaShape F J t u v * v (a:F)) := by
   unfold mixedThetaShape
   rw [hcoords, covariance_exp_add, hL]
   rfl
 unfold mixedRadialTheta
 rw [fractionalShapeIdealTheta_eq_tsum_mixedGaussian,
   fractionalShapeIdealTheta_eq_tsum_mixedGaussian]
 rw [covariance_reindex I J a hJ (fun x => mixedGaussian F x (mixedThetaShape F J t u))]
 apply tsum_congr
 intro x
 unfold mixedGaussian
 congr 3
 apply Finset.sum_congr rfl
 intro v _
 rw [map_mul, hs]
 ring

end DedekindZetaZeroFree.Hecke

end

section

open NumberField
open scoped nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

open DedekindZetaZeroFree.AbelianQuotient.Theta

private theorem continuous_class_slice (F:Type) [Field F] [NumberField F]
   (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ) (ht:0 < t) :
   Continuous (mixedRadialTheta F I t) := by
 change Continuous ((fun p:ℝ × Angular F ↦ mixedRadialTheta F I p.1 p.2) ∘
   (fun u:Angular F ↦ (t, u)))
 exact (continuousOn_mixedRadialTheta F I).comp_continuous
   (continuous_const.prodMk continuous_id) (fun _ ↦ ⟨ht, Set.mem_univ _⟩)

private theorem periodic_slice (F:Type) [Field F] [NumberField F]
   (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ)
   (z:{v:InfinitePlace F // v ≠ Units.dirichletUnitTheorem.w₀} → ℤ)
   (u:Angular F) :
   mixedRadialTheta F I t (u + fun i => (z i:ℝ)) = mixedRadialTheta F I t u := by
 classical
 have h:angularLift F (u + fun i => (z i:ℝ)) =
     angularLift F u + DedekindZetaZeroFree.Theta.unitCoordinateShift z := by
   ext v
   by_cases hv:v = Units.dirichletUnitTheorem.w₀ <;>
     simp [angularLift, DedekindZetaZeroFree.Theta.unitCoordinateShift, hv]
 simpa only [mixedRadialTheta, mixedThetaShape, h, add_right_comm] using
   fractionalShapeIdealTheta_expMapBasis_add_unitCoordinateShift F I
     (angularLift F u + radialLift F ((Real.log t - Real.log (mixedThetaCovolume F I)) /
       (Module.finrank ℚ F:ℝ))) z

private theorem principal_of_class (F:Type) [Field F] [NumberField F]
   (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ)
   (hclass:ClassGroup.mk F I = ClassGroup.mk F J) :
   ∃ a:Fˣ, (J:FractionalIdeal (𝓞 F)⁰ F) =
     FractionalIdeal.spanSingleton (𝓞 F)⁰ (a:F) * (I:FractionalIdeal (𝓞 F)⁰ F) := by
 have hq := congrArg (ClassGroup.equiv F) hclass
 simp only [ClassGroup.equiv_mk, FractionalIdeal.canonicalEquiv_self] at hq
 have hq':QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range I =
     QuotientGroup.mk' (toPrincipalIdeal (𝓞 F) F).range J := hq
 rw [QuotientGroup.mk'_eq_mk'] at hq'
 rcases hq' with ⟨a, ⟨b, rfl⟩, ha⟩
 refine ⟨b, ?_⟩
 simpa only [Units.val_mul, coe_toPrincipalIdeal, mul_comm] using
   (congrArg (fun U:(FractionalIdeal (𝓞 F)⁰ F)ˣ => (U:FractionalIdeal (𝓞 F)⁰ F)) ha).symm

theorem mixedAngularAverage_class_invariant (F:Type) [Field F] [NumberField F]
   (I J:(FractionalIdeal (𝓞 F)⁰ F)ˣ)
   (hclass:ClassGroup.mk F I = ClassGroup.mk F J)
   (t:ℝ) (ht:0 < t) :
   DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t =
     DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F J t := by
 classical
 obtain ⟨a, ha⟩ := principal_of_class F I J hclass
 obtain ⟨d, hd⟩ := principalCenteredShapeCovariance F I J a ha
 unfold mixedAngularAverage
 simp_rw [hd t ht]
 exact (periodicCubeIntegral_translation (mixedRadialTheta F I t)
   (continuous_class_slice F I t ht) (periodic_slice F I t) d).symm

theorem mixedNegAngularAverage_eq_mixedAngularAverage
   (F:Type) [Field F] [NumberField F]
   (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) (t:ℝ) (ht:0 < t) :
   DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F I t =
     DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F I t := by
 classical
 exact periodicCubeIntegral_negation (mixedRadialTheta F I t)
   (continuous_class_slice F I t ht) (periodic_slice F I t)

end DedekindZetaZeroFree.Hecke

end

section

noncomputable section

open scoped NumberField nonZeroDivisors

namespace DedekindZetaZeroFree.Hecke

def principalTraceDualClass (F:Type) [Field F] [NumberField F]:ClassGroup (𝓞 F) :=
 ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1)

theorem mk_traceDualIdealUnit (F:Type) [Field F] [NumberField F]
   (I:(FractionalIdeal (𝓞 F)⁰ F)ˣ) :
   ClassGroup.mk F (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I) =
     principalTraceDualClass F * (ClassGroup.mk F I)⁻¹ := by
 have h:DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F I =
     DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F 1 * I⁻¹ := by
   apply Units.ext
   simpa using
     DedekindZetaZeroFree.AbelianQuotient.Theta.coe_traceDualIdealUnit_eq_dual_one_mul_inv F I
 rw [h, map_mul, map_inv]
 rfl

def principalTraceDualClassEquiv (F:Type) [Field F] [NumberField F] :
   ClassGroup (𝓞 F) ≃ ClassGroup (𝓞 F) where
 toFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
 invFun C := (principalTraceDualClass F)⁻¹ * C⁻¹
 left_inv := by
   intro C
   simp [mul_inv_rev, mul_comm]
 right_inv := by
   intro C
   simp [mul_inv_rev, mul_comm]

@[simp] theorem principalTraceDualClassEquiv_apply (F:Type) [Field F] [NumberField F]
   (C:ClassGroup (𝓞 F)) :
   principalTraceDualClassEquiv F C = (principalTraceDualClass F)⁻¹ * C⁻¹ := rfl


theorem mk_traceDual_inverseClassIdealRepresentative (F:Type) [Field F] [NumberField F]
   (C:ClassGroup (𝓞 F)) :
   ClassGroup.mk F
     (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
       (FractionalIdeal.mk0 F
         (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) =
   ClassGroup.mk F
     (FractionalIdeal.mk0 F
       (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
         (principalTraceDualClassEquiv F C))) := by
 rw [mk_traceDualIdealUnit, ClassGroup.mk_mk0, ClassGroup.mk_mk0]
 simp [DedekindZetaZeroFree.AbelianQuotient.Theta.mk0_inverseClassIdealRepresentative,
   mul_inv_rev, mul_comm]

end DedekindZetaZeroFree.Hecke

end

end

section

namespace DedekindZetaZeroFree.Hecke

theorem mixedThetaPair_selfdual (F:Type) [Field F] [NumberField F] :
   ∀ t:ℝ, 0 < t →
     (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f t =
       (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g t := by
 intro t ht
 change (_:ℂ) * ∑ C:ClassGroup (NumberField.RingOfIntegers F),
     DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
       (FractionalIdeal.mk0 F
         (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t =
   (_:ℂ) * ∑ C:ClassGroup (NumberField.RingOfIntegers F),
     DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage F
       (DedekindZetaZeroFree.AbelianQuotient.Theta.traceDualIdealUnit F
         (FractionalIdeal.mk0 F
           (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C))) t
 congr 1
 symm
 calc
   _ = ∑ C:ClassGroup (NumberField.RingOfIntegers F),
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
         (FractionalIdeal.mk0 F
           (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F
             (principalTraceDualClassEquiv F C))) t := by
     apply Finset.sum_congr rfl
     intro C _
     rw [mixedNegAngularAverage_eq_mixedAngularAverage F _ t ht]
     exact mixedAngularAverage_class_invariant F _ _
       (mk_traceDual_inverseClassIdealRepresentative F C) t ht
   _ = _ := (principalTraceDualClassEquiv F).sum_comp
     (fun C ↦ DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage F
       (FractionalIdeal.mk0 F
         (DedekindZetaZeroFree.AbelianQuotient.Theta.inverseClassIdealRepresentative F C)) t)




end DedekindZetaZeroFree.Hecke

end

section

namespace DedekindZetaZeroFree.Hecke

theorem mixedThetaPair_global_selfDual (F:Type) [Field F] [NumberField F] :
   (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g =
     (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f := by
 funext t
 calc
   (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g t =
       (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).g
         (Real.exp (Real.log t)) := by
     simp only [DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedNegAngularAverage,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaShape, Real.log_exp]
   _ = (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f
         (Real.exp (Real.log t)) :=
     (mixedThetaPair_selfdual F _ (Real.exp_pos _)).symm
   _ = (DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair F).f t := by
     simp only [DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaPair,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedAngularAverage,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedRadialTheta,
       DedekindZetaZeroFree.AbelianQuotient.Theta.mixedThetaShape, Real.log_exp]

end DedekindZetaZeroFree.Hecke

end

namespace OMA.DedekindReflection

open Complex Filter NumberField NumberField.InfinitePlace Set MeasureTheory Asymptotics
open scoped Topology NumberField

variable (K:Type*) [Field K] [NumberField K]

noncomputable def archFactor (s:ℂ):ℂ :=
 exp (s * (Real.log (discr K).natAbs / 2:ℝ)) *
   Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K

theorem archFactor_ne_zero {s:ℂ} (hs:0 < s.re):archFactor K s ≠ 0 := by
 have hR := Gammaℝ_ne_zero_of_re_pos hs
 have hC:Gammaℂ s ≠ 0 := by
   rw [← Gammaℝ_mul_Gammaℝ_add_one]
   exact mul_ne_zero hR (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
 exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (pow_ne_zero _ hR)) (pow_ne_zero _ hC)

theorem differentiable_inv_archFactor:Differentiable ℂ (fun s => (archFactor K s)⁻¹) := by
 simp only [archFactor, mul_inv, ← inv_pow, ← Complex.exp_neg]
 exact ((by fun_prop:Differentiable ℂ
   (fun s:ℂ => exp (-(s * (Real.log (discr K).natAbs / 2:ℝ))))).mul
     (differentiable_Gammaℝ_inv.pow _)).mul (differentiable_Gammaℂ_inv.pow _)

structure EntireCompletion where
 xi:ℂ → ℂ
 entire:Differentiable ℂ xi
 reflect (s:ℂ):xi (1 - s) = xi s
 series (s:ℂ) (hs:1 < s.re) :
   xi s = s * (s - 1) * (archFactor K s * dedekindZeta K s)

theorem EntireCompletion.agrees (X:EntireCompletion K) {Z:ℂ → ℂ}
   (hZ:ERH.IsDedekindZeta K Z) :
   EqOn (fun s => s * (s - 1) * Z s) (fun s => (archFactor K s)⁻¹ * X.xi s) {1}ᶜ := by
 have hL:AnalyticOnNhd ℂ (fun s => s * (s - 1) * Z s) ({1}ᶜ:Set ℂ) :=
   (analyticOnNhd_id.mul (analyticOnNhd_id.sub analyticOnNhd_const)).mul
     (hZ.1.analyticOnNhd isOpen_compl_singleton)
 have hR := ((differentiable_inv_archFactor K).mul X.entire).differentiableOn
     (s := ({1}ᶜ:Set ℂ)) |>.analyticOnNhd isOpen_compl_singleton
 apply hL.eqOn_of_preconnected_of_eventuallyEq hR
   (isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
   (show (2:ℂ) ∈ ({1}ᶜ:Set ℂ) by norm_num)
 filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
   (show 1 < (2:ℂ).re by norm_num)] with s hs
 change _ = (archFactor K s)⁻¹ * X.xi s
 rw [X.series s hs, hZ.2 s hs]
 field_simp [archFactor_ne_zero K (zero_lt_one.trans hs)]

theorem EntireCompletion.eq_completed (X:EntireCompletion K) {Z:ℂ → ℂ}
   (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hpos:0 < s.re) (hs:s ≠ 1) :
   X.xi s = s * (s - 1) * archFactor K s * Z s := by
 have he := X.agrees K hZ (show s ∈ ({1}ᶜ:Set ℂ) from hs)
 dsimp only at he
 field_simp [archFactor_ne_zero K hpos] at he
 linear_combination -he

theorem EntireCompletion.functional_equation (X:EntireCompletion K) {Z:ℂ → ℂ}
   (hZ:ERH.IsDedekindZeta K Z) {s:ℂ} (hs:0 < s.re) (hs':s.re < 1) :
   archFactor K (1 - s) * Z (1 - s) = archFactor K s * Z s := by
 have ht:0 < (1 - s).re := by simp; linarith
 have ht':(1 - s).re < 1 := by simp; linarith
 have hs1:s ≠ 1 := fun h => by simp [h] at hs'
 have ht1:1 - s ≠ 1 := fun h => by simp [h] at ht'
 have he := X.reflect s
 rw [X.eq_completed K hZ ht ht1, X.eq_completed K hZ hs hs1] at he
 apply mul_left_cancel₀ (mul_ne_zero (ne_zero_of_re_pos hs) (sub_ne_zero.mpr hs1) :
   s * (s - 1) ≠ 0)
 linear_combination he

end OMA.DedekindReflection

namespace OMA.DedekindReflection

open Complex MeasureTheory NumberField NumberField.InfinitePlace Set
open scoped Topology NumberField nonZeroDivisors
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.AbelianQuotient.Theta

variable (K:Type) [Field K] [NumberField K]

theorem gammaFactor_eq (s:ℂ):zetaGammaFactor K s = archFactor K s := by
 have hD:0 < ((discr K).natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hd:((|discr K|:ℤ):ℂ) = (((discr K).natAbs:ℝ):ℂ) := by
   calc
     ((|discr K|:ℤ):ℂ) = (((discr K).natAbs:ℤ):ℂ) :=
       congrArg (fun n:ℤ => (n:ℂ)) (Int.natCast_natAbs _).symm
     _ = _ := by simp only [Int.cast_natCast, Complex.ofReal_natCast]
 rw [zetaGammaFactor, archFactor, hd,
   Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hD.ne'), ← Complex.ofReal_log hD.le]
 push_cast
 ring_nf

noncomputable def dedekindEntireCompletion:EntireCompletion K := by
 let P := mixedThetaPair K
 have hg:P.g = P.f := DedekindZetaZeroFree.Hecke.mixedThetaPair_global_selfDual K
 have hsym (s:ℂ):P.symm.Λ₀ s = P.Λ₀ s := by
   simp only [WeakFEPair.Λ₀, WeakFEPair.f_modif, WeakFEPair.symm, hg,
     show P.ε = 1 from rfl, show P.g₀ = P.f₀ from rfl, inv_one]
 refine ⟨fun s => s * (s - 1) * P.Λ₀ s + P.f₀,
   ((differentiable_id.mul (differentiable_id.sub_const _)).mul P.differentiable_Λ₀).add_const _, ?_, ?_⟩
 · intro s
   have he:P.Λ₀ (1 - s) = P.Λ₀ s := by
     simpa only [show P.k = 1 from rfl, show P.ε = 1 from rfl, ofReal_one, one_smul, hsym]
       using P.functional_equation₀ s
   rw [he]
   ring
 · intro s hs
   have hΛ:P.Λ s = archFactor K s * dedekindZeta K s := by
     rw [← gammaFactor_eq]
     exact (P.hasMellin (s := s) (by simpa [P] using hs)).2.symm.trans
       (hasMellin_mixedThetaPair K hs).2
   have h₀:s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
   have h₁:1 - s ≠ 0 := sub_ne_zero.mpr (fun e => by simp [← e] at hs)
   have he:P.Λ₀ s = archFactor K s * dedekindZeta K s +
       (1 / s) * P.f₀ + (1 / (1 - s)) * P.f₀ := by
     simpa only [hΛ, show P.k = 1 from rfl, show P.ε = 1 from rfl,
       show P.g₀ = P.f₀ from rfl, ofReal_one, smul_eq_mul] using P.Λ₀_eq s
   rw [he]
   field_simp [h₀, h₁]
   ring


end OMA.DedekindReflection

/- The Euler product and prime-ideal coefficients are adapted from Artin ii H1,
Chris Birkbeck and AINTLIB (3a12c285, c3bc9bfa), copyright 2026 Chris Birkbeck.
The boundary argument follows Michael Stoll and David Loeffler. Apache-2.0. -/

noncomputable section

namespace Elliott

open Polynomial Filter
open scoped Topology Classical

section AnalyticContinuation

open Asymptotics MeasureTheory Complex

private theorem euler_factor_log_nonneg {a:ℝ} (ha₀:0 ≤ a) (ha₁:a < 1) {z:ℂ} (hz:‖z‖ = 1) :
     0 ≤ 3 * (-log (1 - a)).re + 4 * (-log (1 - a * z)).re + (-log (1 - a * z ^ 2)).re := by
 have hac₀:‖(a:ℂ)‖ < 1 := by
   simpa only [Complex.norm_of_nonneg ha₀] using ha₁
 have hac₁:‖a * z‖ < 1 := by rwa [norm_mul, hz, mul_one]
 have hac₂:‖a * z ^ 2‖ < 1 := by rwa [norm_mul, norm_pow, hz, one_pow, mul_one]
 rw [← ((hasSum_re <| hasSum_taylorSeries_neg_log hac₀).mul_left 3).add
   ((hasSum_re <| hasSum_taylorSeries_neg_log hac₁).mul_left 4) |>.add
   (hasSum_re <| hasSum_taylorSeries_neg_log hac₂) |>.tsum_eq]
 refine tsum_nonneg fun n ↦ ?_
 simp only [← ofReal_pow, div_natCast_re, ofReal_re, mul_pow, mul_re, ofReal_im, zero_mul,
   sub_zero]
 rcases n.eq_zero_or_pos with rfl | hn
 · simp
 · simp only [← mul_div_assoc, ← add_div]
   refine div_nonneg ?_ n.cast_nonneg
   rw [← pow_mul, pow_mul', sq, mul_re, ← sq, ← sq, ← sq_norm_sub_sq_re, norm_pow, hz]
   convert! (show 0 ≤ 2 * a ^ n * ((z ^ n).re + 1) ^ 2 by positivity) using 1
   ring

theorem euler_product_norm_ge_one {ι:Type*} (a:ι → ℝ) (z:ι → ℂ)
   (ha:∀ i, 0 ≤ a i) (ha':∀ i, a i < 1) (hz:∀ i, ‖z i‖ = 1)
   (hs₀:Summable (fun i ↦ -log (1 - (a i:ℂ))))
   (hs₁:Summable (fun i ↦ -log (1 - (a i:ℂ) * z i)))
   (hs₂:Summable (fun i ↦ -log (1 - (a i:ℂ) * z i ^ 2))) :
   1 ≤ ‖exp (∑' i, -log (1 - (a i:ℂ))) ^ 3 *
     exp (∑' i, -log (1 - (a i:ℂ) * z i)) ^ 4 *
     exp (∑' i, -log (1 - (a i:ℂ) * z i ^ 2))‖ := by
 have h₀ := (hasSum_re hs₀.hasSum).summable.mul_left 3
 have h₁ := (hasSum_re hs₁.hasSum).summable.mul_left 4
 have h₂ := (hasSum_re hs₂.hasSum).summable
 simp only [← exp_nat_mul, Nat.cast_ofNat, ← exp_add, norm_exp, add_re, mul_re,
   re_ofNat, im_ofNat, zero_mul, sub_zero, Real.one_le_exp_iff]
 rw [re_tsum hs₀, re_tsum hs₁, re_tsum hs₂, ← tsum_mul_left, ← tsum_mul_left,
   ← h₀.tsum_add h₁, ← (h₀.add h₁).tsum_add h₂]
 exact tsum_nonneg fun i ↦ euler_factor_log_nonneg (ha i) (ha' i) (hz i)

theorem boundary_nonvanishing (Z:ℂ → ℂ) (t:ℝ)
   (hpole:(fun x:ℝ ↦ Z (1+x)) =O[𝓝[>] 0] fun x ↦ (1:ℂ) / x)
   (hd:DifferentiableAt ℂ Z (1 + I*t)) (hc:ContinuousAt Z (1 + 2*I*t))
   (hprod:∀ x:ℝ, 0 < x →
     1 ≤ ‖Z (1+x)^3 * Z (1+x+I*t)^4 * Z (1+x+2*I*t)‖):Z (1+I*t) ≠ 0 := by
 intro hz
 have hzero:(fun x:ℝ ↦ Z (1+x+I*t)) =O[𝓝[>] 0] fun x ↦ (x:ℂ) := by
   simp_rw [add_comm (1:ℂ), add_assoc]
   have h := hd.hasDerivAt
   rw [← zero_add (1 + _)] at h
   simpa only [zero_add, hz, sub_zero] using
     (Complex.isBigO_comp_ofReal_nhds
       (h.comp_add_const 0 _).differentiableAt.isBigO_sub).mono nhdsWithin_le_nhds
 have hreg:(fun x:ℝ ↦ Z (1+x+2*I*t)) =O[𝓝[>] 0] fun _ ↦ (1:ℂ) := by
   apply IsBigO.mono _ nhdsWithin_le_nhds
   simp_rw [add_comm (1:ℂ), add_assoc]
   rw [← zero_add (1 + _)] at hc
   exact (hc.comp (f := fun x:ℝ ↦ x + (1 + 2*I*t)) (x := 0) (by fun_prop)).tendsto.isBigO_one ℂ
 have hcancel (x:ℝ):((1/x)^3*x^4*1:ℂ) = x := by
   rcases eq_or_ne x 0 with rfl | hx
   · norm_num
   · have hx':(x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
     field_simp
 have hlo:(fun _:ℝ ↦ (1:ℝ)) =O[𝓝[>] 0]
     fun x:ℝ ↦ Z (1+x)^3 * Z (1+x+I*t)^4 * Z (1+x+2*I*t) :=
   IsBigO.of_bound' (eventually_nhdsWithin_of_forall fun x hx ↦
     (norm_one (α := ℝ)).symm ▸ hprod x hx)
 have h := ((hpole.pow 3).mul (hzero.pow 4)).mul hreg
 simp only [hcancel] at h
 have hh := (hlo.trans h).norm_right
 simp only [norm_real] at hh
 exact isLittleO_irrefl (.of_forall fun _ ↦ one_ne_zero)
   (hh.of_norm_right.trans_isLittleO (isLittleO_id_one.mono nhdsWithin_le_nhds))

end AnalyticContinuation

end Elliott
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

namespace Chebotarev

section NumberFieldEulerProduct

variable (L:Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal:Type _ := {I:Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n:ℕ):ℕ :=
 Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero:idealNormMultiplicity L 0 = 0 := by
 unfold idealNormMultiplicity
 rw [Nat.card_eq_zero]
 exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s:ℂ} (hs:1 < s.re) :
   NumberField.dedekindZeta L s =
     ∑' n:ℕ, (idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s) := by
 unfold NumberField.dedekindZeta LSeries
 refine tsum_congr fun n ↦ ?_
 unfold LSeries.term
 rcases Nat.eq_zero_or_pos n with rfl | hn
 · have hs0:s ≠ 0 := by rintro rfl; norm_num at hs
   simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
 · simp only [hn.ne', ↓reduceIte]
   rw [Complex.cpow_neg, div_eq_mul_inv]
   congr 1
   unfold idealNormMultiplicity
   have hequiv:{I:Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
       {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
     refine {
       toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
       invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl }
     intro h
     rw [h, Ideal.absNorm_bot] at hI
     lia
   exact_mod_cast Nat.card_congr hequiv

lemma sum_idealNormMultiplicity_isBigO :
   (fun n:ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k:ℝ))
     =O[Filter.atTop] (fun n:ℕ ↦ (n:ℝ) ^ (1:ℝ)) := by
 classical
 have h_finite:∀ (b:ℕ), {I:NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
   Set.Finite.preimage (f := fun I:NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
     (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
 have h_sum_card:∀ n:ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
     Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
   have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I:NonzeroIdeal L ↦
     Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
   rw [show ((fun I:NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
       {I:NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
     ext ⟨I, hI⟩
     simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
     exact ⟨fun h ↦ h.2, fun h ↦
       ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
   exact key.symm
 have h_card_bridge:∀ n:ℕ,
     Nat.card {I:NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
     Nat.card {I:(Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1:ℕ):ℝ) ≤ (n:ℝ)} :=
   fun n ↦ Nat.card_congr
     { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
         ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
       invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
         ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
       left_inv := fun _ ↦ rfl
       right_inv := fun _ ↦ rfl }
 refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
   (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
     tendsto_natCast_atTop_atTop).congr' ?_)
 filter_upwards with n
 simp only [Function.comp_apply, Real.rpow_one]
 rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
 push_cast
 rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s:ℂ} (hs:1 < s.re) :
   Summable fun n:ℕ ↦ ‖(idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s)‖ := by
 classical
 have h_lss:LSeriesSummable (fun n:ℕ ↦ ((idealNormMultiplicity L n:ℝ):ℂ)) s :=
   LSeriesSummable_of_sum_norm_bigO_and_nonneg
     (f := fun n ↦ (idealNormMultiplicity L n:ℝ))
     (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
     (by exact_mod_cast hs)
 have h_term_eq:LSeries.term (fun n:ℕ ↦ ((idealNormMultiplicity L n:ℝ):ℂ)) s =
     fun n ↦ (idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s) := by
   funext n
   simp only [LSeries.term]
   split_ifs with hn
   · subst hn
     simp [idealNormMultiplicity_zero]
   · simp [Complex.cpow_neg, div_eq_mul_inv]
 exact (h_term_eq ▸ h_lss :
   Summable fun n ↦ (idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s)).norm

private noncomputable def insertPiEquiv {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
   (ha:a ∉ s):({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
 ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
   (ha:a ∉ s) (e:{i // i ∈ insert a s} → ℕ) :
   (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι:Type*} [DecidableEq ι] (a:ι) (s:Finset ι)
   (ha:a ∉ s) (e:{i // i ∈ insert a s} → ℕ) (i:{i // i ∈ s}) :
   (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι:Type*} [DecidableEq ι] (g:ι → ℂ) (a:ι) (s:Finset ι)
   (ha:a ∉ s) (e:{i // i ∈ insert a s} → ℕ) :
   ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
     g a ^ (insertPiEquiv a s ha e).1 *
       ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
 rw [insertPiEquiv_fst]
 conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
   = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
   Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
 rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
 · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
 · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
     Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι:Type*} (g:ι → ℂ)
   (hg:∀ i, ‖g i‖ < 1) (s:Finset ι) :
   (Summable fun e:{i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
     HasSum (fun e:{i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
       (∏ i ∈ s, (1 - g i)⁻¹) := by
 classical
 induction s using Finset.induction with
 | empty =>
   rw [Finset.prod_empty]
   refine ⟨?_, ?_⟩
   · have h1:(fun e:{i // i ∈ (∅:Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
         = fun _ ↦ (1:ℝ) := by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact (hasSum_unique (fun _:{i // i ∈ (∅:Finset ι)} → ℕ ↦ (1:ℝ))).summable
   · have h1:(fun e:{i // i ∈ (∅:Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
         = fun _ ↦ (1:ℂ) := by
       funext e
       simp [Finset.attach_empty]
     rw [h1]
     exact hasSum_unique (fun _:{i // i ∈ (∅:Finset ι)} → ℕ ↦ (1:ℂ))
 | insert a s ha ih =>
   obtain ⟨ihsum, ihhas⟩ := ih
   rw [Finset.prod_insert ha]
   have hgeo:HasSum (fun n:ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
     hasSum_geometric_of_norm_lt_one (hg a)
   have hgeosum:Summable (fun n:ℕ ↦ ‖g a ^ n‖) := by
     simp_rw [norm_pow]
     exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
   have hprodsum:Summable (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
       g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
     summable_mul_of_summable_norm (f := fun n:ℕ ↦ g a ^ n)
       (g := fun e:{i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
   have hHsum:Summable (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
       ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
     Summable.mul_norm (f := fun n:ℕ ↦ g a ^ n)
       (g := fun e:{i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
   have hHhas:HasSum (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
       g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
     HasSum.mul (f := fun n:ℕ ↦ g a ^ n)
       (g := fun e:{i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
   refine ⟨?_, ?_⟩
   · have heq:(fun e:{i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
         = (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
             ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
       funext e
       rw [Function.comp_apply, prodInsertAttach g a s ha e]
     rw [heq]
     exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
   · have heq:(fun e:{i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
         = (fun x:ℕ × ({i // i ∈ s} → ℕ) ↦
             g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
       funext e
       rw [Function.comp_apply, prodInsertAttach g a s ha e]
     rw [heq]
     exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι:Type*} (S:Finset ι) (m:ι → ℕ) (z:ℂ) :
   (∏ i ∈ S, (m i:ℂ) ^ z) = ((∏ i ∈ S, m i:ℕ):ℂ) ^ z := by
 classical
 induction S using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
     Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s:ℂ} (hs:1 < s.re)
   (𝔭:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
   ‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ < 1 := by
 have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have hne1:Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
 have h2:2 ≤ Ideal.absNorm 𝔭.1 := by lia
 rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
 exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem absNorm_prod_pow_of_primeIdeal
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
   Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
     ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
 rw [map_prod]
 exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s:ℂ}
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
   (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s)) =
     (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭):ℂ) ^ (-s) := by
 have hinner:∀ 𝔭 ∈ S.attach,
     (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s) =
       ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭:ℕ):ℂ) ^ (-s) := fun 𝔭 _ ↦ by
   rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
   ring_nf
 rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n:ℕ) :
   Finite {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
 Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I:NonzeroIdeal L ↦ I.1)
   ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
   (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M:Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
   [IsTopologicalAddGroup M] (n:ℕ) (g:ℕ → M) :
   (∑' y:{I:NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
     = idealNormMultiplicity L n • g n :=
 (tsum_congr fun y:{I:NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
   (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s:ℂ} (hs:1 < s.re) :
   HasSum (fun I:NonzeroIdeal L ↦ (Ideal.absNorm I.1:ℂ) ^ (-s))
     (NumberField.dedekindZeta L s) := by
 classical
 set e := Equiv.sigmaFiberEquiv (fun I:NonzeroIdeal L ↦ Ideal.absNorm I.1)
 have hval:∀ n:ℕ, (∑' y:{I:NonzeroIdeal L // Ideal.absNorm I.1 = n},
     (Ideal.absNorm (y.1).1:ℂ) ^ (-s)) = (idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s) :=
   fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k:ℂ) ^ (-s), nsmul_eq_mul]
 have hnorm:∀ n:ℕ, (∑' y:{I:NonzeroIdeal L // Ideal.absNorm I.1 = n},
     ‖(Ideal.absNorm (y.1).1:ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n:ℂ) * (n:ℂ) ^ (-s)‖ :=
   fun n ↦ by
     rw [tsum_absNormFiber L n fun k ↦ ‖(k:ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
       Complex.norm_natCast]
 have hsummable:Summable fun I:NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1:ℂ) ^ (-s)‖ := by
   rw [← e.summable_iff]
   refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
   exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
 have hsummable_sigma:Summable fun p:Σ n, {I:NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
     (Ideal.absNorm (e p).1:ℂ) ^ (-s) :=
   (e.summable_iff (f := fun I:NonzeroIdeal L ↦ (Ideal.absNorm I.1:ℂ) ^ (-s))).mpr
     hsummable.of_norm
 have hval_sum:(∑' I:NonzeroIdeal L, (Ideal.absNorm I.1:ℂ) ^ (-s))
     = NumberField.dedekindZeta L s := by
   rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
     ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1:ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
   exact tsum_congr hval
 exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
   (𝔭 𝔮:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n:ℕ) :
   factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
 rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
   normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
   normalize_eq, Multiset.count_singleton]
 split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
   (e:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
   (𝔮:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
   factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
     ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
 classical
 induction S using Finset.induction with
 | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
     Finsupp.coe_zero, Pi.zero_apply]
 | insert a s ha ih =>
   rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
     factorization_mul (pow_ne_zero _ a.2.2)
       (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
     Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
     Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
   · rw [Finset.mem_image]
     rintro ⟨x, -, hx⟩
     exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
   (e:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
   (𝔮:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
   factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
 classical
 rw [factorization_prod_primePow_apply L S e 𝔮]
 simp_rw [factorization_primePow_apply L]
 by_cases h𝔮:𝔮 ∈ S
 · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩:{x // x ∈ S})]
   · rw [if_pos rfl]
   · rintro b _ hb
     rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
   · exact fun h ↦ absurd (Finset.mem_attach S _) h
 · rw [if_neg h𝔮, Finset.sum_eq_zero]
   rintro ⟨b, hb⟩ -
   rw [if_neg (fun h:𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞:NonzeroIdeal L) :
   Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
 (normalizedFactors 𝔞.1).toFinset.attach.map
   (⟨fun p:{x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
       have hp := p.2
       rw [Multiset.mem_toFinset] at hp
       exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
         (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
       {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
     fun a b h ↦ Subtype.ext (congrArg
       (fun x:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x:Ideal (𝓞 L))) h)⟩ :
     {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞:NonzeroIdeal L) (p:Ideal (𝓞 L))
   (hp:p ∈ normalizedFactors 𝔞.1) :
   ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
 refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
     (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
 rw [primeFactorsOf, Finset.mem_map]
 exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f:S →₀ ℕ) (𝔮:S) :
   factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
 classical
 have hprod:(∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h:q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
     = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
   Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
 rw [← hprod, factorization_prod_primePow_eq L S
   (fun q ↦ if h:q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
   (𝔞:NonzeroIdeal L) (hsupp:∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
   (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
 classical
 rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
     = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
   rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
     (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
 rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
   (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
   (fun p hp ↦ by
     rw [Multiset.mem_toFinset] at hp
     obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
     exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
   (fun p _ hp ↦ by
     rw [Multiset.mem_toFinset] at hp
     rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
 conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
 exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
   intro p hp
   simp only [Function.mem_mulSupport] at hp
   rw [Finset.mem_coe, Multiset.mem_toFinset]
   by_contra hc
   rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
   exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
   (hw_mul:∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e:S → ℕ) :
   w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
 classical
 have wpow:∀ (𝔭:Ideal (𝓞 L)) (_:𝔭 ≠ ⊥) (k:ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
   intro 𝔭 h𝔭 k
   induction k with
   | zero => simpa using hw_one
   | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
 have key:∀ T:Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
   intro T
   induction T using Finset.induction with
   | empty => simpa using hw_one
   | insert a t ha ih =>
     rw [Finset.prod_insert ha, Finset.prod_insert ha,
       hw_mul (pow_ne_zero _ a.1.2.2)
         (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
       wpow a.1.1 a.1.2.2, ih]
 exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s:ℂ} (hs:1 < s.re)
   (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
   (hw_mul:∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
   (hw_norm:∀ 𝔞, ‖w 𝔞‖ ≤ 1)
   (S:Finset {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
   (idealOfExp:(S →₀ ℕ) → NonzeroIdeal L)
   (hidealOfExp:∀ e:S →₀ ℕ,
     (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
   (hinj:Function.Injective idealOfExp) :
   (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
     = ∑' 𝔞:Set.range idealOfExp,
         w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1:ℂ) ^ (-s) := by
 classical
 have hg:∀ 𝔭:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
   ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
     (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
 have hHS := (finsetGeometricProd_summable_and_hasSum
   (fun 𝔭:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
     w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)) hg S).2
 have hsummand:∀ e:S →₀ ℕ,
     (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-s)) ^ e 𝔭)
       = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1:ℂ) ^ (-s) := fun e ↦ by
   simp_rw [mul_pow]
   rw [Finset.prod_mul_distrib,
     show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1:ℂ) ^ (-s)) ^ e 𝔭)
       = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1:ℂ) ^ (-(e 𝔭:ℂ) * s) from
     Finset.prod_congr rfl fun 𝔭 _ ↦ by
       rw [← Complex.cpow_nat_mul]
       ring_nf,
     prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
     ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
 have hHS':HasSum
     (fun e:S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1:ℂ) ^ (-s))
     (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹) := by
   have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
   refine hbase.congr_fun fun e ↦ ?_
   simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
   exact (hsummand e).symm
 rw [← hHS'.tsum_eq]
 exact (tsum_range
   (fun 𝔞:NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s:ℂ} (hs:1 < s.re)
   (w:Ideal (𝓞 L) → ℂ) (hw_one:w ⊤ = 1)
   (hw_mul:∀ {𝔞 𝔟:Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
   (hw_norm:∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
   (∏' 𝔭:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
       (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
     = ∑' 𝔞:NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) := by
 classical
 set P := {𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
 set Dw:NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1:ℂ) ^ (-s) with hDw
 set idealOfExp:(S:Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
   fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
     Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
 have hnormD:Summable fun 𝔞:NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
   refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
     (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
   rw [hDw]
   exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
 have hinj:∀ S:Finset P, Function.Injective (idealOfExp S) := by
   intro S e e' h
   rw [hidealOfExp, Subtype.mk.injEq] at h
   ext 𝔮
   rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
 have hmem:∀ (S:Finset P) (𝔞:NonzeroIdeal L),
     (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
     𝔞 ∈ Set.range (idealOfExp S) := by
   intro S 𝔞 hsupp
   refine ⟨Finsupp.onFinset S.attach
     (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
   rw [hidealOfExp, Subtype.ext_iff]
   simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
 have hpartial:∀ S:Finset P,
     (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹)
       = ∑' 𝔞:Set.range (idealOfExp S), Dw 𝔞.1 := by
   intro S
   exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
     (fun e ↦ rfl) (hinj S)
 refine HasProd.tprod_eq ?_
 rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
 intro ε hε
 obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
   (gt_mem_nhds hε)).exists
 refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
 have hF_sub:∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
   intro 𝔞 h𝔞F
   refine hmem S 𝔞 fun p hp ↦ ?_
   obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
   exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
 rw [dist_eq_norm, hpartial S]
 have hsplit:∑' 𝔞:NonzeroIdeal L, Dw 𝔞 =
     (∑' 𝔞:Set.range (idealOfExp S), Dw 𝔞.1) +
       ∑' 𝔞:↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
   (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
 rw [hsplit, sub_add_cancel_left, norm_neg]
 refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
 refine lt_of_le_of_lt ?_ hF
 refine (hnormD.subtype _).tsum_le_tsum_of_inj
   (fun 𝔞:↥(Set.range (idealOfExp S))ᶜ ↦
     (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩:{x // x ∉ F}))
   (fun x y h ↦ Subtype.ext (congrArg (fun z:{x // x ∉ F} ↦ (z:NonzeroIdeal L)) h))
   (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s:ℂ} (hs:1 < s.re) :
   NumberField.dedekindZeta L s =
     ∏' 𝔭:{𝔭:Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
       (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ := by
 have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
 simp only [one_mul] at hw
 exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

end NumberFieldEulerProduct

end Chebotarev

namespace Elliott

open NumberField Complex
open scoped Topology

abbrev PrimeIdeal (K:Type*) [Field K] [NumberField K] :=
 {P:Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}

private theorem summable_primeIdeal_log (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):Summable (fun P:PrimeIdeal K ↦
     -log (1 - (Ideal.absNorm P.1:ℂ) ^ (-s))) := by
 let inc (P:PrimeIdeal K):Chebotarev.NonzeroIdeal K := ⟨P.val, P.property.2⟩
 have hi:Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun J:Chebotarev.NonzeroIdeal K ↦ J.val) h)
 exact ((Chebotarev.hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.comp_injective hi).clog_one_sub.neg

theorem dedekind_eq_exp_primeIdeal_log (K:Type*) [Field K] [NumberField K]
   {s:ℂ} (hs:1 < s.re):dedekindZeta K s =
     exp (∑' P:PrimeIdeal K, -log (1 - (Ideal.absNorm P.1:ℂ) ^ (-s))) := by
 have hn (P:PrimeIdeal K):1 - (Ideal.absNorm P.1:ℂ) ^ (-s) ≠ 0 := by
   intro h
   have hh := Chebotarev.norm_absNorm_cpow_neg_lt_one K hs P
   rw [← sub_eq_zero.mp h, norm_one] at hh
   exact hh.false
 have H := (summable_primeIdeal_log K hs).hasSum.cexp.tprod_eq
 simpa only [Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hs,
   Function.comp_apply, exp_neg, exp_log (hn _)] using H

theorem dedekind_ne_zero (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re) :
   dedekindZeta K s ≠ 0 := by
 rw [dedekind_eq_exp_primeIdeal_log K hs]
 exact exp_ne_zero _

theorem dedekind_product_bound (K:Type*) [Field K] [NumberField K] (σ t:ℝ) (hσ:1 < σ) :
   1 ≤ ‖dedekindZeta K σ ^ 3 * dedekindZeta K (σ + I*t) ^ 4 *
     dedekindZeta K (σ + 2*I*t)‖ := by
 let n (P:PrimeIdeal K) := Ideal.absNorm P.val
 let a (P:PrimeIdeal K) := (n P:ℝ) ^ (-σ)
 let z (P:PrimeIdeal K) := (n P:ℂ) ^ (-(I*t))
 have hn (P:PrimeIdeal K):n P ≠ 0 := fun h ↦ P.property.2 (Ideal.absNorm_eq_zero_iff.mp h)
 have ha₀ (P:PrimeIdeal K):0 ≤ a P := Real.rpow_nonneg (Nat.cast_nonneg _) _
 have hA (P:PrimeIdeal K):(a P:ℂ) = (n P:ℂ) ^ (-(σ:ℂ)) := by
   simp only [a, ofReal_cpow (Nat.cast_nonneg _), ofReal_neg, ofReal_natCast]
 have hB (P:PrimeIdeal K):(a P:ℂ)*z P = (n P:ℂ) ^ (-(σ + I*t)) := by
   rw [hA, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P))]
 have hC (P:PrimeIdeal K):(a P:ℂ)*z P^2 = (n P:ℂ) ^ (-(σ + 2*I*t)) := by
   rw [hA, neg_add, cpow_add _ _ (Nat.cast_ne_zero.mpr (hn P)),
     show -(2 * I * t) = (2:ℕ) * -(I*t) by ring, cpow_nat_mul]
 have ha₁ (P:PrimeIdeal K):a P < 1 := by
   rw [← Complex.norm_of_nonneg (ha₀ P), hA]
   exact Chebotarev.norm_absNorm_cpow_neg_lt_one K hσ P
 have hz (P:PrimeIdeal K):‖z P‖ = 1 := by
   change ‖(n P:ℂ) ^ (-(I*t))‖ = 1
   rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (hn P))]
   simp
 have hs₁:1 < ((σ:ℂ) + I*t).re := by simpa using hσ
 have hs₂:1 < ((σ:ℂ) + 2*I*t).re := by simpa [mul_re] using hσ
 rw [dedekind_eq_exp_primeIdeal_log K hσ, dedekind_eq_exp_primeIdeal_log K hs₁,
   dedekind_eq_exp_primeIdeal_log K hs₂]
 have hh := euler_product_norm_ge_one a z ha₀ ha₁ hz
   (by simpa only [hA, n] using summable_primeIdeal_log K (s := (σ:ℂ)) hσ)
   (by simpa only [hB, n] using summable_primeIdeal_log K hs₁)
   (by simpa only [hC, n] using summable_primeIdeal_log K hs₂)
 simp only [hB, hC] at hh
 simpa only [hA, n] using hh

end Elliott

namespace DedekindResidue

open MeasureTheory Complex NumberField
open scoped ENNReal NNReal

variable (K:Type*) [Field K] [NumberField K]

theorem absNorm_ne_zero_of_prime {𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
   Ideal.absNorm 𝔭.1 ≠ 0 :=
 fun h => 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)

theorem absNorm_ne_one_of_prime {𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
   Ideal.absNorm 𝔭.1 ≠ 1 :=
 fun h => 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)

theorem two_le_absNorm_of_prime {𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
   2 ≤ Ideal.absNorm 𝔭.1 := by
 have h0:Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
 have h1:Ideal.absNorm 𝔭.1 ≠ 1 := absNorm_ne_one_of_prime K
 omega

theorem two_le_absNorm_of_prime_real {𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} :
   (2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by
 exact_mod_cast two_le_absNorm_of_prime (K := K) (𝔭 := 𝔭)

theorem two_mul_rpow_neg_lt_one {𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}} {σ:ℝ}
   (hσ:1 < σ):2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) < 1 := by
 have hN2:(2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := two_le_absNorm_of_prime_real K
 have hmono:2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) ≤ 2 * (2:ℝ) ^ (-σ) := by
   refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
   rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
   exact (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
     (Real.rpow_pos_of_pos (by norm_num) _)).mpr
       (Real.rpow_le_rpow (by norm_num) hN2 (by linarith))
 have h2s:(2:ℝ) * (2:ℝ) ^ (-σ) < 1 := by
   have hs2:(2:ℝ) ^ (-σ) < (2:ℝ) ^ (-(1:ℝ)) :=
     Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
   rw [Real.rpow_neg_one] at hs2
   norm_num at hs2
   linarith
 linarith

theorem summable_primeIdeal_rpow {σ:ℝ} (hσ:1 < σ) :
   Summable (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
     (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) := by
 have hσsum:Summable (fun I:Chebotarev.NonzeroIdeal K =>
     (Ideal.absNorm I.1:ℝ) ^ (-σ)) := by
   have h1 := (Chebotarev.hasSum_nonzeroIdeal_absNorm_cpow K
     (s := ((σ:ℝ):ℂ)) (by simpa using hσ)).summable
   have h1':Summable (fun I:Chebotarev.NonzeroIdeal K =>
       (((Ideal.absNorm I.1:ℝ) ^ (-σ):ℝ):ℂ)) := by
     refine h1.congr (fun I => ?_)
     rw [show ((Ideal.absNorm I.1:ℕ):ℂ) = (((Ideal.absNorm I.1:ℝ)):ℂ) by
         push_cast; ring,
       show -(((σ:ℝ)):ℂ) = (((-σ:ℝ)):ℂ) by push_cast; ring,
       ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
   exact Complex.summable_ofReal.mp h1'
 have hinj:Function.Injective
     (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
       (⟨𝔭.1, 𝔭.2.2⟩:Chebotarev.NonzeroIdeal K)) := by
   intro 𝔭 𝔮 h
   have h':(⟨𝔭.1, 𝔭.2.2⟩:Chebotarev.NonzeroIdeal K) = ⟨𝔮.1, 𝔮.2.2⟩ := h
   exact Subtype.ext (Subtype.mk_eq_mk.mp h')
 exact (hσsum.comp_injective hinj).congr (fun 𝔭 => rfl)

theorem summable_primeIdeal_log_rpow {σ:ℝ} (hσ:1 < σ) :
   Summable (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
     Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) := by
 set δ:ℝ := (σ - 1)/2 with hδ
 have hδpos:0 < δ := by rw [hδ]; linarith
 have hexp:1 < σ - δ := by rw [hδ]; linarith
 refine Summable.of_nonneg_of_le (fun 𝔭 => ?_) (fun 𝔭 => ?_)
   ((summable_primeIdeal_rpow K hexp).mul_left (1/δ))
 · have hN:(1:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero_of_prime K)
   have := Real.log_nonneg hN
   positivity
 · have hN:(1:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_ne_zero_of_prime K)
   have hNpos:(0:ℝ) < (Ideal.absNorm 𝔭.1:ℝ) := by linarith
   -- log N ≤ N^δ/δ
   have hlog:Real.log (Ideal.absNorm 𝔭.1) ≤ (Ideal.absNorm 𝔭.1:ℝ)^δ / δ := by
     have h1:Real.log ((Ideal.absNorm 𝔭.1:ℝ)^δ)
         ≤ (Ideal.absNorm 𝔭.1:ℝ)^δ - 1 :=
       Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos δ)
     rw [Real.log_rpow hNpos] at h1
     refine (le_div_iff₀ hδpos).mpr ?_
     have h3:(0:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ)^δ := (Real.rpow_pos_of_pos hNpos δ).le
     nlinarith
   calc Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)
       ≤ ((Ideal.absNorm 𝔭.1:ℝ)^δ / δ) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) :=
         mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hNpos.le _)
     _ = (1/δ) * ((Ideal.absNorm 𝔭.1:ℝ)^δ * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) := by
         ring
     _ = (1/δ) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(σ - δ)) := by
         rw [← Real.rpow_add hNpos, show δ + -σ = -(σ - δ) by ring]

theorem logDeriv_euler_factor {c:ℂ} (hc:c ≠ 0) (z:ℂ) :
   logDeriv (fun w => (1 - c ^ (-w))⁻¹) z
     = -(Complex.log c * c ^ (-z) / (1 - c ^ (-z))) := by
 have hinner_deriv:HasDerivAt (fun w:ℂ => 1 - c ^ (-w))
     (Complex.log c * c ^ (-z)) z := by
   have h1:HasDerivAt (fun w:ℂ => -w) (-1:ℂ) z := (hasDerivAt_id z).neg
   have h2 := h1.const_cpow (c := c) (Or.inl hc)
   have h3 := h2.const_sub 1
   rw [show -(c ^ (-z) * Complex.log c * (-1)) = Complex.log c * c ^ (-z) by ring] at h3
   exact h3
 have hinner_diff:DifferentiableAt ℂ (fun w:ℂ => 1 - c ^ (-w)) z :=
   hinner_deriv.differentiableAt
 have hfun:(fun w:ℂ => (1 - c ^ (-w))⁻¹)
     = fun w:ℂ => (fun v:ℂ => 1 - c ^ (-v)) w ^ (-1:ℤ) := by
   funext w
   rw [zpow_neg_one]
 rw [hfun, logDeriv_fun_zpow hinner_diff]
 have hld:logDeriv (fun w:ℂ => 1 - c ^ (-w)) z
     = Complex.log c * c ^ (-z) / (1 - c ^ (-z)) := by
   rw [logDeriv_apply, hinner_deriv.deriv]
 rw [hld]
 push_cast
 ring

theorem exists_min_re_of_isCompact {S:Set ℂ} (hS:IsCompact S) (hne:S.Nonempty)
   (hsub:S ⊆ {z:ℂ | 1 < z.re}) :
   ∃ σ₀:ℝ, 1 < σ₀ ∧ ∀ x ∈ S, σ₀ ≤ x.re := by
 obtain ⟨z₀, hz₀S, hz₀min⟩ := hS.exists_isMinOn hne
   (Complex.continuous_re.continuousOn)
 exact ⟨z₀.re, hsub hz₀S, fun x hx => hz₀min hx⟩

theorem euler_g_bound (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x:ℂ} {σ₀:ℝ}
   (h1:1 < σ₀) (h2:σ₀ ≤ x.re) :
   ‖(1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x))⁻¹ - 1‖
     ≤ 2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) := by
 have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
 have hN2:(2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := two_le_absNorm_of_prime_real K
 have hnorm:‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-x)‖ = (Ideal.absNorm 𝔭.1:ℝ) ^ (-x.re) := by
   rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
 have hle:‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-x)‖ ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) := by
   rw [hnorm]
   exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
 have hhalf:‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-x)‖ ≤ 1/2 := by
   refine le_trans hle ?_
   have hstep1:(Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-σ₀) := by
     rw [Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
     refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith) _)
       (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
     exact Real.rpow_le_rpow (by norm_num) hN2 (by linarith)
   have hstep2:(2:ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-(1:ℝ)) :=
     Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
   have hstep3:(2:ℝ) ^ (-(1:ℝ)) = 1/2 := by
     rw [Real.rpow_neg_one]
     norm_num
   calc (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) ≤ (2:ℝ) ^ (-σ₀) := hstep1
     _ ≤ (2:ℝ) ^ (-(1:ℝ)) := hstep2
     _ = 1/2 := hstep3
 set w:ℂ := (Ideal.absNorm 𝔭.1:ℂ) ^ (-x) with hwdef
 have hfac_ne:(1:ℂ) - w ≠ 0 := by
   intro h0
   have h1':w = 1 := by linear_combination -h0
   rw [h1'] at hhalf
   norm_num at hhalf
 have hid:(1 - w)⁻¹ - 1 = w * (1 - w)⁻¹ := by
   field_simp
   ring
 rw [hid, norm_mul]
 have hlow:(1:ℝ)/2 ≤ ‖1 - w‖ := by
   have h1':‖(1:ℂ)‖ - ‖w‖ ≤ ‖1 - w‖ := norm_sub_norm_le _ _
   rw [norm_one] at h1'
   linarith
 have hinv:‖(1 - w)⁻¹‖ ≤ 2 := by
   rw [norm_inv]
   rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]
   refine (inv_le_inv₀ ?_ (by norm_num)).mpr hlow
   linarith
 calc ‖w‖ * ‖(1 - w)⁻¹‖ ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) * 2 :=
       mul_le_mul hle hinv (norm_nonneg _) (Real.rpow_nonneg (by linarith) _)
   _ = 2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀) := by ring

theorem multipliableLocallyUniformlyOn_eulerFactors :
   MultipliableLocallyUniformlyOn
     (fun (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (z:ℂ) =>
       (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹)
     {z:ℂ | 1 < z.re} := by
 have hfun:(fun (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (z:ℂ) =>
     (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹)
     = fun 𝔭 z => 1 + ((1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹ - 1) := by
   funext 𝔭 z
   ring
 rw [hfun]
 refine ⟨fun z => ∏' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
   (1 + ((1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹ - 1)), ?_⟩
 refine hasProdLocallyUniformlyOn_of_forall_compact
   (isOpen_lt continuous_const Complex.continuous_re) ?_
 intro S hsub hcS
 rcases S.eq_empty_or_nonempty with hN | hN
 · simpa [hasProdUniformlyOn_iff_tendstoUniformlyOn, hN] using tendstoUniformlyOn_empty
 obtain ⟨σ₀, hσ₀, hσ₀min⟩ := exists_min_re_of_isCompact hcS hN hsub
 have hnonvan:∀ (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}), ∀ x ∈ S,
     (1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x) ≠ 0 := by
   intro 𝔭 x hx h0
   have hb := euler_g_bound K 𝔭 hσ₀ (hσ₀min x hx)
   rw [h0] at hb
   simp only [inv_zero, zero_sub, norm_neg, norm_one] at hb
   linarith [two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hσ₀]
 have hsum_u:Summable (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
     2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ₀)) :=
   (summable_primeIdeal_rpow K hσ₀).mul_left 2
 refine hsum_u.hasProdUniformlyOn_one_add hcS ?_ ?_
 · refine Filter.Eventually.of_forall (fun 𝔭 x hx => ?_)
   exact euler_g_bound K 𝔭 hσ₀ (hσ₀min x hx)
 · intro 𝔭
   refine ContinuousOn.sub ?_ continuousOn_const
   refine ContinuousOn.inv₀ ?_ (fun x hx => hnonvan 𝔭 x hx)
   refine ContinuousOn.sub continuousOn_const ?_
   refine Continuous.continuousOn ?_
   refine Continuous.const_cpow continuous_neg ?_
   left
   intro h0
   have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
   rw [show ((Ideal.absNorm 𝔭.1:ℕ):ℂ) = 0 ↔ Ideal.absNorm 𝔭.1 = 0 from
     Nat.cast_eq_zero] at h0
   exact hne0 h0

theorem euler_factor_ne_zero (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x:ℂ}
   (hx:1 < x.re) :
   (1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x) ≠ 0 := by
 intro h0
 have hb := euler_g_bound K 𝔭 hx (le_refl x.re)
 rw [h0] at hb
 simp only [inv_zero, zero_sub, norm_neg, norm_one] at hb
 linarith [two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hx]

theorem euler_inv_norm_le_two (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) {x:ℂ}
   (hx:1 < x.re) :
   ‖((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x))⁻¹‖ ≤ 2 := by
 have hb := euler_g_bound K 𝔭 hx (le_refl x.re)
 have hsmall:2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-x.re) ≤ 1 :=
   (two_mul_rpow_neg_lt_one K (𝔭 := 𝔭) hx).le
 calc ‖((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x))⁻¹‖
     ≤ ‖((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-x))⁻¹ - 1‖ + ‖(1:ℂ)‖ :=
       norm_le_norm_sub_add _ _
   _ ≤ 2 * (Ideal.absNorm 𝔭.1:ℝ) ^ (-x.re) + 1 := by
       rw [norm_one]
       linarith [hb]
   _ ≤ 2 := by linarith

theorem neg_logDeriv_dedekindZeta_eq_tsum {s:ℂ} (hs:1 < s.re) :
   -(logDeriv (NumberField.dedekindZeta K) s)
     = ∑' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
         Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
           / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)) := by
 have hUo:IsOpen {z:ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
 have hsU:s ∈ {z:ℂ | 1 < z.re} := hs
 have hNcast:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     ((Ideal.absNorm 𝔭.1:ℕ):ℂ) ≠ 0 := by
   intro 𝔭 h0
   have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
   exact hne0 (Nat.cast_eq_zero.mp h0)
 have hf_ne:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹ ≠ 0 :=
   fun 𝔭 => inv_ne_zero (euler_factor_ne_zero K 𝔭 hs)
 have hd:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     DifferentiableOn ℂ (fun z => ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹)
       {z:ℂ | 1 < z.re} := by
   intro 𝔭 z hz
   refine DifferentiableAt.differentiableWithinAt ?_
   refine DifferentiableAt.inv ?_ (euler_factor_ne_zero K 𝔭 hz)
   refine DifferentiableAt.const_sub ?_ 1
   exact (differentiable_neg.differentiableAt).const_cpow (Or.inl (hNcast 𝔭))
 -- summability of the factor log-derivatives at s
 have hclosed_bound:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     ‖-(Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
       / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)))‖
     ≤ 2 * (Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re)) := by
   intro 𝔭
   have hne0:Ideal.absNorm 𝔭.1 ≠ 0 := absNorm_ne_zero_of_prime K
   have hN1:(1:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne0
   have hlogeq:‖Complex.log (Ideal.absNorm 𝔭.1:ℂ)‖ = Real.log (Ideal.absNorm 𝔭.1) := by
     rw [show ((Ideal.absNorm 𝔭.1:ℕ):ℂ) = (((Ideal.absNorm 𝔭.1:ℝ)):ℂ) by
         push_cast; ring,
       ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   have hweq:‖(Ideal.absNorm 𝔭.1:ℂ) ^ (-s)‖ = (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re) := by
     rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
   rw [norm_neg, norm_div, norm_mul, hlogeq, hweq]
   rw [div_eq_mul_inv, ← norm_inv]
   calc Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re)
       * ‖((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹‖
       ≤ Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re) * 2 := by
         refine mul_le_mul_of_nonneg_left (euler_inv_norm_le_two K 𝔭 hs) ?_
         have := Real.log_nonneg hN1
         positivity
     _ = 2 * (Real.log (Ideal.absNorm 𝔭.1) * (Ideal.absNorm 𝔭.1:ℝ) ^ (-s.re)) := by
         ring
 have hclosed_sum:Summable (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
     -(Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
       / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)))) := by
   refine Summable.of_norm_bounded ?_ hclosed_bound
   exact (summable_primeIdeal_log_rpow K hs).mul_left 2
 have hld_eq:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     logDeriv (fun z => ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) s
       = -(Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
           / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))) :=
   fun 𝔭 => logDeriv_euler_factor (hNcast 𝔭) s
 have hm:Summable (fun 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} =>
     logDeriv (fun z => ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) s) :=
   hclosed_sum.congr (fun 𝔭 => (hld_eq 𝔭).symm)
 have hnez:(∏' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))⁻¹) ≠ 0 := by
   rw [← Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hs]
   exact Elliott.dedekind_ne_zero K hs
 have hkey := logDeriv_tprod_eq_tsum hUo hsU hf_ne hd hm
   (multipliableLocallyUniformlyOn_eulerFactors K) hnez
 have hev:NumberField.dedekindZeta K =ᶠ[nhds s]
     (fun z => ∏' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
       ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) := by
   filter_upwards [hUo.mem_nhds hsU] with z hz
   exact Chebotarev.dedekindZeta_eq_tprod_primeIdeal K hz
 have hζld:logDeriv (NumberField.dedekindZeta K) s
     = logDeriv (fun z => ∏' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
         ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) s := by
   rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
 calc -(logDeriv (NumberField.dedekindZeta K) s)
     = -(∑' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
         logDeriv (fun z => ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) s) := by
       rw [hζld, hkey]
   _ = ∑' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
         -(logDeriv (fun z => ((1:ℂ) - (Ideal.absNorm 𝔭.1:ℂ) ^ (-z))⁻¹) s) :=
       tsum_neg.symm
   _ = ∑' 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
         Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
           / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)) := by
       refine tsum_congr (fun 𝔭 => ?_)
       rw [hld_eq 𝔭, neg_neg]

theorem summable_primeIdeal_pow_log_rpow {σ:ℝ} (hσ:1 < σ) :
   Summable (fun pk:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
     Real.log (Ideal.absNorm pk.1.1)
       * (Ideal.absNorm pk.1.1:ℝ) ^ (-(((pk.2+1:ℕ)):ℝ) * σ)) := by
 have hfacts:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     (2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := fun 𝔭 => two_le_absNorm_of_prime_real K
 have hr:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     (0:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) ∧ (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) < 1 := by
   intro 𝔭
   constructor
   · positivity
   · rw [Real.rpow_neg (by linarith [hfacts 𝔭]), inv_lt_one_iff₀]
     right
     exact Real.one_lt_rpow_iff_of_pos (by linarith [hfacts 𝔭]) |>.mpr
       (Or.inl ⟨by linarith [hfacts 𝔭], by linarith⟩)
 have hnn:∀ pk:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ,
     0 ≤ Real.log (Ideal.absNorm pk.1.1)
       * (Ideal.absNorm pk.1.1:ℝ) ^ (-(((pk.2+1:ℕ)):ℝ) * σ) := by
   intro pk
   have h1:(1:ℝ) ≤ (Ideal.absNorm pk.1.1:ℝ) := by linarith [hfacts pk.1]
   have := Real.log_nonneg h1
   positivity
 -- the exponent identity N^{-(k+1)σ} = (N^{-σ})^{k+1}
 have hexp:∀ (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (k:ℕ),
     (Ideal.absNorm 𝔭.1:ℝ) ^ (-(((k+1:ℕ)):ℝ) * σ)
       = ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) ^ (k+1) := by
   intro 𝔭 k
   rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) (k+1),
     ← Real.rpow_mul (by linarith [hfacts 𝔭])]
   congr 1
   push_cast
   ring
 refine (summable_prod_of_nonneg hnn).mpr ⟨?_, ?_⟩
 · intro 𝔭
   exact (((summable_geometric_of_lt_one (hr 𝔭).1 (hr 𝔭).2).mul_left
       ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ))).mul_left (Real.log (Ideal.absNorm 𝔭.1))).congr
     (fun k => by rw [hexp 𝔭 k, pow_succ'])
 · -- the 𝔭-sums are dominated by a constant multiple of log(N𝔭)·N𝔭^{-σ}
   have hval:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
       (∑' k:ℕ, Real.log (Ideal.absNorm 𝔭.1)
         * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(((k+1:ℕ)):ℝ) * σ))
       ≤ (1 - (2:ℝ) ^ (-σ))⁻¹ * (Real.log (Ideal.absNorm 𝔭.1)
           * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) := by
     intro 𝔭
     have h2σ:(2:ℝ) ^ (-σ) < 1 := by
       rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
       right
       exact Real.one_lt_rpow_iff_of_pos (by norm_num) |>.mpr
         (Or.inl ⟨by norm_num, by linarith⟩)
     have hmono:(Ideal.absNorm 𝔭.1:ℝ) ^ (-σ) ≤ (2:ℝ) ^ (-σ) := by
       rw [Real.rpow_neg (by linarith [hfacts 𝔭]), Real.rpow_neg (by norm_num)]
       refine (inv_le_inv₀ (Real.rpow_pos_of_pos (by linarith [hfacts 𝔭]) _)
         (Real.rpow_pos_of_pos (by norm_num) _)).mpr ?_
       exact Real.rpow_le_rpow (by norm_num) (hfacts 𝔭) (by linarith)
     have hsum:(∑' k:ℕ, Real.log (Ideal.absNorm 𝔭.1)
         * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(((k+1:ℕ)):ℝ) * σ))
         = Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)
           * (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ))⁻¹) := by
       rw [show (fun k:ℕ => Real.log (Ideal.absNorm 𝔭.1)
           * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(((k+1:ℕ)):ℝ) * σ))
           = fun k:ℕ => Real.log (Ideal.absNorm 𝔭.1)
             * ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)
               * ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) ^ k) from
         funext (fun k => by rw [hexp 𝔭 k, pow_succ'])]
       rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (hr 𝔭).1 (hr 𝔭).2]
     rw [hsum]
     have hlognn:0 ≤ Real.log (Ideal.absNorm 𝔭.1) :=
       Real.log_nonneg (by linarith [hfacts 𝔭])
     have hinv:(1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ))⁻¹ ≤ (1 - (2:ℝ) ^ (-σ))⁻¹ := by
       refine (inv_le_inv₀ (by linarith [(hr 𝔭).2]) (by linarith [h2σ, hmono])).mpr ?_
       linarith
     calc Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)
           * (1 - (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ))⁻¹)
         ≤ Real.log (Ideal.absNorm 𝔭.1) * ((Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)
           * (1 - (2:ℝ) ^ (-σ))⁻¹) := by
           refine mul_le_mul_of_nonneg_left ?_ hlognn
           refine mul_le_mul_of_nonneg_left hinv (by positivity)
       _ = (1 - (2:ℝ) ^ (-σ))⁻¹ * (Real.log (Ideal.absNorm 𝔭.1)
           * (Ideal.absNorm 𝔭.1:ℝ) ^ (-σ)) := by ring
   refine Summable.of_nonneg_of_le (fun 𝔭 => ?_) hval
     ((summable_primeIdeal_log_rpow K hσ).mul_left _)
   exact tsum_nonneg (fun k => hnn (𝔭, k))

theorem summable_primeIdeal_complex_log (s:ℂ) (hs:1 < s.re) :
   Summable (fun pk:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
     Complex.log (Ideal.absNorm pk.1.1:ℂ)
       * (Ideal.absNorm pk.1.1:ℂ) ^ (-(((pk.2+1:ℕ)):ℂ) * s)) := by
 have hfacts:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     2 ≤ Ideal.absNorm 𝔭.1 := fun 𝔭 => two_le_absNorm_of_prime K
 -- norm identities
 have hnorm:∀ (𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (k:ℕ),
     ‖Complex.log (Ideal.absNorm 𝔭.1:ℂ)
       * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(((k+1:ℕ)):ℂ) * s)‖
     = Real.log (Ideal.absNorm 𝔭.1)
       * (Ideal.absNorm 𝔭.1:ℝ) ^ (-(((k+1:ℕ)):ℝ) * s.re) := by
   intro 𝔭 k
   have h2 := hfacts 𝔭
   have hN1:(1:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by
     exact_mod_cast (by omega:1 ≤ Ideal.absNorm 𝔭.1)
   have hlogeq:‖Complex.log (Ideal.absNorm 𝔭.1:ℂ)‖ = Real.log (Ideal.absNorm 𝔭.1) := by
     rw [show ((Ideal.absNorm 𝔭.1:ℕ):ℂ) = (((Ideal.absNorm 𝔭.1:ℝ)):ℂ) by
         push_cast; ring,
       ← Complex.ofReal_log (by linarith), Complex.norm_real, Real.norm_eq_abs,
       abs_of_nonneg (Real.log_nonneg hN1)]
   rw [norm_mul, hlogeq, Complex.norm_natCast_cpow_of_pos (by omega)]
   congr 2
   rw [show (-(((k+1:ℕ)):ℂ) * s) = -((((k+1:ℕ)):ℝ):ℂ) * s by push_cast; ring]
   rw [neg_mul, Complex.neg_re, Complex.re_ofReal_mul]
   ring
 -- summability of the double family
 have hsummable:Summable (fun pk:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ =>
     Complex.log (Ideal.absNorm pk.1.1:ℂ)
       * (Ideal.absNorm pk.1.1:ℂ) ^ (-(((pk.2+1:ℕ)):ℂ) * s)) := by
   refine Summable.of_norm ?_
   refine (summable_primeIdeal_pow_log_rpow K hs).congr (fun pk => ?_)
   exact (hnorm pk.1 pk.2).symm
 exact hsummable

theorem neg_logDeriv_dedekindZeta_eq_tsum_prod {s:ℂ} (hs:1 < s.re) :
   -(logDeriv (NumberField.dedekindZeta K) s)
     = ∑' pk:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} × ℕ,
         Complex.log (Ideal.absNorm pk.1.1:ℂ)
           * (Ideal.absNorm pk.1.1:ℂ) ^ (-(((pk.2+1:ℕ)):ℂ) * s) := by
 have hfacts:∀ 𝔭:{𝔭:Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
     2 ≤ Ideal.absNorm 𝔭.1 := fun 𝔭 => two_le_absNorm_of_prime K
 have hsummable := summable_primeIdeal_complex_log K s hs
 have hslice := fun P ↦ hsummable.prod_factor P
 rw [neg_logDeriv_dedekindZeta_eq_tsum K hs, hsummable.tsum_prod' hslice]
 refine tsum_congr (fun 𝔭 => ?_)
 -- per-prime geometric expansion
 set w:ℂ := (Ideal.absNorm 𝔭.1:ℂ) ^ (-s) with hw
 have hwlt:‖w‖ < 1 := by
   rw [hw, Complex.norm_natCast_cpow_of_pos (by have := hfacts 𝔭; omega), Complex.neg_re]
   have hN2:(2:ℝ) ≤ (Ideal.absNorm 𝔭.1:ℝ) := by exact_mod_cast hfacts 𝔭
   rw [Real.rpow_neg (by linarith), inv_lt_one_iff₀]
   right
   exact Real.one_lt_rpow_iff_of_pos (by linarith) |>.mpr
     (Or.inl ⟨by linarith, by linarith⟩)
 have hgeom:(∑' k:ℕ, w ^ (k+1)) = w / (1 - w) := by
   rw [show (fun k:ℕ => w ^ (k+1)) = fun k:ℕ => w * w ^ k from
     funext (fun k => pow_succ' w k), tsum_mul_left,
     tsum_geometric_of_norm_lt_one hwlt, div_eq_mul_inv]
 have hcpow:∀ k:ℕ, (Ideal.absNorm 𝔭.1:ℂ) ^ (-(((k+1:ℕ)):ℂ) * s) = w ^ (k+1) := by
   intro k
   rw [hw, show (-(((k+1:ℕ)):ℂ) * s) = (((k+1:ℕ)):ℂ) * (-s) by ring,
     Complex.cpow_nat_mul]
 calc Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (Ideal.absNorm 𝔭.1:ℂ) ^ (-s)
       / (1 - (Ideal.absNorm 𝔭.1:ℂ) ^ (-s))
     = Complex.log (Ideal.absNorm 𝔭.1:ℂ) * (w / (1 - w)) := by
       rw [hw, mul_div_assoc]
   _ = Complex.log (Ideal.absNorm 𝔭.1:ℂ) * ∑' k:ℕ, w ^ (k+1) := by rw [hgeom]
   _ = ∑' k:ℕ, Complex.log (Ideal.absNorm 𝔭.1:ℂ) * w ^ (k+1) := tsum_mul_left.symm
   _ = ∑' k:ℕ, Complex.log (Ideal.absNorm 𝔭.1:ℂ)
         * (Ideal.absNorm 𝔭.1:ℂ) ^ (-(((k+1:ℕ)):ℂ) * s) := by
       refine tsum_congr (fun k => ?_)
       rw [hcpow k]

end DedekindResidue
namespace Elliott

open Ideal NumberField Filter
open scoped ArithmeticFunction.vonMangoldt Topology

def primePowerNorm (K:Type*) [Field K] [NumberField K] (u:PrimeIdeal K × ℕ):ℕ :=
 absNorm u.1.val ^ (u.2+1)

def idealMangoldt (K:Type*) [Field K] [NumberField K] (n:ℕ):ℝ :=
 ∑' u:{u:PrimeIdeal K × ℕ // primePowerNorm K u = n}, Real.log (absNorm u.val.1.val)

theorem idealMangoldt_nonneg (K:Type*) [Field K] [NumberField K] (n:ℕ) :
   0 ≤ idealMangoldt K n := tsum_nonneg fun u ↦
 Real.log_nonneg (by exact_mod_cast (DedekindResidue.two_le_absNorm_of_prime (K := K)
   (𝔭 := u.val.1)).trans' (by decide:1 ≤ 2))

private theorem primePowerNorm_minFac (K:Type*) [Field K] [NumberField K] (u:PrimeIdeal K × ℕ) :
   (primePowerNorm K u).minFac = absNorm (under ℤ u.1.val) := by
 have:u.1.val.IsPrime := u.1.property.1
 have:NeZero u.1.val := ⟨u.1.property.2⟩
 have hp := Nat.absNorm_under_prime u.1.val
 rw [primePowerNorm, Nat.pow_minFac (by omega),
   ← Ideal.pow_inertiaDeg (absNorm (under ℤ u.1.val)) u.1.val,
   hp.pow_minFac (u.1.val.inertiaDeg_pos ℤ).ne']

theorem idealMangoldt_le (K:Type*) [Field K] [NumberField K] (n:ℕ) :
   idealMangoldt K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
 classical
 let T := {u:PrimeIdeal K × ℕ // primePowerNorm K u = n}
 by_cases ht:Nonempty T
 swap
 · have:IsEmpty {u:PrimeIdeal K × ℕ // primePowerNorm K u = n} := not_nonempty_iff.mp ht
   rw [idealMangoldt, tsum_empty]
   exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
 let u₀:T := Classical.choice ht
 let p := n.minFac
 let 𝔭 := Ideal.span {(p:ℤ)}
 have hp (u:T):p = absNorm (under ℤ u.val.1.val) := by
   simpa only [u.property] using primePowerNorm_minFac K u.val
 have hp':p.Prime := by
   have:u₀.val.1.val.IsPrime := u₀.val.1.property.1
   have:NeZero u₀.val.1.val := ⟨u₀.val.1.property.2⟩
   rw [hp u₀]
   exact Nat.absNorm_under_prime _
 have:Fact p.Prime := ⟨hp'⟩
 have:𝔭.IsMaximal := Int.ideal_span_isMaximal_of_prime p
 let inc (u:T):𝔭.primesOver (𝓞 K) :=
   ⟨u.val.1.val, u.val.1.property.1, by
     change u.val.1.val.LiesOver (Ideal.span {(p:ℤ)})
     rw [hp u]
     infer_instance⟩
 have hi:Function.Injective inc := by
   rintro ⟨⟨P, i⟩, hi⟩ ⟨⟨Q,j⟩, hj⟩ e
   obtain rfl:P = Q := Subtype.ext (congrArg (fun J:𝔭.primesOver (𝓞 K) ↦ J.val) e)
   have hpow:absNorm P.val ^ (i+1) = absNorm P.val ^ (j+1) := hi.trans hj.symm
   have := Nat.pow_right_injective (DedekindResidue.two_le_absNorm_of_prime (K := K) (𝔭 := P)) hpow
   congr 2
   omega
 have:Finite T := Finite.of_injective inc hi
 have hpw (u:T):p ^ u.val.1.val.inertiaDeg ℤ = absNorm u.val.1.val := by
   have:u.val.1.val.IsPrime := u.val.1.property.1
   rw [hp u]
   exact Ideal.pow_inertiaDeg _ _
 have hv:ArithmeticFunction.vonMangoldt n = Real.log p := by
   have:u₀.val.1.val.IsPrime := u₀.val.1.property.1
   rw [← u₀.property, primePowerNorm, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
     ← hpw u₀, ArithmeticFunction.vonMangoldt_apply_pow (u₀.val.1.val.inertiaDeg_pos ℤ).ne',
     ArithmeticFunction.vonMangoldt_apply_prime hp']
 let W (q:𝔭.primesOver (𝓞 K)):ℝ := ((q.val.ramificationIdx ℤ * q.val.inertiaDeg ℤ:ℕ):ℝ) * Real.log p
 have hlog:0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp'.one_le)
 have hsum:∑' q, W q = (Module.finrank ℚ K:ℝ) * Real.log p := by
   rw [tsum_fintype]
   simp only [W, ← Finset.sum_mul, ← Nat.cast_sum, sum_ramification_inertia_eq_finrank,
     RingOfIntegers.rank]
 rw [hv, ← hsum]
 apply Summable.tsum_le_tsum_of_inj (ι := T) inc hi _ _ Summable.of_finite Summable.of_finite
 · intro q _
   dsimp [W]
   positivity
 · intro u
   change Real.log (absNorm u.val.1.val:ℝ) ≤
     ((u.val.1.val.ramificationIdx ℤ * u.val.1.val.inertiaDeg ℤ:ℕ):ℝ) * Real.log p
   rw [← hpw u, Nat.cast_pow, Real.log_pow]
   have:u.val.1.val.IsPrime := u.val.1.property.1
   apply mul_le_mul_of_nonneg_right _ hlog
   exact_mod_cast Nat.le_mul_of_pos_left _ (u.val.1.val.ramificationIdx_pos ℤ)

end Elliott

namespace Elliott

open Complex Ideal NumberField

theorem idealMangoldt_series (K:Type*) [Field K] [NumberField K] {s:ℂ} (hs:1 < s.re) :
   LSeries (fun n ↦ (idealMangoldt K n:ℂ)) s = -logDeriv (dedekindZeta K) s := by
 let weight (u:PrimeIdeal K × ℕ):ℂ := log (absNorm u.1.val:ℂ) *
   (absNorm u.1.val:ℂ) ^ (-((u.2 + 1:ℕ):ℂ) * s)
 have hsum:HasSum weight (-logDeriv (dedekindZeta K) s) := by
   rw [DedekindResidue.neg_logDeriv_dedekindZeta_eq_tsum_prod K hs]
   exact (DedekindResidue.summable_primeIdeal_complex_log K s hs).hasSum
 have group := hsum.tsum_fiberwise (primePowerNorm K)
 rw [← group.tsum_eq]
 apply tsum_congr
 intro n
 have hterm:∀ u:{u:PrimeIdeal K × ℕ // primePowerNorm K u = n},
     weight u.val = (Real.log (absNorm u.val.1.val):ℂ) * (n:ℂ)^(-s) := by
   rintro ⟨u, hu⟩
   subst n
   dsimp only [weight, primePowerNorm]
   rw [Nat.cast_pow, ← natCast_cpow_natCast_mul, ofReal_log (Nat.cast_nonneg _), ofReal_natCast]
   congr 2
   ring
 change LSeries.term _ s n = ∑' u:{u:PrimeIdeal K × ℕ // primePowerNorm K u = n}, weight u.val
 rw [show (fun u:{u:PrimeIdeal K × ℕ // primePowerNorm K u = n} ↦ weight u.val) =
     fun u ↦ (Real.log (absNorm u.val.1.val):ℂ) * (n:ℂ)^(-s) from funext hterm,
   tsum_mul_right, ← ofReal_tsum]
 by_cases hn:n = 0
 · subst n
   simp [LSeries.term, zero_cpow (neg_ne_zero.mpr (ne_zero_of_one_lt_re hs))]
 · simp [LSeries.term, hn, idealMangoldt, cpow_neg, div_eq_mul_inv]

end Elliott

end
end

noncomputable section
namespace OMA.HooleyTail

open Complex NumberField NumberField.InfinitePlace Set Filter Asymptotics
open OMA.DedekindReflection
open DedekindZetaZeroFree.AbelianQuotient.Theta
open scoped Topology NumberField

variable (K:Type) [Field K] [NumberField K]

private theorem arch_at_zero:archFactor K 0 = 0 := by
 have h := Fintype.card_pos (α := InfinitePlace K)
 rw [card_eq_nrRealPlaces_add_nrComplexPlaces] at h
 have hr:Gammaℝ 0 = 0 := by simp [Gammaℝ_def]
 have hc:Gammaℂ 0 = 0 := by simp [Gammaℂ_def]
 by_cases he:nrRealPlaces K = 0
 · have hn:nrComplexPlaces K ≠ 0 := by omega
   simp [archFactor, hr, hc, he, hn]
 · simp [archFactor, hr, he]

def regularFactor:ℂ → ℂ := dslope (fun s => (archFactor K s)⁻¹) 0

theorem regularFactor_entire:Differentiable ℂ (regularFactor K) := by
 apply differentiableOn_univ.mp
 exact (Complex.differentiableOn_dslope univ_mem).mpr (differentiable_inv_archFactor K).differentiableOn

theorem mul_regularFactor (s:ℂ):s * regularFactor K s = (archFactor K s)⁻¹ := by
 simpa [regularFactor, arch_at_zero, smul_eq_mul] using
   sub_smul_dslope (fun z => (archFactor K z)⁻¹) 0 s

def regularZeta (s:ℂ) := regularFactor K s * (dedekindEntireCompletion K).xi s

theorem regularZeta_entire:Differentiable ℂ (regularZeta K) :=
 (regularFactor_entire K).mul (dedekindEntireCompletion K).entire

def continuedZeta (s:ℂ) := regularZeta K s / (s - 1)

theorem regularZeta_eq {s:ℂ} (hs:s ≠ 1) :
   regularZeta K s = (s - 1) * continuedZeta K s := by
 unfold continuedZeta
 field_simp [sub_ne_zero.mpr hs]

theorem continuedZeta_spec:ERH.IsDedekindZeta K (continuedZeta K) := by
 constructor
 · exact (regularZeta_entire K).differentiableOn.div
     (differentiable_id.sub_const _).differentiableOn (fun s hs => sub_ne_zero.mpr hs)
 · intro s hs
   have hs':s ≠ 1 := fun e => by simp [e] at hs
   rw [continuedZeta, regularZeta, (dedekindEntireCompletion K).series s hs,
     div_eq_iff (sub_ne_zero.mpr hs')]
   calc
     _ = (s * regularFactor K s) * archFactor K s * ((s-1) * dedekindZeta K s) := by ring
     _ = _ := by rw [mul_regularFactor, inv_mul_cancel₀ (archFactor_ne_zero K (by linarith))]; ring

theorem regularZeta_one_ne:regularZeta K 1 ≠ 0 := by
 have h := mul_regularFactor K 1
 rw [one_mul] at h
 rw [regularZeta, h]
 apply mul_ne_zero (inv_ne_zero (archFactor_ne_zero K (by norm_num)))
 change (1:ℂ) * (1 - 1) * (mixedThetaPair K).Λ₀ 1 +
   (alpha K:ℂ) * (Fintype.card (ClassGroup (𝓞 K)):ℂ) ≠ 0
 have hr := Units.regulator_pos K
 have ht := Units.torsionOrder_pos K
 have ha:0 < alpha K := by unfold alpha; positivity
 simpa only [sub_self, mul_zero, zero_mul, zero_add] using
   mul_ne_zero (ofReal_ne_zero.mpr ha.ne') (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

theorem regularZeta_ne_zero (hRH:ERH.ExtendedRiemannHypothesis K) {s:ℂ}
   (hs:1 / 2 < s.re):regularZeta K s ≠ 0 := by
 by_cases he:s = 1
 · exact he ▸ regularZeta_one_ne K
 rw [regularZeta_eq K he]
 apply mul_ne_zero (sub_ne_zero.mpr he)
 have spec := continuedZeta_spec K
 rcases lt_trichotomy s.re 1 with h | h | h
 · intro hz
   exact hs.ne' (hRH _ spec s (by linarith) h hz)
 · have es:s = 1 + I*s.im := by
     conv_lhs => rw [← re_add_im s, h, ofReal_one, mul_comm]
   have ht:s.im ≠ 0 := fun hz => he (by simpa [hz] using es)
   rw [es]
   apply Elliott.boundary_nonvanishing
   · have hv:Tendsto (fun x:ℝ => regularZeta K (1+x)) (𝓝[>] 0) (𝓝 (regularZeta K 1)) := by
       apply ((regularZeta_entire K 1).continuousAt.tendsto).comp
       exact (by simpa [Pi.add_def] using ((continuous_const.add Complex.continuous_ofReal).tendsto (0:ℝ)) :
         Tendsto (fun x:ℝ => (1:ℂ)+x) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
     have hxne:∀ᶠ x:ℝ in 𝓝[>] 0, (x:ℂ) ≠ 0 :=
       eventually_nhdsWithin_of_forall fun x hx => ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
     apply (isBigO_mul_iff_isBigO_div hxne).mp
     apply (hv.isBigO_one ℂ).congr' _ EventuallyEq.rfl
     filter_upwards [hxne] with x hx
     rw [regularZeta_eq K (by simpa using hx:(1:ℂ)+x ≠ 1)]
     simp
   · exact spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))
   · exact (spec.1.differentiableAt (isOpen_compl_singleton.mem_nhds (by simp [ht]))).continuousAt
   · intro x hx
     have hh := Elliott.dedekind_product_bound K (1+x) s.im (by linarith)
     push_cast at hh
     simpa only [spec.2 _ (by simp [hx]:1 < (1 + (x:ℂ)).re),
       spec.2 _ (by simpa using hx:1 < (1+(x:ℂ)+I*s.im).re),
       spec.2 _ (by simpa [mul_re] using hx:1 < (1+(x:ℂ)+2*I*s.im).re)] using hh
 · rw [spec.2 s h]
   exact Elliott.dedekind_ne_zero K h

end OMA.HooleyTail

end

namespace OMA.HooleyTail
open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Real Topology

theorem mellin_bounded_on_strip (P:WeakFEPair ℂ) (a b:ℝ) :
   ∃ C:ℝ, ∀ s:ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ₀ s‖ ≤ C := by
 let k (s:ℂ) (t:ℝ) := (t:ℂ) ^ (s-1) • P.f_modif t
 have hi (s:ℂ):IntegrableOn (k s) (Ioi 0) :=
   (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
 refine ⟨∫ t in Ioi (0:ℝ), ‖k a t‖ + ‖k b t‖, ?_⟩
 intro s ha hb
 apply (norm_integral_le_integral_norm (k s)).trans
 apply integral_mono_ae (hi s).norm ((hi a).norm.add (hi b).norm)
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 have ht':0 < t := ht
 change ‖k s t‖ ≤ ‖k a t‖ + ‖k b t‖
 simp only [k, norm_smul, norm_cpow_eq_rpow_re_of_pos ht', sub_re, one_re, ofReal_re]
 rcases le_total t 1 with h | h
 · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge ht' h (sub_le_sub_right ha 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_right (by positivity))
 · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h (sub_le_sub_right hb 1))
     (norm_nonneg (P.f_modif t))).trans (le_add_of_nonneg_left (by positivity))

private theorem norm_GammaReal_conj (s:ℂ):‖Gammaℝ (conj s)‖ = ‖Gammaℝ s‖ := by
 simp only [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
 rw [show conj s / 2 = conj (s/2) by rw [map_div₀, map_ofNat], Gamma_conj, norm_conj]
 simp

private theorem norm_GammaComplex_conj (s:ℂ):‖Gammaℂ (conj s)‖ = ‖Gammaℂ s‖ := by
 rw [← Gammaℝ_mul_Gammaℝ_add_one, ← Gammaℝ_mul_Gammaℝ_add_one]
 rw [show conj s + 1 = conj (s+1) by simp]
 simp only [norm_mul, norm_GammaReal_conj]

theorem gamma_boundary_ratios {s:ℂ} (hs:s.re = -(1/2:ℝ)) :
   ‖Gammaℝ (1-s)‖ = ‖Gammaℝ s‖ * (‖s‖ / (2 * Real.pi)) ∧
   ‖Gammaℂ (1-s)‖ = ‖Gammaℂ s‖ * (‖s‖ / (2 * Real.pi)) *
     (‖s+1‖ / (2 * Real.pi)) := by
 have he:1-s = conj (s+2) := by apply Complex.ext <;> simp [hs]; ring
 have h0:s ≠ 0 := by intro h; simp [h] at hs
 have h1:s+1 ≠ 0 := by
   intro h
   have := congrArg re h
   norm_num [hs] at this
 rw [he, norm_GammaReal_conj, norm_GammaComplex_conj, Gammaℝ_add_two h0,
   show s+2 = s+1+1 by ring, Gammaℂ_add_one h1, Gammaℂ_add_one h0]
 simp only [norm_mul, norm_div, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
 constructor <;> ring

end OMA.HooleyTail

noncomputable section
namespace OMA.HooleyTail
open Complex NumberField Elliott
open scoped Topology

private def σ₀:ℝ := 3/2
private theorem sigma_gt:1 < σ₀ := by norm_num [σ₀]

private def weight (n:ℕ) := (n:ℝ) ^ (-σ₀)

private theorem basic_sum:Summable (fun n:ℕ => ArithmeticFunction.vonMangoldt n * weight n) := by
 have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (σ₀:ℂ)) sigma_gt).norm
 apply h.congr
 intro n
 by_cases hn:n = 0
 · simp [hn, LSeries.term]
 · rw [LSeries.term, if_neg hn, norm_div]
   change ‖((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)‖ / _ = _
   rw [Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
     norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), ofReal_re, weight,
     Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

private def primeWeight (K:Type) [Field K] [NumberField K] (u:PrimeIdeal K × ℕ) :=
 Real.log (Ideal.absNorm u.1.1) * weight (primePowerNorm K u)

private theorem primeWeight_sum (K:Type) [Field K] [NumberField K]:Summable (primeWeight K) := by
 apply (DedekindResidue.summable_primeIdeal_pow_log_rpow K sigma_gt).congr
 intro u
 simp only [primeWeight, weight, primePowerNorm, Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
 congr 2
 ring

private theorem weighted_bound (K:Type) [Field K] [NumberField K] :
   (∑' u, primeWeight K u) ≤ (Module.finrank ℚ K:ℝ) * ∑' n, ArithmeticFunction.vonMangoldt n * weight n := by
 have h := (primeWeight_sum K).hasSum.tsum_fiberwise (primePowerNorm K)
 rw [← h.tsum_eq, ← tsum_mul_left]
 apply h.summable.tsum_le_tsum _ (basic_sum.mul_left _)
 intro n
 change (∑' u:{v:PrimeIdeal K × ℕ // primePowerNorm K v = n},
   Real.log (Ideal.absNorm u.1.1.1) * weight (primePowerNorm K u.1)) ≤ _
 let T := {v:PrimeIdeal K × ℕ // primePowerNorm K v = n}
 have eqn (u:T):primePowerNorm K u.1 = n := u.2
 simp_rw [eqn, tsum_mul_right]
 rw [← mul_assoc]
 exact mul_le_mul_of_nonneg_right (idealMangoldt_le K n) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

def rightConstant:ℝ :=
 (2 / Real.log 2) * ∑' n, ArithmeticFunction.vonMangoldt n * weight n

theorem eulerLog_bound (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2 ≤ s.re) :
   ‖∑' P:PrimeIdeal K, -log (1 - (Ideal.absNorm P.1:ℂ) ^ (-s))‖ ≤
     rightConstant * Module.finrank ℚ K := by
 let f (P:PrimeIdeal K) := -log (1 - (Ideal.absNorm P.1:ℂ) ^ (-s))
 let g (u:PrimeIdeal K × ℕ) := (2 / Real.log 2) * primeWeight K u
 let inc (P:PrimeIdeal K):PrimeIdeal K × ℕ := (P,0)
 have hg:Summable g := (primeWeight_sum K).mul_left _
 have pos2:0 < Real.log 2 := Real.log_pos (by norm_num)
 have hnon (u:PrimeIdeal K × ℕ):0 ≤ g u := by
   have hN := DedekindResidue.two_le_absNorm_of_prime_real K (𝔭 := u.1)
   have hl:0 ≤ Real.log (Ideal.absNorm u.1.1) := Real.log_nonneg (by linarith)
   dsimp [g, primeWeight, weight]
   positivity
 have hinj:Function.Injective inc := fun _ _ h => congrArg Prod.fst h
 have hle (P:PrimeIdeal K):‖f P‖ ≤ g (inc P) := by
   let N := Ideal.absNorm P.val
   have hN:(2:ℝ) ≤ N := DedekindResidue.two_le_absNorm_of_prime_real K
   have hN':0 < (N:ℝ) := by linarith
   have hz:‖(N:ℂ)^(-s)‖ ≤ weight N := by
     rw [norm_natCast_cpow_of_pos (by exact_mod_cast hN'), neg_re]
     exact Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg hs)
   have hsmall:weight N ≤ 1/2 := by
     calc
       _ ≤ (N:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [σ₀])
       _ ≤ _ := by rw [Real.rpow_neg_one, one_div]; exact (inv_le_inv₀ hN' (by norm_num)).mpr hN
   have hh := norm_log_one_add_half_le_self (z := -((N:ℂ)^(-s))) (by simpa using hz.trans hsmall)
   have hlog := Real.log_le_log (by norm_num:0 < (2:ℝ)) hN
   have hfac:(3/2:ℝ) ≤ 2 / Real.log 2 * Real.log N := by
     rw [div_mul_eq_mul_div, le_div_iff₀ pos2]
     linarith
   change ‖-log (1 - (N:ℂ)^(-s))‖ ≤ 2 / Real.log 2 * (Real.log N * weight (N ^ (0+1)))
   rw [norm_neg, pow_one, ← mul_assoc]
   apply le_trans _ (mul_le_mul hfac hz (norm_nonneg _) (by linarith))
   simpa [sub_eq_add_neg] using hh
 have hf := (hg.comp_injective hinj).of_nonneg_of_le (fun P => norm_nonneg (f P)) hle
 apply (norm_tsum_le_tsum_norm hf).trans
 apply (hf.tsum_le_tsum_of_inj inc hinj (fun u _ => hnon u) hle hg).trans
 rw [show (∑' u, g u) = (2 / Real.log 2) * ∑' u, primeWeight K u by exact tsum_mul_left]
 unfold rightConstant
 calc
   _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_bound K) (by positivity)
   _ = _ := by ring

theorem log_norm_dedekind_bound (K:Type) [Field K] [NumberField K] {s:ℂ} (hs:3/2 ≤ s.re) :
   |Real.log ‖dedekindZeta K s‖| ≤ rightConstant * Module.finrank ℚ K := by
 rw [dedekind_eq_exp_primeIdeal_log K (by linarith), norm_exp, Real.log_exp]
 exact (Complex.abs_re_le_norm _).trans (eulerLog_bound K hs)

end OMA.HooleyTail

end

namespace OMA.HooleyTail
open Finset

theorem largeIndexPrimes_card (a:ℤ) (ha:1 < a.natAbs) (M:ℕ) (S:Finset ℕ)
   (hS:∀ p ∈ S, p.Prime ∧ ∃ m ∈ Icc 1 M, (a:ZMod p)^m = 1) :
   2 ^ S.card ≤ (2 * a.natAbs) ^ (M * M) := by
 classical
 let N := ∏ m ∈ Icc 1 M, (a ^ m - 1).natAbs
 have hNz:0 < N := by
   apply Finset.prod_pos
   intro m hm
   apply Int.natAbs_pos.mpr
   intro he
   have hh := congrArg Int.natAbs (sub_eq_zero.mp he)
   rw [Int.natAbs_pow] at hh
   exact (one_lt_pow₀ ha (by have := (mem_Icc.mp hm).1; omega)).ne' hh
 have hs:S ⊆ N.primeFactors := by
   intro p hp
   obtain ⟨hpp, m, hm, hpow⟩ := hS p hp
   apply Nat.mem_primeFactors.mpr
   refine ⟨hpp, ?_, hNz.ne'⟩
   apply dvd_trans _ (Finset.dvd_prod_of_mem _ hm)
   have hz:((a^m-1:ℤ):ZMod p) = 0 := by push_cast; rw [hpow, sub_self]
   exact_mod_cast (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
 calc
   2 ^ S.card = ∏ _ ∈ S, 2 := by simp
   _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp => (hS p hp).1.two_le)
   _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le' hs
     (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le)
   _ ≤ N := Nat.le_of_dvd hNz (Nat.prod_primeFactors_dvd N)
   _ ≤ ∏ _ ∈ Icc 1 M, (2 * a.natAbs)^M := by
     apply Finset.prod_le_prod'
     intro m hm
     obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
     have ham:1 ≤ a.natAbs ^ m := Nat.one_le_pow _ _ (by omega)
     calc
       _ ≤ a.natAbs ^ m + 1 := by simpa [Int.natAbs_pow] using Int.natAbs_sub_le (a^m) 1
       _ ≤ 2 ^ m * a.natAbs ^ m := by
         have ht:2 ≤ (2:ℕ)^m := by simpa using (Nat.pow_le_pow_right (by decide:0 < 2) hm1)
         nlinarith
       _ = (2 * a.natAbs)^m := (mul_pow ..).symm
       _ ≤ _ := Nat.pow_le_pow_right (by omega) hmM
   _ = _ := by simp [← pow_mul]

open Filter Real
open scoped Topology

noncomputable def largeRange (a:ℤ) (x:ℕ):Finset ℕ := by
 classical
 exact x.primesLE.filter fun p => ∃ q:Nat.Primes,
   √(x:ℝ) * (log x)^2 < q.val ∧ q.val ∣ p-1 ∧ (a:ZMod p)^((p-1)/q.val) = 1

theorem largeRange_bound (a:ℤ) (ha:1 < a.natAbs) {x:ℕ} (hx:1 < x) :
   ((largeRange a x).card:ℝ) * log 2 ≤
     (x:ℝ) / (log x)^4 * log (2 * (a.natAbs:ℝ)) := by
 let M := ⌊√(x:ℝ) / (log x)^2⌋₊
 have hx':1 < (x:ℝ) := by exact_mod_cast hx
 have hl := log_pos hx'
 have hroot := Real.sqrt_pos.mpr (zero_lt_one.trans hx')
 have hf := largeIndexPrimes_card a ha M (largeRange a x) (by
   intro p hp
   classical
   obtain ⟨hp, q, hq, hd, he⟩ := Finset.mem_filter.mp hp
   obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
   have hm:0 < p-1 := Nat.sub_pos_of_lt hprime.one_lt
   have hq':(0:ℝ) < q.val := by exact_mod_cast q.property.pos
   let m := (p-1)/q.val
   refine ⟨hprime, m, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) q.property.pos, ?_⟩, he⟩
   apply Nat.le_floor
   have hmx:(m:ℝ)*q.val ≤ x := by
     exact_mod_cast (Nat.div_mul_cancel hd).le.trans (Nat.sub_le _ _ |>.trans hle)
   have hm0:(0:ℝ) ≤ m := Nat.cast_nonneg _
   have hmt := (mul_le_mul_of_nonneg_left hq.le hm0).trans hmx
   apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
   apply (le_of_mul_le_mul_right (a := √(x:ℝ)) (by
     calc
       (m:ℝ) * (log x)^2 * √(x:ℝ) = (m:ℝ) * (√(x:ℝ) * (log x)^2) := by ring
       _ ≤ _ := hmt
       _ = √(x:ℝ) * √(x:ℝ) := (Real.mul_self_sqrt (by positivity)).symm) hroot))
 have hf':(2:ℝ) ^ (largeRange a x).card ≤ (2 * (a.natAbs:ℝ)) ^ (M*M) := by exact_mod_cast hf
 have hh := Real.log_le_log (by positivity) hf'
 rw [Real.log_pow, Real.log_pow] at hh
 apply hh.trans
 have ha':1 < (a.natAbs:ℝ) := by exact_mod_cast ha
 apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
 rw [Nat.cast_mul]
 have hM:(M:ℝ) ≤ √(x:ℝ) / (log x)^2 := Nat.floor_le (by positivity)
 calc
   _ ≤ (√(x:ℝ) / (log x)^2) * (√(x:ℝ) / (log x)^2) :=
     mul_self_le_mul_self (Nat.cast_nonneg _) hM
   _ = _ := by rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; ring

theorem prime_counting_lower:∀ᶠ x:ℕ in atTop,
   (x:ℝ) * (log 2 / 2) ≤ (x.primeCounting:ℝ) * log x := by
 have hc:0 < log 2 / 4 := by positivity
 have ht:Tendsto (fun n:ℕ => (n:ℝ)+1) atTop atTop :=
   tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ)))
 filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hc), eventually_gt_atTop 1] with x hb hx
 have hx':1 < (x:ℝ) := by exact_mod_cast hx
 have h := (div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge x)
 change ‖log ((x:ℝ)+1)‖ ≤ (log 2/4)*‖(x:ℝ)+1‖ at hb
 rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (x:ℝ)+1 by positivity)] at hb
 have hh := (le_abs_self _).trans hb
 nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (Real.log_nonneg (by norm_num:1 ≤ (2:ℝ)))]

theorem largeRange_relative (a:ℤ) (ha:1 < a.natAbs) (ε:ℝ) (hε:0 < ε) :
   ∀ᶠ x:ℕ in atTop, ((largeRange a x).card:ℝ) / x.primeCounting < ε := by
 let A := log (2 * (a.natAbs:ℝ))
 let c := log 2 / 2
 have hc:0 < c := by dsimp [c]; positivity
 have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
 have hlim:Tendsto (fun n:ℕ => A / (log (n:ℝ))^3) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide:3 ≠ 0)).comp hL)
 filter_upwards [prime_counting_lower, eventually_gt_atTop 1,
   hlim.eventually_lt_const (mul_pos (mul_pos hε hc) (Real.log_pos (by norm_num:1 < (2:ℝ))))] with x hp hx ht
 have hx':1 < (x:ℝ) := by exact_mod_cast hx
 have hl := Real.log_pos hx'
 have hpc:0 < (x.primeCounting:ℝ) := by
   by_contra! hn
   exact (mul_pos (zero_lt_one.trans hx') hc).not_ge (hp.trans (mul_nonpos_of_nonpos_of_nonneg hn hl.le))
 rw [div_lt_iff₀ hpc]
 apply (mul_lt_mul_iff_left₀ (mul_pos hl (Real.log_pos (by norm_num:1 < (2:ℝ))))).mp
 have h3 := (div_lt_iff₀ (pow_pos hl 3)).mp ht
 have h4 := (le_div_iff₀ (pow_pos hl 4)).mp (show ((largeRange a x).card:ℝ)*log 2 ≤
   ((x:ℝ)*A) / (log x)^4 by simpa only [div_mul_eq_mul_div] using largeRange_bound a ha hx)
 have ht' := mul_lt_mul_of_pos_left h3 (zero_lt_one.trans hx')
 have hscaled:((largeRange a x).card:ℝ)*log 2*log x < (x:ℝ)*c*ε*log 2 := by
   apply (mul_lt_mul_iff_left₀ (pow_pos hl 3)).mp
   nlinarith only [h4, ht']
 have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ ε*log 2 by positivity)
 dsimp [c] at hscaled
 nlinarith only [hscaled, hp']

end OMA.HooleyTail

/- Disk estimates adapted under Apache-2.0 from ChebyshevBias, based on
@nil-commits, Arithmetica4 (023f6441), via @marcusbuffett, OMA PR 5370. -/
namespace OMA.HooleyTail
open Complex MeasureTheory Set Filter Topology Metric
theorem borelCaratheodory_sub_center {f:ℂ → ℂ} {z₀ z:ℂ} {M R r:ℝ}
   (hR:0 < R) (hrR:r < R)
   (hf:DifferentiableOn ℂ f (Metric.ball z₀ R))
   (hre:∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
   (hz:‖z - z₀‖ ≤ r) :
   ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
 have hz_ball:z - z₀ ∈ Metric.ball (0:ℂ) R := by
   rw [Metric.mem_ball, dist_zero_right]
   exact lt_of_le_of_lt hz hrR
 have hz₀_mem:z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
 have hA_nonneg:0 ≤ M - (f z₀).re := sub_nonneg.mpr (hre z₀ hz₀_mem)
 set g:ℂ → ℂ := fun w => f (z₀ + w) - f z₀
 have hg_diff:DifferentiableOn ℂ g (Metric.ball (0:ℂ) R) := by
   refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
     (differentiableOn_const (f z₀))
   intro w hw
   simpa [Metric.mem_ball, dist_eq_norm] using hw
 have hg0:g 0 = 0 := by simp [g]
 
 have hε:∀ ε:ℝ, 0 < ε →
     ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
   intro ε hε0
   have hM':0 < M - (f z₀).re + ε := by linarith
   have hmaps:Set.MapsTo g (Metric.ball (0:ℂ) R) {w:ℂ | w.re ≤ M - (f z₀).re + ε} := by
     intro w hw
     have hw':z₀ + w ∈ Metric.ball z₀ R := by
       rw [Metric.mem_ball, dist_zero_right] at hw
       rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
       exact hw
     show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
     rw [Complex.sub_re]
     linarith [hre (z₀ + w) hw']
   have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
   have hgz:g (z - z₀) = f z - f z₀ := by simp [g]
   rw [hgz] at hbc
   have hmono:2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
       (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
     have hden1:0 < R - ‖z - z₀‖ := by linarith
     have hden2:0 < R - r := by linarith
     have h1:‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
       rw [div_le_div_iff₀ hden1 hden2]
       nlinarith [norm_nonneg (z - z₀)]
     have h2 := mul_le_mul_of_nonneg_left h1 (by linarith:0 ≤ 2 * (M - (f z₀).re + ε))
     linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
         2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
       show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
         (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
   exact hbc.trans hmono
 
 by_contra hlt
 push Not at hlt
 set gap:ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
 have hgap:0 < gap := sub_pos.mpr hlt
 have hr_nonneg:0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
 have hcoeff_nonneg:0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
 set ε:ℝ := gap / (2 * (2 * r / (R - r) + 1))
 have hε0:0 < ε := by positivity
 have hbd := hε ε hε0
 have hmul:(2 * r / (R - r)) * ε ≤ gap / 2 := by
   dsimp only [ε]
   have hden:0 < 2 * (2 * r / (R - r) + 1) := by positivity
   rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
   nlinarith
 linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
     (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]
theorem exists_holomorphic_log_ball {h:ℂ → ℂ} {s₀:ℂ} {r:ℝ} (hr:0 < r)
   (hh:DifferentiableOn ℂ h (Metric.ball s₀ r))
   (hnz:∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
   ∃ L:ℂ → ℂ, L s₀ = 0 ∧
     (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
     (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
 set H:ℂ → ℂ := fun z => deriv h z / h z
 have hH_diff:DifferentiableOn ℂ H (Metric.ball s₀ r) :=
   (hh.deriv Metric.isOpen_ball).div hh hnz
 obtain ⟨L, hL0, hL_deriv⟩ := hH_diff.isExactOn_ball.with_val_at s₀ 0
 refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
 
 set q:ℂ → ℂ := fun w => h w * cexp (-L w)
 have hq_deriv:∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
   intro w hw
   have hh_at:HasDerivAt h (deriv h w) w :=
     (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
   have hL_at:HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
   have hexp:HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
     hL_at.neg.cexp
   refine (hh_at.mul hexp).congr_deriv ?_
   have hne := hnz w hw
   field_simp [hne]
   ring
 have hq_const:q z = q s₀ := by
   have hconv:Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
   refine hconv.is_const_of_fderivWithin_eq_zero
     (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt) ?_
     hz (Metric.mem_ball_self hr)
   intro w hw
   rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
     ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
   simp
 have hqs₀:q s₀ = h s₀ := by simp [q, hL0]
 have hhz₀:h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
 rw [hqs₀] at hq_const
 dsimp only [q] at hq_const
 have hmul:h z = h s₀ * cexp (L z) := by
   calc h z = (h z * cexp (-L z)) * cexp (L z) := by
         rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
     _ = h s₀ * cexp (L z) := by rw [hq_const]
 rw [hmul, mul_div_cancel_left₀ _ hhz₀]

theorem logDerivative_disk_bound {h:ℂ → ℂ} {c z:ℂ} {M R e:ℝ}
   (he:0 < e) (hR:0 < R) (hz:dist z c ≤ R - 2*e)
   (hd:DifferentiableOn ℂ h (ball c R)) (hn:∀ w ∈ ball c R, h w ≠ 0)
   (hM:∀ w ∈ ball c R, Real.log ‖h w / h c‖ ≤ M) :
   ‖deriv h z / h z‖ ≤ 2*R*M / e^2 := by
 obtain ⟨L,h0,hL,heq⟩ := exists_holomorphic_log_ball hR hd hn
 have hLd:DifferentiableOn ℂ L (ball c R) :=
   fun w hw => (hL w hw).differentiableAt.differentiableWithinAt
 have hre (w:ℂ) (hw:w ∈ ball c R):(L w).re ≤ M := by
   simpa only [← heq w hw, Complex.norm_exp, Real.log_exp] using hM w hw
 have hM0:0 ≤ M := by simpa only [h0, zero_re] using hre c (mem_ball_self hR)
 have hsub:closedBall z e ⊆ ball c R := by
   intro w hw
   rw [mem_ball]
   linarith [dist_triangle w z c, mem_closedBall.mp hw]
 have hbound (w:ℂ) (hw:w ∈ sphere z e):‖L w‖ ≤ 2*R*M/e := by
   have hw':‖w-c‖ ≤ R-e := by
     rw [← dist_eq_norm]
     linarith [dist_triangle w z c, mem_sphere.mp hw]
   have hh := borelCaratheodory_sub_center hR (by linarith:R-e < R) hLd hre hw'
   rw [h0, sub_zero, zero_re, sub_zero, sub_sub_cancel] at hh
   apply hh.trans
   rw [div_mul_eq_mul_div]
   exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hM0) he.le
 have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le he (hLd.diffContOnCl_ball hsub) hbound
 rw [(hL _ (hsub (mem_closedBall_self he.le))).deriv] at hh
 simpa only [div_div, pow_two] using hh

end OMA.HooleyTail

namespace OMA.HooleyTail
open Complex Set MeasureTheory Filter
open scoped Topology

noncomputable def rieszWeight (x:ℝ):ℂ := (Ioc 0 1).indicator (fun t:ℝ => (1-(t:ℂ))^2) x
noncomputable def rieszKernel (s:ℂ) := 2 / (s * (s+1) * (s+2))

theorem riesz_mellin {s:ℂ} (hs:0 < s.re):HasMellin rieszWeight s (rieszKernel s) := by
 have h0 := hasMellin_one_Ioc hs
 have h1 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
 have h2 := hasMellin_cpow_Ioc 2 (s := s) (by norm_num; linarith)
 have hsm := hasMellin_const_smul h1.1 (2:ℂ)
 have hsub := hasMellin_sub h0.1 hsm.1
 have h := hasMellin_add hsub.1 h2.1
 rw [hsub.2, h0.2, hsm.2, h1.2, h2.2] at h
 convert h using 1 <;> first | rfl | skip
 · funext t
   by_cases ht:t ∈ Ioc (0:ℝ) 1
   · simp [rieszWeight, ht, smul_eq_mul]; ring
   · simp [rieszWeight, ht]
 · have ha:s ≠ 0 := ne_zero_of_re_pos hs
   have hb:s+1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
   have hc:s+2 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
   simp only [rieszKernel, smul_eq_mul]
   field_simp
   ring

theorem rieszKernel_integrable:VerticalIntegrable rieszKernel 2 := by
 let z (y:ℝ) := (2:ℂ)+(y:ℂ)*I
 have hz (y:ℝ):(z y).re = 2 := by simp [z]
 have hn (y:ℝ) (k:ℕ):z y + k ≠ 0 :=
   ne_zero_of_re_pos (by simp [hz]; positivity)
 apply integrable_inv_one_add_sq.mono'
 · apply Continuous.aestronglyMeasurable
   unfold rieszKernel
   apply Continuous.div continuous_const (by fun_prop)
   intro y
   exact mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by simp)) (by simpa [z] using hn y 1))
     (by simpa [z] using hn y 2)
 · apply Filter.Eventually.of_forall
   intro t
   change ‖2 / (z t * (z t + 1) * (z t + 2))‖ ≤ _
   have hs (k:ℕ):‖z t+k‖^2 = (2+(k:ℝ))^2+t^2 := by
     simp [Complex.sq_norm, Complex.normSq_apply, z]
     ring
   have hs0:‖z t‖ ^ 2 = 4 + t^2 := by convert hs 0 using 1 <;> norm_num
   have e1 := hs 1
   have e2 := hs 2
   norm_num at e1 e2
   have hs1:‖z t‖ ≤ ‖z t+1‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
   have hs2:2 ≤ ‖z t+2‖ := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (by nlinarith [sq_nonneg t])
   have hp:0 < ‖z t‖ := norm_pos_iff.mpr (ne_zero_of_re_pos (by rw [hz]; norm_num))
   have hp1 := hp.trans_le hs1
   have hp2:0 < ‖z t+2‖ := lt_of_lt_of_le (by norm_num:(0:ℝ)<2) hs2
   rw [norm_div, norm_ofNat, norm_mul, norm_mul, ← one_div,
     div_le_div_iff₀ (by positivity) (by positivity), one_mul]
   calc
     _ ≤ (‖z t‖ * ‖z t‖) * 2 := by nlinarith
     _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs1 hp.le) hs2 (by norm_num) (by positivity)

theorem riesz_inversion {x:ℝ} (hx:0 < x) :
   mellinInv 2 rieszKernel x = rieszWeight x := by
 have hd (t:ℝ):mellin rieszWeight ((2:ℝ)+(t:ℂ)*I) = rieszKernel ((2:ℝ)+(t:ℂ)*I) :=
   (riesz_mellin (by simp)).2
 have hi:VerticalIntegrable (mellin rieszWeight) 2 := by
   exact rieszKernel_integrable.congr (.of_forall fun t => (hd t).symm)
 have hct:ContinuousAt rieszWeight x := by
   have H:Continuous (fun t:ℝ => ((max (1-t) 0:ℝ):ℂ)^2) := by fun_prop
   apply H.continuousAt.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t ≤ 1
   · simp [rieszWeight, ht, h]
   · simp [rieszWeight, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 simpa only [mellinInv, hd] using mellinInv_mellin_eq 2 rieszWeight hx
   (riesz_mellin (by norm_num:0 < ((2:ℝ):ℂ).re)).1 hi hct

end OMA.HooleyTail

namespace OMA.HooleyTail
open Finset

noncomputable def secondRieszMean (f:ℕ → ℝ) (N:ℕ) :=
 ∑ n ∈ Icc 1 N, f n * (1 - (n:ℝ)/N)^2

theorem sum_le_four_riesz (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) {x:ℕ} (hx:0 < x) :
   ∑ n ∈ Icc 1 x, f n ≤ 4 * secondRieszMean f (2*x) := by
 have hx':0 < (x:ℝ) := by exact_mod_cast hx
 calc
   _ ≤ ∑ n ∈ Icc 1 x, 4 * (f n * (1-(n:ℝ)/(2*x))^2) := by
     apply sum_le_sum
     intro n hn
     have hn':(n:ℝ) ≤ x := by exact_mod_cast (mem_Icc.mp hn).2
     have hfrac:(n:ℝ)/(2*x) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
     have hsq := (sq_le_sq₀ (by norm_num:(0:ℝ) ≤ 1/2) (by linarith:0 ≤ 1-(n:ℝ)/(2*x))).mpr
       (by linarith:1/2 ≤ 1-(n:ℝ)/(2*x))
     nlinarith [mul_le_mul_of_nonneg_left hsq (hf n)]
   _ ≤ ∑ n ∈ Icc 1 (2*x), 4 * (f n * (1-(n:ℝ)/(2*x))^2) := by
     exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun n _ _ => by
       have := hf n
       positivity)
   _ = _ := by simp [secondRieszMean, mul_sum]
end OMA.HooleyTail

noncomputable section
namespace OMA.HooleyTail
open Complex NumberField NumberField.InfinitePlace OMA.DedekindReflection
open scoped NumberField

variable (K:Type) [Field K] [NumberField K]

theorem arch_norm_left {s:ℂ} (hs:s.re = -(1/2:ℝ)) :
   ‖archFactor K (1-s)‖ = ‖archFactor K s‖ * (discr K).natAbs *
     (‖s‖ / (2*Real.pi)) ^ nrRealPlaces K *
     (‖s‖ / (2*Real.pi) * (‖s+1‖ / (2*Real.pi))) ^ nrComplexPlaces K := by
 obtain ⟨hr,hc⟩ := gamma_boundary_ratios hs
 simp only [archFactor, norm_mul, norm_pow, hr, hc, mul_pow, norm_exp, mul_re, ofReal_re,
   ofReal_im, mul_zero, sub_zero, sub_re, one_re, hs]
 have hD:0 < ((discr K).natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 rw [show (1 - -(1/2:ℝ)) * (Real.log (discr K).natAbs / 2) =
   (-(1/2:ℝ))*(Real.log (discr K).natAbs / 2) + Real.log (discr K).natAbs by ring,
   Real.exp_add, Real.exp_log hD]
 ring

theorem regularZeta_left {s:ℂ} (hs:s.re = -(1/2:ℝ)) :
   ‖regularZeta K s‖ = ‖s-1‖ * ‖dedekindZeta K (1-s)‖ * (discr K).natAbs *
     (‖s‖/(2*Real.pi))^nrRealPlaces K *
     (‖s‖/(2*Real.pi)*(‖s+1‖/(2*Real.pi)))^nrComplexPlaces K := by
 have hp:1 < (1-s).re := by rw [sub_re, one_re, hs]; norm_num
 have hA:archFactor K s ≠ 0 := by
   intro hz
   have H := arch_norm_left K hs
   rw [hz, norm_zero, zero_mul, zero_mul, zero_mul, norm_eq_zero] at H
   exact archFactor_ne_zero K (zero_lt_one.trans hp) H
 have he := (dedekindEntireCompletion K).reflect s
 rw [(dedekindEntireCompletion K).series _ hp] at he
 have h0:s ≠ 0 := fun e => by simp [e] at hs
 have hf:regularZeta K s = (s-1)*dedekindZeta K (1-s)*archFactor K (1-s)/(archFactor K s) := by
   rw [regularZeta, ← he]
   have h := mul_regularFactor K s
   field_simp [hA] at h ⊢
   linear_combination (s-1) * dedekindZeta K (1-s) * archFactor K (1-s) * h
 rw [hf, norm_div, norm_mul, norm_mul, arch_norm_left K hs]
 field_simp [norm_ne_zero_iff.mpr hA]

end OMA.HooleyTail

namespace OMA.HooleyTail
open Complex NumberField NumberField.InfinitePlace OMA.DedekindReflection
open scoped NumberField

theorem strip_boundary_bound (K:Type) [Field K] [NumberField K] {s:ℂ}
   (hs:s.re = -(1/2:ℝ) ∨ s.re = 7/2) :
   ‖regularZeta K s‖ ≤ Real.exp (rightConstant * Module.finrank ℚ K) *
     (discr K).natAbs * ‖s+2‖^(Module.finrank ℚ K + 1) := by
 let B := Real.exp (rightConstant * Module.finrank ℚ K)
 have hz {w:ℂ} (hw:3/2 ≤ w.re):‖dedekindZeta K w‖ ≤ B := by
   have h := (le_abs_self _).trans (log_norm_dedekind_bound K hw)
   exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr (Elliott.dedekind_ne_zero K (by linarith)))).mp h
 let d := ‖s+2‖
 have hD:1 ≤ ((discr K).natAbs:ℝ) := by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K))
 have hnorm (a:ℝ):‖s+(a:ℂ)‖^2 = (s.re+a)^2+s.im^2 := by
   rw [Complex.sq_norm, Complex.normSq_apply]
   simp [pow_two]
 have hd:1 ≤ d := by
   have h := Complex.abs_re_le_norm (s+2)
   simp only [add_re, re_ofNat] at h
   rcases hs with h' | h' <;> dsimp [d] <;> linarith [(le_abs_self _).trans h]
 have hsd:‖s-1‖ ≤ d := by
   apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   have h := hnorm (-1)
   simp only [ofReal_neg, ofReal_one, ← sub_eq_add_neg] at h
   have h' := hnorm 2
   norm_num only [ofReal_ofNat] at h'
   change ‖s-1‖^2 ≤ ‖s+2‖^2
   rw [h,h']
   rcases hs with e | e <;> norm_num [e]
 rcases hs with h | h
 · have hdiv (a:ℝ) (ha:a = 0 ∨ a = 1):‖s+(a:ℂ)‖/(2*Real.pi) ≤ d := by
     have h':‖s+(a:ℂ)‖ ≤ d := by
       apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
       have h0 := hnorm a
       have h2 := hnorm 2
       norm_num only [ofReal_ofNat] at h2
       change ‖s+(a:ℂ)‖^2 ≤ ‖s+2‖^2
       rw [h0,h2,h]
       rcases ha with rfl | rfl <;> norm_num
     exact (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans h'
   have h0:‖s‖ / (2*Real.pi) ≤ d := by simpa using hdiv 0 (Or.inl rfl)
   have h1:‖s+1‖ / (2*Real.pi) ≤ d := by simpa using hdiv 1 (Or.inr rfl)
   rw [regularZeta_left K h]
   change _ ≤ B * _ * d ^ _
   rw [← card_add_two_mul_card_eq_rank, pow_succ, pow_add, pow_mul, pow_two]
   calc
     _ ≤ d * B * (discr K).natAbs * d ^ nrRealPlaces K *
         ((d*d)^nrComplexPlaces K) := by
           gcongr
           exact hz (by simp [h]; norm_num)
     _ = _ := by ring
 · have hne:s ≠ 1 := fun e => by norm_num [e] at h
   rw [regularZeta_eq K hne, (continuedZeta_spec K).2 s (by linarith), norm_mul]
   change _ ≤ B * _ * d^_
   have hp:d ≤ d^(Module.finrank ℚ K+1) := by
     simpa using (pow_le_pow_right₀ hd (show 1 ≤ Module.finrank ℚ K+1 by omega))
   calc
     _ ≤ d^(Module.finrank ℚ K+1) * B := by
       exact mul_le_mul (hsd.trans hp) (hz (by linarith)) (norm_nonneg _) (by positivity)
     _ ≤ _ := by
       have := mul_le_mul_of_nonneg_left hD (Real.exp_pos (rightConstant * Module.finrank ℚ K)).le
       dsimp [B] at *
       nlinarith [mul_le_mul_of_nonneg_right this (pow_nonneg (norm_nonneg (s+2)) (Module.finrank ℚ K+1))]
end OMA.HooleyTail

end

noncomputable section
namespace OMA.HooleyTail
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]

theorem logDeriv_continuation {s:ℂ} (hs:s ≠ 1) (hn:regularZeta K s ≠ 0) :
   -logDeriv (continuedZeta K) s = 1/(s-1) - logDeriv (regularZeta K) s := by
 have hd := regularZeta_entire K s
 change -logDeriv (fun w:ℂ => regularZeta K w / (w-1)) s = _
 rw [logDeriv_div (g := fun w:ℂ => w-1) s hn (sub_ne_zero.mpr hs) hd (differentiableAt_id.sub_const 1)]
 have hl:logDeriv (fun w:ℂ => w-1) s = 1/(s-1) :=
   congrArg (fun v:ℂ => v / (s-1)) ((hasDerivAt_id s).sub_const 1).deriv
 rw [hl]
 ring

theorem criticalStrip_logDeriv {δ M:ℝ} (hδ:0 < δ) (hδ':δ ≤ 1/4)
   (hRH:ERH.ExtendedRiemannHypothesis K) (t:ℝ)
   (hM:∀ w ∈ ball (2+(t:ℂ)*I) (3/2-δ/2),
     Real.log ‖regularZeta K w / regularZeta K (2+(t:ℂ)*I)‖ ≤ M) :
   let s:ℂ := ((1/2+δ:ℝ):ℂ)+(t:ℂ)*I
   ‖-logDeriv (continuedZeta K) s‖ ≤ 4 + 48*M/δ^2 := by
 let s:ℂ := ((1/2+δ:ℝ):ℂ)+(t:ℂ)*I
 let c:ℂ := 2+(t:ℂ)*I
 have hs:s.re = 1/2+δ := by simp [s]
 have hc:c.re = 2 := by simp [c]
 have hr:0 < 3/2-δ/2 := by linarith
 have hz:dist s c = 3/2-δ := by
   rw [dist_eq_norm]
   simp only [s, c, add_sub_add_right_eq_sub]
   rw [show ((1/2+δ:ℝ):ℂ)-2 = (((1/2+δ)-2:ℝ):ℂ) by push_cast; ring,
     Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
   ring
 have hn (w:ℂ) (hw:w ∈ ball c (3/2-δ/2)):regularZeta K w ≠ 0 := by
   apply regularZeta_ne_zero K hRH
   have hh := Complex.abs_re_le_norm (w-c)
   rw [sub_re, hc, ← dist_eq_norm] at hh
   linarith [mem_ball.mp hw, (abs_le.mp hh).1]
 have hM':0 ≤ M := by
   have hm := hM c (mem_ball_self hr)
   change Real.log ‖regularZeta K c / regularZeta K c‖ ≤ M at hm
   simpa only [div_self (hn c (mem_ball_self hr)), norm_one, Real.log_one] using hm
 have hd := logDerivative_disk_bound (show 0 < δ/4 by linarith) hr
   (z := s) (c := c) (by linarith) (regularZeta_entire K).differentiableOn hn hM
 have hb:1/4 ≤ ‖s-1‖ := by
   have h := Complex.abs_re_le_norm (s-1)
   rw [sub_re, hs, one_re] at h
   linarith [(abs_le.mp h).1]
 have hs1:s ≠ 1 := fun he => by norm_num [he] at hb
 change ‖-logDeriv (continuedZeta K) s‖ ≤ _
 rw [logDeriv_continuation K hs1 (regularZeta_ne_zero K hRH (by rw [hs]; linarith))]
 apply (norm_sub_le ..).trans
 apply add_le_add
 · rw [norm_div, norm_one, div_le_iff₀ (by linarith:0 < ‖s-1‖)]
   linarith
 · apply hd.trans
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg δ)) hM']

end OMA.HooleyTail

end


noncomputable section
namespace OMA.HooleyTail
open Complex MeasureTheory Set
open scoped Real

private theorem gamma_norm_majorant {z:ℂ} (hz:0 < z.re) :
   ‖Gamma z‖ ≤ Real.Gamma z.re := by
 rw [Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
 apply (norm_integral_le_integral_norm _).trans
 apply le_of_eq
 apply setIntegral_congr_fun measurableSet_Ioi
 intro x hx
 dsimp only
 rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
   norm_cpow_eq_rpow_re_of_pos hx]
 simp

private theorem sine_norm_majorant (z:ℂ):‖sin z‖ ≤ Real.exp |z.im| := by
 rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat]
 apply (div_le_iff₀ (by norm_num:(0:ℝ) < 2)).mpr
 apply (norm_sub_le ..).trans
 simp only [norm_exp, mul_I_re, neg_im, neg_neg]
 linarith [Real.exp_le_exp.mpr (le_abs_self z.im),
   Real.exp_le_exp.mpr (neg_le_abs z.im)]

theorem reciprocalGamma_strip :
   ∃ C:ℝ, 1 ≤ C ∧ ∀ z:ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 7/2 →
     1 ≤ |z.im| → ‖(Gamma z)⁻¹‖ ≤ C * Real.exp (Real.pi * |z.im|) := by
 obtain ⟨B,hB⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 6)).exists_bound_of_continuousOn
   (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (by intro x hx; exact lt_of_lt_of_le zero_lt_one hx.1))
 refine ⟨max 1 B, le_max_left .., ?_⟩
 intro z ha hb ht
 have hstep (k:ℕ):‖Gamma ((k:ℂ)-z)‖ ≤ ‖Gamma ((k+1:ℂ)-z)‖ := by
   have hk:1 ≤ ‖(k:ℂ)-z‖ := ht.trans (by simpa using abs_im_le_norm ((k:ℂ)-z))
   have hn:(k:ℂ)-z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
   rw [show (k+1:ℂ)-z = ((k:ℂ)-z)+1 by ring, Gamma_add_one _ hn, norm_mul]
   simpa using mul_le_mul_of_nonneg_right hk (norm_nonneg (Gamma ((k:ℂ)-z)))
 have hj:‖Gamma (1-z)‖ ≤ ‖Gamma (5-z)‖ := by
   have h1 := hstep 1
   have h2 := hstep 2
   have h3 := hstep 3
   have h4 := hstep 4
   norm_num at h1 h2 h3 h4
   exact h1.trans (h2.trans (h3.trans h4))
 have hr:(5-z).re ∈ Icc (1:ℝ) 6 := by simp only [sub_re, re_ofNat, mem_Icc]; constructor <;> linarith
 have hg := (gamma_norm_majorant (z := 5-z) (by linarith [hr.1])).trans
   ((le_abs_self _).trans (hB _ hr))
 have hπ:(Real.pi:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
 have hs:sin (Real.pi*z) ≠ 0 := by
   rw [Complex.sin_ne_zero_iff]
   intro k he
   have hi := congrArg Complex.im he
   simp at hi
   norm_num [hi] at ht
 have he := Complex.Gamma_mul_Gamma_one_sub z
 have hn := (mul_ne_zero_iff.mp (he ▸ div_ne_zero hπ hs)).1
 have hi:(Gamma z)⁻¹ = Gamma (1-z) * sin (Real.pi*z) / Real.pi := by
   have he' := (eq_div_iff hs).mp he
   field_simp [hπ, hn]
   rw [mul_comm (Real.pi:ℂ) z] at he'
   linear_combination -he'
 have hsin := sine_norm_majorant (Real.pi*z)
 simp [abs_mul, abs_of_pos Real.pi_pos] at hsin
 rw [hi, norm_div, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
 exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
   (mul_le_mul (hj.trans (hg.trans (le_max_right ..))) hsin (norm_nonneg _) (by positivity))
end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex Filter Asymptotics Set NumberField NumberField.InfinitePlace
open OMA.DedekindReflection DedekindZetaZeroFree.AbelianQuotient.Theta
open scoped Topology

private def StripGrowth (f:ℂ → ℂ):Prop :=
 ∃ A:ℝ, 0 ≤ A ∧ ∀ z:ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 7/2 → 2 ≤ |z.im| →
   ‖f z‖ ≤ Real.exp (A * (1 + |z.im|))

private theorem StripGrowth.bounded {f:ℂ → ℂ} (C:ℝ)
   (h:∀ z:ℂ, -(1/2:ℝ) ≤ z.re → z.re ≤ 7/2 → 2 ≤ |z.im| → ‖f z‖ ≤ C) :
   StripGrowth f := by
 refine ⟨|C|, abs_nonneg _, fun z ha hb ht => (h _ ha hb ht).trans ?_⟩
 linarith [Real.add_one_le_exp (|C| *(1+|z.im|)), le_abs_self C, mul_nonneg (abs_nonneg C) (abs_nonneg z.im)]

private theorem StripGrowth.mul {f g:ℂ → ℂ} (hf:StripGrowth f) (hg:StripGrowth g) :
   StripGrowth (fun z => f z * g z) := by
 obtain ⟨A,hA,hf⟩ := hf
 obtain ⟨B,hB,hg⟩ := hg
 refine ⟨A+B, by positivity, fun z ha hb ht => ?_⟩
 rw [norm_mul, add_mul, Real.exp_add]
 exact mul_le_mul (hf _ ha hb ht) (hg _ ha hb ht) (norm_nonneg _) (Real.exp_pos _).le

private theorem StripGrowth.add {f g:ℂ → ℂ} (hf:StripGrowth f) (hg:StripGrowth g) :
   StripGrowth (fun z => f z + g z) := by
 obtain ⟨A,hA,hf⟩ := hf
 obtain ⟨B,hB,hg⟩ := hg
 refine ⟨max A B + 1, by positivity, fun z ha hb ht => ?_⟩
 let u := 1+|z.im|
 have hu:1 ≤ u := by dsimp [u]; linarith
 have he:2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
 change _ ≤ Real.exp ((max A B + 1)*u)
 rw [add_mul, one_mul, Real.exp_add]
 apply (norm_add_le ..).trans
 have h1 := (hf _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
   (le_max_left A B) (by linarith:0 ≤ u)))
 have h2 := (hg _ ha hb ht).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
   (le_max_right A B) (by linarith:0 ≤ u)))
 linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (max A B*u)).le]

private theorem StripGrowth.pow {f:ℂ → ℂ} (hf:StripGrowth f) (n:ℕ) :
   StripGrowth (fun z => f z ^ n) := by
 induction n with
 | zero => apply StripGrowth.bounded 1; simp
 | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem growth_gammaReal (j:ℝ) (hj:j ∈ Icc (0:ℝ) 1) :
   StripGrowth (fun z => (Gammaℝ (z+j))⁻¹) := by
 obtain ⟨C,hC,h⟩ := reciprocalGamma_strip
 let D := Real.pi ^ (3:ℝ) * C
 have hD:0 ≤ D := by dsimp [D]; positivity
 refine ⟨D+Real.pi, by positivity, fun z ha hb ht => ?_⟩
 let w := z+(j:ℂ)
 have hr:-(1/2:ℝ) ≤ w.re ∧ w.re ≤ 9/2 := by
   simp only [w, add_re, ofReal_re]; constructor <;> linarith [hj.1,hj.2]
 have hi:w.im = z.im := by simp [w]
 have hh := h (w/2) (by rw [div_ofNat_re]; linarith [hr.1])
   (by rw [div_ofNat_re]; linarith [hr.2])
   (by rw [div_ofNat_im,hi,abs_div,abs_of_pos (by norm_num:0 < (2:ℝ))]; linarith)
 change ‖(Gammaℝ w)⁻¹‖ ≤ _
 rw [Gammaℝ_def, mul_inv_rev, norm_mul, norm_inv, norm_inv,
   norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re,
   neg_div, Real.rpow_neg Real.pi_pos.le, inv_inv]
 rw [norm_inv, div_ofNat_im, hi, abs_div, abs_of_pos (by norm_num:0 < (2:ℝ))] at hh
 calc
   _ ≤ (C * Real.exp (Real.pi * (|z.im| / 2))) * Real.pi ^ (3:ℝ) := by
     gcongr
     · linarith [Real.pi_gt_three]
     · linarith [hr.2]
   _ = D * Real.exp (Real.pi * (|z.im| / 2)) := by ring
   _ ≤ Real.exp (D * (1+|z.im|)) * Real.exp (Real.pi*(1+|z.im|)) := by
     gcongr
     · linarith [Real.add_one_le_exp (D*(1+|z.im|)), mul_nonneg hD (abs_nonneg z.im)]
     · linarith
   _ = _ := by rw [← Real.exp_add, add_mul]

private theorem regularZeta_strip_growth (K:Type) [Field K] [NumberField K] :
   StripGrowth (regularZeta K) := by
 let P := mixedThetaPair K
 obtain ⟨M,hM⟩ := mellin_bounded_on_strip P (-(1/2)) (7/2)
 have hL:StripGrowth P.Λ₀ := StripGrowth.bounded M (fun z ha hb _ => hM z ha hb)
 have hconst (a:ℂ):StripGrowth (fun _ => a) := StripGrowth.bounded ‖a‖ (by simp)
 have hid:StripGrowth (fun z => z) := by
   refine ⟨4, by norm_num, fun z ha hb ht => (norm_le_abs_re_add_abs_im _).trans ?_⟩
   have h:|z.re| ≤ 4 := abs_le.mpr ⟨by linarith,by linarith⟩
   linarith [Real.add_one_le_exp (4*(1+|z.im|))]
 have hxi:StripGrowth (dedekindEntireCompletion K).xi := by
   change StripGrowth (fun s => s*(s-1)*P.Λ₀ s+P.f₀)
   simpa only [sub_eq_add_neg] using ((hid.mul (hid.add (hconst (-1)))).mul hL).add (hconst P.f₀)
 let d := Real.log (discr K).natAbs / 2
 have hdisc:StripGrowth (fun z:ℂ => (Complex.exp (z*(d:ℂ)))⁻¹) := by
   refine StripGrowth.bounded (Real.exp (4*|d|)) (fun z ha hb ht => ?_)
   rw [← Complex.exp_neg, norm_exp, neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
   apply Real.exp_le_exp.mpr
   exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr; exact abs_le.mpr ⟨by linarith,by linarith⟩)
 have hR:StripGrowth (fun z => (Gammaℝ z)⁻¹) := by
   simpa using growth_gammaReal 0 (by norm_num)
 have hC:StripGrowth (fun z => (Gammaℂ z)⁻¹) := by
   simpa only [ofReal_one, Gammaℝ_mul_Gammaℝ_add_one, ← mul_inv] using
     hR.mul (growth_gammaReal 1 (by norm_num))
 have harch:StripGrowth (fun z => (archFactor K z)⁻¹) := by
   simpa only [archFactor, mul_inv, inv_pow, d] using
     (hdisc.mul (hR.pow (nrRealPlaces K))).mul (hC.pow (nrComplexPlaces K))
 obtain ⟨A,hA,h⟩ := harch
 apply StripGrowth.mul (f := regularFactor K) (g := (dedekindEntireCompletion K).xi) _ hxi
 refine ⟨A,hA,fun z ha hb ht => ?_⟩
 have h1:1 ≤ ‖z‖ := by linarith [abs_im_le_norm z]
 have he := congrArg norm (mul_regularFactor K z)
 rw [norm_mul] at he
 exact (show ‖regularFactor K z‖ ≤ ‖z‖ * ‖regularFactor K z‖ by
   simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (regularFactor K z))).trans
   (he ▸ h z ha hb ht)

theorem strip_interior_bound (K:Type) [Field K] [NumberField K] {s:ℂ}
   (ha:-(1/2:ℝ) ≤ s.re) (hb:s.re ≤ 7/2) :
   ‖regularZeta K s‖ ≤ Real.exp (rightConstant * Module.finrank ℚ K) *
     (discr K).natAbs * ‖s+2‖^(Module.finrank ℚ K + 1) := by
 let n := Module.finrank ℚ K + 1
 let F := fun z:ℂ => regularZeta K z / (z+2)^n
 have hn (z:ℂ) (hz:-(1/2:ℝ) ≤ z.re):1 ≤ ‖z+2‖ := by
   have h := (le_abs_self _).trans (abs_re_le_norm (z+2))
   simp only [add_re, re_ofNat] at h
   linarith
 have hd (z:ℂ) (hz:-(1/2:ℝ) ≤ z.re):DifferentiableAt ℂ F z := by
   exact (regularZeta_entire K z).div (by fun_prop) (pow_ne_zero n (norm_ne_zero_iff.mp (by linarith [hn z hz])))
 have hF:DiffContOnCl ℂ F (re ⁻¹' Ioo (-(1/2:ℝ)) (7/2)) := by
   constructor
   · exact fun z hz => (hd z hz.1.le).differentiableWithinAt
   · rw [closure_preimage_re, closure_Ioo (by norm_num)]
     exact fun z hz => (hd z hz.1).continuousAt.continuousWithinAt
 obtain ⟨A,hA,hg⟩ := regularZeta_strip_growth K
 have hbd (z:ℂ) (hz:z.re = -(1/2:ℝ) ∨ z.re = 7/2) :
     ‖F z‖ ≤ Real.exp (rightConstant * Module.finrank ℚ K) * (discr K).natAbs := by
   have hza:-(1/2:ℝ) ≤ z.re := by rcases hz with h|h <;> norm_num [h]
   rw [show ‖F z‖ = ‖regularZeta K z‖ / ‖z+2‖^n by simp [F], div_le_iff₀ (pow_pos (by linarith [hn z hza]) _)]
   exact strip_boundary_bound K hz
 have h := PhragmenLindelof.vertical_strip hF (C := Real.exp (rightConstant * Module.finrank ℚ K) * (discr K).natAbs)
   (by
     refine ⟨1/2, by linarith [Real.pi_gt_three], 3*A, Asymptotics.IsBigO.of_bound 1 ?_⟩
     rw [eventually_inf_principal, eventually_comap]
     filter_upwards [eventually_ge_atTop (2:ℝ)] with t ht z he hz
     change |z.im| = t at he
     subst t
     have hlow := hn z hz.1.le
     change ‖regularZeta K z / (z+2)^n‖ ≤ 1 * ‖Real.exp _‖
     rw [norm_div, norm_pow, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
     apply (div_le_self (norm_nonneg _) (one_le_pow₀ hlow)).trans
     apply (hg z hz.1.le hz.2.le ht).trans
     apply Real.exp_le_exp.mpr
     have h' := Real.add_one_le_exp (1/2 * |z.im|)
     nlinarith [mul_le_mul_of_nonneg_left h' hA, mul_nonneg hA (abs_nonneg z.im)]
   ) (fun z h => hbd z (Or.inl h)) (fun z h => hbd z (Or.inr h)) ha hb
 change ‖regularZeta K s / (s+2)^n‖ ≤ _ at h
 rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (by linarith [hn s ha]) _)] at h
 exact h

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex Set Metric Filter NumberField
open scoped Topology
variable (K:Type) [Field K] [NumberField K]

def diskMajorant (t:ℝ) := 2 * rightConstant * Module.finrank ℚ K +
   Real.log (discr K).natAbs + (Module.finrank ℚ K + 1:ℝ) * Real.log (|t|+6)

theorem regularZeta_disk_ratio (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ}
   (hδ:0 < δ) (t:ℝ):∀ w ∈ ball (2+(t:ℂ)*I) (3/2-δ/2),
     Real.log ‖regularZeta K w / regularZeta K (2+(t:ℂ)*I)‖ ≤ diskMajorant K t := by
 let c:ℂ := 2+(t:ℂ)*I
 have hc:c.re = 2 := by simp [c]
 have hcim:c.im = t := by simp [c]
 intro w hw
 have hh:‖w-c‖ < 3/2-δ/2 := by simpa only [c, ← dist_eq_norm] using mem_ball.mp hw
 have hre := abs_re_le_norm (w-c)
 rw [sub_re,hc] at hre
 have hw1:1/2 < w.re := by linarith [(abs_le.mp hre).1]
 have hw2:w.re ≤ 7/2 := by linarith [(abs_le.mp hre).2]
 have hwb := strip_interior_bound K (s := w) (by linarith) hw2
 have hwpos := norm_pos_iff.mpr (regularZeta_ne_zero K hRH hw1)
 have hcpos := norm_pos_iff.mpr (regularZeta_ne_zero K hRH (s := c) (by rw [hc]; norm_num))
 have hn:‖w+2‖ ≤ |t|+6 := by
   have h1 := norm_add_le (w-c) (c+2)
   rw [show w-c+(c+2)=w+2 by ring] at h1
   have h2 := norm_le_abs_re_add_abs_im (c+2)
   simp only [add_re, re_ofNat, hc, add_im, im_ofNat, add_zero, hcim] at h2
   norm_num at h2
   linarith
 have hD:(0:ℝ) < (discr K).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hlog := Real.log_le_log hwpos (hwb.trans (mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (norm_nonneg _) hn _) (by positivity)))
 have ht:0 < |t|+6 := by positivity
 rw [Real.log_mul (mul_pos (Real.exp_pos _) hD).ne' (pow_pos ht _).ne',
   Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp, Real.log_pow] at hlog
 have hc1:1 ≤ ‖c-1‖ := by
   have h := abs_re_le_norm (c-1)
   norm_num [sub_re,hc] at h
   exact h
 have hcZ := log_norm_dedekind_bound K (s := c) (by rw [hc]; norm_num)
 have hlow:-(rightConstant * Module.finrank ℚ K) ≤ Real.log ‖regularZeta K c‖ := by
   rw [regularZeta_eq K (by intro he; simp [he] at hc),
     (continuedZeta_spec K).2 c (by rw [hc]; norm_num), norm_mul,
     Real.log_mul (by linarith) (norm_ne_zero_iff.mpr (Elliott.dedekind_ne_zero K (by rw [hc]; norm_num)))]
   linarith [(abs_le.mp hcZ).1,Real.log_nonneg hc1]
 change Real.log ‖regularZeta K w / regularZeta K c‖ ≤ _
 rw [norm_div, Real.log_div hwpos.ne' hcpos.ne']
 simp only [Nat.cast_add, Nat.cast_one] at hlog
 dsimp [diskMajorant]
 linarith

theorem critical_line_bound (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ}
   (hδ:0 < δ) (hδ':δ ≤ 1/4) (t:ℝ) :
   ‖-logDeriv (continuedZeta K) (((1/2+δ:ℝ):ℂ)+(t:ℂ)*I)‖ ≤
     4 + 48 * diskMajorant K t / δ^2 :=
 criticalStrip_logDeriv K hδ hδ' hRH t (regularZeta_disk_ratio K hRH hδ t)

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex NumberField Metric Set Filter
open scoped Topology

theorem regular_logDeriv_strip (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ ≤ 1/4)
   (s:ℂ) (hl:1/2+δ ≤ s.re) (hr:s.re ≤ 2) :
   ‖logDeriv (regularZeta K) s‖ ≤ 48 * diskMajorant K s.im / δ^2 := by
 let c:ℂ := 2+(s.im:ℂ)*I
 have hc:c.re = 2 := by simp [c]
 have ht:c.im = s.im := by simp [c]
 have hR:0 < 3/2-δ/2 := by linarith
 have hz:dist s c ≤ (3/2-δ/2)-2*(δ/4) := by
   rw [dist_eq_norm, show s-c = ((s.re-2:ℝ):ℂ) by apply Complex.ext <;> simp [hc,ht],norm_real,Real.norm_eq_abs,
     abs_of_nonpos (by linarith)]
   linarith
 have hn (w:ℂ) (hw:w ∈ ball c (3/2-δ/2)):regularZeta K w ≠ 0 := by
   apply regularZeta_ne_zero K hRH
   have hh := abs_re_le_norm (w-c)
   rw [sub_re,hc,← dist_eq_norm] at hh
   linarith [mem_ball.mp hw,(abs_le.mp hh).1]
 have hm := regularZeta_disk_ratio K hRH hδ s.im
 have h0 := hm c (mem_ball_self hR)
 change Real.log ‖regularZeta K c / regularZeta K c‖ ≤ _ at h0
 rw [div_self (hn c (mem_ball_self hR)),norm_one,Real.log_one] at h0
 apply (logDerivative_disk_bound (by linarith:0 < δ/4) hR hz (regularZeta_entire K).differentiableOn hn hm).trans
 rw [div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (mul_nonneg hδ.le (sq_nonneg δ)) h0]

theorem diskMajorant_linear (K:Type) [Field K] [NumberField K] (t:ℝ) :
   diskMajorant K t ≤ (2*|rightConstant|+12) *
     (Real.log (discr K).natAbs + Module.finrank ℚ K) * (1+|t|) := by
 have hn:(1:ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
 have hD:0 ≤ Real.log (discr K).natAbs := Real.log_nonneg
   (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hlog := Real.log_le_sub_one_of_pos (show 0 < |t|+6 by positivity)
 let n:ℝ := Module.finrank ℚ K
 let D := Real.log (discr K).natAbs
 change 2*rightConstant*n+D+(n+1)*Real.log (|t|+6) ≤ (2*|rightConstant|+12)*(D+n)*(1+|t|)
 have hn':1 ≤ n := hn
 have hD':0 ≤ D := hD
 calc
   _ ≤ 2*|rightConstant| *n+D+(2*n)*(|t|+6) := by
     have hp:0 ≤ Real.log (|t|+6) := Real.log_nonneg (by linarith [abs_nonneg t])
     gcongr <;> first | exact le_abs_self _ | linarith
   _ ≤ (2*|rightConstant|+12)*(D+n)*(1+|t|) := by
     nlinarith only [hD',abs_nonneg rightConstant,mul_nonneg (abs_nonneg rightConstant) hD',
       mul_nonneg hD' (abs_nonneg t),mul_nonneg (by linarith:0 ≤ n) (abs_nonneg t),
       mul_nonneg (mul_nonneg (abs_nonneg rightConstant) (by linarith:0 ≤ D+n)) (abs_nonneg t)]

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex Set MeasureTheory Filter
open scoped Topology

private def poleWeight (x:ℝ):ℂ :=
 (Ioc 0 1).indicator (fun t:ℝ => (1-(t:ℂ))^3 / (3*t)) x

private theorem pole_mellin {s:ℂ} (hs:1 < s.re) :
   HasMellin poleWeight s (rieszKernel s / (s-1)) := by
 have hm := hasMellin_cpow_Ioc (-1) (s := s) (by simp; linarith)
 have h0 := hasMellin_one_Ioc (zero_lt_one.trans hs)
 have h1 := hasMellin_cpow_Ioc 1 (s := s) (by simp; linarith)
 have h2 := hasMellin_cpow_Ioc 2 (s := s) (by norm_num; linarith)
 have hA := hasMellin_const_smul hm.1 (1/3:ℂ)
 have hB := hasMellin_sub hA.1 h0.1
 have hC := hasMellin_add hB.1 h1.1
 have hD := hasMellin_const_smul h2.1 (1/3:ℂ)
 have h := hasMellin_sub hC.1 hD.1
 rw [hC.2,hB.2,hA.2,hm.2,h0.2,h1.2,hD.2,h2.2] at h
 convert h using 1 <;> first | rfl | skip
 · funext x
   by_cases hx:x ∈ Ioc (0:ℝ) 1
   · have hx0:(x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.1.ne'
     simp [poleWeight,hx,smul_eq_mul,cpow_neg]
     field_simp
     ring
   · simp [poleWeight,hx]
 · have h0':s ≠ 0 := ne_zero_of_re_pos (by linarith)
   have h1':s+1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
   have h2':s+2 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
   have hm':s-1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
   simp only [rieszKernel,smul_eq_mul,← sub_eq_add_neg]
   field_simp
   ring

theorem pole_riesz_inversion {x:ℝ} (hx:0 < x) :
   mellinInv 2 (fun s => rieszKernel s / (s-1)) x = poleWeight x := by
 let z (t:ℝ) := (2:ℂ)+(t:ℂ)*I
 have hz (t:ℝ):(z t).re = 2 := by simp [z]
 have he (t:ℝ):mellin poleWeight (z t) = rieszKernel (z t) / (z t-1) :=
   (pole_mellin (by rw [hz]; norm_num)).2
 have hi:VerticalIntegrable (mellin poleWeight) 2 := by
   apply rieszKernel_integrable.norm.mono'
   · apply AEStronglyMeasurable.congr _ (Filter.Eventually.of_forall fun t => (he t).symm)
     simp only [div_eq_mul_inv]
     exact rieszKernel_integrable.1.mul (show AEStronglyMeasurable (fun t:ℝ => (z t-1)⁻¹) from (by dsimp [z]; fun_prop:Measurable _).aestronglyMeasurable)
   · filter_upwards with t
     change ‖mellin poleWeight (z t)‖ ≤ ‖rieszKernel (z t)‖
     rw [he,norm_div]
     apply div_le_self (norm_nonneg _)
     have h := abs_re_le_norm (z t-1)
     norm_num [hz] at h
     exact h
 have hct:ContinuousAt poleWeight x := by
   have h:ContinuousAt (fun t:ℝ => ((max (1-t) 0:ℝ):ℂ)^3/(3*t)) x := by
     apply ContinuousAt.div (by fun_prop) (by fun_prop)
     exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr hx.ne')
   apply h.congr_of_eventuallyEq
   filter_upwards [lt_mem_nhds hx] with t ht
   by_cases h:t ≤ 1
   · simp [poleWeight, ht, h]
   · simp [poleWeight, h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
 have hd (t:ℝ):mellin poleWeight ((2:ℂ)+(t:ℂ)*I) = _ := he t
 simpa only [mellinInv, hd, z, ofReal_ofNat] using mellinInv_mellin_eq 2 poleWeight hx
   (pole_mellin (by norm_num:1 < ((2:ℝ):ℂ).re)).1 hi hct

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex MeasureTheory Set Finset NumberField
open scoped Real

theorem riesz_series_integral (f:ℕ → ℝ) (hf:LSeriesSummable (fun n => (f n:ℂ)) 2)
   {N:ℕ} (hN:0 < N) :
   (secondRieszMean f N:ℂ) = (1/(2*Real.pi):ℝ) • ∫ t:ℝ,
     let s := (2:ℂ)+(t:ℂ)*I
     LSeries (fun n => (f n:ℂ)) s * ((N:ℂ)^s * rieszKernel s) := by
 let z (t:ℝ) := (2:ℂ)+(t:ℂ)*I
 let g (n:ℕ) := (f n:ℂ)
 let K (t:ℝ) := (N:ℂ)^(z t) * rieszKernel (z t)
 have hN':(0:ℝ) < N := by exact_mod_cast hN
 have hre (t:ℝ):(z t).re = 2 := by simp [z]
 have hzct:Continuous z := by dsimp [z]; fun_prop
 have hK:Integrable K := by
   apply (rieszKernel_integrable.norm.const_mul ((N:ℝ)^2)).mono'
   · apply Continuous.aestronglyMeasurable
     dsimp only [K, rieszKernel]
     apply Continuous.mul
     · exact hzct.const_cpow (.inl (by exact_mod_cast hN.ne':(N:ℂ) ≠ 0))
     · apply Continuous.div continuous_const (by dsimp [z]; fun_prop)
       intro t
       apply mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (by rw [hre]; norm_num)) _) _
       all_goals apply ne_zero_of_re_pos; norm_num [hre]
   · apply Filter.Eventually.of_forall
     intro t
     change ‖(N:ℂ)^(z t)*rieszKernel (z t)‖ ≤ (N:ℝ)^2*‖rieszKernel (z t)‖
     rw [norm_mul,norm_natCast_cpow_of_pos hN,hre,Real.rpow_two]
 let F (n:ℕ) (t:ℝ) := LSeries.term g (z t) n * K t
 have hnorm (n:ℕ) (t:ℝ):‖F n t‖ = ‖LSeries.term g 2 n‖ * ‖K t‖ := by
   simp only [F,norm_mul,LSeries.norm_term_eq,hre,re_ofNat]
 have hi (n:ℕ):Integrable (F n) := by
   apply (hK.norm.const_mul ‖LSeries.term g 2 n‖).mono'
   · apply AEStronglyMeasurable.mul _ hK.1
     by_cases hn:n = 0
     · simp [hn]; exact aestronglyMeasurable_const
     · apply Continuous.aestronglyMeasurable
       simp only [LSeries.term_of_ne_zero hn]
       apply Continuous.div continuous_const
       · exact hzct.const_cpow (.inl (by exact_mod_cast hn:(n:ℂ) ≠ 0))
       · intro t
         exact cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hn))
   · exact Filter.Eventually.of_forall fun t => (hnorm n t).le
 have hs:Summable (fun n => ∫ t, ‖F n t‖) := by
   simp_rw [hnorm,integral_const_mul]
   exact hf.norm.mul_right _
 let A := (1/(2*Real.pi):ℝ)
 have e (n:ℕ):A • (∫ t, F n t) = g n * rieszWeight ((n:ℝ)/N) := by
   by_cases hn:n = 0
   · subst n; simp [F,rieszWeight]
   have hn':(0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
   rw [← riesz_inversion (div_pos hn' hN'), mellinInv, mul_smul_comm]
   change A • _ = A • (g n * _)
   rw [← integral_const_mul]
   congr 1
   apply integral_congr_ae
   filter_upwards with t
   change LSeries.term g (z t) n * ((N:ℂ)^z t * _) = g n * (((((n:ℝ)/N:ℝ):ℂ)^(-z t)) * _)
   rw [LSeries.term_of_ne_zero hn,ofReal_div,div_cpow_ofReal_nonneg hn'.le hN'.le]
   simp only [ofReal_natCast,cpow_neg,div_eq_mul_inv,inv_inv,z,ofReal_ofNat]
   ring
 have hswap := integral_tsum_of_summable_integral_norm hi hs
 have ht (t:ℝ):∑' n, F n t = LSeries g (z t) * K t := tsum_mul_right
 simp_rw [ht] at hswap
 change _ = A • ∫ t, LSeries g (z t) * K t
 simp only [Complex.real_smul] at e ⊢
 rw [← hswap, ← tsum_mul_left, show (fun n => (A:ℂ) * ∫ t, F n t) =
   (fun n => g n * rieszWeight ((n:ℝ)/N)) from funext e]
 rw [tsum_eq_sum (s := Finset.Icc 1 N)]
 · simp only [secondRieszMean, ofReal_sum, ofReal_mul, ofReal_pow, ofReal_sub,
     ofReal_one,ofReal_div,ofReal_natCast]
   apply Finset.sum_congr rfl
   intro n hn
   have hn' := Finset.mem_Icc.mp hn
   have hpos:(0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
   have hle:(n:ℝ) ≤ N := by exact_mod_cast hn'.2
   simp [g,rieszWeight,div_pos hpos hN',(div_le_one hN').mpr hle]
 · intro n hn
   have hmem:(n:ℝ)/N ∉ Set.Ioc 0 1 := by
     intro h
     exact hn (Finset.mem_Icc.mpr ⟨by
       have:(0:ℝ)<n := (div_pos_iff_of_pos_right hN').mp h.1
       exact_mod_cast this, by exact_mod_cast (div_le_one hN').mp h.2⟩)
   simp [rieszWeight,hmem]
end OMA.HooleyTail
end
/- Kummer tower adapted under Apache-2.0 from Artin parts.ii.R1.H1 and @senamakel, parts.i.R1.H3. -/
namespace Artin
open Polynomial
noncomputable def kummerDegree (a:ℤ) (k:ℕ):ℕ :=
 Module.finrank ℚ (X ^ k - C (a:ℚ)).SplittingField
end Artin

section
namespace Artin.Kummer
open Polynomial IntermediateField
abbrev KField (a:ℤ) (k:ℕ) := (X ^ k - C (a:ℚ)).SplittingField
instance kfIsSplittingField (a:ℤ) (k:ℕ):IsSplittingField ℚ (KField a k) (X ^ k - C (a:ℚ)) :=
 Polynomial.IsSplittingField.splittingField _
variable {a:ℤ} {k:ℕ}
lemma poly_ne_zero (hk:k ≠ 0):(X ^ k - C (a:ℚ)) ≠ 0 :=
 Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hk) _
lemma mem_rootSet_iff (hk:k ≠ 0) {x:KField a k} :
   x ∈ (X ^ k - C (a:ℚ)).rootSet (KField a k) ↔ x ^ k = a := by
 rw [mem_rootSet_of_ne (poly_ne_zero hk)]
 simp [sub_eq_zero]
lemma card_rootSet (ha:a ≠ 0) (hk:k ≠ 0) :
   Fintype.card ((X ^ k - C (a:ℚ)).rootSet (KField a k)) = k := by
 rw [card_rootSet_eq_natDegree (separable_X_pow_sub_C _ (by exact_mod_cast hk)
   (by exact_mod_cast ha)) (IsSplittingField.splits (KField a k) _), natDegree_X_pow_sub_C]
lemma exists_root (ha:a ≠ 0) (hk:k ≠ 0):∃ α:KField a k, α ^ k = a := by
 have:Nonempty ((X ^ k - C (a:ℚ)).rootSet (KField a k)) := by
   rw [← Fintype.card_pos_iff, card_rootSet ha hk]; exact Nat.pos_of_ne_zero hk
 obtain ⟨⟨α, hα⟩⟩ := this
 exact ⟨α, (mem_rootSet_iff hk).1 hα⟩
lemma exists_isPrimitiveRoot (ha:a ≠ 0) (hk:k ≠ 0) :
   ∃ ζ:KField a k, IsPrimitiveRoot ζ k := by
 have:NeZero k := ⟨hk⟩
 obtain ⟨α, hα⟩ := exists_root ha hk
 have hα0:α ≠ 0 := by
   rintro rfl; rw [zero_pow hk] at hα; exact ha (by exact_mod_cast hα.symm)
 let f:(X ^ k - C (a:ℚ)).rootSet (KField a k) → rootsOfUnity k (KField a k) :=
   fun r => ⟨Units.mk0 (r.1 / α) (div_ne_zero (by
     intro h0; have := (mem_rootSet_iff hk).1 r.2; rw [h0, zero_pow hk] at this
     exact ha (by exact_mod_cast this.symm)) hα0), by
     rw [mem_rootsOfUnity']
     simp [div_pow, (mem_rootSet_iff hk).1 r.2, hα, ha]⟩
 have hf:Function.Injective f := by
   intro r s hrs
   have := congrArg (fun u:rootsOfUnity k (KField a k) => ((u:(KField a k)ˣ):KField a k)) hrs
   simp only [f, Units.val_mk0] at this
   exact Subtype.ext ((div_left_inj' hα0).1 this)
 have hcard:k ≤ Nat.card (rootsOfUnity k (KField a k)) := by
   have := Nat.card_le_card_of_injective f hf
   rwa [Nat.card_eq_fintype_card, card_rootSet ha hk] at this
 exact (HasEnoughRootsOfUnity.of_card_le hcard).prim
section Tower
variable {ζ α:KField a k}
lemma finrank_adjoin_zeta (hk:k ≠ 0) (hζ:IsPrimitiveRoot ζ k) :
   Module.finrank ℚ ℚ⟮ζ⟯ = k.totient := by
 have:NeZero k := ⟨hk⟩
 have:IsCyclotomicExtension {k} ℚ ℚ⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 exact IsCyclotomicExtension.finrank ℚ⟮ζ⟯
   (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hk))
lemma div_mem_adjoin_zeta (hk:k ≠ 0) (hζ:IsPrimitiveRoot ζ k) {x y:KField a k}
   (hy:y ≠ 0) (h:x ^ k = y ^ k):x / y ∈ ℚ⟮ζ⟯ := by
 have:NeZero k := ⟨hk⟩
 obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x / y) (by
   rw [div_pow, h, div_self (pow_ne_zero _ hy)])
 rw [← hi]
 exact pow_mem (mem_adjoin_simple_self ℚ ζ) _
lemma adjoin_root_eq_top (ha:a ≠ 0) (hk:k ≠ 0) (hζ:IsPrimitiveRoot ζ k)
   (hα:α ^ k = a):ℚ⟮ζ⟯⟮α⟯ = ⊤ := by
 have hα0:α ≠ 0 := by
   rintro rfl; rw [zero_pow hk] at hα; exact ha (by exact_mod_cast hα.symm)
 rw [← restrictScalars_eq_top_iff (K := ℚ), eq_top_iff]
 have hsplit := (isSplittingField_iff_intermediateField (K := ℚ) (L := KField a k)
   (p := X ^ k - C (a:ℚ))).1 inferInstance
 rw [← hsplit.2, adjoin_le_iff]
 intro r hr
 rw [mem_rootSet_iff hk] at hr
 have hmem:r / α ∈ ℚ⟮ζ⟯ := div_mem_adjoin_zeta hk hζ hα0 (by rw [hr, hα])
 have:r = (r / α) * α := by field_simp
 rw [this]
 refine mul_mem ?_ (mem_adjoin_simple_self _ α)
 exact IntermediateField.algebraMap_mem (ℚ⟮ζ⟯⟮α⟯) (⟨r / α, hmem⟩:ℚ⟮ζ⟯)
lemma isIntegral_root:IsIntegral ℚ⟮ζ⟯ α := Algebra.IsIntegral.isIntegral α
lemma kummerDegree_eq_totient_mul (ha:a ≠ 0) (hk:k ≠ 0) (hζ:IsPrimitiveRoot ζ k)
   (hα:α ^ k = a) :
   kummerDegree a k = k.totient * (minpoly ℚ⟮ζ⟯ α).natDegree := by
 unfold kummerDegree
 rw [← Module.finrank_mul_finrank ℚ ℚ⟮ζ⟯ (KField a k), finrank_adjoin_zeta hk hζ,
   ← finrank_top', ← adjoin_root_eq_top ha hk hζ hα, adjoin.finrank (isIntegral_root (ζ := ζ) (α := α))]
lemma natDegree_minpoly_le {e:ℕ} (he:0 < e) (h:α ^ e ∈ ℚ⟮ζ⟯) :
   (minpoly ℚ⟮ζ⟯ α).natDegree ≤ e := by
 have hne:(X ^ e - C (⟨α ^ e, h⟩:ℚ⟮ζ⟯)) ≠ 0 := X_pow_sub_C_ne_zero he _
 have := minpoly.degree_le_of_ne_zero ℚ⟮ζ⟯ α hne (by simp)
 rw [degree_X_pow_sub_C he, degree_eq_natDegree (minpoly.ne_zero (isIntegral_root (ζ := ζ) (α := α)))] at this
 exact_mod_cast this
end Tower
lemma exists_int_pow_of_rat_pow {q:ℕ} (hq:q ≠ 0) {b:ℚ} (h:b ^ q = (a:ℚ)) :
   ∃ c:ℤ, c ^ q = a := by
 have hden:b.den = 1 := by
   have := congrArg Rat.den h
   rw [Rat.den_pow, Rat.den_intCast] at this
   exact (Nat.pow_eq_one.1 this).resolve_right hq
 refine ⟨b.num, ?_⟩
 have:(b.num:ℚ) = b := Rat.coe_int_num_of_den_eq_one hden
 exact_mod_cast (this ▸ h)
theorem prime_kummer_degree {q:ℕ} (hq:q.Prime)
   (ha:a ≠ 0) (hn:∀ n:ℤ, a ≠ n^q) :
   kummerDegree a q = q * (q-1) := by
 obtain ⟨α,hα⟩ := exists_root ha hq.ne_zero
 obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot ha hq.ne_zero
 have hab := kummerDegree_eq_totient_mul ha hq.ne_zero hζ hα
 rw [Nat.totient_prime hq] at hab
 have hirr := X_pow_sub_C_irreducible_of_prime hq (fun b (hb:b^q = (a:ℚ)) => by
   obtain ⟨d,hd⟩ := exists_int_pow_of_rat_pow hq.ne_zero hb
   exact hn d hd.symm)
 have hmin:minpoly ℚ α = X^q-C (a:ℚ) :=
   (minpoly.eq_of_irreducible_of_monic hirr (by simp [hα]) (monic_X_pow_sub_C _ hq.ne_zero)).symm
 have hdiv := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ℚ) α)
 rw [hmin,natDegree_X_pow_sub_C] at hdiv
 change q ∣ kummerDegree a q at hdiv
 rw [hab] at hdiv
 have hd := (hq.dvd_mul.mp hdiv).resolve_left (by
   intro e
   have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) e
   have := hq.two_le
   omega)
 have hle := natDegree_minpoly_le (ζ := ζ) (α := α) hq.pos (by rw [hα]; exact intCast_mem _ a)
 have he := le_antisymm hle (Nat.le_of_dvd (minpoly.natDegree_pos (isIntegral_root (ζ := ζ) (α := α))) hd)
 rw [hab,he,Nat.mul_comm]
end Artin.Kummer
end
noncomputable section
namespace OMA.HooleyTail
open Complex MeasureTheory Set Filter
open scoped Topology

theorem shift_integral_strip {f:ℂ → ℂ} {a b C:ℝ} (hab:a ≤ b)
   (hd:∀ z:ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ f z)
   (hbound:∀ z:ℂ, a ≤ z.re → z.re ≤ b → ‖f z‖ ≤ C * (1+z.im^2)⁻¹) :
   (∫ t:ℝ, f ((b:ℂ)+(t:ℂ)*I)) = ∫ t:ℝ, f ((a:ℂ)+(t:ℂ)*I) := by
 let H (t:ℝ) := ∫ u in a..b, f ((u:ℂ)+(t:ℂ)*I)
 let V (u T:ℝ) := ∫ t in -T..T, f ((u:ℂ)+(t:ℂ)*I)
 have hrect (T:ℝ):H (-T) - H T + I*V b T - I*V a T = 0 := by
   let z:ℂ := (a:ℂ)+((-T:ℝ):ℂ)*I
   let w:ℂ := (b:ℂ)+(T:ℂ)*I
   have he := integral_boundary_rect_eq_zero_of_differentiableOn f z w (fun v hv =>
     (hd v (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.1)
       (by simpa [z,w,inf_eq_left.mpr hab,sup_eq_right.mpr hab] using hv.1.2)).differentiableWithinAt)
   simpa [z,w,H,V,smul_eq_mul] using he
 have hi (u:ℝ) (hu:u ∈ Icc a b):Integrable (fun t:ℝ => f ((u:ℂ)+(t:ℂ)*I)) := by
   apply (integrable_inv_one_add_sq.const_mul C).mono'
   · apply Continuous.aestronglyMeasurable
     apply continuous_iff_continuousAt.mpr
     intro t
     exact (hd _ (by simpa using hu.1) (by simpa using hu.2)).continuousAt.comp (by fun_prop)
   · exact Eventually.of_forall fun t => by simpa using hbound ((u:ℂ)+(t:ℂ)*I) (by simpa using hu.1) (by simpa using hu.2)
 have hH (T:ℝ):‖H T‖ ≤ C * (1+T^2)⁻¹ * |b-a| := by
   apply intervalIntegral.norm_integral_le_of_norm_le_const
   intro u hu
   rw [uIoc_of_le hab] at hu
   simpa using hbound ((u:ℂ)+(T:ℂ)*I) (by simpa using hu.1.le) (by simpa using hu.2)
 have ht:Tendsto (fun T:ℝ => C * (1+T^2)⁻¹ * |b-a|) atTop (𝓝 0) := by
   have he:Tendsto (fun T:ℝ => (1+T^2)⁻¹) atTop (𝓝 0) :=
     tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun T:ℝ => by linarith:∀ T:ℝ, T^2 ≤ 1+T^2) (tendsto_pow_atTop (by decide:2 ≠ 0)))
   simpa using (he.const_mul C).mul_const |b-a|
 have hp:Tendsto H atTop (𝓝 0) := squeeze_zero_norm hH ht
 have hm:Tendsto (fun T:ℝ => H (-T)) atTop (𝓝 0) :=
   squeeze_zero_norm (fun T => by simpa using hH (-T)) ht
 have hv (u:ℝ) (hu:u ∈ Icc a b):Tendsto (V u) atTop (𝓝 (∫ t:ℝ, f ((u:ℂ)+(t:ℂ)*I))) :=
   intervalIntegral_tendsto_integral (hi u hu) tendsto_neg_atTop_atBot tendsto_id
 have he := (((hm.sub hp).add ((hv b ⟨hab,le_rfl⟩).const_mul I)).sub ((hv a ⟨le_rfl,hab⟩).const_mul I))
 have hz := tendsto_nhds_unique (he.congr hrect) tendsto_const_nhds
 simpa [sub_eq_zero,I_ne_zero] using hz
end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex NumberField Set Filter MeasureTheory
open scoped Topology

private theorem rieszKernel_decay (s:ℂ) (hs:1/2 ≤ s.re) :
   ‖rieszKernel s‖ ≤ 54 / (1+|s.im|)^3 := by
 have hb (k:ℕ):1+|s.im| ≤ 3*‖s+k‖ := by
   have hr := (le_abs_self _).trans (abs_re_le_norm (s+k))
   have hi := abs_im_le_norm (s+k)
   simp only [add_re,natCast_re,add_im,natCast_im,add_zero] at *
   linarith [Nat.cast_nonneg (α := ℝ) k]
 have h0 := hb 0
 have h1 := hb 1
 have h2 := hb 2
 norm_num at h0 h1 h2
 rw [rieszKernel,norm_div,norm_ofNat,norm_mul,norm_mul,
   div_le_div_iff₀ (by
     have h := abs_nonneg s.im
     exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by positivity)]
 have he := mul_le_mul (mul_le_mul h0 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
 nlinarith only [he]

def countError (K:Type) [Field K] [NumberField K] (δ:ℝ) :=
 2592 * (2*|rightConstant|+12) * (Real.log (discr K).natAbs + Module.finrank ℚ K) / δ^2

private def shiftedIntegrand (K:Type) [Field K] [NumberField K] (y:ℝ) (s:ℂ) :=
 -logDeriv (regularZeta K) s * ((y:ℂ)^s * rieszKernel s)

private theorem shiftedIntegrand_bound (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ y:ℝ} (hδ:0 < δ) (hδ':δ ≤ 1/4)
   (hy:0 < y) (s:ℂ) (hl:1/2+δ ≤ s.re) (hr:s.re ≤ 2) :
   ‖shiftedIntegrand K y s‖ ≤ (y^s.re * countError K δ) * (1+s.im^2)⁻¹ := by
 let B := (2*|rightConstant|+12) * (Real.log (discr K).natAbs + Module.finrank ℚ K)
 have hD:0 ≤ Real.log (discr K).natAbs := Real.log_nonneg (by
   exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
 have hB:0 ≤ B := by dsimp [B]; positivity
 have hlb := (regular_logDeriv_strip K hRH hδ hδ' s hl hr).trans
   (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (diskMajorant_linear K s.im) (by norm_num:(0:ℝ) ≤ 48)) (sq_nonneg δ))
 have ht := rieszKernel_decay s (by linarith)
 have hpos:0 < 1+|s.im| := by positivity
 rw [shiftedIntegrand,norm_mul,norm_neg,norm_mul,norm_cpow_eq_rpow_re_of_pos hy]
 calc
   _ ≤ (48 * (B*(1+|s.im|)) / δ^2) * (y^s.re * (54/(1+|s.im|)^3)) := by
     exact mul_le_mul hlb (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hy.le _)) (by positivity) (by positivity)
   _ = y^s.re * countError K δ / (1+|s.im|)^2 := by
     dsimp [B,countError]; field_simp; ring
   _ ≤ _ := by
     rw [← div_eq_mul_inv]
     apply div_le_div_of_nonneg_left (by dsimp [countError]; positivity) (by positivity)
     nlinarith [sq_abs s.im,abs_nonneg s.im]

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Complex Set Filter MeasureTheory NumberField
open scoped Real Topology

private theorem ideal_series_summable (K:Type) [Field K] [NumberField K] :
   LSeriesSummable (fun n => (Elliott.idealMangoldt K n:ℂ)) 2 := by
 let d:ℝ := Module.finrank ℚ K
 have h := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2:ℂ)) (by norm_num)).norm.mul_left d
 apply h.of_norm_bounded
 intro n
 rw [LSeries.norm_term_eq,LSeries.norm_term_eq]
 split_ifs
 · simp
 · simp only [Complex.norm_of_nonneg (Elliott.idealMangoldt_nonneg K n),
     Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
   rw [← mul_div_assoc]
   exact div_le_div_of_nonneg_right (Elliott.idealMangoldt_le K n) (by positivity)

private theorem shifted_diff (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {y:ℝ} (hy:0 < y) {s:ℂ} (hs:1/2 < s.re) :
   DifferentiableAt ℂ (shiftedIntegrand K y) s := by
 have hd := regularZeta_entire K
 have hl := (hd.deriv s).div (hd s) (regularZeta_ne_zero K hRH hs)
 unfold shiftedIntegrand rieszKernel logDeriv
 apply hl.neg.mul
 apply DifferentiableAt.mul
 · apply DifferentiableAt.const_cpow differentiableAt_id
   exact Or.inl (ofReal_ne_zero.mpr hy.ne')
 · apply DifferentiableAt.div (by fun_prop) (by fun_prop)
   apply mul_ne_zero (mul_ne_zero _ _) _
   all_goals apply ne_zero_of_re_pos
   · linarith
   · simp only [add_re,one_re]; linarith
   · simp only [add_re,re_ofNat]; linarith

theorem secondRieszMean_bound (K:Type) [Field K] [NumberField K]
   (hRH:ERH.ExtendedRiemannHypothesis K) {δ:ℝ} (hδ:0 < δ) (hδ':δ ≤ 1/4)
   {N:ℕ} (hN:1 ≤ N) :
   secondRieszMean (Elliott.idealMangoldt K) N ≤ (N:ℝ)/3 +
     (N:ℝ)^(1/2+δ) * countError K δ := by
 let y:ℝ := N
 have hy:1 ≤ y := by dsimp [y]; exact_mod_cast hN
 have hy':0 < y := by linarith
 let σ := 1/2+δ
 let z (u t:ℝ):ℂ := (u:ℂ)+(t:ℂ)*I
 have hre (u t:ℝ):(z u t).re = u := by simp [z]
 have him (u t:ℝ):(z u t).im = t := by simp [z]
 let F := shiftedIntegrand K y
 have hert:0 ≤ countError K δ := by
   have hd:0 ≤ Real.log (discr K).natAbs := Real.log_nonneg (by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   dsimp [countError]; positivity
 have hdiff (s:ℂ) (h:σ ≤ s.re):DifferentiableAt ℂ F s :=
   shifted_diff K hRH hy' (by dsimp [σ] at h; linarith)
 have hbd (u t:ℝ) (hu:u ∈ Icc σ 2) :
     ‖F (z u t)‖ ≤ y^u * countError K δ * (1+t^2)⁻¹ := by
   simpa only [hre,him] using shiftedIntegrand_bound K hRH hδ hδ' hy' (z u t)
     (by rw [hre]; exact hu.1) (by rw [hre]; exact hu.2)
 have hσ:σ ≤ 2 := by dsimp [σ]; linarith
 have hint (u:ℝ) (hu:u ∈ Icc σ 2):Integrable (fun t => F (z u t)) := by
   apply (integrable_inv_one_add_sq.const_mul (y^u * countError K δ)).mono' _ (.of_forall fun t => hbd u t hu)
   apply Continuous.aestronglyMeasurable
   apply continuous_iff_continuousAt.mpr
   intro t
   exact (hdiff _ (by rw [hre]; exact hu.1)).continuousAt.comp (by dsimp [z]; fun_prop)
 have hshift:(∫ t, F (z 2 t)) = ∫ t, F (z σ t) := by
   apply shift_integral_strip (C := y^(2:ℝ) * countError K δ) hσ (fun s hl _ => hdiff s hl)
   intro s hl hr
   apply (shiftedIntegrand_bound K hRH hδ hδ' hy' s hl hr).trans
   gcongr
 let P (t:ℝ) := (y:ℂ)^(z 2 t) * (rieszKernel (z 2 t) / (z 2 t-1))
 have hP:Integrable P := by
   apply (rieszKernel_integrable.norm.const_mul (y^2)).mono'
   · apply AEStronglyMeasurable.mul
     · apply Continuous.aestronglyMeasurable
       exact (show Continuous (z 2) by dsimp [z]; fun_prop).const_cpow (.inl (ofReal_ne_zero.mpr hy'.ne'))
     · simp only [div_eq_mul_inv]
       exact rieszKernel_integrable.1.mul (show Measurable (fun t => (z 2 t-1)⁻¹) by dsimp [z]; fun_prop).aestronglyMeasurable
   · filter_upwards with t
     have hn := abs_re_le_norm (z 2 t-1)
     norm_num [hre] at hn
     change ‖(y:ℂ)^z 2 t * (rieszKernel (z 2 t) / (z 2 t-1))‖ ≤ y^2 * ‖rieszKernel (z 2 t)‖
     rw [norm_mul,norm_div,norm_cpow_eq_rpow_re_of_pos hy',hre,Real.rpow_two]
     exact mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) hn) (sq_nonneg _)
 let A := (1/(2*Real.pi):ℝ)
 have hPval:A • (∫ t, P t) = poleWeight y⁻¹ := by
   have h := pole_riesz_inversion (inv_pos.mpr hy')
   simpa only [mellinInv,ofReal_inv,inv_cpow_ofReal_nonneg hy'.le,cpow_neg,inv_inv,ofReal_ofNat,smul_eq_mul,P,z,A] using h
 have hid (t:ℝ):LSeries (fun n => (Elliott.idealMangoldt K n:ℂ)) (z 2 t) *
     ((y:ℂ)^z 2 t * rieszKernel (z 2 t)) = P t + F (z 2 t) := by
   let s := z 2 t
   have hs:1 < s.re := by change 1 < (z 2 t).re; rw [hre]; norm_num
   have he:continuedZeta K =ᶠ[𝓝 s] dedekindZeta K :=
     Filter.mem_of_superset ((isOpen_Ioi.preimage continuous_re).mem_nhds hs) (fun w hw => (continuedZeta_spec K).2 w hw)
   rw [Elliott.idealMangoldt_series K hs, ← (logDeriv_congr_nhds he).eq_of_nhds,
     logDeriv_continuation K (by intro h; change s = 1 at h; simp [h] at hs)
       (regularZeta_ne_zero K hRH (by linarith))]
   dsimp [P,F,shiftedIntegrand]; ring
 have he := riesz_series_integral (Elliott.idealMangoldt K) (ideal_series_summable K) hN
 change _ = A • ∫ t, LSeries _ (z 2 t) * ((y:ℂ)^z 2 t * rieszKernel (z 2 t)) at he
 simp_rw [hid] at he
 rw [integral_add hP (hint 2 ⟨hσ,le_rfl⟩),smul_add,hPval,hshift] at he
 have hm := congrArg Complex.re he
 rw [add_re,ofReal_re] at hm
 have hp:(poleWeight y⁻¹).re ≤ y/3 := by
   have hv:0 < y⁻¹ := inv_pos.mpr hy'
   have hv':y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
   have hi:y⁻¹ ∈ Ioc 0 1 := ⟨hv,hv'⟩
   have heq:poleWeight y⁻¹ = ((((1-y⁻¹)^3 * y/3:ℝ)):ℂ) := by
     simp [poleWeight,hi,div_eq_mul_inv,inv_inv]; ring
   rw [heq,ofReal_re]
   have hpow:(1-y⁻¹)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
   linarith [mul_le_mul_of_nonneg_right hpow hy'.le]
 have hb:‖∫ t, F (z σ t)‖ ≤ y^σ * countError K δ * Real.pi := by
   apply (norm_integral_le_integral_norm _).trans
   rw [← integral_univ_inv_one_add_sq, ← integral_const_mul]
   exact integral_mono (hint σ ⟨le_rfl,hσ⟩).norm (integrable_inv_one_add_sq.const_mul _)
     (fun t => hbd σ t ⟨le_rfl,hσ⟩)
 have hh := (le_abs_self _).trans (abs_re_le_norm (A • (∫ t, F (z σ t))))
 rw [norm_smul, Real.norm_of_nonneg (by dsimp [A]; positivity)] at hh
 have hA:0 ≤ A := by dsimp [A]; positivity
 have hh' := hh.trans (mul_le_mul_of_nonneg_left hb hA)
 have e:A * (y^σ * countError K δ * Real.pi) = y^σ * countError K δ / 2 := by
   dsimp [A]; field_simp
 change _ ≤ y/3 + y^σ * countError K δ
 linarith [show 0 ≤ y^σ * countError K δ by positivity]

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open NumberField Finset
theorem uniform_primeIdeal_count:∃ C:ℝ, 0 < C ∧
   ∀ (K:Type) [Field K] [NumberField K], ERH.ExtendedRiemannHypothesis K →
   ∀ x:ℕ, 4 ≤ Real.log x →
     ∑ n ∈ Icc 1 x, Elliott.idealMangoldt K n ≤ (8/3:ℝ)*x +
       C * Real.sqrt x * (Real.log x)^2 *
         (Real.log (discr K).natAbs + Module.finrank ℚ K) := by
 let B := 2592 * (2*|rightConstant|+12)
 refine ⟨32 * Real.exp 1 * B, by dsimp [B]; positivity, ?_⟩
 intro K _ _ hRH x hx
 have hx0:0 < x := by
   by_contra! h
   have he:x = 0 := by omega
   norm_num [he] at hx
 have hx':(0:ℝ)<x := by exact_mod_cast hx0
 let y:ℝ := 2*x
 have hy:0 < y := by dsimp [y]; positivity
 have hylog:Real.log y = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx'.ne'
 have hlog:4 ≤ Real.log y := by linarith [Real.log_nonneg (by norm_num:(1:ℝ) ≤ 2)]
 have hlog':0 < Real.log y := by linarith
 let δ := 1 / Real.log y
 have hδ:0 < δ := by dsimp [δ]; positivity
 have hδ':δ ≤ 1/4 := by dsimp [δ]; rw [div_le_div_iff₀ hlog' (by norm_num)]; linarith
 have ha := secondRieszMean_bound K hRH hδ hδ' (N := 2*x) (by omega)
 have hb := sum_le_four_riesz _ (Elliott.idealMangoldt_nonneg K) hx0
 push_cast at ha
 change _ ≤ y/3 + y^(1/2+δ) * countError K δ at ha
 have hpow:y^(1/2+δ) = Real.sqrt y * Real.exp 1 := by
   rw [Real.rpow_add hy,← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
   dsimp [δ]; rw [mul_one_div_cancel hlog'.ne']
 have hd:0 ≤ Real.log (discr K).natAbs + Module.finrank ℚ K := by
   have := Real.log_nonneg (show 1 ≤ ((discr K).natAbs:ℝ) by
     exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (discr_ne_zero K)))
   positivity
 have hE:countError K δ = B * (Real.log (discr K).natAbs + Module.finrank ℚ K) * (Real.log y)^2 := by
   dsimp [countError,B,δ]; simp only [div_eq_mul_inv,one_mul,← inv_pow, inv_inv]
 have hyroot:Real.sqrt y ≤ 2*Real.sqrt x := by
   rw [show y = 2*(x:ℝ) from rfl, Real.sqrt_mul (by norm_num:0 ≤ (2:ℝ))]
   gcongr; exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
 have hlogsq:(Real.log y)^2 ≤ (2*Real.log x)^2 := by
   gcongr
   linarith [Real.log_le_sub_one_of_pos (by norm_num:0 < (2:ℝ))]
 rw [hpow,hE] at ha
 have hB:0 ≤ B := by dsimp [B]; positivity
 have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hyroot (Real.exp_pos 1).le)
   (mul_le_mul_of_nonneg_left hlogsq (mul_nonneg hB hd))
   (by positivity) (by positivity)
 dsimp [y] at ha hprod
 linarith only [hb,ha,hprod]
end OMA.HooleyTail
end
noncomputable section
namespace Artin.Kummer
open Polynomial NumberField MulAction Ideal
open scoped Pointwise NumberField

theorem kummer_splits_mod {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
   (ha:(a:ZMod p) ≠ 0) (hd:q ∣ p-1) (hw:(a:ZMod p)^((p-1)/q) = 1) :
   (X^q-C (a:ZMod p)).Splits := by
 let:Fact p.Prime := ⟨hp⟩
 obtain ⟨g,hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (ZMod.isCyclic_units_prime hp)
 rw [Nat.card_eq_fintype_card,ZMod.card_units] at hg
 have hg':IsPrimitiveRoot (g:ZMod p) (p-1) :=
   IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hg)
 have:NeZero (p-1) := ⟨by have := hp.one_lt; omega⟩
 obtain ⟨j,-,hj⟩ := hg'.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
 have hkj:q ∣ j := by
   have hdiv:p-1 ∣ j*((p-1)/q) := hg'.dvd_of_pow_eq_one _ (by rw [pow_mul,hj,hw])
   have hpos := Nat.div_pos (Nat.le_of_dvd (by have := hp.one_lt; omega) hd) hq.pos
   conv_lhs at hdiv => rw [← Nat.mul_div_cancel' hd]
   exact Nat.dvd_of_mul_dvd_mul_right hpos hdiv
 obtain ⟨t,ht⟩ := hkj
 have hu := IsPrimitiveRoot.iff_orderOf.mpr
   (orderOf_pow_orderOf_div (orderOf_pos g).ne' (show q ∣ orderOf g by rwa [hg]))
 apply X_pow_sub_C_splits_of_isPrimitiveRoot (IsPrimitiveRoot.coe_units_iff.mpr hu)
   (α := (g:ZMod p)^t)
 rw [← pow_mul,Nat.mul_comm,← ht,hj]

theorem stabilizer_trivial {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
   (ha:(a:ZMod p) ≠ 0) (hd:q ∣ p-1) (hw:(a:ZMod p)^((p-1)/q) = 1)
   (P:Ideal (𝓞 (KField a q))) [P.IsMaximal] [P.LiesOver (Ideal.span {(p:ℤ)})] :
   ∀ g:stabilizer Gal(KField a q/ℚ) P, g.val = 1 := by
 let:Fact p.Prime := ⟨hp⟩
 let K := KField a q
 let R := 𝓞 K
 let F := R ⧸ P
 let:Field F := Ideal.Quotient.field P
 let:CharP F p := ringChar.of_eq (by rw [Ideal.ringChar_quot,← (inferInstance:P.LiesOver (Ideal.span {(p:ℤ)})).over]; simp)
 let i:ZMod p →+* F := ZMod.castHom (by simp) F
 let φ := Ideal.Quotient.mk P
 let f (S:Type) [CommRing S]:S[X] := X^q-C (a:S)
 have hmap {S T:Type} [CommRing S] [CommRing T] (j:S →+* T) :
     (f S).map j = f T := by simp [f]
 have hm (S:Type) [CommRing S] [Nontrivial S]:(f S).Monic := monic_X_pow_sub_C _ hq.ne_zero
 have hroot {S:Type} [CommRing S] [IsDomain S] (x:S) :
     x ∈ (f S).roots ↔ x^q = (a:S) := by rw [Polynomial.mem_roots (hm S).ne_zero]; simp only [f,Polynomial.IsRoot.def,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero]
 have hsR:(f R).Splits := by
   let j := algebraMap R K
   apply Splits.of_splits_map_of_injective (i := j) (FaithfulSMul.algebraMap_injective R K)
   · rw [hmap,← hmap (algebraMap ℚ K)]; exact IsSplittingField.splits K _
   · rw [hmap]
     intro x hx
     have he := (hroot x).mp hx
     exact ⟨⟨x,f ℤ,hm ℤ,by change aeval x (X^q-C a) = 0; simp [he]⟩,rfl⟩
 have hsp:(f (ZMod p)).Splits := kummer_splits_mod hp hq ha hd hw
 have hqz:(q:ZMod p) ≠ 0 := by
   rw [ne_eq,ZMod.natCast_eq_zero_iff]
   intro hh
   have hP := hp.one_lt
   have hqle := Nat.le_of_dvd (by omega:0 < p-1) hd
   have := Nat.le_of_dvd hq.pos hh
   omega
 have hsep:(f F).Separable := separable_X_pow_sub_C _ (by simpa using (_root_.map_ne_zero i).mpr hqz)
   (by simpa using (_root_.map_ne_zero i).mpr ha)
 have hnod:((f R).roots.map φ).Nodup := by
   rw [← hsR.roots_map_of_ne_zero (φ := φ) (by rw [hmap]; exact (hm F).ne_zero), hmap]
   exact nodup_roots hsep
 intro g
 apply Polynomial.Gal.ext
 intro x hx
 have hxe := (mem_rootSet_iff (a := a) hq.ne_zero).mp hx
 let u:R := ⟨x,f ℤ,hm ℤ,by change aeval x (X^q-C a) = 0; simp [hxe]⟩
 have hu:u^q = (a:R) := by
   apply Subtype.ext
   change algebraMap R K (u^q) = algebraMap R K (a:R)
   exact (map_pow _ u q).trans (hxe.trans (map_intCast (algebraMap R K) a).symm)
 have hgu:(g.val • u)^q = (a:R) := by rw [← smul_pow',hu]; exact map_intCast ((MulSemiringAction.toRingAut _ _) g.val) _
 have hφ := hsp.mem_range_of_isRoot (i := i) (hm _).ne_zero (x := φ u) (by
   rw [hmap]; exact isRoot_of_mem_roots ((hroot _).mpr (by rw [← map_pow,hu]; simp)))
 obtain ⟨v,hv⟩ := hφ
 let τ := Ideal.Quotient.stabilizerHom P (Ideal.span {(p:ℤ)}) Gal(K/ℚ) g
 have heq:τ (φ u) = φ u := by
   rw [← hv]
   exact DFunLike.congr_fun (Subsingleton.elim (τ.toRingHom.comp i) i) v
 have he:g.val • u = u := Multiset.inj_on_of_nodup_map hnod _
   ((hroot _).mpr hgu) _ ((hroot _).mpr hu) heq
 exact congrArg (fun v:R => (v:K)) he

end Artin.Kummer
end
noncomputable section
namespace Artin.Kummer
open Polynomial NumberField IntermediateField Ideal
open scoped NumberField
private theorem radical_different_bound (E L:Type) [Field E] [Field L] [NumberField E]
   [NumberField L] [Algebra E L] (u:𝓞 L) {a:ℤ} {q:ℕ} (hq:0 < q)
   (ha:a ≠ 0) (hpow:u^q = (a:𝓞 L))
   (htop:Algebra.adjoin E {algebraMap (𝓞 L) L u} = ⊤) :
   (differentIdeal (𝓞 E) (𝓞 L)).absNorm ≤ (q*a.natAbs)^(Module.finrank ℚ L) := by
 let f := X^q-C (a:𝓞 E)
 have he:aeval u f = 0 := by simp [f,hpow]
 have hu:IsIntegral (𝓞 E) u := Algebra.IsIntegral.isIntegral u
 obtain ⟨g,hg⟩ := minpoly.isIntegrallyClosed_dvd hu he
 let D := differentIdeal (𝓞 E) (𝓞 L)
 have hmin := aeval_derivative_mem_differentIdeal (𝓞 E) E L u htop
 have hd:aeval u f.derivative ∈ D := by
   rw [hg,derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
   exact D.mul_mem_right _ hmin
 have hv:((q:𝓞 L)*a) ∈ D := by
   have h := D.mul_mem_right u hd
   have hder:aeval u f.derivative = (q:𝓞 L)*u^(q-1) := by simp [f, derivative_X_pow]
   rw [hder,mul_assoc,← pow_succ,Nat.sub_add_cancel hq,hpow] at h
   exact h
 have habs:((q*a.natAbs:ℕ):𝓞 L) ∈ D := by
   rw [Nat.cast_mul]
   cases a.natAbs_eq with
   | inl h => exact (show (a:𝓞 L) = (a.natAbs:𝓞 L) by simpa only [Int.cast_natCast] using congrArg (fun z:ℤ => (z:𝓞 L)) h) ▸ hv
   | inr h =>
     rw [show (a.natAbs:𝓞 L) = -(a:𝓞 L) by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z:ℤ => (z:𝓞 L)) (by omega:(a.natAbs:ℤ) = -a),mul_neg]
     exact D.neg_mem hv
 have hdiv := absNorm_dvd_absNorm_of_le ((span_singleton_le_iff_mem D).mpr habs)
 rw [absNorm_span_natCast,RingOfIntegers.rank] at hdiv
 exact Nat.le_of_dvd (pow_pos (mul_pos hq (Int.natAbs_pos.mpr ha)) _) hdiv

theorem prime_kummer_discr {a:ℤ} (ha:a ≠ 0) {q:ℕ} (hq:q.Prime) :
   letI := NumberField.of_module_finite ℚ (KField a q)
   (NumberField.discr (KField a q)).natAbs ≤ (q^2*a.natAbs)^kummerDegree a q := by
 let K := KField a q
 let:NumberField K := NumberField.of_module_finite ℚ K
 let:Fact q.Prime := ⟨hq⟩
 let:NeZero q := ⟨hq.ne_zero⟩
 obtain ⟨ζ,hζ⟩ := exists_isPrimitiveRoot ha hq.ne_zero
 obtain ⟨α,hα⟩ := exists_root ha hq.ne_zero
 let E := ℚ⟮ζ⟯
 let:IsCyclotomicExtension {q} ℚ E := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
 let u:𝓞 K := ⟨α, X^q-C a, monic_X_pow_sub_C _ hq.ne_zero, by change aeval α (X^q-C a) = 0; simp [hα]⟩
 have hu:u^q = (a:𝓞 K) := by
   apply Subtype.ext
   change algebraMap (𝓞 K) K (u^q) = algebraMap (𝓞 K) K (a:𝓞 K)
   exact (map_pow _ u q).trans (hα.trans (map_intCast (algebraMap (𝓞 K) K) a).symm)
 have H := radical_different_bound E K u hq.pos ha hu
   (Algebra.adjoin_eq_top_of_intermediateField (fun x _ => IsAlgebraic.of_finite _ _) (adjoin_root_eq_top ha hq.ne_zero hζ hα))
 have hE:(NumberField.discr E).natAbs = q^(q-2) := by
   rw [IsCyclotomicExtension.Rat.discr_prime q E]
   simp [Int.natAbs_mul]
 have hd:(q-2)*Module.finrank E K ≤ kummerDegree a q := by
   change _ ≤ Module.finrank ℚ K
   rw [← Module.finrank_mul_finrank ℚ E K]
   apply Nat.mul_le_mul_right
   change q-2 ≤ Module.finrank ℚ ℚ⟮ζ⟯
   rw [finrank_adjoin_zeta hq.ne_zero hζ,Nat.totient_prime hq]
   omega
 change (NumberField.discr K).natAbs ≤ _
 rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow E (𝓞 E) K (𝓞 K),hE,← pow_mul]
 calc
   _ ≤ (q*a.natAbs)^kummerDegree a q * q^kummerDegree a q :=
     Nat.mul_le_mul H (Nat.pow_le_pow_right hq.pos hd)
   _ = _ := by rw [← mul_pow]; ring

end Artin.Kummer
end
noncomputable section
namespace Elliott
open NumberField Ideal Filter Polynomial
open scoped Topology Classical Pointwise
private theorem idealMangoldt_prime_of_splitting (K:Type*) [Field K] [NumberField K]
   (p:ℕ) (hp:p.Prime) (S:Prop)
   (hS:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K), S ↔ absNorm P.val = p)
   (hu:∀ P:(Ideal.span {(p:ℤ)}).primesOver (𝓞 K), P.val.ramificationIdx ℤ = 1) :
   idealMangoldt K p = if S then (Module.finrank ℚ K:ℝ)*Real.log p else 0 := by
 have:Fact p.Prime := ⟨hp⟩
 let B := (Ideal.span {(p:ℤ)}).primesOver (𝓞 K)
 let T := {u:PrimeIdeal K × ℕ // primePowerNorm K u = p}
 have hN (u:T):absNorm u.val.1.val = p ∧ u.val.2+1 = 1 := hp.pow_eq_iff.mp u.property
 let inc (u:T):B :=
   ⟨u.val.1.val, u.val.1.property.1, by
     have h := primePowerNorm_minFac K u.val
     rw [u.property, hp.minFac_eq] at h
     exact (congrArg (fun m:ℕ ↦ u.val.1.val.LiesOver (Ideal.span {(m:ℤ)})) h).mpr
       (Int.liesOver_span_absNorm u.val.1.val)⟩
 have hn (P:B):P.val ≠ ⊥ :=
   Ideal.absNorm_eq_zero_iff.not.mp ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
 by_cases hs:S
 · let e:T ≃ B := {
     toFun := inc
     invFun := fun P ↦ ⟨(⟨P.val, P.property.1, hn P⟩, 0), by
       change absNorm P.val ^ (0+1) = p
       simpa using (hS P).mp hs⟩
     left_inv := fun u ↦ by
       apply Subtype.ext
       apply Prod.ext
       · rfl
       · exact (Nat.add_right_cancel ((hN u).2:u.val.2+1 = 0+1)).symm
     right_inv := fun _ ↦ rfl }
   have hcard:Nat.card B = Module.finrank ℚ K := by
     let:Fintype B := inferInstanceAs (Fintype ((Ideal.span {(p:ℤ)}).primesOver (𝓞 K)))
     have h := sum_ramification_inertia_eq_finrank (Ideal.span {(p:ℤ)}) (𝓞 K)
     have hf (P:B):P.val.inertiaDeg ℤ = 1 :=
       (hp.pow_eq_iff.mp ((Ideal.pow_inertiaDeg p P.val).trans ((hS P).mp hs))).2
     simpa only [hu, hf, mul_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
       RingOfIntegers.rank, Nat.card_eq_fintype_card] using h
   rw [if_pos hs, idealMangoldt]
   change (∑' u:T, Real.log (absNorm u.val.1.val)) = _
   simp only [(hN _).1, tsum_const, nsmul_eq_mul, Nat.card_congr e, hcard]
 · have:IsEmpty T := ⟨fun u ↦ hs ((hS (inc u)).mpr (hN u).1)⟩
   rw [if_neg hs]
   exact tsum_empty (f := fun u:T ↦ Real.log (absNorm u.val.1.val))

theorem kummer_prime_coefficient {a:ℤ} {p q:ℕ} (hp:p.Prime) (hq:q.Prime)
   (ha:(a:ZMod p) ≠ 0) (hd:q ∣ p-1) (hw:(a:ZMod p)^((p-1)/q) = 1) :
   letI := NumberField.of_module_finite ℚ (Artin.Kummer.KField a q)
   idealMangoldt (Artin.Kummer.KField a q) p = Artin.kummerDegree a q * Real.log p := by
 let K := Artin.Kummer.KField a q
 let:NumberField K := NumberField.of_module_finite ℚ K
 let:Fact p.Prime := ⟨hp⟩
 let:IsGalois ℚ K := IsGalois.of_separable_splitting_field
   (p := X^q-C (a:ℚ)) (separable_X_pow_sub_C _ (by exact_mod_cast hq.ne_zero) (by
     exact_mod_cast (show a ≠ 0 by rintro rfl; simp at ha)))
 let I := Ideal.span {(p:ℤ)}
 have hloc (P:I.primesOver (𝓞 K)):P.val.ramificationIdx ℤ = 1 ∧ P.val.inertiaDeg ℤ = 1 := by
   have hP:P.val ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp
     ((Ideal.pow_inertiaDeg p P.val) ▸ pow_ne_zero _ hp.ne_zero)
   let:P.val.IsMaximal := P.property.1.isMaximal hP
   let:P.val.LiesOver I := P.property.2
   have htr := Artin.Kummer.stabilizer_trivial hp hq ha hd hw P.val
   have hsub:Subsingleton (MulAction.stabilizer Gal(K/ℚ) P.val) :=
     ⟨fun g h => Subtype.ext ((htr g).trans (htr h).symm)⟩
   have hc:Nat.card (MulAction.stabilizer Gal(K/ℚ) P.val) = 1 := Nat.card_unique
   rw [Ideal.card_stabilizer_eq I, Ideal.ramificationIdxIn_eq_ramificationIdx I P.val Gal(K/ℚ),
     Ideal.inertiaDegIn_eq_inertiaDeg I P.val Gal(K/ℚ)] at hc
   exact ⟨Nat.eq_one_of_mul_eq_one_right hc,Nat.eq_one_of_mul_eq_one_left hc⟩
 have hh := idealMangoldt_prime_of_splitting K p hp True (fun P => by
   rw [true_iff, ← Ideal.pow_inertiaDeg p P.val,(hloc P).2,pow_one])
   (fun P => (hloc P).1)
 change idealMangoldt K p = (Module.finrank ℚ K:ℝ)*Real.log p
 simpa only [if_true] using hh
end Elliott
end
noncomputable section
namespace OMA.HooleyTail
open Real Finset Filter NumberField Artin.Kummer
open scoped Classical Topology

def witnessPrimes (a:ℤ) (q x:ℕ) := x.primesLE.filter fun (p:ℕ) =>
 √(x:ℝ) < p ∧ (a:ZMod p) ≠ 0 ∧ q ∣ p-1 ∧ (a:ZMod p)^((p-1)/q) = 1

theorem witnessPrimes_bound (a:ℤ) (ha:a ≠ 0)
   (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) :
   ∃ C:ℝ, 0 < C ∧ ∀ x q:ℕ, 4 ≤ log x → a.natAbs ≤ x → q.Prime → q ≤ x → (∀ n:ℤ, a ≠ n^q) →
     ((witnessPrimes a q x).card:ℝ) * log x ≤
       (16/3:ℝ)*x / ((q:ℝ)*(q-1)) + C * √(x:ℝ)*(log x)^3 := by
 obtain ⟨B,hB,hcount⟩ := uniform_primeIdeal_count
 refine ⟨8*B,by positivity,?_⟩
 intro x q hx hax hq hqx hn
 let K := KField a q
 let:NumberField K := NumberField.of_module_finite ℚ K
 let n:ℝ := Module.finrank ℚ K
 have hnpos:0 < n := by dsimp [n]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
 have hψ := hcount K (herh q hq.squarefree) x hx
 have hdeg:n = (q:ℝ)*(q-1) := by
   change (Artin.kummerDegree a q:ℝ) = _
   rw [prime_kummer_degree hq ha hn,Nat.cast_mul,Nat.cast_sub hq.one_lt.le,Nat.cast_one]
 have hd := prime_kummer_discr ha hq
 have hDpos:(0:ℝ)<(NumberField.discr K).natAbs := by exact_mod_cast Int.natAbs_pos.mpr (discr_ne_zero K)
 have hx0:(0:ℝ)<x := by exact_mod_cast hq.pos.trans_le hqx
 have hD:log (NumberField.discr K).natAbs ≤ 3*n*log x := by
   have h:((NumberField.discr K).natAbs:ℝ) ≤ ((x:ℝ)^3)^Artin.kummerDegree a q := by
     apply (show ((NumberField.discr K).natAbs:ℝ) ≤ ((q:ℝ)^2*a.natAbs)^Artin.kummerDegree a q by exact_mod_cast hd).trans
     apply pow_le_pow_left₀ (by positivity)
     rw [pow_succ (x:ℝ) 2]
     gcongr
   have H := log_le_log hDpos h
   rw [log_pow,log_pow] at H
   change _ ≤ n * (3 * log x) at H
   linarith
 let S := witnessPrimes a q x
 have hsum:(S.card:ℝ)*(n*log x/2) ≤ ∑ p ∈ Icc 1 x, Elliott.idealMangoldt K p := by
   rw [← nsmul_eq_mul,← sum_const]
   apply (sum_le_sum (g := fun p => Elliott.idealMangoldt K p) ?_).trans
   · exact sum_le_sum_of_subset_of_nonneg (fun p hp => by
       have h := Nat.mem_primesLE.mp (mem_filter.mp hp).1
       exact mem_Icc.mpr ⟨h.2.pos,h.1⟩) (fun p _ _ => Elliott.idealMangoldt_nonneg K p)
   · intro p hp
     obtain ⟨h,hs,ha',hd',hw⟩ := mem_filter.mp hp
     have hprime := (Nat.mem_primesLE.mp h).2
     have H := Elliott.kummer_prime_coefficient hprime hq ha' hd' hw
     change Elliott.idealMangoldt K p = n * log p at H
     rw [H]
     have hh := log_le_log (sqrt_pos.mpr hx0) hs.le
     rw [log_sqrt hx0.le] at hh
     nlinarith [mul_le_mul_of_nonneg_left hh hnpos.le]
 have hh := hsum.trans hψ
 have hE:log (NumberField.discr K).natAbs + n ≤ 4*n*log x := by
   nlinarith [mul_le_mul_of_nonneg_left hx hnpos.le]
 have hprod := mul_le_mul_of_nonneg_left hE (show 0 ≤ B*√(x:ℝ)*(log x)^2 by positivity)
 rw [← hdeg]
 apply (mul_le_mul_iff_left₀ hnpos).mp
 rw [add_mul,div_mul_cancel₀ _ hnpos.ne']
 change (S.card:ℝ)*(n*log x/2) ≤ 8/3*(x:ℝ) + B*√(x:ℝ)*(log x)^2*(log (NumberField.discr K).natAbs+n) at hh
 change (S.card:ℝ)*log x*n ≤ _
 linarith only [hh,hprod]

end OMA.HooleyTail
end
/- Selberg sieve and Brun–Titchmarsh adapted under Apache-2.0 from @senamakel, Artin parts.i.R1.H2, PrimeNumberTheoremAnd and artin-grh. -/
section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega
open Nat ArithmeticFunction Finset
namespace ArithmeticFunction.IsMultiplicative
variable {R:Type*}
end ArithmeticFunction.IsMultiplicative
namespace Aux
theorem sum_over_dvd_ite {α:Type _} [Ring α] {P:ℕ} (hP:P ≠ 0) {n:ℕ} (hn:n ∣ P)
   {f:ℕ → α}:∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
 by
 rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]
theorem moebius_inv_dvd_lower_bound (l m:ℕ) (hm:Squarefree m) :
   (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
 have hm_pos:0 < m := Nat.pos_of_ne_zero hm.ne_zero
 revert hm
 revert m
 apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
   {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
 intro m hm_pos hm
 rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
 by_cases hl:l ∣ m
 · rw [if_pos hl, sum_eq_single l]
   · have hmul:m / l * l = m := Nat.div_mul_cancel hl
     rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
       hmul]
     apply coprime_of_squarefree_mul; rw [hmul]; exact hm
   · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
   · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
 · rw [if_neg hl, sum_eq_zero]; intro d hd
   rw [if_neg, smul_zero]
   by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)
theorem moebius_inv_dvd_lower_bound' {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
 rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
   sum_over_dvd_ite hP.ne_zero hm]
 simp_rw[ite_and, ←sum_filter, filter_comm]
theorem moebius_inv_dvd_lower_bound_real {P:ℕ} (hP:Squarefree P) (l m:ℕ) (hm:m ∣ P) :
   (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) =
     if l = m then (μ l:ℝ) else 0 := by
 norm_cast
 apply moebius_inv_dvd_lower_bound' hP l m hm
theorem inv_sub_antitoneOn_gt
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c:R) :
   AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
 refine antitoneOn_iff_forall_lt.mpr ?_
 intro a ha b hb hab
 rw [Set.mem_Ioi] at ha hb
 gcongr
theorem inv_sub_antitoneOn_Icc
   {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b c:R) (ha:c < a) :
   AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
 by_cases hab:a ≤ b
 · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
 · simp [hab, Set.Subsingleton.antitoneOn]
theorem inv_antitoneOn_Icc {R:Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
   (a b:R) (ha:0 < a) :
   AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
 convert inv_sub_antitoneOn_Icc a b 0 ha; ring
theorem log_add_one_le_sum_inv (n:ℕ) :
   Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
 calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
      _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
      _ ≤ _ := ?_
 · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
 · norm_num
 · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
   apply inv_antitoneOn_Icc
   norm_num
theorem log_le_sum_inv (y:ℝ) (hy:1 ≤ y) :
   Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
 calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
      _ ≤ _ := ?_
 · gcongr
   apply (le_ceil y).trans
   norm_cast
   exact ceil_le_floor_add_one y
 · apply log_add_one_le_sum_inv
theorem sum_inv_le_log (n:ℕ) (hn:1 ≤ n) :
   ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
 by
 rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn]:1 ∈ Icc 1 n), add_comm]
 gcongr
 · norm_num
 simp only [Icc_erase_left]
 calc
   ∑ d ∈ Ico 2 (n + 1), (d:ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
   _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
   _ = Real.log ↑n := ?_
 · congr; norm_num;
 · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x:ℝ => (x - 1)⁻¹
   · linarith [hn]
   apply inv_sub_antitoneOn_Icc; norm_num
 rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
 · norm_num
 norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]
theorem sum_inv_le_log_real (y:ℝ) (hy:1 ≤ y) :
   ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
 trans (1 + Real.log (⌊y⌋₊))
 · apply sum_inv_le_log (⌊y⌋₊)
   apply le_floor; norm_cast
 gcongr
 · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
 · apply floor_le; linarith
theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d:ℝ) else (0:ℝ))
   ≤ (1 + Real.log x) ^ k := by
 have hx_pos:0 < x := by
   linarith
 calc
   _ = ∑ d ∈ P.divisors,
         ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
           if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d:ℝ)⁻¹ else 0 else 0 := ?_
   _ = ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 else 0 := ?_
   _ ≤ ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         if ↑(∏ i, a i) ≤ x then ∏ i, (a i:ℝ)⁻¹ else 0 := ?_
   _ ≤ ∑ a ∈ Fintype.piFinset fun _i:Fin k => P.divisors,
         ∏ i, if ↑(a i) ≤ x then (a i:ℝ)⁻¹ else 0 := ?_
   _ = ∏ _i:Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
   _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d:ℝ)⁻¹ else 0) ^ k := by
     rw [prod_const, Finset.card_fin]
   _ ≤ (1 + Real.log x) ^ k := ?_
 · apply sum_congr rfl; intro d hd
   rw [mem_divisors] at hd
   simp_rw [ite_and];
   rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
     card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
   simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
 · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
   · apply if_ctx_congr _ _ (fun _ => rfl)
     · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
     · intro; rw [cast_prod, ← prod_inv_distrib]
   · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
   · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
 · apply sum_le_sum; intro a _
   by_cases h:(∏ i, a i ∣ P)
   · rw [if_pos h]
   rw [if_neg h]
   split_ifs with h'
   · apply prod_nonneg; intro i _; norm_num
   · rfl
 · apply sum_le_sum; intro a ha
   split_ifs with h
   · gcongr with i hi
     rw [if_pos]
     apply le_trans _ h
     norm_cast
     rw [←prod_erase_mul (a:=i) (h:= hi)]
     apply Nat.le_mul_of_pos_left
     rw [Fintype.mem_piFinset] at ha
     apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
   · apply prod_nonneg; intro j _
     split_ifs
     · norm_num
     · rfl
 · rw [←sum_filter]
   gcongr
   trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
   · apply sum_le_sum_of_subset_of_nonneg
     · intro d; rw[mem_filter, mem_Icc]
       intro hd
       constructor
       · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
       · rw [le_floor_iff hx_pos.le]
         exact hd.2
     · norm_num
   apply sum_inv_le_log_real
   linarith
theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h:ℕ} (x:ℝ) (hx:1 ≤ x)
   (hP:Squarefree P) :
   (∑ d ∈ P.divisors, if ↑d ≤ x then (h:ℝ) ^ ω d else (0:ℝ)) ≤
     x * (1 + Real.log x) ^ h := by
 trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h:ℝ) ^ ω d / d else (0:ℝ))
 · simp_rw [mul_ite, mul_zero, ←sum_filter]
   gcongr with i hi
   rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
   trans (1*(h:ℝ)^ω i)
   · rw [one_mul]
   gcongr
   rw [mem_filter] at hi
   rw [←div_eq_mul_inv]
   apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
 rw [←mul_sum];
 gcongr
 apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP
end Aux
end
end

section
noncomputable section
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius
open Finset Real Nat Aux BoundingSieve
namespace SelbergSieve
variable (s:BoundingSieve)
section UpperBoundSieve
structure UpperBoundSieve where mk ::
 μPlus:ℕ → ℝ
 hμPlus:IsUpperMoebius μPlus
instance ubToμPlus:CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus
end UpperBoundSieve
section SieveLemmas
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus:UpperBoundSieve) :
   siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
 apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus
end SieveLemmas
section LambdaSquared
private theorem lambdaSquared_eq_zero_of_support_wlog {w:ℕ → ℝ} {y:ℝ}
   (hw:∀ (d:ℕ), ¬d ^ 2 ≤ y → w d = 0)
   {d:ℕ} (hd:¬↑d ≤ y) (d1:ℕ) (d2:ℕ) (h:d = Nat.lcm d1 d2) (hle:d1 ≤ d2) :
   w d1 * w d2 = 0 := by
 rw [hw d2, mul_zero]
 by_contra hyp; apply hd
 apply le_trans _ hyp
 norm_cast
 calc _ ≤ (d1.lcm d2) := by rw [h]
     _ ≤ (d1*d2) := Nat.div_le_self _ _
     _ ≤ _       := ?_
 · rw [sq]; gcongr
theorem lambdaSquared_eq_zero_of_support (w:ℕ → ℝ) (y:ℝ)
   (hw:∀ d:ℕ, ¬d ^ 2 ≤ y → w d = 0) (d:ℕ) (hd:¬d ≤ y) :
   lambdaSquared w d = 0 := by
 dsimp only [lambdaSquared]
 by_cases hy:0 ≤ y
 swap
 · push Not at hd hy
   have:∀ d':ℕ, w d' = 0 := by
     intro d'; apply hw
     have:(0:ℝ) ≤ (d') ^ 2 := by norm_num
     linarith
   apply sum_eq_zero; intro d1 _
   apply sum_eq_zero; intro d2 _
   rw [this d1, this d2]
   simp only [mul_zero, ite_self]
 apply sum_eq_zero; intro d1 _
 apply sum_eq_zero; intro d2 _
 split_ifs with h
 swap
 · rfl
 rcases Nat.le_or_le d1 d2 with hle | hle
 · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
 · rw [mul_comm]
   apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
     (Nat.lcm_comm d1 d2 ▸ h) hle
end LambdaSquared
end SelbergSieve
end
end

section
noncomputable section
open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega
open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve
namespace SelbergSieve
variable (s:SelbergSieve)
@[simp]
def selbergBoundingSum:ℝ :=
 ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then s.selbergTerms l else 0
theorem selbergBoundingSum_pos :
   0 < s.selbergBoundingSum := by
 dsimp only [selbergBoundingSum]
 rw [← sum_filter]
 apply sum_pos;
 · intro l hl
   rw [mem_filter, mem_divisors] at hl
   · apply BoundingSieve.selbergTerms_pos (hl.1.1)
 · simp_rw [Finset.Nonempty, mem_filter]; use 1
   constructor
   · apply one_mem_divisors.mpr prodPrimes_ne_zero
   rw [cast_one, one_pow]
   exact s.one_le_level
theorem selbergBoundingSum_ne_zero:s.selbergBoundingSum ≠ 0 := by
 apply _root_.ne_of_gt
 exact s.selbergBoundingSum_pos
theorem selbergBoundingSum_nonneg:0 ≤ s.selbergBoundingSum := _root_.le_of_lt s.selbergBoundingSum_pos
def selbergWeights:ℕ → ℝ := fun d =>
 if d ∣ s.prodPrimes then
   (s.nu d)⁻¹ * s.selbergTerms d * μ d * s.selbergBoundingSum⁻¹ *
     ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
 else 0
theorem selbergWeights_eq_zero_of_not_dvd {d:ℕ} (hd:¬ d ∣ s.prodPrimes) :
   s.selbergWeights d = 0 := by
 rw [selbergWeights, if_neg hd]
theorem selbergWeights_eq_zero (d:ℕ) (hd:¬d ^ 2 ≤ s.level) :
   s.selbergWeights d = 0 := by
 dsimp only [selbergWeights]
 split_ifs with h
 · rw [mul_eq_zero_of_right _]
   apply Finset.sum_eq_zero
   refine fun m hm => if_neg ?_
   intro hyp
   have:(d^2:ℝ) ≤ (d*m)^2 := by
     norm_cast;
     refine Nat.pow_le_pow_left ?h 2
     exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
   linarith [hyp.1]
 · rfl
theorem selbergWeights_mul_mu_nonneg (d:ℕ) (hdP:d ∣ s.prodPrimes) :
   0 ≤ s.selbergWeights d * μ d := by
 dsimp only [selbergWeights]
 rw [if_pos hdP, mul_assoc]
 trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * s.selbergBoundingSum⁻¹ * ∑ m ∈ divisors s.prodPrimes,
         if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then s.selbergTerms m else 0)
 swap
 · apply le_of_eq; ring
 refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
 · apply sq_nonneg
 · exact inv_nonneg.mpr (le_of_lt <| nu_pos_of_dvd_prodPrimes hdP)
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos hdP
 · exact inv_nonneg.mpr s.selbergBoundingSum_nonneg
 apply sum_nonneg; intro m hm
 split_ifs with h
 · exact le_of_lt <| BoundingSieve.selbergTerms_pos (dvd_of_mem_divisors hm)
 · rfl
lemma sum_mul_subst (k n:ℕ) {f:ℕ → ℝ} (h:∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
     ∑ l ∈ n.divisors, f l
   = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
 by_cases hn: n = 0
 · simp [hn]
 by_cases hkn:k ∣ n
 swap
 · rw [sum_eq_zero, sum_eq_zero]
   · rintro m _
     rw [if_neg]
     rintro h
     apply hkn
     exact (Nat.dvd_mul_right k m).trans h
   · intro l hl; apply h l (dvd_of_mem_divisors hl)
     apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
 trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
 · rw [sum_congr rfl]; intro l hl
   by_cases hkl:k ∣ l
   swap
   · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
     intro m _; rw [ite_id]
   rw [sum_eq_single (l/k)]
   · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
   · intro m _ hmlk
     apply if_neg; revert hmlk; contrapose!; intro hlkm
     rw [hlkm, mul_comm, Nat.mul_div_cancel];
     apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
   · contrapose!; intro _
     rw [mem_divisors]
     exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
 · rw [sum_comm, sum_congr rfl]; intro m _
   split_ifs with hdvd
   · rw [sum_ite_eq_of_mem']
     simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
   · apply sum_eq_zero; intro l hl
     apply if_neg;
     rintro rfl
     simp only [mem_divisors, ne_eq] at hl
     exact hdvd hl.1
theorem selbergWeights_eq_dvds_sum (d:ℕ) :
   s.nu d * s.selbergWeights d =
     s.selbergBoundingSum⁻¹ * μ d *
       ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0 := by
 by_cases h_dvd:d ∣ s.prodPrimes
 swap
 · dsimp only [selbergWeights]; rw [if_neg h_dvd]
   rw [sum_eq_zero]
   · ring
   intro l hl; rw [mem_divisors] at hl
   rw [if_neg]; push Not; intro h
   exfalso; exact h_dvd (dvd_trans h hl.left)
 dsimp only [selbergWeights]
 rw [if_pos h_dvd]
 repeat rw [mul_sum]
 apply symm
 rw [sum_mul_subst d s.prodPrimes]
 · apply sum_congr rfl
   intro m hm
   rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
   apply if_ctx_congr _ _ fun _ => rfl
   · rw [coprime_comm]
     constructor
     · intro h
       push_cast at h
       exact ⟨h.2.2, coprime_of_squarefree_mul
         <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
     · intro h
       push_cast
       exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
         Nat.dvd_mul_right d m, h.1⟩
   · intro h
     trans ((s.nu d)⁻¹ * (s.nu d) * s.selbergTerms d * μ d / s.selbergBoundingSum * s.selbergTerms m)
     · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
         (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime <| coprime_comm.mp h.2]
       ring
     ring
 · intro l _ hdl
   rw [if_neg, mul_zero]
   push Not; intro h; contradiction
theorem selbergWeights_diagonalisation (l:ℕ) (hl:l ∈ divisors s.prodPrimes) :
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
     if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
 calc
   (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) =
       ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
         if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then s.selbergTerms k * s.selbergBoundingSum⁻¹ * (μ d:ℝ) else 0 := by
     apply sum_congr rfl; intro d _
     rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
     apply sum_congr rfl; intro k _
     rw [mul_ite_zero, ite_zero_mul_ite_zero]
     apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
     intro _; ring
   _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
           (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * s.selbergTerms k * s.selbergBoundingSum⁻¹
         else 0 := by
     rw [sum_comm]; apply sum_congr rfl; intro k _
     apply symm
     rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
     intro d _
     rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
     apply if_ctx_congr _ _ (fun _ => rfl)
     · tauto
     intro _; ring
   _ = if l ^ 2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0 := by
     rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then s.selbergTerms l * μ l * s.selbergBoundingSum⁻¹ else 0) hl]
     apply sum_congr rfl; intro k hk
     rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
       ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · rw [and_comm, eq_comm]; apply and_congr_right
       intro heq; rw [heq]
     · intro h; rw [h.1]; ring
def selbergMuPlus:ℕ → ℝ :=
 lambdaSquared s.selbergWeights
theorem weight_one_of_selberg:s.selbergWeights 1 = 1 := by
 dsimp only [selbergWeights]
 rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_one]
 simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
   cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
   coprime_one_right_eq_true, and_true, cast_one]
 rw [inv_mul_cancel₀]
 convert! s.selbergBoundingSum_ne_zero
theorem selbergμPlus_eq_zero (d:ℕ) (hd:¬d ≤ s.level):s.selbergMuPlus d = 0 := by
 apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
 apply s.selbergWeights_eq_zero
def selbergUbSieve:UpperBoundSieve :=
 ⟨s.selbergMuPlus, BoundingSieve.upperMoebius_lambdaSquared s.selbergWeights (s.weight_one_of_selberg)⟩
theorem mainSum_eq_diag_quad_form :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus =
     ∑ l ∈ divisors s.prodPrimes,
       1 / s.selbergTerms l *
         (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * s.selbergWeights d else 0) ^ 2 :=
 by simpa only [one_div,selbergMuPlus] using s.toBoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq s.selbergWeights
theorem selberg_bound_simple_mainSum :
   mainSum (s := s.toBoundingSieve) s.selbergMuPlus = s.selbergBoundingSum⁻¹ := by
 rw [mainSum_eq_diag_quad_form]
 trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then s.selbergTerms l * (s.selbergBoundingSum⁻¹) ^ 2 else 0))
 · apply sum_congr rfl; intro l hl
   rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
   apply if_congr Iff.rfl _ rfl
   trans (1/s.selbergTerms l * s.selbergTerms l * s.selbergTerms l * (μ l:ℝ)^2  * (s.selbergBoundingSum⁻¹) ^ 2)
   · ring
   norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
   rw [one_div_mul_cancel <| _root_.ne_of_gt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hl]
   ring
 conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
 dsimp only [selbergBoundingSum]
 rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
 · ring
 · apply _root_.ne_of_gt; apply selbergBoundingSum_pos
lemma eq_gcd_mul_of_dvd_of_coprime {k d m:ℕ} (hkd:k ∣ d) (hmd:Coprime m d) (hk:k ≠ 0) :
   k = d.gcd (k*m) := by
 obtain ⟨r, hr⟩ := hkd
 have hrdvd:r ∣ d := by use k; rw [mul_comm]; exact hr
 apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
 apply Coprime.coprime_dvd_right hrdvd hmd
private lemma _helper {k m d:ℕ} (hkd:k ∣ d) (hk:k ∈ divisors s.prodPrimes) (hm:m ∈ divisors s.prodPrimes) :
   k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
   (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
 constructor
 · intro h
   constructor
   · exact h.2.2
   · obtain ⟨r, hr⟩ := hkd
     rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
     rw [hr, coprime_comm]; apply Coprime.mul_left
     · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
     · exact h.2.1
 · intro h
   constructor
   · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
     · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
     · exact dvd_of_mem_divisors hk
     · exact dvd_of_mem_divisors hm
   constructor
   · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
   · exact h.1
theorem selbergBoundingSum_ge {d:ℕ} (hdP:d ∣ s.prodPrimes) :
   s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
 calc
 _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then s.selbergTerms l else 0) := by
   dsimp only [selbergBoundingSum]
   rw [sum_comm, sum_congr rfl]; intro l _
   simp_rw [ite_and]
   rw [sum_ite_eq_of_mem']
   · rw [mem_divisors]
     exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
 _ = (∑ k ∈ divisors s.prodPrimes,
         if k ∣ d then
           s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0) := by
   apply sum_congr rfl; intro k hk
   rw [mul_sum]
   split_ifs with hkd
   swap
   · rw [sum_eq_zero]; intro l _
     rw [if_neg]
     push Not; intro h; exfalso
     rw [h] at hkd
     exact hkd <| Nat.gcd_dvd_left d l
   rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
   · intro m hm
     rw [mul_ite_zero, ← ite_and]
     apply if_ctx_congr _ _ fun _ => rfl
     · exact_mod_cast s._helper hkd hk hm
     · intro h
       apply (BoundingSieve.selbergTerms_isMultiplicative (s := s.toBoundingSieve)).map_mul_of_coprime
       rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
   · intro l _ hkl; apply if_neg
     push Not; intro h; exfalso
     rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
 _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
         then s.selbergTerms k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then s.selbergTerms m else 0
         else 0 ) := by
   apply sum_le_sum; intro k _
   split_ifs with hkd
   swap
   · rfl
   apply mul_le_mul le_rfl _ _ (le_of_lt <| BoundingSieve.selbergTerms_pos <| hkd.trans hdP)
   · apply sum_le_sum; intro m hm
     split_ifs with h h' h'
     · rfl
     · exfalso; apply h'
       refine ⟨?_, h.2⟩
       · trans ((d*m)^2:ℝ)
         · norm_cast; gcongr
           refine Nat.le_of_dvd ?_ hkd
           apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
         exact h.1
     · refine le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
     · rfl
   apply sum_nonneg; intro m hm
   split_ifs
   · apply le_of_lt <| BoundingSieve.selbergTerms_pos <| dvd_of_mem_divisors hm
   · rfl
 _ = _ := by
   conv => enter [1, 2, k]; rw [← ite_zero_mul]
   rw [←sum_mul, BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP]
   trans (s.selbergBoundingSum * s.selbergBoundingSum⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * s.selbergTerms d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
     Coprime m d then s.selbergTerms m else 0))
   · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
     · ring
     · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
     · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
   dsimp only [selbergWeights]; rw [if_pos hdP]
   ring
theorem selberg_bound_weights (d:ℕ):|s.selbergWeights d| ≤ 1 := by
 by_cases hdP:d ∣ s.prodPrimes
 swap
 · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
 have:1*s.selbergBoundingSum ≥ s.selbergWeights d * ↑(μ d) * s.selbergBoundingSum := by
   rw[one_mul]
   exact s.selbergBoundingSum_ge hdP
 replace this:s.selbergWeights d * μ d ≤ 1 := by
   apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
 convert this using 1
 rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
   abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
   (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]
theorem selberg_bound_muPlus (n:ℕ) (hn:n ∈ divisors s.prodPrimes) :
   |s.selbergMuPlus n| ≤ (3:ℝ) ^ ω n := by
 let f:ℕ → ℕ → ℝ := fun x z:ℕ => if n = x.lcm z then 1 else 0
 dsimp only [selbergMuPlus, lambdaSquared]
 calc
   |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| ≤
       ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then s.selbergWeights d1 * s.selbergWeights d2 else 0| := ?_
   _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
   _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
   _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p:ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
   _ = (3:ℕ) ^ ω n := ?_
   _ = (3:ℝ) ^ ω n := ?_
 · apply abs_sum_le_sum_abs
 · gcongr; apply abs_sum_le_sum_abs
 · gcongr with d1 _ d2
   rw [apply_ite abs, abs_zero, abs_mul]
   simp only [f]
   by_cases h:n = d1.lcm d2
   · rw [if_pos h, if_pos h]
     exact (mul_le_of_le_one_left (abs_nonneg <| s.selbergWeights d2) (s.selberg_bound_weights d1)).trans
       (s.selberg_bound_weights d2)
   rw [if_neg h, if_neg h]
 · rw [← Finset.sum_product']
 · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
 · norm_cast
   simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
 norm_num
theorem selberg_bound_simple_errSum :
   errSum (s := s.toBoundingSieve) s.selbergMuPlus ≤
     ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 dsimp only [errSum]
 gcongr with d hd
 split_ifs with h
 · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
   · apply s.selberg_bound_muPlus d hd
   · norm_num
 · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]
theorem selberg_bound_simple :
   siftedSum (s := s.toBoundingSieve) ≤
     s.totalMass / s.selbergBoundingSum +
       ∑ d ∈ divisors s.prodPrimes, if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
 let μPlus := s.selbergUbSieve
 calc
   siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
     siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
   _ ≤ _ := ?_
 gcongr
 · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
 · apply s.selberg_bound_simple_errSum
end SelbergSieve
end
end

section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
 ArithmeticFunction.omega
open BoundingSieve SelbergSieve
noncomputable section
namespace Sieve
lemma prodDistinctPrimes_squarefree (s:Finset ℕ) (h:∀ p ∈ s, p.Prime) :
   Squarefree (∏ p ∈ s, p) := by
 refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
 intro p hp; by_contra h_dvd
 by_cases hps:p ∈ s
 · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
     at h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
   rw [Finset.mem_erase] at hq
   exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
 · have:p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
   obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
   have heq:p = q := by
     rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
     exact hq.2
   rw [heq] at hps; exact hps hq.1
def CompletelyMultiplicative (f:ArithmeticFunction ℝ):Prop :=
 f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b
namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta:CompletelyMultiplicative ζ := by
 unfold CompletelyMultiplicative
 simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
   mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
   true_and, ← ite_or, or_comm, implies_true]
theorem id:CompletelyMultiplicative ArithmeticFunction.id := by
   constructor <;> simp
theorem pmul (f g:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
 constructor
 · rw [pmul_apply, hf.1, hg.1, mul_one]
 intro a b
 simp_rw [pmul_apply, hf.2, hg.2]; ring
theorem pdiv {f g:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f)
   (hg:CompletelyMultiplicative g) :
   CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
 constructor
 · rw [pdiv_apply, hf.1, hg.1, div_one]
 intro a b
 simp_rw [pdiv_apply, hf.2, hg.2]; ring
theorem isMultiplicative {f:ArithmeticFunction ℝ} (hf:CompletelyMultiplicative f) :
   ArithmeticFunction.IsMultiplicative f :=
 ⟨hf.1, fun _ => hf.2 _ _⟩
theorem apply_pow (f:ArithmeticFunction ℝ) (hf:CompletelyMultiplicative f) (a n:ℕ) :
   f (a^n) = f a ^ n := by
 induction n with
 | zero => simp_rw [pow_zero, hf.1]
 | succ n' ih => simp_rw [pow_succ, hf.2, ih]
end CompletelyMultiplicative
theorem prod_factors_one_div_compMult_ge (M:ℕ) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (hf_nonneg:∀ n, 0 ≤ f n) (d:ℕ) (hd:Squarefree d)
   (hf_size:∀ n, n.Prime → n ∣ d → f n < 1) :
   f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
 calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
   = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
       conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
       rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
         ←Finset.prod_mul_distrib]
       simp_rw[one_div, div_eq_mul_inv]
 _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
   gcongr with p hp
   · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
   rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
   rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
     ← mul_div_mul_left (c := (-1:ℝ)) (f p ^ (M + 1) - f p ^ 1)]
   · gcongr
     · apply hf_nonneg
     · linarith [hf_size p hp.1 hp.2]
     · rw [pow_one]
       have:0 ≤ f p ^ (M + 1) := by
         apply pow_nonneg
         apply hf_nonneg
       linarith only [this]
     · linarith only
   · norm_num
   · apply ne_of_lt <| hf_size p hp.1 hp.2
   · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)
 _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
    simp_rw [hf.apply_pow]
theorem prod_factors_sum_pow_compMult (M:ℕ) (hM:M ≠ 0) (f:ArithmeticFunction ℝ)
   (hf:CompletelyMultiplicative f) (d:ℕ) (hd:Squarefree d) :
   ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
   = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
 rw [Finset.prod_sum]
 let i:(a:_) → (ha:a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
   fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
 have hfact_i:∀ a ha,
     ∀ p , Nat.factorization (i a ha) p = if hp:p ∈ d.primeFactors then a p hp else 0 := by
   intro a ha p
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
       Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
       Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
     · ring
     · intro q _ hq
       rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
       apply Nat.factorization_eq_zero_of_not_dvd
       rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
       · push Not
         exact fun _ => hq
       · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
       · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
     · intro h
       exfalso
       exact h (Finset.mem_attach _ _)
     · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
         (List.mem_toFinset.mp q.2)))
   · rw [dif_neg hp]
     by_cases hpp:p.Prime
     swap
     · apply Nat.factorization_eq_zero_of_not_prime _ hpp
     apply Nat.factorization_eq_zero_of_not_dvd
     intro hp_dvd
     obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
     apply hp
     rw [Nat.mem_primeFactors]
     constructor
     · exact hpp
     refine ⟨?_, hd.ne_zero⟩
     trans q
     · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
     · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq
 have hi_ne_zero:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     i a ha ≠ 0 := by
   intro a ha
   erw [Finset.prod_ne_zero_iff]
   exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
     (List.mem_toFinset.mp p.property)))
 have hi:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
   intro a ha
   rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
     (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
   constructor; constructor
   · rw [Finsupp.le_iff]; intro p _
     rw [hfact_i a ha]
     by_cases hp:p ∈ d.primeFactors
     · rw [dif_pos hp]
       rw [Nat.factorization_pow, Finsupp.smul_apply]
       simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
       trans (M • 1)
       · norm_num
         exact (ha p hp).2
       · gcongr
         rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
         rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
         exact hp.2
     · rw [dif_neg hp]; norm_num
   · apply pow_ne_zero _ hd.ne_zero
   · rw [Finsupp.le_iff]; intro p hp
     rw [Nat.support_factorization] at hp
     rw [hfact_i a ha]
     rw [dif_pos hp]
     trans 1
     · exact hd.natFactorization_le_one p
     simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
     exact (ha p hp).1
 have h:∀ (a:_) (ha:a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
     ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
   intro a ha
   apply symm
   apply hf.isMultiplicative.map_prod
   intro x _ y _ hxy
   simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
   apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
   apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
   have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
   rw [Nat.Prime.coprime_iff_not_dvd hxp]
   rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
     (List.mem_toFinset.mp y.2)]
   exact fun hc => hxy (Subtype.ext hc)
 have i_inj:∀ a ha b hb, i a ha = i b hb → a = b := by
   intro a ha b hb hiab
   apply_fun Nat.factorization at hiab
   ext p hp
   obtain hiabp := DFunLike.ext_iff.mp hiab p
   rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
   exact hiabp
 have i_surj:∀ (b:ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
   intro b hb
   have h:(fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
     rw [Finset.mem_pi]; intro p hp
     rw [Finset.mem_Icc]
     rw [Finset.mem_filter] at hb
     have hb_ne_zero:b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
     have hpp:p.Prime := Nat.prime_of_mem_primeFactors hp
     constructor
     · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
       · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
     · rw [Nat.mem_divisors] at hb
       trans Nat.factorization (d^M) p
       · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
       rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
       have:d.factorization p ≤ 1 := by
         apply hd.natFactorization_le_one
       exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
   use (fun p _ => Nat.factorization b p)
   use h
   apply Nat.eq_of_factorization_eq
   · apply hi_ne_zero _ h
   · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
   intro p
   rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
   rw [Finset.mem_filter, Nat.mem_divisors] at hb
   by_cases hp:p ∈ d.primeFactors
   · rw [dif_pos hp]
   · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
     rw [Nat.mem_primeFactors] at hp
     left
     push Not at hp
     by_cases hpp:p.Prime
     · right; intro h
       apply absurd (hp hpp)
       push Not
       exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
     · left; exact hpp
 exact Finset.sum_bij i hi i_inj i_surj h
theorem prod_primes_dvd_of_dvd (P:ℕ) {s:Finset ℕ} (h:∀ p ∈ s, p ∣ P) (h':∀ p ∈ s, p.Prime) :
   ∏ p ∈ s, p ∣ P := by
 simp_rw [Nat.prime_iff] at h'
 apply Finset.prod_primes_dvd _ h' h
lemma sqrt_le_self (x:ℝ) (hx:1 ≤ x):Real.sqrt x ≤ x := by
 refine Iff.mpr Real.sqrt_le_iff ?_
 constructor
 · linarith
 refine le_self_pow₀ hx ?right.h
 norm_num
lemma Nat.squarefree_dvd_pow (a b N:ℕ) (ha:Squarefree a) (hab:a ∣ b ^ N):a ∣ b := by
 by_cases hN:N=0
 · rw [hN, pow_zero, Nat.dvd_one] at hab
   rw [hab]; simp
 rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
 exact hab
open ArithmeticFunction
theorem selbergBoundingSum_ge_sum_div_coprime (s:SelbergSieve) (q:ℕ)
   (hP:∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → ¬ p ∣ q → p ∣ s.prodPrimes)
   (hnu:CompletelyMultiplicative s.nu) (hnu_nonneg:∀ n, 0 ≤ s.nu n)
   (hnu_lt:∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1) :
   s.selbergBoundingSum ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
     (fun m => m.Coprime q), s.nu m := by
 unfold selbergBoundingSum
 calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then s.toBoundingSieve.selbergTerms l else 0)
    ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
       ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
  _ ≥ ∑ m ∈ (Finset.Icc 1 (Nat.floor <| Real.sqrt s.level)).filter
         (fun m => m.Coprime q), s.nu m := ?_
 · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
   rw [Finset.mem_filter, Nat.mem_divisors] at hl
   have hlsq:Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
   trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
   · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
     · exact hnu
     · exact hlsq
     · rw [ne_eq, Nat.floor_eq_zero, not_lt]
       exact s.one_le_level
   rw [BoundingSieve.selbergTerms_apply l]
   simp_rw [← one_div]
   apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
   · intro p hpp hpl
     apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
   · exact hnu_nonneg
 rw [←Finset.sum_biUnion]
 · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
   intro m hm'
   rw [Finset.mem_filter] at hm'
   obtain ⟨hm, hmq⟩ := hm'
   have hprod_pos:0 < (∏ p ∈ m.primeFactors, p) := by
     apply Finset.prod_pos;
     intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
   have hprod_ne_zero: (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
     apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
   rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
   rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
   · have hm_ne_zero:m ≠ 0 := by
       exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
     use ∏ p ∈ m.primeFactors, p
     constructor; constructor; constructor
     · apply prod_primes_dvd_of_dvd <;> intro p hp
       · refine hP p (Nat.prime_of_mem_primeFactors hp) ?_ ?_
         · trans (m:ℝ)
           · exact_mod_cast Nat.le_of_mem_primeFactors hp
           trans (Real.sqrt s.level)
           · exact hm.2
           apply sqrt_le_self s.level s.one_le_level
         · intro hpq
           have hcop:p.Coprime q := hmq.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
           exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (hcop.eq_one_of_dvd hpq)
       exact Nat.prime_of_mem_primeFactors hp
     · exact prodPrimes_ne_zero
     · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
       · trans (m:ℝ)
         · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
           exact Nat.prod_primeFactors_dvd m
         exact hm.2
       apply le_of_lt; norm_cast
     constructor; constructor
     · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
       · intro p
         have hy_mul_prod_nonneg :
             0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
           apply mul_nonneg
           · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
           · norm_num
         trans (Nat.factorization m) p * 1
         · rw [mul_one]
         rw [Finsupp.smul_apply, smul_eq_mul]
         by_cases hpp:p.Prime
         swap
         · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
         by_cases hpdvd:p ∣ m
         swap
         · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
         apply mul_le_mul
         · trans m
           · apply le_of_lt <| Nat.factorization_lt _ _
             apply hm_ne_zero
           apply Nat.le_floor
           refine le_trans hm.2 ?_
           apply sqrt_le_self _ s.one_le_level
         · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
           apply Finset.dvd_prod_of_mem
           rw [Nat.mem_primeFactors]
           exact ⟨hpp, hpdvd, hm_ne_zero⟩
         · norm_num
         · norm_num
       exact hm_ne_zero
     · exact hprod_ne_zero
     · exact Nat.prod_primeFactors_dvd m
   · apply Real.sqrt_nonneg
 · intro i hi j hj hij t hti htj x hx
   simp only [Finset.bot_eq_empty, Finset.notMem_empty]
   specialize hti hx
   specialize htj hx
   simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
   have h:∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
     intro i j n hiP hix hij
     apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
     exact Trans.trans hix hij
   have hidvdj:i ∣ j := by
     apply h i j hi.1.1 hti.2 htj.1.1
   have hjdvdi:j ∣ i := by
     apply h j i hj.1.1 htj.2 hti.1.1
   exact hij <| Nat.dvd_antisymm hidvdj hjdvdi
theorem rem_sum_le_of_const_of_dvd (s:SelbergSieve) (C:ℝ)
   (hrem:∀ d ∈ s.prodPrimes.divisors, |rem (s := s.toBoundingSieve) d| ≤ C) :
   ∑ d ∈ s.prodPrimes.divisors,
       (if (d:ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
     ≤ C * s.level * (1+Real.log s.level)^3 := by
 rw [←Finset.sum_filter]
 trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
 · gcongr with d hd
   rw [Finset.mem_filter] at hd
   exact hrem d hd.1
 rw [←Finset.sum_mul, mul_comm, mul_assoc]
 gcongr
 · have h1:1 ∈ s.prodPrimes.divisors := Nat.one_mem_divisors.mpr prodPrimes_ne_zero
   linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 h1]
 rw [Finset.sum_filter]
 apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
 apply prodPrimes_squarefree
end Sieve
end
end

section
open Finset Sieve SelbergSieve BoundingSieve
open scoped Nat ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.omega
noncomputable section
namespace Artin.BrunTitchmarsh
theorem sum_inv_coprime_ge (q N:ℕ) :
   ((q.totient:ℝ) / q) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ ≤
     ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
 induction q using Nat.recOnPrimePow generalizing N with
 | zero =>
   simp only [Nat.totient_zero, CharP.cast_eq_zero, zero_div, zero_mul]
   exact sum_nonneg fun _ _ => by positivity
 | one => simp
 | prime_pow_mul a p n hp hpa hn ih =>
   have ha:a ≠ 0 := by rintro rfl; exact hpa (dvd_zero p)
   have hp0:(0:ℝ) < p := by exact_mod_cast hp.pos
   set T := (Icc 1 N).filter (fun m => m.Coprime a) with hT
   have hsplit:∑ m ∈ T, (m:ℝ)⁻¹ =
       ∑ m ∈ (Icc 1 N).filter (fun m => m.Coprime (p ^ n * a)), (m:ℝ)⁻¹ +
         ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ := by
     rw [← sum_filter_not_add_sum_filter T (fun m => p ∣ m), hT, filter_filter]
     congr 2
     ext m
     simp only [mem_filter, Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff hn,
       Nat.coprime_comm (m := p), Nat.Prime.coprime_iff_not_dvd hp]
     tauto
   have hmult:∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
     have hsub:T.filter (fun m => p ∣ m) ⊆ T.image (fun m => p * m) := by
       intro m hm
       simp only [hT, mem_filter, mem_Icc] at hm
       obtain ⟨⟨⟨h1, hN⟩, hcop⟩, k, rfl⟩ := hm
       refine mem_image.mpr ⟨k, ?_, rfl⟩
       simp only [hT, mem_filter, mem_Icc]
       have hk:1 ≤ k := by
         rcases Nat.eq_zero_or_pos k with h | h
         · rw [h, mul_zero] at h1; omega
         · exact h
       refine ⟨⟨hk, ?_⟩, hcop.coprime_dvd_left (dvd_mul_left k p)⟩
       nlinarith [hp.two_le]
     calc ∑ m ∈ T.filter (fun m => p ∣ m), (m:ℝ)⁻¹
         ≤ ∑ m ∈ T.image (fun m => p * m), (m:ℝ)⁻¹ :=
           sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
       _ = ∑ m ∈ T, ((p * m:ℕ):ℝ)⁻¹ := by
           rw [sum_image]
           intro i _ j _ hij
           exact Nat.eq_of_mul_eq_mul_left hp.pos hij
       _ = (p:ℝ)⁻¹ * ∑ m ∈ T, (m:ℝ)⁻¹ := by
           rw [mul_sum]
           refine sum_congr rfl fun m _ => ?_
           push_cast
           rw [mul_inv]
   have htot:((p ^ n * a).totient:ℝ) / ((p ^ n * a:ℕ):ℝ) =
       (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) := by
     have hcop:(p ^ n).Coprime a :=
       Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
     rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp hn]
     have hp1:(((p - 1:ℕ)):ℝ) = p - 1 := by
       rw [Nat.cast_sub hp.one_lt.le]; simp
     have ha0:(a:ℝ) ≠ 0 := by exact_mod_cast ha
     obtain ⟨k, rfl⟩:∃ k, n = k + 1 := ⟨n - 1, by omega⟩
     push_cast
     rw [hp1]
     field_simp
     ring
   have hB := ih N
   have hH:0 ≤ ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
   have hpinv:(p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
   rw [htot]
   calc (1 - (p:ℝ)⁻¹) * ((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹
       = (1 - (p:ℝ)⁻¹) * (((a.totient:ℝ) / a) * ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹) := by ring
     _ ≤ (1 - (p:ℝ)⁻¹) * ∑ m ∈ T, (m:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hB (by linarith)
     _ ≤ _ := by linarith
def sievePrimes (q:ℕ) (z:ℝ):Finset ℕ :=
 (range (⌊z⌋₊ + 1)).filter fun p => p.Prime ∧ ¬ p ∣ q
def sieveProd (q:ℕ) (z:ℝ):ℕ := ∏ p ∈ sievePrimes q z, p
lemma sieveProd_squarefree (q:ℕ) (z:ℝ):Squarefree (sieveProd q z) :=
 prodDistinctPrimes_squarefree _ fun _ hp => (mem_filter.mp hp).2.1
lemma coprime_sieveProd (q:ℕ) (z:ℝ):(sieveProd q z).Coprime q :=
 Nat.Coprime.prod_left fun _ hp =>
   (Nat.Prime.coprime_iff_not_dvd (mem_filter.mp hp).2.1).mpr (mem_filter.mp hp).2.2
lemma dvd_sieveProd {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:(p:ℝ) ≤ z) (hpq:¬ p ∣ q) :
   p ∣ sieveProd q z := by
 apply dvd_prod_of_mem
 simp only [sievePrimes, mem_filter, mem_range]
 refine ⟨Nat.lt_succ_of_le (Nat.le_floor hpz), hp, hpq⟩
lemma coprime_sieveProd_of_lt {q p:ℕ} {z:ℝ} (hp:p.Prime) (hpz:⌊z⌋₊ < p) :
   (sieveProd q z).Coprime p :=
 Nat.Coprime.prod_left fun r hr => by
   simp only [sievePrimes, mem_filter, mem_range] at hr
   exact (Nat.coprime_primes hr.2.1 hp).mpr (by omega)
def apSieve (q:ℕ) (x z:ℝ) (hz:1 ≤ z):SelbergSieve where
 support := (range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])
 prodPrimes := sieveProd q z
 prodPrimes_squarefree := sieveProd_squarefree q z
 weights := fun _ => 1
 weights_nonneg := fun _ => zero_le_one
 totalMass := x / q
 nu := (ζ:ArithmeticFunction ℝ).pdiv .id
 nu_mult := by arith_mult
 nu_pos_of_prime := fun p hp _ => by
   simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
 nu_lt_one_of_prime := fun p hp _ => by
   simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
     ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
     ArithmeticFunction.id_apply, one_div]
   apply inv_lt_one_of_one_lt₀
   exact_mod_cast hp.one_lt
 level := z
 one_le_level := hz
lemma apSieve_nu_apply {d:ℕ} (hd:d ≠ 0) :
   ((ζ:ArithmeticFunction ℝ).pdiv .id) d = (d:ℝ)⁻¹ := by
 simp [hd]
lemma card_filter_modEq_one_dvd (q d M:ℕ) (hq:0 < q) (hd:0 < d) (hcop:q.Coprime d) :
   ∃ e:ℕ, e ≤ 1 ∧
     ((range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n)).card = M / (q * d) + e := by
 have hcrt := (Nat.chineseRemainder hcop 1 0).prop
 set c := (Nat.chineseRemainder hcop 1 0:ℕ)
 have hset:(range M).filter (fun n => n ≡ 1 [MOD q] ∧ d ∣ n) =
     (range M).filter (· ≡ c [MOD q * d]) := by
   ext n
   simp only [mem_filter]
   constructor
   · rintro ⟨h1, h2, h3⟩
     exact ⟨h1, Nat.chineseRemainder_modEq_unique hcop h2 (Nat.modEq_zero_iff_dvd.mpr h3)⟩
   · rintro ⟨h1, h2⟩
     exact ⟨h1, (h2.of_mul_right d).trans hcrt.1,
       Nat.modEq_zero_iff_dvd.mp ((h2.of_mul_left q).trans hcrt.2)⟩
 rw [hset, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ (Nat.mul_pos hq hd)]
 exact ⟨_, by split_ifs <;> simp, rfl⟩
lemma abs_rem_apSieve_le (q:ℕ) (hq:0 < q) (x z:ℝ) (hx:0 ≤ x) (hz:1 ≤ z) {d:ℕ}
   (hd:d ∈ (sieveProd q z).divisors) :
   |rem (s := (apSieve q x z hz).toBoundingSieve) d| ≤ 2 := by
 have hd0:d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
 have hcop:q.Coprime d :=
   ((coprime_sieveProd q z).coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).symm
 obtain ⟨e, he, hcard⟩ := card_filter_modEq_one_dvd q d (⌊x⌋₊ + 1) hq (Nat.pos_of_ne_zero hd0) hcop
 have hmult:multSum (s := (apSieve q x z hz).toBoundingSieve) d =
     (((⌊x⌋₊ + 1) / (q * d) + e:ℕ):ℝ) := by
   rw [← hcard]
   simp only [multSum, apSieve, sum_filter, ← sum_boole]
   refine sum_congr rfl fun n _ => ?_
   by_cases h1:n ≡ 1 [MOD q] <;> by_cases h2:d ∣ n <;> simp [h1, h2]
 rw [rem, hmult]
 simp only [apSieve, apSieve_nu_apply hd0]
 set M := ⌊x⌋₊ + 1
 set r := M / (q * d)
 set D:ℝ := (q:ℝ) * d
 have hD1:(1:ℝ) ≤ D := by
   have:1 ≤ q * d := Nat.mul_pos hq (Nat.pos_of_ne_zero hd0)
   simp only [D]; exact_mod_cast this
 have hD:(0:ℝ) < D := by linarith
 have hdiv := Nat.div_add_mod M (q * d)
 have hmod := Nat.mod_lt M (Nat.mul_pos hq (Nat.pos_of_ne_zero hd0))
 have hMR:(M:ℝ) = D * r + ((M % (q * d):ℕ):ℝ) := by
   simp only [D, r]; exact_mod_cast hdiv.symm
 have hmodR:((M % (q * d):ℕ):ℝ) < D := by simp only [D]; exact_mod_cast hmod
 have hmod0:(0:ℝ) ≤ ((M % (q * d):ℕ):ℝ) := Nat.cast_nonneg _
 have hxM:x < M := by simp only [M]; push_cast; exact Nat.lt_floor_add_one x
 have hMx:(M:ℝ) ≤ x + 1 := by simp only [M]; push_cast; linarith [Nat.floor_le hx]
 have heq:(d:ℝ)⁻¹ * (x / q) = x / D := by
   simp only [D]; field_simp
 rw [heq]
 have hlo:(r:ℝ) - 1 ≤ x / D := by
   rw [le_div_iff₀ hD]; nlinarith
 have hhi:x / D ≤ r + 1 := by
   rw [div_le_iff₀ hD]; nlinarith
 have he':(e:ℝ) ≤ 1 := by exact_mod_cast he
 have he0:(0:ℝ) ≤ e := Nat.cast_nonneg e
 push_cast
 rw [abs_le]
 constructor <;> linarith
def primeCountAP (q:ℕ) (x:ℝ):ℕ :=
 ((range (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]).card
lemma one_add_log_pow_four_le {t:ℝ} (ht:1 ≤ t) :
   (1 + Real.log t) ^ 4 ≤ 6561 * Real.sqrt t := by
 have ht0:0 ≤ t := by linarith
 have h8:Real.log t ≤ t ^ (1 / 8:ℝ) / (1 / 8) := Real.log_le_rpow_div ht0 (by norm_num)
 have h1:1 ≤ t ^ (1 / 8:ℝ) := Real.one_le_rpow ht (by norm_num)
 have hlog:0 ≤ Real.log t := Real.log_nonneg ht
 have h9:1 + Real.log t ≤ 9 * t ^ (1 / 8:ℝ) := by linarith
 have hpow:(t ^ (1 / 8:ℝ)) ^ 4 = Real.sqrt t := by
   rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
   norm_num
 calc (1 + Real.log t) ^ 4 ≤ (9 * t ^ (1 / 8:ℝ)) ^ 4 := by
       gcongr
   _ = 6561 * Real.sqrt t := by rw [mul_pow, hpow]; norm_num
theorem primeCountAP_le (q:ℕ) (hq:1 ≤ q) (x:ℝ) (hqx:(q:ℝ) < x) :
   (primeCountAP q x:ℝ) ≤ 20000 * x / (q.totient * Real.log (x / q)) := by
 classical
 have hq0:(0:ℝ) < q := by exact_mod_cast hq
 have hx0:0 < x := by linarith
 set t := x / q with ht_def
 have ht1:1 < t := by rw [ht_def, lt_div_iff₀ hq0]; linarith
 have hlogt:0 < Real.log t := Real.log_pos ht1
 set z := Real.sqrt t with hz_def
 have hz1:1 ≤ z := by rw [hz_def, Real.one_le_sqrt]; linarith
 have hlogz:Real.log z = Real.log t / 2 := by
   rw [hz_def, Real.log_sqrt (by linarith)]
 have hphi:(0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
 have hphiq:(q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
 set s := apSieve q x z hz1 with hs
 have h1:(primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := by
   have hsift:siftedSum (s := s.toBoundingSieve) =
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card := by
     simp only [siftedSum, hs, apSieve]
     rw [← sum_boole, sum_filter]
   have hsub:(range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q]) ⊆
       (((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊ := by
     intro p hp
     simp only [mem_filter] at hp
     obtain ⟨hpx, hp, hp1⟩ := hp
     rw [mem_union]
     by_cases hpz:p ≤ ⌊z⌋₊
     · right; exact mem_Icc.mpr ⟨hp.one_lt.le, hpz⟩
     · left
       simp only [mem_filter]
       exact ⟨⟨hpx, hp1⟩, coprime_sieveProd_of_lt hp (by omega)⟩
   rw [hsift, primeCountAP]
   calc (((range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card:ℝ)
       ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)) ∪ Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_le_card hsub
     _ ≤ ((((range (⌊x⌋₊ + 1)).filter (· ≡ 1 [MOD q])).filter
         (fun n => (sieveProd q z).Coprime n)).card:ℝ) + (Icc 1 ⌊z⌋₊).card := by
         exact_mod_cast card_union_le _ _
     _ ≤ _ := by
         gcongr
         rw [Nat.card_Icc, Nat.add_sub_cancel]
         exact Nat.floor_le (by linarith)
 have h2 := SelbergSieve.selberg_bound_simple s
 have h3:∑ d ∈ Nat.divisors (s.prodPrimes), (if (d:ℝ) ≤ s.level then
     (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0) ≤ 2 * z * (1 + Real.log z) ^ 3 :=
   rem_sum_le_of_const_of_dvd s 2 fun d hd => abs_rem_apSieve_le q hq x z hx0.le hz1 hd
 have hnu_eq:s.nu = (ζ:ArithmeticFunction ℝ).pdiv .id := rfl
 have h4:((q.totient:ℝ) / q) * (Real.log t / 4) ≤ s.selbergBoundingSum := by
   have hS := selbergBoundingSum_ge_sum_div_coprime s q
     (fun p hp hpz hpq => dvd_sieveProd hp hpz hpq)
     (by rw [hnu_eq]; exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id)
     (fun n => by
       rw [hnu_eq]
       by_cases h:n = 0 <;> simp [h])
     (fun p hp _ => s.nu_lt_one_of_prime p hp (by assumption))
   have hlev:s.level = z := rfl
   rw [hlev] at hS
   have hsqz:1 ≤ Real.sqrt z := by rw [Real.one_le_sqrt]; exact hz1
   have hsum:∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => m.Coprime q), s.nu m =
       ∑ m ∈ (Icc 1 ⌊Real.sqrt z⌋₊).filter (fun m => m.Coprime q), (m:ℝ)⁻¹ := by
     refine sum_congr rfl fun m hm => ?_
     have:m ≠ 0 := by
       simp only [mem_filter, mem_Icc] at hm; omega
     rw [hnu_eq, apSieve_nu_apply this]
   have hlog := Aux.log_le_sum_inv (Real.sqrt z) hsqz
   have hlogsq:Real.log (Real.sqrt z) = Real.log t / 4 := by
     rw [Real.log_sqrt (by linarith), hlogz]; ring
   have hcop := sum_inv_coprime_ge q ⌊Real.sqrt z⌋₊
   have hfrac:0 ≤ (q.totient:ℝ) / q := by positivity
   calc ((q.totient:ℝ) / q) * (Real.log t / 4)
       = ((q.totient:ℝ) / q) * Real.log (Real.sqrt z) := by rw [hlogsq]
     _ ≤ ((q.totient:ℝ) / q) * ∑ d ∈ Icc 1 ⌊Real.sqrt z⌋₊, (d:ℝ)⁻¹ :=
         mul_le_mul_of_nonneg_left hlog hfrac
     _ ≤ _ := hcop
     _ = _ := hsum.symm
     _ ≤ _ := hS
 have hX:s.totalMass = x / q := rfl
 have h5:s.totalMass / s.selbergBoundingSum ≤ 4 * x / (q.totient * Real.log t) := by
   rw [hX]
   have hpos:0 < ((q.totient:ℝ) / q) * (Real.log t / 4) := by positivity
   calc x / q / s.selbergBoundingSum ≤ x / q / (((q.totient:ℝ) / q) * (Real.log t / 4)) :=
         div_le_div_of_nonneg_left (by positivity) hpos h4
     _ = 4 * x / (q.totient * Real.log t) := by
         field_simp
 have h6:2 * z * (1 + Real.log z) ^ 3 + z ≤ 19683 * x / (q.totient * Real.log t) := by
   have hlz:Real.log z ≤ Real.log t := by rw [hlogz]; linarith
   have hlz0:0 ≤ Real.log z := Real.log_nonneg hz1
   have hA:1 ≤ (1 + Real.log z) ^ 3 := one_le_pow₀ (by linarith)
   have hz0:0 ≤ z := by linarith
   have hstep:2 * z * (1 + Real.log z) ^ 3 + z ≤ 3 * z * (1 + Real.log t) ^ 3 := by
     have:(1 + Real.log z) ^ 3 ≤ (1 + Real.log t) ^ 3 := by gcongr
     nlinarith
   have hzz:z * z = t := Real.mul_self_sqrt (by linarith)
   have hkey:3 * z * (1 + Real.log t) ^ 3 * Real.log t ≤ 19683 * t := by
     have h4' := one_add_log_pow_four_le ht1.le
     have hB:(1 + Real.log t) ^ 3 * Real.log t ≤ (1 + Real.log t) ^ 4 := by
       rw [pow_succ]
       have:0 ≤ (1 + Real.log t) ^ 3 := by positivity
       nlinarith
     calc 3 * z * (1 + Real.log t) ^ 3 * Real.log t
         = 3 * z * ((1 + Real.log t) ^ 3 * Real.log t) := by ring
       _ ≤ 3 * z * (6561 * z) :=
           mul_le_mul_of_nonneg_left (hB.trans h4') (by positivity)
       _ = 19683 * t := by rw [← hzz]; ring
   have htx:19683 * t / Real.log t ≤ 19683 * x / (q.totient * Real.log t) := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     have hxq:x / q * q.totient ≤ x := by
       rw [div_mul_eq_mul_div, div_le_iff₀ hq0]; nlinarith
     have h19:0 ≤ 19683 * Real.log t := by positivity
     rw [ht_def] at h19 ⊢
     nlinarith [mul_le_mul_of_nonneg_right hxq h19]
   calc 2 * z * (1 + Real.log z) ^ 3 + z ≤ 3 * z * (1 + Real.log t) ^ 3 := hstep
     _ ≤ 19683 * t / Real.log t := by rw [le_div_iff₀ hlogt]; exact hkey
     _ ≤ _ := htx
 calc (primeCountAP q x:ℝ) ≤ siftedSum (s := s.toBoundingSieve) + z := h1
   _ ≤ s.totalMass / s.selbergBoundingSum + 2 * z * (1 + Real.log z) ^ 3 + z := by
       have:s.level = z := rfl
       simp only [this] at h2 h3
       linarith
   _ ≤ 4 * x / (q.totient * Real.log t) + 19683 * x / (q.totient * Real.log t) := by
       linarith
   _ ≤ 20000 * x / (q.totient * Real.log t) := by
       rw [← add_div]
       gcongr
       linarith
end Artin.BrunTitchmarsh
end
end

/- Dyadic prime estimates adapted from Open Math Agents, Artin parts.i.R1, under Apache-2.0. -/
noncomputable section
namespace OMA.HooleyTail
open Finset Filter Real
open scoped Classical Topology
lemma sum_inv_primes_dyadic_le {B:ℝ} (hB:2 ≤ B) :
   ∑ q ∈ (Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime, (q:ℝ)⁻¹ ≤ 2 * Real.log 4 / Real.log B := by
 have hB0:0 < B := by linarith
 have hlogB:0 < Real.log B := Real.log_pos (by linarith)
 set Q := (Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime with hQ
 have hgt:∀ q ∈ Q, B < q := fun q hq => by
   simp only [hQ, mem_filter, mem_Ioc] at hq
   exact (Nat.floor_lt hB0.le).mp hq.1.1
 
 have hcard:(Q.card:ℝ) * Real.log B ≤ 2 * B * Real.log 4 := by
   have hθ:∑ q ∈ Q, Real.log q ≤ Chebyshev.theta (2 * B) := by
     rw [Chebyshev.theta]
     apply sum_le_sum_of_subset_of_nonneg
     · intro q hq
       simp only [hQ, mem_filter, mem_Ioc] at hq ⊢
       exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
     · intro q _ _
       exact Real.log_natCast_nonneg q
   have hle:(Q.card:ℝ) * Real.log B ≤ ∑ q ∈ Q, Real.log q := by
     rw [← nsmul_eq_mul, ← sum_const]
     exact sum_le_sum fun q hq => Real.log_le_log hB0 (hgt q hq).le
   have := Chebyshev.theta_le_log4_mul_x (x := 2 * B) (by linarith)
   linarith
 calc ∑ q ∈ Q, (q:ℝ)⁻¹ ≤ ∑ _q ∈ Q, B⁻¹ :=
       sum_le_sum fun q hq => inv_anti₀ hB0 (hgt q hq).le
   _ = Q.card * B⁻¹ := by rw [sum_const, nsmul_eq_mul]
   _ ≤ 2 * Real.log 4 / Real.log B := by
       rw [le_div_iff₀ hlogB]
       calc (Q.card:ℝ) * B⁻¹ * Real.log B = (Q.card * Real.log B) * B⁻¹ := by ring
         _ ≤ (2 * B * Real.log 4) * B⁻¹ := by gcongr
         _ = 2 * Real.log 4 := by field_simp

lemma sum_inv_primes_le {A:ℝ} (hA:2 ≤ A) (J:ℕ) :
   ∑ q ∈ (Ioc ⌊A⌋₊ ⌊A * 2 ^ J⌋₊).filter Nat.Prime, (q:ℝ)⁻¹ ≤
     J * (2 * Real.log 4 / Real.log A) := by
 have hlogA:0 < Real.log A := Real.log_pos (by linarith)
 induction J with
 | zero => simp
 | succ J ih =>
   have hAJ:A ≤ A * 2 ^ J := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
   have hmono1:⌊A⌋₊ ≤ ⌊A * 2 ^ J⌋₊ := Nat.floor_mono hAJ
   have hmono2:⌊A * 2 ^ J⌋₊ ≤ ⌊A * 2 ^ (J + 1)⌋₊ := Nat.floor_mono (by
     rw [pow_succ]; nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) J])
   rw [sum_filter, ← sum_Ioc_consecutive _ hmono1 hmono2, ← sum_filter, ← sum_filter]
   have hblock := sum_inv_primes_dyadic_le (B := A * 2 ^ J) (by linarith)
   have h2:2 * (A * 2 ^ J) = A * 2 ^ (J + 1) := by ring
   rw [h2] at hblock
   have hlog:2 * Real.log 4 / Real.log (A * 2 ^ J) ≤ 2 * Real.log 4 / Real.log A := by
     have h4:0 ≤ 2 * Real.log 4 := by positivity
     exact div_le_div_of_nonneg_left h4 hlogA (Real.log_le_log (by linarith) hAJ)
   push_cast
   linarith

def lowerCut (x:ℝ) := √x / (log x)^5
def upperCut (x:ℝ) := √x * (log x)^2
def midQs (x:ℝ) := (Ioc ⌊lowerCut x⌋₊ ⌊upperCut x⌋₊).filter Nat.Prime

theorem middle_estimate {x:ℕ} (hx:4096 ≤ log x)
   (bt:∀ q:ℕ, 1 ≤ q → (q:ℝ) < x → (Artin.BrunTitchmarsh.primeCountAP q x:ℝ) ≤
     20000*x/(q.totient*log ((x:ℝ)/q))) :
   ∑ q ∈ midQs x, (Artin.BrunTitchmarsh.primeCountAP q x:ℝ) ≤
     61440000*(x:ℝ)*log (log x)/(log x)^2 := by
 let L := log (x:ℝ)
 let l := log L
 have hL:4096 ≤ L := hx
 have hLp:0 < L := by linarith
 have hx0:0 < (x:ℝ) := by
   rcases Nat.eq_zero_or_pos x with rfl|h
   · norm_num at hx
   · exact_mod_cast h
 have hl1:1 ≤ l := by
   change 1 ≤ log L
   rw [← log_exp 1]
   apply log_le_log (exp_pos _)
   linarith [exp_one_lt_d9]
 have hsmall:l ≤ L/32 := by
   have he := log_le_rpow_div hLp.le (by norm_num:(0:ℝ)<1/2)
   rw [← sqrt_eq_rpow] at he
   have hs:64 ≤ √L := (le_sqrt (by norm_num) hLp.le).mpr (by linarith)
   dsimp [l]; nlinarith [Real.sq_sqrt hLp.le]
 have hlow:L/4 ≤ log (lowerCut x) := by
   rw [lowerCut,log_div (sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',log_sqrt hx0.le,log_pow]
   change L/4 ≤ L/2-5*l
   linarith
 have hA:2 ≤ lowerCut x := by
   have hp:0 < lowerCut x := div_pos (sqrt_pos.mpr hx0) (pow_pos hLp _)
   apply (log_le_log_iff (by norm_num) hp).mp
   linarith [log_two_lt_d9]
 let J := ⌈7*l/log 2⌉₊
 have hlog2 := log_two_gt_d9
 have hJ1:7*l/log 2 ≤ (J:ℝ) := Nat.le_ceil _
 have hc:(upperCut x) ≤ lowerCut x * 2 ^ J := by
   have hpow:L^7 ≤ (2:ℝ)^J := by
     rw [← Real.rpow_natCast L,Real.rpow_def_of_pos hLp, ← Real.rpow_natCast 2,Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
     rw [div_le_iff₀ (by linarith)] at hJ1
     change l * 7 ≤ log 2 * J
     linarith
   change √(x:ℝ)*L^2 ≤ √(x:ℝ)/L^5*2^J
   rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hLp 5)]
   calc
     _ = √(x:ℝ)*L^7 := by ring
     _ ≤ _ := mul_le_mul_of_nonneg_left hpow (sqrt_nonneg _)
 have hJ:(J:ℝ) ≤ 16*l := by
   have h := Nat.ceil_lt_add_one (show 0 ≤ 7*l/log 2 by positivity)
   have h':7*l/log 2 ≤ 15*l := by rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg (by linarith:0 ≤ l) (sub_nonneg.mpr (le_of_lt hlog2))]
   change (⌈7*l/log 2⌉₊:ℝ) ≤ _
   linarith
 have hsum:∑ q ∈ midQs x, (q:ℝ)⁻¹ ≤ 384*l/L := by
   apply le_trans (b := ∑ q ∈ (Ioc ⌊lowerCut x⌋₊ ⌊lowerCut x*2^J⌋₊).filter Nat.Prime, (q:ℝ)⁻¹)
   · apply sum_le_sum_of_subset_of_nonneg
     · intro q hq
       simp only [midQs,mem_filter,mem_Ioc] at hq ⊢
       exact ⟨⟨hq.1.1,hq.1.2.trans (Nat.floor_mono hc)⟩,hq.2⟩
     · intros; positivity
   apply (sum_inv_primes_le hA J).trans
   calc
     _ ≤ (16*l)*(2*3/(L/4)) := by
       have h4 := Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)
       have:0 < log (lowerCut x) := by linarith
       have:0 < log 4 := by positivity
       gcongr; first | positivity | linarith
     _ = _ := by ring
 have hpoint (q:ℕ) (hq:q ∈ midQs x):(Artin.BrunTitchmarsh.primeCountAP q x:ℝ) ≤ 160000*(x:ℝ)/L*(q:ℝ)⁻¹ := by
   obtain ⟨hqI,hqp⟩ := mem_filter.mp hq
   have hqp0:0 < (q:ℝ) := by exact_mod_cast hqp.pos
   have hqu:(q:ℝ) ≤ upperCut x := (Nat.le_floor_iff (by dsimp [upperCut]; positivity)).mp (mem_Ioc.mp hqI).2
   have hrel := log_le_log hqp0 hqu
   rw [upperCut, log_mul (sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',log_pow,log_sqrt hx0.le] at hrel
   have hrat:L/4 ≤ log ((x:ℝ)/q) := by
     rw [log_div hx0.ne' hqp0.ne']
     change log (q:ℝ) ≤ L/2 + 2*l at hrel
     change L/4 ≤ L-log (q:ℝ)
     linarith
   have hqx:(q:ℝ)<x := (one_lt_div hqp0).mp ((log_pos_iff (by positivity)).mp (by linarith:0 < log ((x:ℝ)/q)))
   have hφ:(q:ℝ)/2 ≤ q.totient := by
     rw [Nat.totient_prime hqp,Nat.cast_sub hqp.one_lt.le,Nat.cast_one]
     have h:(2:ℝ) ≤ q := by exact_mod_cast hqp.two_le
     linarith
   apply (bt q hqp.one_lt.le hqx).trans
   calc
     _ ≤ 20000*(x:ℝ)/((q/2:ℝ)*(L/4)) := by gcongr
     _ = _ := by field_simp; ring
 apply (sum_le_sum hpoint).trans
 rw [← mul_sum]
 apply (mul_le_mul_of_nonneg_left hsum (by positivity:0 ≤ 160000*(x:ℝ)/L)).trans
 change _ ≤ 61440000*(x:ℝ)*l/L^2
 apply le_of_eq; ring

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Filter Finset Real
open scoped Classical Topology

def smallQs (x:ℕ) (P:Finset Nat.Primes) :=
 (Nat.primesLE ⌊lowerCut x⌋₊).filter fun q => q ∉ P.image Subtype.val

def wMain (q:ℕ) := 1 / ((q:ℝ)*(q-1))

private theorem summable_wMain:Summable wMain := by
 apply Summable.of_norm_bounded_eventually ((Real.summable_nat_pow_inv.mpr (by decide:1 < 2)).mul_left 2)
 rw [Nat.cofinite_eq_atTop]
 filter_upwards [eventually_ge_atTop 2] with q hq
 have h:2 ≤ (q:ℝ) := by exact_mod_cast hq
 have hpos:0 < (q:ℝ)-1 := by linarith
 rw [wMain,Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
 nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith:0 ≤ (q:ℝ))]

theorem small_range_sum {a:ℤ} (ha0:a ≠ 0) {m:ℕ}
   (hn:∀ q:ℕ, q.Prime → q ∉ m.primeFactors → ∀ n:ℤ, a ≠ n^q)
   (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) (η:ℝ) (hη:0 < η) :
   ∀ᶠ P:Finset Nat.Primes in atTop, ∀ᶠ x:ℕ in atTop,
   (∑ q ∈ smallQs x P, ((witnessPrimes a q x).card:ℝ)) * log x < η*x := by
 obtain ⟨C,hC,hbound⟩ := witnessPrimes_bound a ha0 herh
 obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp summable_wMain (η/12) (by positivity)
 filter_upwards [eventually_ge_atTop (T.subtype Nat.Prime),
   eventually_ge_atTop (m.primeFactors.subtype Nat.Prime)] with P hP hPm
 have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
 have hlim:Tendsto (fun x:ℕ => C / (log x)^2) atTop (𝓝 0) :=
   tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide:2 ≠ 0)).comp ht)
 filter_upwards [ht.eventually_ge_atTop 4, eventually_ge_atTop a.natAbs,
   eventually_ge_atTop 2,hlim.eventually_lt_const (show 0 < η/2 by positivity)] with x hx ha hx2 herr
 change 4 ≤ log (x:ℝ) at hx
 let Q := smallQs x P
 have hx':1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
 have hL:0 < log x := by linarith
 have hcut:0 ≤ lowerCut x := by dsimp [lowerCut]; positivity
 have hcut':lowerCut x ≤ x := by
   apply (div_le_self (sqrt_nonneg _) (one_le_pow₀ (by linarith:1 ≤ log x))).trans (sqrt_le_self_iff.mpr (Or.inr hx'))
 have hQ (q:ℕ) (hq:q ∈ Q):q.Prime ∧ q ≤ x := by
   have h := Nat.mem_primesLE.mp (mem_filter.mp hq).1
   exact ⟨h.2,by exact_mod_cast ((Nat.le_floor_iff hcut).mp h.1).trans hcut'⟩
 have hdis:Disjoint Q T := by
   apply Finset.disjoint_left.mpr
   intro q hq ht'
   let r:Nat.Primes := ⟨q,(hQ q hq).1⟩
   have hr:r ∈ T.subtype Nat.Prime := mem_subtype.mpr ht'
   exact (mem_filter.mp hq).2 (mem_image.mpr ⟨r,hP hr,rfl⟩)
 have hm := (le_abs_self _).trans_lt (hT Q hdis)
 have hc:(Q.card:ℝ) ≤ lowerCut x := by
   have hsub:Q ⊆ Icc 1 ⌊lowerCut x⌋₊ := fun q hq => by
     have h := Nat.mem_primesLE.mp (mem_filter.mp hq).1
     exact mem_Icc.mpr ⟨h.2.pos,h.1⟩
   have hcard := card_le_card hsub
   simp only [Nat.card_Icc] at hcard
   have hcard:Q.card ≤ ⌊lowerCut x⌋₊ := by omega
   exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hcut)
 have hs (q:ℕ) (hq:q ∈ Q):((witnessPrimes a q x).card:ℝ)*log x ≤
     (16/3:ℝ)*x*wMain q + C*√(x:ℝ)*(log x)^3 := by
   have hp := (hQ q hq).1
   have hex:q ∉ m.primeFactors := fun h => (mem_filter.mp hq).2
     (mem_image.mpr ⟨⟨q,hp⟩,hPm (mem_subtype.mpr h),rfl⟩)
   simpa [wMain,div_eq_mul_inv] using hbound x q hx ha hp (hQ q hq).2 (hn q hp hex)
 rw [sum_mul]
 apply (sum_le_sum hs).trans_lt
 rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
 have hmul := mul_le_mul_of_nonneg_right hc (show 0 ≤ C*√(x:ℝ)*(log x)^3 by positivity)
 have heq:lowerCut x * (C*√(x:ℝ)*(log x)^3) = (C/(log x)^2)*x := by
   rw [lowerCut]; field_simp; nlinarith only [Real.sq_sqrt (by positivity:0 ≤ (x:ℝ))]
 rw [heq] at hmul
 have he := mul_lt_mul_of_pos_right herr (by linarith:0 < (x:ℝ))
 have he' := mul_lt_mul_of_pos_left hm (show 0 < (16/3:ℝ)*x by positivity)
 nlinarith only [he,he',hmul,mul_pos hη (by linarith:0 < (x:ℝ))]

end OMA.HooleyTail
end
noncomputable section
namespace OMA.HooleyTail
open Real Filter Finset
open scoped Classical Topology

private def badSet (a:ℤ) (P:Finset Nat.Primes) := {p:ℕ | p.Prime ∧ (a:ZMod p) ≠ 0 ∧
   ∃ q:Nat.Primes, q ∉ P ∧ q.val ∣ p-1 ∧ (a:ZMod p)^((p-1)/q.val) = 1}

private def badPrimes (a:ℤ) (P:Finset Nat.Primes) (x:ℕ) :=
   x.primesLE.filter fun p => p ∈ badSet a P

private theorem badPrimes_card (a:ℤ) (P:Finset Nat.Primes) (x:ℕ) :
   ((badPrimes a P x).card:ℝ) ≤ √(x:ℝ) + ∑ q ∈ smallQs x P, ((witnessPrimes a q x).card:ℝ) +
     ∑ q ∈ midQs x, (Artin.BrunTitchmarsh.primeCountAP q x:ℝ) + (largeRange a x).card := by
 let S := Icc 1 ⌊√(x:ℝ)⌋₊
 let A := (smallQs x P).biUnion fun q => witnessPrimes a q x
 let ap (q:ℕ) := (range (x+1)).filter fun p => p.Prime ∧ p ≡ 1 [MOD q]
 let B := (midQs x).biUnion ap
 have hsub:badPrimes a P x ⊆ S ∪ A ∪ B ∪ largeRange a x := by
   intro p hp
   obtain ⟨hpx,hp',ha,q,hq,hd,hw⟩ := mem_filter.mp hp
   simp only [mem_union]
   by_cases hs:(p:ℝ) ≤ √(x:ℝ)
   · exact Or.inl (Or.inl (Or.inl (mem_Icc.mpr ⟨hp'.pos,Nat.le_floor hs⟩)))
   by_cases hl:(q.val:ℝ) ≤ lowerCut x
   · apply Or.inl (Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val,?_,?_⟩)))
     · apply mem_filter.mpr
       refine ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hl,q.property⟩,?_⟩
       rintro he
       obtain ⟨r,hr,hrq⟩ := mem_image.mp he
       exact hq ((Subtype.ext hrq:r=q) ▸ hr)
     · exact mem_filter.mpr ⟨hpx,lt_of_not_ge hs,ha,hd,hw⟩
   by_cases hu:(q.val:ℝ) ≤ upperCut x
   · apply Or.inl (Or.inr (mem_biUnion.mpr ⟨q.val,?_,?_⟩))
     · apply mem_filter.mpr
       refine ⟨mem_Ioc.mpr ⟨?_,Nat.le_floor hu⟩,q.property⟩
       exact (Nat.floor_lt (by dsimp [lowerCut]; positivity)).mpr (lt_of_not_ge hl)
     · exact mem_filter.mpr ⟨mem_range.mpr (by have := (Nat.mem_primesLE.mp hpx).1; omega),
         hp',((Nat.modEq_iff_dvd' hp'.one_lt.le).mpr hd).symm⟩
   · exact Or.inr (mem_filter.mpr ⟨hpx,q,lt_of_not_ge hu,hd,hw⟩)
 have hU := card_le_card hsub
 have hA:A.card ≤ ∑ q ∈ smallQs x P, (witnessPrimes a q x).card := card_biUnion_le
 have hB:B.card ≤ ∑ q ∈ midQs x, (ap q).card := card_biUnion_le
 have hS:S.card = ⌊√(x:ℝ)⌋₊ := by simp [S]
 have he:(badPrimes a P x).card ≤ ⌊√(x:ℝ)⌋₊ + ∑ q ∈ smallQs x P, (witnessPrimes a q x).card +
     ∑ q ∈ midQs x, (ap q).card + (largeRange a x).card := by
   have := card_union_le (S ∪ A ∪ B) (largeRange a x)
   have := card_union_le (S ∪ A) B
   have := card_union_le S A
   omega
 have hep (q:ℕ):(ap q).card = Artin.BrunTitchmarsh.primeCountAP q x := by
   simp [ap,Artin.BrunTitchmarsh.primeCountAP]
 simp_rw [hep] at he
 apply (Nat.cast_le (α := ℝ).mpr he).trans
 push_cast
 gcongr
 exact Nat.floor_le (sqrt_nonneg _)

theorem tail_relative (a:ℤ) (ha:1 < a.natAbs) {m:ℕ}
   (hn:∀ q:ℕ, q.Prime → q ∉ m.primeFactors → ∀ n:ℤ, a ≠ n^q)
   (herh:ArtinPrimitiveRootsConjecture.HooleyHypothesis a) (ε:ℝ) (hε:0 < ε) :
   ∀ᶠ P:Finset Nat.Primes in atTop, ∀ᶠ x:ℕ in atTop,
     ((badPrimes a P x).card:ℝ) / x.primeCounting < ε := by
 have ha0:a ≠ 0 := by rintro rfl; simp at ha
 let c := log 2 / 2
 have hc:0 < c := by dsimp [c]; positivity
 let η := ε*c/5
 have hη:0 < η := by dsimp [η]; positivity
 filter_upwards [small_range_sum ha0 hn herh η hη] with P hP
 have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
 have hL := Real.tendsto_log_atTop.comp hNat
 have hm := hL.eventually (Real.isLittleO_log_id_atTop.bound (show 0 < η/61440000 by positivity))
 have hs := hNat.eventually ((isLittleO_log_rpow_atTop (by norm_num:0 < (1/2:ℝ))).bound hη)
 filter_upwards [hP,prime_counting_lower,largeRange_relative a ha (ε/4) (by positivity),
   hm,hs,hL.eventually_ge_atTop 4096,eventually_ge_atTop 2] with x hsmall hcount hlarge hmid hsqrt hx hx2
 change 4096 ≤ log x at hx
 have hx0:0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
 have hl:0 < log x := by linarith
 have hπ:0 < (x.primeCounting:ℝ) := by
   change (x:ℝ)*c ≤ (x.primeCounting:ℝ)*log x at hcount
   by_contra! h
   exact (mul_pos hx0 hc).not_ge (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h hl.le))
 rw [div_lt_iff₀ hπ] at hlarge ⊢
 change ‖log (log x)‖ ≤ η/61440000 * ‖log (x:ℝ)‖ at hmid
 rw [Real.norm_of_nonneg hl.le] at hmid
 have hmid' := (le_abs_self _).trans hmid
 change ‖log x‖ ≤ η*‖(x:ℝ)^(1/2:ℝ)‖ at hsqrt
 rw [← sqrt_eq_rpow,Real.norm_of_nonneg (sqrt_nonneg _),Real.norm_of_nonneg hl.le] at hsqrt
 have hs' := mul_le_mul_of_nonneg_left hsqrt (sqrt_nonneg (x:ℝ))
 have hsr:√(x:ℝ)*log x ≤ η*x := by nlinarith [Real.sq_sqrt hx0.le]
 have hBT := middle_estimate hx (fun q hq hqx => Artin.BrunTitchmarsh.primeCountAP_le q hq x hqx)
 have hmidBound:(∑ q ∈ midQs x, (Artin.BrunTitchmarsh.primeCountAP q x:ℝ))*log x ≤ η*x := by
   apply (mul_le_mul_iff_left₀ hl).mp
   rw [le_div_iff₀ (sq_pos_of_pos hl)] at hBT
   nlinarith only [hBT,mul_le_mul_of_nonneg_left hmid' (show 0 ≤ 61440000*(x:ℝ) by positivity)]
 have hc' := mul_le_mul_of_nonneg_left hcount (show 0 ≤ ε by positivity)
 have hb := mul_le_mul_of_nonneg_right (badPrimes_card a P x) hl.le
 apply (mul_lt_mul_iff_left₀ hl).mp
 dsimp [η,c] at hsr hmidBound hsmall
 nlinarith only [hb,hsr,hmidBound,hsmall,hc',mul_lt_mul_of_pos_right hlarge hl,
   mul_pos (mul_pos hε hπ) hl]

end OMA.HooleyTail
end
open Filter Set OMA.HooleyTail in
theorem OMA.solution : OMA.R_ArtinPrimitiveRootsConjecture_conditional_artin_primitive_roots_variants_part_ii_power_squarefreePart_not_modeq_one_R1.H2 := by
 intro a m b he hb hm _ _ hRH ε hε
 have hb0 := hb 2 0 (by decide)
 have hb1 := hb 2 1 (by decide)
 norm_num at hb0 hb1
 have ha:1 < (a:ℤ).natAbs := by
   simpa [he] using (Nat.one_lt_pow (by omega : m ≠ 0) (by omega : 1 < b))
 have hn (q:ℕ) (hq:q.Prime) (hex:q ∉ m.primeFactors) (z:ℤ) : (a:ℤ) ≠ z^q := by
   intro hz
   have hpow:b^m = z.natAbs^q := by simpa [he] using congrArg Int.natAbs hz
   have hc:q.Coprime m := hq.coprime_iff_not_dvd.mpr fun hd =>
     hex (Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩)
   obtain ⟨v,hv,_⟩ := Nat.exists_eq_pow_of_exponent_coprime_of_pow_eq_pow hc.symm hpow
   exact hb q v hq.one_lt hv
 filter_upwards [tail_relative (a:ℤ) ha hn hRH ε hε] with P hP
 obtain ⟨N,hN⟩ := eventually_atTop.mp hP
 apply eventually_atTop.mpr
 refine ⟨N+1,?_⟩
 intro x hx
 obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
 have hden:({p:ℕ | p.Prime} ∩ Iio (n+1)) = (n.primesLE:Set ℕ) := by
   ext p
   simp [Nat.mem_primesLE,and_comm]
 have hnum:(badSet a P ∩ {p:ℕ | p.Prime}) ∩ Iio (n+1) = (badPrimes a P n:Set ℕ) := by
   classical
   ext p
   simp only [badPrimes, Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE,
     Set.mem_inter_iff, mem_Iio, mem_ofPred_eq,Nat.lt_succ_iff]
   tauto
 suffices H : (badSet (a:ℤ) P).partialDensity {p | p.Prime} (n+1) < ε by
   simpa only [badSet, Int.cast_natCast] using H
 rw [Set.partialDensity,hden,hnum,Set.ncard_coe_finset,Set.ncard_coe_finset,Nat.primesLE_card_eq_primeCounting]
 exact hN n (by omega)
