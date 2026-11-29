import OMAReductions.R_Erdos114_erdos_114_variants_large_n_R1
import Mathlib

/-! Adapted from refs/Erdos114.erdos_114.R1.H1.lean, Lemma 4 component,
 by the Erdős 114 Prize Squad (prover-b). Licensed under Apache-2.0,
 https://www.apache.org/licenses/LICENSE-2.0 . Only the circle integral bridge is included. -/
open Real renaming circleAverage → circAvg, exp_pos → expPos, exp_le_exp → expLe, sq_sqrt → sqrtSq, sqrt_nonneg → sqrtNN, add_one_le_exp → addOneExp, pi_pos → piPos, sqrt → rSqrt, exp → rExp, norm_eq_abs → rAbs, pi→ piR, rpow_nonneg → rpowNN, measurable_log → measLog, two_pi_pos → twoPiPos, rpow_inv_natCast_pow → rpowInvCastPow
open Multiset renaming sum_nonneg → sumNN, mem_cons_of_mem → inCons, mem_cons_self → inHead, card_map → cardMap, mem_toFinset → memFin, prod_cons → pCons, card_cons → cCons, sum_cons → sCons, map_cons → mCons, mem_map → mMem, map_map→ mapMap, induction_on→ inductionM, map_congr → mapCongr, toFinset_card_of_nodup → toFiCarNod, filter_add_not → filterAddNot
open Nat renaming exists_eq_succ_of_ne_zero → asSucc, cast_nonneg → castNN, cast_ne_zero → castNZ, cast_one → castOne, cast_add → castAdd, cast_sub → castSub, cast_succ → castSucc
open Complex renaming volume_ball → ballVol, volume_closedBall → clBallVol, sq_norm → sqNorm, mul_conj → mulConj, normSq_eq_norm_sq → normSqEq, norm_natCast → cNat, norm_real → cReal, exp→ cExp, I→ cI, ofReal_one → oROne, ofReal_add → oRAdd, ofReal_sub → oRSub, exp_add → expAdd, re_le_norm → reLeNorm, ofReal_ne_zero → oRNeZero
open Polynomial renaming mem_roots → inRoots, derivative → dP, natDegree_derivative → degDer, leadingCoeff_derivative → leadDer, natDegree_pos_iff_degree_pos → natDPosIffDegPos, natDegree_sub_C → degSubC, natDegree_X_pow_sub_C → degXPowSubC, mem_nthRootsFinset → memNth, isRoot_of_mem_roots → isRootMemRoots, natDegree_zero → degZero, degree_C_le → degreeCLe, eval → ev
open ENNReal renaming ofReal_ne_top → realFin, toReal_mono → toRLe, ofReal_mul → ofMul, ofReal_le_ofReal → ofLe, toReal_ofReal → realOf, ofReal→ eReal, continuous_ofReal → contOR, toReal_mul → tRMul, toReal_pow → tRPow, toReal_add → tRAdd, toReal_le_toReal → tRLeTR, add_ne_top → addNeTop
open Finset renaming sum_le_sum → sumLe, sum_congr→ sumEq, range→ fRange, mem_range → memRange, sum_const → sumCst, mem_image → memImg, mul_sum → mulSum, mem_coe → memCoe
open Erdos114 renaming lemniscateLength → levelLen, lemniscate → levelSet
open IsAlgClosed renaming splits → algSplit
private alias mlL:= mul_le_mul_of_nonneg_left
private alias mlR:= mul_le_mul_of_nonneg_right
private alias ooCC:= Set.Ioo_subset_Icc_self
private alias nNN:= norm_nonneg
private alias absNN:= abs_of_nonneg
private alias divLeL:= div_le_div_of_nonneg_left
open Function renaming comp_def→ compDef, support_mul_subset_left → suppMulSubL
open MeasureTheory in
private noncomputable abbrev lenμ := (μH[1]:Measure ℂ)
open scoped ENNReal
private abbrev CP := Polynomial ℂ
private noncomputable abbrev dval (p:CP) := p.derivative.eval
open _root_ renaming mul_nonneg → mulNN, continuous_const → contCst, sq_nonneg → sqNN, measurableSet_le → msLe, measurableSet_Ioc → msIoc, measurableSet_ball → msBall, measurableSet_Ioo → msIoo, mul_le_of_le_one_left → mulLeLeOneL, sub_nonneg → subNN, abs_of_pos → absPos, div_le_div_of_nonneg_right → divLeDivNNR, measurable_const → measCst, div_nonneg → divNN, add_nonneg → addNN, continuous_norm → contNorm, continuous_id → contId, inv_nonneg → invNN, norm_mul → normMul, div_le_iff₀ → divLeI, le_add_of_nonneg_right → LeAddNNR, pow_le_pow_left₀ → powLeL, zero_lt_one → zLtOne, one_ne_zero → OneNeZero, norm_pos_iff → normPosIff, le_max_right → LeMaxR, norm_ne_zero_iff → normNeZeroIff, lt_of_le_of_ne → LtLeNe, le_of_mul_le_mul_right → mulLeRCancel, le_max_left → LeMaxL, fderiv_of_notMem_tsupport → fderNotTsu, measurableSet_Icc → msIcc, le_mul_of_one_le_left → LeMulOneLeL, hasDerivAt_circleMap → hasDCir, measurableSet_closedBall → msCBall, add_le_add → addLeAdd, continuous_iff_continuousAt → contIffCon, tendsto_natCast_atTop_atTop → tendNatAtTAtT, mul_comm → mulComm, min_le_right → minLeR, div_eq_mul_inv → divEqMulInv, le_div_iff₀ → leDivI, continuous_snd → contSnd, continuous_fst → contFst, tendsto_const_nhds → tendCstNhds, zero_le_one → zeroLeOne, smul_eq_mul → smulEqMul, mul_le_mul → mulLeMul, measurableSet_Ioi → msIoi, continuousOn_iff_continuous_domRestrict → contIffConDom, norm_div → normDiv, le_add_of_nonneg_left → LeAddNNL, norm_add_le → normAddLe, mul_le_of_le_one_right → mulLeLeOneR, lt_of_not_ge → LtNotGe, pow_nonneg → powNN, one_mul → OneMul, le_of_lt → LeLt, intervalIntegrable_const → inteCon, eq_or_lt_of_le → EqOrLtLe, div_le_self → divLe, div_le_div_of_nonneg_left → divLeDivNNL, sq_pos_of_pos → sqPosPos, norm_pow → normPow, mul_left_comm → mulLComm, Real → Rr, Complex → Cc
open Set renaming indicator_of_notMem → indOut, indicator_of_mem → indMem, indicator_nonneg → indNN, finite_singleton → finiSin
open MeasureTheory renaming measure_mono → μMono, ae_of_all → aeAll, integrableOn_iff_integrable_of_support_subset → inteIffIntSupSub, integrable_finsetSum → igSum, ofReal_integral_eq_lintegral_ofReal → oRIntEqLintOR, measure_ball_lt_top → μBallLtTop, integrableOn_const → igOnCst, ae_restrict_of_ae → aeRestAe, setLIntegral_congr_fun → setLConFun, setIntegral_mono_on → setIMonOn, setIntegral_le_integral → setILeInt, integral_mono_of_nonneg → intMonoNN, setIntegral_mono_set → setIMonSet, measureReal_mono → volRMono, measureReal_nonneg → volRNN, lintegral_indicator → lintInd, setLIntegral_indicator → setLInd, tendsto_integral_of_dominated_convergence → tendIntDomCon, compl_mem_ae_iff → complMemAeIff, withDensity_apply → withApp, setLIntegral_measure_zero → setLMeaZer, setIntegral_congr_fun → setIConFun, hausdorffMeasure_real → hMeasReal
open intervalIntegral renaming integral_of_le → intLe, integral_eq_sub_of_hasDerivAt → inteEqSubHas, integral_const → intCst
open Filter renaming eventually_ge_atTop → evenGeAtT, eventually_gt_atTop → evenGtAtT
open TopologicalSpace renaming isOpen_iUnion_countable → isOpIUnCou
open Real.smoothTransition renaming zero_of_nonpos → zeroNP, nonneg → NN, one_of_one_le → OneOneLe, le_one → LeOne
open LinearMap renaming det_restrictScalars → detRes
open ContinuousLinearMap renaming comp_apply → compApply
open Algebra renaming norm_complex_eq → normCxEq
open IsCompact renaming of_isClosed_subset → isClosedSub
open Metric renaming closedBall → cBall, mem_thickening_iff → memThiIff
open Polynomial Set MeasureTheory Metric Filter Topology
private noncomputable abbrev sublevel (p:CP) (r:ℝ) := {z:ℂ | ‖p.eval z‖ < r}
open Real renaming sin → sinR
open Real renaming cos → cosR
open Real renaming log → logR
open Complex renaming arg → argC
open Metric renaming closedBall → disk
open _root_ renaming MeasurableSet → MeasSet
open MeasureTheory renaming IntegrableOn → IgOn
open _root_ renaming Real → R
open _root_.Polynomial renaming natDegree → degP
open _root_ renaming dist_eq_norm → disEqNorm, sub_eq_zero → subEqZero, ContinuousOn → conOn, HasDerivAt → hasDerAt, norm_sub_norm_le → normSubNormLe, ContinuousAt → conAt, AnalyticAt → anaAt, norm_sub_le → normSubLe, measurable_subtype_coe → measSubCoe, div_le_div_iff₀ → divLeDivIff₀, LipschitzWith → lipWit, dist_triangle → disTri, norm_multiset_sum_le → normMulSumLe, hasDerivAt_const → hasDerAtC, div_mul_cancel₀ → divMulCan₀, div_le_one → divLeOne, ContDiff → conDif, AnalyticOnNhd → anaOnNhd, isOpen_lt → isOpeLt, eventually_cobounded_le_norm → eveCobLeNorm, intermediate_value_Icc → intValIcc, circleMap_zero → cirMapZero, continuousAt_const → contAtC, pow_le_pow_right₀ → powLePowR₀, HasCompactSupport → hasComSup, DifferentiableAt → difAt, fderiv_fun_mul → fdeFunMul, subset_tsupport → subTsu, IsCompact → isCom, measurable_fderiv_apply_const → measFdeAppC, isClosed_tsupport → isCloTsu, contDiff_const → conDifC, mul_le_mul_of_nonneg_left → mulLeMulOfNNL
open _root_.Finset renaming sum_range_succ → sumRanSuc, sum_add_distrib → sumAddDis
open _root_.Complex renaming ofRealCLM → ofReaCLM, norm_conj → normCon, mul_re → mulRe, normSq_apply → normSqApp, cos_arg → cosArg, mul_conj' → mulCon, polarCoord → polCoo, div_ofNat_re → divOfNatRe, norm_two → normTwo, ofReal → ofRea, norm_exp → normExp
open _root_.Real renaming dist_eq → disEq, rpow_neg → rPowNeg, exp_nat_mul → expNatMul, sqrt_pos → sqrPos, Angle → ang, smoothTransition → smoTra, pi_gt_three → piGtThr, sqrt_le_sqrt → sqrLeSqr, one_le_sqrt → oneLeSqr
open _root_.ENNReal renaming ofReal_sum_of_nonneg → ofReaSumOfNN, ofReal_add → ofReaAdd, ofReal_natCast → ofReaNatCas
open _root_.Polynomial renaming IsRoot → isRoo, coeff_derivative → coeDer
open _root_.Nat renaming cast_mul → casMul, floor_le → floLe
open _root_.Set renaming indicator → ind, mem_iUnion → memIUni
open _root_.MeasureTheory renaming integral_indicator → intInd, setIntegral_indicator → setIntInd, integral_finsetSum → intFinSum, integral_const_mul → intCMul, integral_mono → intMon, lintegral_const → lIntC, integral_nonneg → intNN, integral_add → intAdd, integral_congr_ae → intConAe, integral_mono_ae → intMonAe, setIntegral_const → setIntC
open _root_.MeasureTheory.Measure renaming real → rea, restrict_apply → restApp, map_apply → mapApp, restrict_eq_self_of_ae_mem → restEqSelOfAeMem, restrict_apply_univ → restAppUni
open _root_.Metric renaming mem_ball → memBal, ball → bal, mem_closedBall → memCloBal
open _root_.Multiset renaming map_add → mapAdd, sum_add → sumAdd, esymm → esy, toFinset_card_le → toFinCarLe, filter_cons_of_pos → filConOfPos, filter_cons_of_neg → filConOfNeg, mem_filter → memFil
open _root_.Function renaming comp_apply → comApp
private abbrev ENN:=ℝ≥0∞
open Set renaming inter_subset_left → interL, inter_subset_right → interR
open MeasureTheory renaming volume → volμ
namespace OMA.Erdos114Lemma4
open scoped NNReal
noncomputable section
lemma hausdorffMeasure_one_finite_eq_zero {s:Set Cc} (hs:s.Finite):
 lenμ s=0:=by
 have:NullSingletonClass lenμ:=Measure.nullSingletonClass_hausdorff Cc one_pos
 exact hs.measure_zero _
lemma hausdorffMeasure_one_image_le_of_norm_le {f:R→Cc} {s:Set R} {c:R}
 (hc:0≤c) (hf:∀x∈s,∀y∈s,‖f x-f y‖≤c*‖x-y‖):
 lenμ (f '' s)≤eReal c*volμ s:=by
 have hlip:LipschitzOnWith (Real.toNNReal c) f s:=by
   refine LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_
   simpa [disEqNorm,Real.coe_toNNReal c hc] using hf x hx y hy
 have h:=hlip.hausdorffMeasure_image_le zeroLeOne
 rw [ENNReal.rpow_one,hMeasReal] at h
 exact h
theorem hausdorffMeasure_one_image_Icc_eq_integral {a b:R} (hab:a≤b)
 {γ γ':R→Cc} (hinj:InjOn γ (Icc a b))
 (hd:∀t∈Icc a b,hasDerAt γ (γ' t) t) (hc:conOn γ' (Icc a b)):
 lenμ (γ '' Icc a b)=eReal (∫ t in a..b,‖γ' t‖):=by
 let arc (x y:R):=γ '' Icc x y
 let L (t:R):=lenμ.real (arc a t)
 have cont:conOn γ (Icc a b):=fun t ht=>(hd t ht).continuousAt.continuousWithinAt
 have upper {x y:R} (sub:Icc x y⊆Icc a b) {C:R} (hC:0≤C) (h:∀t∈Icc x y,‖γ' t‖≤C):
     lenμ (arc x y)≤eReal C*eReal (y-x):=by
   rw [←Real.volume_Icc]
   apply hausdorffMeasure_one_image_le_of_norm_le hC
   intro u hu v hv
   exact (convex_Icc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
     (fun t ht=>(hd t (sub ht)).hasDerivWithinAt) h hv hu
 obtain ⟨u,hu,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
 let M:=‖γ' u‖
 have finite {x y:R} (sub:Icc x y⊆Icc a b):lenμ (arc x y)≠⊤:=
   ne_top_of_le_ne_top (by finiteness) (upper sub (nNN _) (fun t ht=>hmax (sub ht)))
 have inc {x y:R} (hx:a≤x) (hxy:x≤y) (hy:y≤b):
     L y-L x=lenμ.real (arc x y):=by
   have S:=Icc_subset_Icc hx hy
   have A:Icc a x⊆Icc a b:=Icc_subset_Icc_right (hxy.trans hy)
   have null:lenμ (arc a x∩arc x y)=0:=by
     apply measure_mono_null _ (hausdorffMeasure_one_finite_eq_zero (finiSin (γ x)))
     rintro _ ⟨⟨v,hv,rfl⟩,w,hw,eqn⟩
     obtain rfl:=hinj (S hw) (A hv) eqn
     rw [le_antisymm hv.2 hw.1]; rfl
   have add:=measure_union_add_inter (μ:=lenμ) (arc a x) (isCompact_Icc.image_of_continuousOn (cont.mono S)).measurableSet
   rw [null,add_zero,show arc a x∪arc x y=arc a y by simp only [arc,←image_union,Icc_union_Icc_eq_Icc hx hxy]] at add
   change lenμ (arc a y)=lenμ (arc a x)+lenμ (arc x y) at add
   exact sub_eq_iff_eq_add'.mpr (by simp only [L,Measure.real,add,tRAdd (finite A) (finite S)])
 have ub {x y:R} (hx:a≤x) (hxy:x≤y) (hy:y≤b) {C:R} (hC:0≤C)
    (h:∀t∈Icc x y,‖γ' t‖≤C):L y-L x≤C*(y-x):=by
   rw [inc hx hxy hy]
   simpa only [Measure.real,tRMul,realOf hC,realOf (subNN.mpr hxy)] using
     toRLe (by finiteness) (upper (Icc_subset_Icc hx hy) hC h)
 have LC:conOn L (Icc a b):=by
   apply LipschitzOnWith.continuousOn (K:=‖γ' u‖₊)
   apply LipschitzOnWith.of_le_add_mul
   intro x hx y hy
   change L x≤L y+‖γ' u‖*dist x y
   rcases le_total x y with h | h
   · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr h)]
     have :=inc hx.1 h hy.2
     rw [neg_sub]; linarith [show 0≤lenμ.real (arc x y) from volRNN,mulNN (nNN (γ' u)) (subNN.mpr h)]
   · have H:=ub hy.1 h hx.2 (nNN _) (fun t ht=>hmax (Icc_subset_Icc hy.1 hx.2 ht))
     rw [Real.dist_eq,absNN (subNN.mpr h)]; linarith
 have right (x:R) (hx:x∈Ioo a b):HasDerivWithinAt L ‖γ' x‖ (Ioi x) x:=by
   rw [hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (lt_irrefl x)]
   have S:=Ioo_subset_Icc_self hx
   have chord:=((hasDerivWithinAt_iff_tendsto_slope' (s:=Ioi x) (lt_irrefl x)).mp ((hd x S).hasDerivWithinAt (s:=Ioi x))).norm
   apply Metric.tendsto_nhds.mpr
   intro ε hε
   have localBound:=((hc.norm.continuousAt (Icc_mem_nhds hx.1 hx.2)).eventually_lt_const
     (lt_add_of_pos_right _ (half_pos hε)))
   obtain ⟨δ,hδ,B⟩:=Metric.mem_nhds_iff.mp localBound
   filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2),
     mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ),Metric.tendsto_nhds.mp chord ε hε] with y (hxy:x<y) (hy:y<b) hball hch
   have pos:=sub_pos.mpr hxy
   have UP:=ub hx.1.le hxy.le hy.le (by positivity:0≤‖γ' x‖+ε/2) (fun t ht=>B (by
     rw [memBal,Real.dist_eq,absNN (subNN.mpr ht.1)]
     rw [memBal,Real.dist_eq,absNN pos.le] at hball; linarith [ht.2]) |>.le)
   let f:=fun z:Cc=>dist z (γ x)
   have im:=intermediate_value_Icc hxy.le ((LipschitzWith.dist_left (γ x)).continuous.comp_continuousOn (cont.mono (Icc_subset_Icc hx.1.le hy.le)))
   change Icc (dist (γ x) (γ x)) (dist (γ y) (γ x))⊆((fun z=>dist z (γ x)) ∘ γ) '' Icc x y at im
   rw [dist_self,Set.image_comp] at im
   have lower:eReal (dist (γ y) (γ x))≤lenμ (arc x y):=by
     have H:=μMono (μ:=volμ) im
     rw [Real.volume_Icc,sub_zero,←hMeasReal] at H
     apply H.trans
     simpa only [ENNReal.coe_one,ENNReal.rpow_one,one_mul] using (LipschitzWith.dist_left (γ x)).hausdorffMeasure_image_le (d:=1) zeroLeOne (arc x y)
   have lo:=toRLe (finite (Icc_subset_Icc hx.1.le hy.le)) lower
   rw [realOf dist_nonneg] at lo
   change _≤lenμ.real (arc x y) at lo
   rw [←inc hx.1.le hxy.le hy.le,dist_eq_norm] at lo
   rw [slope_def_module,norm_smul,Real.norm_eq_abs,abs_inv,absNN pos.le,Real.dist_eq,abs_lt] at hch
   rw [slope_def_field,Real.dist_eq,abs_lt]
   constructor
   · have h:=mlL lo (invNN.mpr pos.le); rw [divEqMulInv]; linarith [hch.1]
   · linarith [(divLeI pos).mpr UP]
 have eqn:=intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab LC right
   (hc.norm.intervalIntegrable_of_Icc hab)
 have zero:L a=0:=by simp [L,arc,Measure.real,hausdorffMeasure_one_finite_eq_zero (finiSin (γ a))]
 rw [eqn,zero,sub_zero]
 exact (ENNReal.ofReal_toReal (finite Subset.rfl)).symm
def critVals (p:CP):Set Cc:=
 {w | ∃z:Cc,dval p z=0∧ev z p=w}
def arcSet (p:CP) (I:Set R):Set Cc:=
 {z:Cc | ∃θ∈I,ev z p=cExp ((θ:Cc)*cI)}
private lemma rootMultiplicityEqOneOfDerivNeZero {p:CP} {z:Cc}
 (hr:ev z p=0) (hd:(dP p).eval z≠0):
 p.rootMultiplicity z=1:=by
 have hpne:p≠0:=by
   intro h0; rw [h0,Polynomial.derivative_zero,Polynomial.eval_zero] at hd; exact hd rfl
 have hge1:1≤p.rootMultiplicity z:=
   Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hpne).mpr hr)
 have hdmu:(dP p).rootMultiplicity z=0:=
   Polynomial.rootMultiplicity_eq_zero (by simpa [isRoo] using hd)
 have hrel:=Polynomial.derivative_rootMultiplicity_of_root hr
 omega
private theorem regularFiberChart {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) (w:Cc) (hw:w∉ critVals p):
 ∃(V:Set Cc) (g:Fin n→Cc→Cc),IsOpen V∧w∈V∧
 (∀t∈V,Function.Injective (fun j=>g j t))∧
 (∀j t,t∈V→p.eval (g j t)=t)∧
 (∀j t,t∈V→(dP p).eval (g j t)≠0)∧
 (∀j t,t∈V→hasDerAt (g j) ((dP p).eval (g j t))⁻¹ t)∧
 (∀t∈V,(p-C t).roots=Finset.univ.val.map (fun j=>g j t)):=by
 classical
 let q₀:=p-C w
 have hq0_deg:q₀.natDegree=n:=by
   rw [degSubC,hd]
 have hq0_monic:q₀.Monic:=
   hp.sub_of_left <| degreeCLe.trans_lt <| by
     rw [Polynomial.degree_eq_natDegree hp.ne_zero,hd]
     exact_mod_cast hn
 have hq0_card:q₀.roots.card=n:=by
   rw [IsAlgClosed.card_roots_eq_natDegree,hq0_deg]
 have hq0_nodup:q₀.roots.Nodup:=by
   rw [Multiset.nodup_iff_count_le_one]
   intro ζ
   by_cases hmem:ζ∈q₀.roots
   · have hev:p.eval ζ=w:=by
       have:=(inRoots hq0_monic.ne_zero).mp hmem
       simpa [q₀,subEqZero] using this
     have hd_ne:(dP p).eval ζ≠0:=
       fun hd0=>hw ⟨ζ,hd0,hev⟩
     have hqde:(dP q₀)=p.derivative:=by
       simp [q₀]
     have hmult1:q₀.rootMultiplicity ζ=1:=
       rootMultiplicityEqOneOfDerivNeZero ((inRoots hq0_monic.ne_zero).mp hmem)
         (by rwa [hqde])
     rw [Polynomial.count_roots,hmult1]
   · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le 1
 have hcar:q₀.roots.toFinset.card=n:=by
   rw [toFiCarNod hq0_nodup,hq0_card]
 let zEquiv:Fin n ≃ q₀.roots.toFinset:=(Fintype.equivFinOfCardEq (by simpa using hcar)).symm
 let z:Fin n→Cc:=fun j=>(zEquiv j).1
 have hzin:Function.Injective z:=fun i j hij=>zEquiv.injective (Subtype.ext hij)
 have hzev:∀j,p.eval (z j)=w:=by
   intro j
   have hmem:z j∈q₀.roots:=memFin.mp (zEquiv j).2
   have:=(inRoots hq0_monic.ne_zero).mp hmem
   simpa [q₀,subEqZero] using this
 have hzdn:∀j,(dP p).eval (z j)≠0:=
   fun j hd0=>hw ⟨z j,hd0,hzev j⟩
 have inv (j:Fin n):∃g:Cc→Cc,g w=z j∧conAt g w∧
    ∀ᶠ t in 𝓝 w,p.eval (g t)=t∧(dP p).eval (g t)≠0∧
      hasDerAt g ((dP p).eval (g t))⁻¹ t:=by
   let h:anaAt Cc p.eval (z j):=p.differentiable.analyticAt _
   have ne:deriv p.eval (z j)≠0:=(p.hasDerivAt _).deriv.trans_ne (hzdn j)
   let g:=h.hasStrictDerivAt.localInverse p.eval _ _ ne
   have atw:anaAt Cc g w:=hzev j ▸ h.analyticAt_localInverse ne
   have val:g w=z j:=by rw [←hzev j]; exact HasStrictFDerivAt.localInverse_apply_image ..
   have right:∀ᶠ t in 𝓝 w,p.eval (g t)=t:=hzev j ▸ h.hasStrictDerivAt.eventually_right_inverse ne
   refine ⟨g,val,atw.continuousAt,?_⟩
   filter_upwards [eventually_eventually_nhds.mpr right,atw.eventually_analyticAt] with t ht htA
   have eqn:(fun x=>p.eval (g x))=ᶠ[𝓝 t] id:=ht
   have d:=((p.hasDerivAt _).comp t htA.differentiableAt.hasDerivAt).congr_of_eventuallyEq eqn.symm
   have prod:((dP p).eval (g t))*deriv g t=1:=d.unique (hasDerivAt_id t)
   have non:(dP p).eval (g t)≠0:=left_ne_zero_of_mul_eq_one prod
   exact ⟨eqn.self_of_nhds,non,by rw [←eq_inv_of_mul_eq_one_right prod]; exact htA.differentiableAt.hasDerivAt⟩
 choose g hg hc H using inv
 have inj:∀ᶠ t in 𝓝 w,Function.Injective (fun j=>g j t):=by
   have pair (i j:Fin n):∀ᶠ t in 𝓝 w,(i≠j→ g i t≠g j t):=by
     by_cases hij:i=j
     · simp [hij]
     have ne:g i w≠g j w:=by simpa [hg] using hzin.ne hij
     filter_upwards [((hc i).ne_iff_eventually_ne (hc j)).mp ne] with t ht using fun _=>ht
   filter_upwards [eventually_all.mpr (fun i=>eventually_all.mpr (pair i))] with t ht
   exact fun i j hij=>by_contra fun h=>ht i j h hij
 obtain ⟨V,hV,hop,hwV⟩:=_root_.mem_nhds_iff.mp (inj.and (eventually_all.mpr H))
 refine ⟨V,g,hop,hwV,fun _ ht=>(hV ht).1,fun j _ ht=>((hV ht).2 j).1,
   fun j _ ht=>((hV ht).2 j).2.1,fun j _ ht=>((hV ht).2 j).2.2,?_⟩
 intro t ht
 let q:=p-C t
 have hq:(degP q)=n:=by rw [degSubC,hd]
 have hnz:q≠0:=by intro e; rw [e,degZero] at hq; omega
 let m:=Finset.univ.val.map (fun j=>g j t)
 have le:m≤q.roots:=by
   apply (Multiset.le_iff_subset (Multiset.Nodup.map (hV ht).1 Finset.univ.nodup)).mpr
   intro a ha
   obtain ⟨j,_,rfl⟩:=mMem.mp ha
   exact (inRoots hnz).mpr (by simp [q,((hV ht).2 j).1])
 exact (Multiset.eq_of_le_of_card_le le (by simp [m,IsAlgClosed.card_roots_eq_natDegree,hq])).symm
private lemma expMulIInjonIoo:InjOn (fun θ:R=>cExp ((θ:Cc)*cI))
 (Ioo (0:R) (2*piR)):=by
 intro θ₁ h₁ θ₂ h₂ heq
 rw [Complex.exp_eq_exp_iff_exists_int] at heq
 rcases heq with ⟨k,hk⟩
 have hrea:θ₁=θ₂+(k:R)*(2*piR):=by
   have hmul:((θ₁:Cc)-(θ₂:Cc)-(((k:R)*(2*piR):R):Cc))*cI=0:=by
     push_cast
     linear_combination hk
   have h0:(θ₁:Cc)-(θ₂:Cc)-(((k:R)*(2*piR):R):Cc)=0:=
     (mul_eq_zero.mp hmul).resolve_right Complex.I_ne_zero
   have hre:=congrArg Complex.re h0
   simp only [Complex.sub_re,Complex.ofReal_re,Complex.zero_re] at hre
   linarith
 have hk0:k=0:=by
   by_contra hne
   have hpi:0<piR:=piPos
   rcases lt_or_gt_of_ne hne with hlt | hgt
   · have hkle:(k:R)≤-1:=by exact_mod_cast Int.le_sub_one_of_lt hlt
     nlinarith [h₁.1,h₂.2]
   · have hkge:(1:R)≤(k:R):=by exact_mod_cast hgt
     nlinarith [h₁.2,h₂.1]
 rw [hk0] at hrea; simp at hrea; exact hrea
private lemma finitePreimageEval {n:ℕ} (hn:1≤n) {p:CP}
 (_hp:p.Monic) (hdeg:(degP p)=n) {S:Set Cc} (hS:S.Finite):
 {z:Cc | ev z p∈S}.Finite:=by
 have h1:∀w:Cc,{z:Cc | ev z p=w}.Finite:=by
   intro w
   have hqne:p-C w≠0:=by
     have hd:(p-C w).natDegree=n:=by rw [degSubC,hdeg]
     intro h0; rw [h0,degZero] at hd; omega
   refine ((p-C w).roots.toFinset.finite_toSet).subset fun z hz=>?_
   exact memCoe.mpr (memFin.mpr ((inRoots hqne).mpr (by simpa [subEqZero] using hz)))
 have heq:{z:Cc | ev z p∈S}=⋃ w∈S,{z:Cc | ev z p=w}:=by
   ext z; simp
 rw [heq]
 exact hS.biUnion fun w _=>h1 w
private structure RegularBranchBall (n:ℕ) (p:CP) (θ:R) where
 δ:R
 g:Fin n→Cc→Cc
 hδ_pos:0<δ
 hinj:∀t∈ball θ δ,Function.Injective (fun j=>g j (cExp ((t:Cc)*cI)))
 hev:∀j,∀t∈ball θ δ,ev (g j (cExp ((t:Cc)*cI))) p=cExp ((t:Cc)*cI)
 hdne:∀j,∀t∈ball θ δ,ev (g j (cExp ((t:Cc)*cI))) (dP p)≠0
 hder:∀j,∀t∈ball θ δ,hasDerAt (g j) (ev (g j (cExp ((t:Cc)*cI))) (dP p))⁻¹ (cExp ((t:Cc)*cI))
 hroots:∀t∈ball θ δ,(p-C (cExp ((t:Cc)*cI))).roots=Finset.univ.val.map (fun j=>g j (cExp ((t:Cc)*cI)))
private lemma existsRegularbranchball {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic) (hd:(degP p)=n) (θ:R)
 (hreg:cExp ((θ:Cc)*cI)∉ critVals p):Nonempty (RegularBranchBall n p θ):=by
 obtain ⟨V,g,ho,hw,hi,he,hnz,hg,hr⟩:=regularFiberChart hn hp hd _ hreg
 have hcon:Continuous (fun t:R=>cExp ((t:Cc)*cI)):=by fun_prop
 obtain ⟨δ,hδ,hs⟩:=Metric.isOpen_iff.mp (ho.preimage hcon) θ hw
 exact ⟨⟨δ,g,hδ,fun _ ht=>hi _ (hs ht),fun j _ ht=>he j _ (hs ht),
   fun j _ ht=>hnz j _ (hs ht),fun j _ ht=>hg j _ (hs ht),fun _ ht=>hr _ (hs ht)⟩⟩
private lemma critValsFinite {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hdeg:(degP p)=n):(critVals p).Finite:=by
 have hdne:(dP p)≠0:=by
   intro h0
   have hc:(dP p).coeff (n-1)=(n:Cc):=by
     have h1:n-1+1=n:=by omega
     rw [Polynomial.coeff_derivative,h1,show p.coeff n=1 from hdeg ▸ hp.coeff_natDegree,OneMul]
     norm_cast
   rw [h0,Polynomial.coeff_zero] at hc
   exact castNZ.mpr (by omega) hc.symm
 refine (((dP p).roots.toFinset.finite_toSet).image p.eval).subset ?_
 rintro w ⟨z,hz0,rfl⟩
 exact ⟨z,memCoe.mpr (memFin.mpr ((inRoots hdne).mpr hz0)),rfl⟩
private lemma badAnglesFinite {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hdeg:(degP p)=n) {α β:R}
 (hα:0≤α) (hβ:β≤2*piR):
 {θ∈Ioo α β | cExp ((θ:Cc)*cI)∈critVals p}.Finite:=by
 let S:={θ∈Ioo α β | cExp ((θ:Cc)*cI)∈critVals p}
 have hSsu:S⊆Ioo (0:R) (2*piR):=fun θ ⟨⟨h1,h2⟩,_⟩=>
   ⟨lt_of_le_of_lt hα h1,lt_of_lt_of_le h2 hβ⟩
 have hImg:(fun θ:R=>cExp ((θ:Cc)*cI)) '' S⊆critVals p:=by
   rintro w ⟨θ,⟨_,hcrit⟩,rfl⟩; exact hcrit
 exact Set.Finite.of_finite_image ((critValsFinite hn hp hdeg).subset hImg)
   (expMulIInjonIoo.mono hSsu)
private lemma ofRealMultisetSumOfNonneg {s:Multiset R} (hs:∀x∈s,0≤x):
 eReal s.sum=(s.map eReal).sum:=by
 induction s using Multiset.induction with
 | empty=>simp
 | cons a t ih=>
   have ha:0≤a:=hs a (inHead a t)
   have ht:∀x∈t,0≤x:=fun x hx=>hs x (inCons hx)
   rw [sCons,mCons,sCons,
    ofReaAdd ha (sumNN ht),ih ht]
private lemma arcAeLevel {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hdeg:(degP p)=n):
 arcSet p (Ioo (0:R) (2*piR))=ᵐ[lenμ] levelSet p:=by
 have h1_zero:lenμ {z:Cc | ev z p=1}=0:=by
   have hfin:=finitePreimageEval hn hp hdeg (finiSin (1:Cc))
   exact hausdorffMeasure_one_finite_eq_zero (by simpa using hfin)
 have hsub1:arcSet p (Ioo (0:R) (2*piR))⊆levelSet p:=by
   rintro z ⟨θ,_,hz⟩
   change ‖ev z p‖=1
   rw [hz,Complex.norm_exp_ofReal_mul_I]
 have hsub2:levelSet p⊆arcSet p (Ioo (0:R) (2*piR))∪{z:Cc | ev z p=1}:=by
   intro z hz
   change ‖ev z p‖=1 at hz
   by_cases h1:ev z p=1
   · exact Or.inr h1
   · left
     have harg:=Complex.norm_mul_exp_arg_mul_I (ev z p)
     rw [hz,oROne,OneMul] at harg
     have harg_ne0:argC (ev z p)≠0:=by
       intro h0; rw [h0] at harg; simp at harg; exact h1 harg.symm
     by_cases hpos:0<argC (ev z p)
     · refine ⟨argC (ev z p),⟨hpos,?_⟩,harg.symm⟩
       linarith [Complex.arg_le_pi (ev z p),piPos]
     · have hneg:argC (ev z p)<0:=LtLeNe (le_of_not_gt hpos) harg_ne0
       refine ⟨argC (ev z p)+2*piR,⟨?_,?_⟩,?_⟩
       · linarith [Complex.neg_pi_lt_arg (ev z p),piPos]
       · linarith
       · rw [oRAdd,add_mul,expAdd,Complex.ofReal_mul,Complex.ofReal_ofNat,
           show (2:Cc)*(piR:Cc)*cI=2*piR*cI by ring,
           Complex.exp_two_pi_mul_I,mul_one,harg]
 filter_upwards [complMemAeIff.mpr h1_zero] with z hz
 exact propext ⟨fun h=>hsub1 h,fun h=>(hsub2 h).resolve_right hz⟩
end
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
section
open Erdos114
noncomputable section
theorem model_fiber_sum {n:ℕ} (hn:0<n) (w:Cc):
 (((X^n-1-C w:CP).roots).map fun z=>
 ‖(X^n-1:CP).derivative.eval z‖⁻¹).sum =
 ‖1+w‖^(-((n-1:ℕ):R)/(n:R)):=by
 let f:CP:=X^n-1-C w
 have hd:f.natDegree=n:=by
  dsimp [f]
  rw [degSubC,←C_1,degXPowSubC]
 have hcd:=(algSplit f).natDegree_eq_card_roots.symm.trans hd
 have hnr:(n:R)≠0:=by positivity
 let k:=n-1
 have hrt (z:Cc) (hz:z∈f.roots):z^n=1+w:=by
  have h:f.eval z=0:=isRootMemRoots hz
  simp only [f,eval_sub,eval_pow,eval_X,eval_one,eval_C] at h
  linear_combination h
 have hnm (z:Cc) (hz:z∈f.roots):
    ‖(X^n-1:CP).derivative.eval z‖⁻¹ =
    (n:R)⁻¹*‖1+w‖^(-(k:R)/n):=by
  have habs:‖z‖^n=‖1+w‖:=by rw [←normPow,hrt z hz]
  have hpow:‖z‖^k=‖1+w‖^((k:R)/n):=by
   rw [←habs,←Real.rpow_natCast ‖z‖ n,←Real.rpow_mul (nNN _)]
   rw [show (n:R)*(k/(n:R))=k by field_simp,Real.rpow_natCast]
  simp only [derivative_sub,derivative_X_pow,derivative_one,sub_zero,eval_mul,eval_C,
   eval_pow,eval_X,normMul,normPow,cNat,mul_inv_rev]
  rw [hpow,neg_div,rPowNeg (nNN _),mulComm]
 change (f.roots.map _).sum=_
 rw [mapCongr rfl hnm,Multiset.map_const',Multiset.sum_replicate,hcd,nsmul_eq_mul]
 dsimp [k]
 field_simp
end
end
section
open Erdos114
noncomputable def mass (p:CP):=((dP p).roots.map fun z=>‖z‖).sum
noncomputable abbrev criticalMass (p:CP):=mass p
private theorem sum_norm_nonneg (s:Multiset Cc):0≤(s.map norm).sum:=sumNN fun x hx=>by
 obtain ⟨_,_,rfl⟩:=mMem.mp hx; exact nNN _
private theorem sum_norm_mono {s t:Multiset Cc} (h:s≤t):(s.map norm).sum≤(t.map norm).sum:=by
 obtain ⟨u,rfl⟩:=exists_add_of_le h
 rw [mapAdd,sumAdd]; exact LeAddNNR (sum_norm_nonneg u)
private theorem massNonneg (p:CP):0≤ mass p:=sum_norm_nonneg _
private lemma productDiskBound (s:Multiset Cc) (w:Cc) {R:Rr} (hR:0<R) (hw:‖w‖≤R):
 ‖(s.map (w - ·)).prod‖≤R^s.card*rExp ((s.map fun z=>‖z‖).sum/R):=by
 induction s using inductionM with
 | empty=>simp
 | cons z s ih=>
  simp only [mCons,pCons,normMul,cCons,
   sCons,add_div,Real.exp_add,pow_succ]
  have hz:‖w-z‖≤R*rExp (‖z‖/R):=by
   calc
    ‖w-z‖≤R+‖z‖:=(normSubLe ..).trans (add_le_add_left hw _)
    _=R*(‖z‖/R+1):=by field_simp; ring
    _≤_:=mlL (addOneExp _) hR.le
  exact (mulLeMul hz ih (nNN _) (by positivity)).trans_eq (by ring)
theorem derivative_disk_bound {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+1)
 {R:Rr} (hR:0<R) (w:Cc) (hw:‖w‖≤R):
 ‖(dP p).eval w‖≤(k+1:Rr)*R^k*rExp (mass p/R):=by
 have hs:=algSplit (dP p)
 have hc:(dP p).roots.card=k:=by rw [←hs.natDegree_eq_card_roots,degDer,hd]; simp
 rw [hs.eval_eq_prod_roots,normMul,leadDer,hp.leadingCoeff,hd]
 rw [OneMul,cNat,castAdd,castOne]
 rw [mul_assoc]
 exact mlL (hc ▸ productDiskBound (dP p).roots w hR hw) (by positivity)
theorem eval_disk_bound {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+1)
 {R:Rr} (hR:0<R) (z:Cc) (hz:‖z‖≤R):
 ‖ev z p-ev 0 p‖≤(k+1:Rr)*R^k*rExp (mass p/R)*‖z‖:=by
 have h:=(convex_closedBall (0:Cc) R).norm_image_sub_le_of_norm_deriv_le
  (f:=p.eval) (fun w _=>(p.hasDerivAt w).differentiableAt)
  (fun w hw=>by rw [(p.hasDerivAt w).deriv]; exact derivative_disk_bound hp hd hR w (by simpa using hw))
  (Metric.mem_closedBall_self hR.le) (show z∈cBall 0 R by simpa using hz)
 simpa using h
theorem critical_sum_zero {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+2)
 (hc:p.coeff (k+1)=0):(dP p).roots.sum=0:=by
 have hs:=(algSplit (dP p)).nextCoeff_eq_neg_sum_roots_mul_leadingCoeff
 have hdeg:(dP p).natDegree=k+1:=by rw [degDer,hd]; omega
 have hz:(dP p).nextCoeff=0:=by
  simp [Polynomial.nextCoeff,hdeg,coeDer,hc]
 rw [hz,leadDer,hd,hp.leadingCoeff,OneMul] at hs
 exact (mul_eq_zero.mp hs.symm).resolve_left (neg_ne_zero.mpr (castNZ.mpr (by omega)))
end
section
open Erdos114
private lemma distanceToUnit (c v:Cc) (him:c.im=0) (hre:c.re≤0) (hv:‖v‖=1):
 ‖1+c‖≤‖v-c‖:=by
 have hc:(c.re:Cc)=c:=by apply Complex.ext <;> simp [him]
 have h1:(↑(1+c.re):Cc)=1+c:=by push_cast; rw [hc]
 have h:=abs_norm_sub_norm_le v c
 rw [hv,←hc,cReal,rAbs,abs_of_nonpos hre] at h
 rw [←h1,cReal,rAbs]
 simpa only [sub_neg_eq_add,hc] using h
theorem nearest_critical {p:CP} {k:ℕ} (hk:0<k) (hd:(degP p)=k+1):
 ∃z∈(dP p).roots,‖z‖≤ mass p/k:=by
 have hc:(dP p).roots.card=k:=by
  rw [←(algSplit _).natDegree_eq_card_roots,degDer,hd]; simp
 have hne:(dP p).roots≠0:=by intro hz; simp [hz] at hc; omega
 obtain ⟨z,hz,hm⟩:=Multiset.exists_min_image (fun w:Cc=>‖w‖) hne
 refine ⟨z,hz,(leDivI (by positivity:0<(k:R))).mpr ?_⟩
 have h:=Multiset.card_nsmul_le_sum (s:=(dP p).roots.map fun w=>‖w‖) (a:=‖z‖)
  (fun w hw=>by obtain ⟨v,hv,rfl⟩:=mMem.mp hw; exact hm v hv)
 simpa [mass,hc,mulComm] using h
theorem origin_size_le_mass {p:CP} {k:ℕ} (hk:0<k) (hp:p.Monic)
 (hd:(degP p)=k+1) (him:(ev 0 p).im=0) (hre:(ev 0 p).re≤0)
 (hcrit:∀z:Cc,dval p z=0→z∈lemniscate p):
 (k+1:Rr)*‖1+ev 0 p‖^(1/(k+1:Rr))≤4*rExp 1*mass p:=by
 obtain ⟨z,hz,hzr⟩:=nearest_critical hk hd
 have hu:=distanceToUnit _ _ him hre (hcrit z (isRootMemRoots hz))
 let R:=mass p/k
 have hR:‖z‖≤R:=hzr
 have hS:mass p=R*k:=by dsimp [R]; field_simp
 have hkr:(1:Rr)≤k:=by exact_mod_cast hk
 by_cases hr:R=0
 · have hz0:=norm_eq_zero.mp (le_antisymm (hr ▸ hR) (nNN _))
   rw [hz0,sub_self,norm_zero] at hu
   have hc:=le_antisymm hu (nNN _)
   rw [hc,Real.zero_rpow (by positivity),hS,hr]; simp
 have hr':0<R:=LtLeNe ((nNN z).trans hR) (Ne.symm hr)
 have hbd:=eval_disk_bound hp hd hr' z hR
 have he:mass p/R=k:=by rw [hS]; field_simp
 rw [he] at hbd
 have hn2:(k+1:Rr)≤(2:Rr)^(k+1):=by
  exact_mod_cast (show k+1≤2^(k+1) by exact Nat.le_of_lt Nat.lt_two_pow_self)
 have he1:1≤ rExp 1:=Real.one_le_exp (by norm_num)
 have he2:rExp k≤(rExp 1)^(k+1):=by
  rw [pow_succ,←expNatMul,mul_one]
  exact le_mul_of_one_le_right (Real.exp_nonneg _) he1
 have hb:‖1+ev 0 p‖≤(2*rExp 1*R)^(k+1):=calc
  _≤(k+1:Rr)*R^k*rExp k*‖z‖:=hu.trans hbd
  _≤(2:Rr)^(k+1)*R^k*(rExp 1)^(k+1)*R:=by gcongr
  _=_:=by rw [mul_pow,mul_pow,pow_succ R]; ring
 have hrt:=Real.rpow_le_rpow (nNN _) hb (by positivity:0≤((k+1:Rr)⁻¹))
 rw [show (k+1:Rr)=((k+1:ℕ):Rr) by norm_num,
  Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hrt
 push_cast at hrt
 rw [one_div,hS]
 calc
  _≤(k+1:Rr)*(2*rExp 1*R):=by gcongr
  _≤_:=by nlinarith [mulNN (subNN.mpr hkr) (mulNN (expPos 1).le hr'.le)]
end
section
open Erdos114
theorem eq_model_of_criticalMass_zero {p:CP} {k:ℕ} (hk:0<k) (hp:p.Monic)
 (hd:(degP p)=k+1) (him:(ev 0 p).im=0) (hre:(ev 0 p).re≤0)
 (hcrit:∀z:Cc,dval p z=0→z∈lemniscate p) (hS:mass p=0):
 p=X^(k+1)-1:=by
 have hnon:∀a∈(dP p).roots.map (fun z=>‖z‖),0≤a:=by
  intro a ha; obtain ⟨_,_,rfl⟩:=mMem.mp ha; exact nNN _
 have hall (z) (hz:z∈(dP p).roots):z=0:=
  norm_eq_zero.mp (Multiset.all_zero_of_le_zero_le_of_sum_eq_zero hnon hS _ (mMem.mpr ⟨z,hz,rfl⟩))
 obtain ⟨z,hz,_⟩:=nearest_critical hk hd
 have hcon:=distanceToUnit _ _ him hre (hcrit z (isRootMemRoots hz))
 rw [hall z hz,sub_self,norm_zero] at hcon
 have hval:ev 0 p=-1:=by
  have he:=norm_eq_zero.mp (le_antisymm hcon (nNN _)); linear_combination he
 have hs:=algSplit (dP p)
 have hD:(dP p)=(X^(k+1):CP).derivative:=calc
  _=C (dP p).leadingCoeff*((dP p).roots.map fun z=>X-C z).prod:=hs.eq_prod_roots
  _=_:=by
   rw [Multiset.eq_replicate_of_mem hall,Multiset.map_replicate,Multiset.prod_replicate,
    ←hs.natDegree_eq_card_roots,degDer,leadDer,hp.leadingCoeff,
    hd,derivative_X_pow]; simp
 have H:p-X^(k+1)=C ((p-X^(k+1)).coeff 0):=
  eq_C_of_derivative_eq_zero (by rw [derivative_sub,hD,sub_self])
 rw [coeff_zero_eq_eval_zero] at H
 simp [hval] at H
 linear_combination H
theorem rigidity_of_strict_comparison
 (h:∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→(degP p)=n→
 p.coeff (n-1)=0→(ev 0 p).im=0→(ev 0 p).re≤0→
 IsConnected (lemniscate p)→
 (∀z:Cc,dval p z=0→z∈lemniscate p)→
 (∀q:CP,q.Monic→(degP q)=n→lemniscateLength q≤lemniscateLength p)→
 0< mass p→lemniscateLength p<lemniscateLength (X^n-1)):
 OMA.R_Erdos114_erdos_114_variants_large_n_R1.H2:=by
 filter_upwards [h,evenGeAtT 2] with n H hn
 intro p hp hd hc him hre hconn hcrit hmax
 have hS:0≤ mass p:=massNonneg p
 have hn0:n≠0:=by omega
 have hm:(X^n-1:CP).Monic:=by rw [←C_1]; exact monic_X_pow_sub_C _ hn0
 have hdeg:(X^n-1:CP).natDegree=n:=by rw [←C_1,degXPowSubC]
 have hzr:mass p=0:=by
  by_contra hne
  exact (H p hp hd hc him hre hconn hcrit hmax (LtLeNe hS (Ne.symm hne))).not_ge (hmax _ hm hdeg)
 obtain ⟨k,rfl⟩:=asSucc hn0
 exact eq_model_of_criticalMass_zero (by omega) hp hd him hre hcrit hzr
end
section
open Finset
private theorem sumOffDiagonalPairs {ι A:Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
 {k:ℕ} (h:Fintype.card ι=k+1) (v:ι→A):
 (∑ i,∑ j∈univ.erase i,(v i+v j))=(2*k) • ∑ i,v i:=by
 have hs (i:ι):(∑ j∈univ.erase i,v j)=(∑ j,v j)-v i:=
  eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ i))
 simp_rw [sum_add_distrib,sumCst,card_erase_of_mem (mem_univ _),card_univ,h,
  Nat.add_sub_cancel,hs,sum_sub_distrib,sumCst,card_univ,h,←Finset.smul_sum,
  add_smul,one_smul,two_mul]
 rw [add_smul]
 abel
theorem pairwise_triangle_defect {ι:Type*} [Fintype ι] [DecidableEq ι] {k:ℕ}
 (h:Fintype.card ι=k+1) (v:ι→Cc):
 (∑ i,∑ j∈univ.erase i,(‖v i‖+‖v j‖-‖v i+v j‖))≤
 (2*(k:R))*((∑ i,‖v i‖)-‖∑ i,v i‖):=by
 have H:‖∑ i,∑ j∈univ.erase i,(v i+v j)‖≤
   ∑ i,∑ j∈univ.erase i,‖v i+v j‖:=
  (norm_sum_le _ _).trans (sumLe fun _ _=>norm_sum_le _ _)
 rw [sumOffDiagonalPairs h,nsmul_eq_mul,normMul,cNat] at H
 simp only [sum_sub_distrib,sumOffDiagonalPairs h (fun i=>‖v i‖),nsmul_eq_mul,casMul,Nat.cast_ofNat] at H ⊢
 linarith
end
section
private lemma rieszDiskIntegrable (R:Rr):
 IgOn (fun z:Cc=>‖z‖⁻¹) (ball 0 R):=by
 rw [integrableOn_fun_norm_addHaar (volμ:Measure Cc) (f:=fun r:Rr=>r⁻¹)]
 apply (igOnCst (C:=(1:Rr)) (s:=Ioo 0 R) (by simp)).congr_fun _ msIoo
 intro x hx; simp [hx.1.ne']
private lemma rieszDiskIntegral {R:Rr} (hR:0≤R):
 (∫ z:Cc in ball 0 R,‖z‖⁻¹)=2*piR*R:=by
 let f:=(Iio R).indicator (fun r:Rr=>r⁻¹)
 have hi:(fun z:Cc=>(ball (0:Cc) R).indicator (fun w=>‖w‖⁻¹) z)=fun z=>f ‖z‖:=by
  funext z; simp [f,ind,Metric.mem_ball]
 rw [←intInd msBall,hi,integral_fun_norm_addHaar]
 have h:(∫ y in Ioi (0:Rr),y^(Module.finrank Rr Cc-1) • f y)=R:=by
  calc
   _=∫ y in Ioi (0:Rr),(Iio R).indicator (fun _:Rr=>(1:Rr)) y:=by
    apply setIConFun msIoi
    intro y hy; by_cases hr:y<R <;> simp [f,ind,hr,hy.out.ne']
   _=_:=by rw [setIntInd measurableSet_Iio]; simp [Ioi_inter_Iio,Real.volume_real_Ioo_of_le hR]
 rw [h]; simp [rea]; ring
theorem riesz_potential_bound {E:Set Cc} (c:Cc) {R:Rr} (hR:0≤R)
 (hE:volμ E≤volμ (ball (0:Cc) R)):
 IgOn (fun z:Cc=>‖z-c‖⁻¹) E∧(∫ z in E,‖z-c‖⁻¹)≤2*piR*R:=by
 let f (z:Cc):=‖z-c‖⁻¹
 let g (z:Cc):=‖z‖⁻¹
 let D:=ball (0:Cc) R
 have hcom:(∫⁻ z in E,eReal (f z))≤∫⁻ z in D,eReal (g z):=by
  rw [lintegral_eq_lintegral_meas_lt _ (f:=f) (Eventually.of_forall fun _=>invNN.mpr (nNN _)) (by dsimp [f]; fun_prop),
   lintegral_eq_lintegral_meas_lt _ (f:=g) (Eventually.of_forall fun _=>invNN.mpr (nNN _)) (by dsimp [g]; fun_prop)]
  apply setLIntegral_mono' msIoi
  intro t ht
  have hset (a:Cc):{z:Cc | t<‖z-a‖⁻¹}=ball a t⁻¹ \ {a}:=by
   ext z
   by_cases hz:z=a
   · subst z; simp [ht.out.le]
   · have hpos:0<‖z-a‖:=normPosIff.mpr (sub_ne_zero.mpr hz)
     simp only [mem_ofPred_eq,Set.mem_sdiff,memBal,disEqNorm,mem_singleton_iff,hz,not_false_eq_true,and_true]
     rw [lt_inv_comm₀ ht.out hpos]
  have hzr:{z:Cc | t<g z}=ball 0 t⁻¹ \ {0}:=by simpa [g] using hset 0
  rw [show {z | t<f z}=_ from hset c,hzr,restApp (msBall.diff (measurableSet_singleton _)),
   restApp (msBall.diff (measurableSet_singleton _))]
  have heq:(ball (0:Cc) t⁻¹ \ {0})∩D=(ball 0 t⁻¹∩D) \ {0}:=by ext; simp; tauto
  rw [heq,measure_sdiff_null (measure_singleton _)]
  rcases le_total R t⁻¹ with h | h
  · rw [inter_eq_right.mpr (ball_subset_ball h)]
    exact (μMono interR).trans hE
  · rw [inter_eq_left.mpr (ball_subset_ball h)]
    exact (μMono (interL.trans sdiff_subset)).trans_eq (by simp)
 have hg:=rieszDiskIntegrable R
 have hg0:∀ᵐ z ∂volμ.restrict D,0≤g z:=Eventually.of_forall fun _=>invNN.mpr (nNN _)
 rw [←oRIntEqLintOR hg hg0,rieszDiskIntegral hR] at hcom
 have hf0 (z:Cc):0≤f z:=invNN.mpr (nNN _)
 have hf:IgOn f E:=by
  refine ⟨(show Measurable f by dsimp [f]; fun_prop).aestronglyMeasurable,?_⟩
  change (∫⁻ z in E,‖f z‖ₑ) < ⊤
  simp_rw [Real.enorm_eq_ofReal (hf0 _)]
  exact hcom.trans_lt ENNReal.ofReal_lt_top
 rw [←oRIntEqLintOR hf (Eventually.of_forall hf0)] at hcom
 exact ⟨hf,(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcom⟩
theorem summed_riesz_bound {ι:Type*} (s:Finset ι) (c:ι→Cc) {E:Set Cc} {R:Rr}
 (hR:0≤R) (hE:volμ E≤volμ (ball (0:Cc) R)):
 (∫ z in E,∑ i∈s,‖z-c i‖⁻¹)≤ s.card*(2*piR*R):=by
 rw [intFinSum]
 · exact (sumLe fun i _=>(riesz_potential_bound (c i) hR hE).2).trans_eq (by simp)
 · exact fun i _=>(riesz_potential_bound (c i) hR hE).1
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
section
end
section
theorem curve_length_measurable {a b:R} {γ γ':R→Cc} (hinj:InjOn γ (Icc a b))
 (hd:∀t∈Icc a b,hasDerAt γ (γ' t) t) (hc:conOn γ' (Icc a b))
 {T:Set R} (hm:MeasSet T) (hT:T⊆Icc a b):
 lenμ (γ '' T)=∫⁻ t in T,eReal ‖γ' t‖:=by
 let I:=Icc a b
 let f:I→Cc:=fun x=>γ x.val
 have hf:Continuous f:=contIffConDom.mp
  (show conOn γ I from fun x hx=>(hd x hx).continuousAt.continuousWithinAt)
 have he:=hf.measurableEmbedding hinj.injective
 let μ:=(lenμ.comap f).map ((↑):I→R)
 let ν:=((volμ:Measure R).withDensity (fun t=>eReal ‖γ' t‖)).restrict I
 have hμ {S:Set R} (hs:MeasSet S):μ S=lenμ (γ '' (I∩S)):=by
  rw [show μ S=_ from mapApp measSubCoe hs,
   Measure.comap_apply f he.injective (fun s h=>he.measurableSet_image.mpr h) _
    (hs.preimage measSubCoe)]
  simp only [f,←image_comp,compDef,←Subtype.image_preimage_coe I S]
 have hν {S:Set R} (hs:MeasSet S):ν S=∫⁻ t in I∩S,eReal ‖γ' t‖:=by
  dsimp only [ν]
  rw [restApp hs,withApp _ (hs.inter msIcc),inter_comm]
 have hI (x y:R) (hxy:Icc x y⊆I):
   lenμ (γ '' Icc x y)=∫⁻ t in Icc x y,eReal ‖γ' t‖:=by
  by_cases hh:x≤y
  · rw [hausdorffMeasure_one_image_Icc_eq_integral hh (hinj.mono hxy) (fun t ht=>hd t (hxy ht)) (hc.mono hxy),
     intLe hh,←integral_Icc_eq_integral_Ioc,
     oRIntEqLintOR ((hc.mono hxy).norm.integrableOn_compact isCompact_Icc) (Eventually.of_forall fun _=>nNN _)]
  · simp [Icc_eq_empty_of_lt (LtNotGe hh)]
 have hfin:lenμ (γ '' I)≠⊤:=by
  by_cases h:a≤b
  · rw [hausdorffMeasure_one_image_Icc_eq_integral h hinj hd hc]; exact realFin
  · simp [I,Icc_eq_empty_of_lt (LtNotGe h)]
 have heq:μ=ν:=by
  apply Measure.ext_of_Icc'
  · intro x y _
    rw [hμ msIcc]
    exact ((μMono (image_mono interL)).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  · intro x y _
    rw [hμ msIcc,hν msIcc]
    have hs:I∩Icc x y⊆I:=interL
    dsimp only [I] at hs ⊢
    rw [Icc_inter_Icc] at hs ⊢
    exact hI _ _ hs
 have h:=(hμ hm).symm.trans ((congrArg (fun m:Measure R=>m T) heq).trans (hν hm))
 rwa [inter_eq_right.mpr (show T⊆I from hT)] at h
end
section
noncomputable def regionalFiber (p:CP) (Ω:Set Cc) (t:R):ENN:=
 ((p-C (cExp ((t:Cc)*cI))).roots.map
  (Ω.indicator fun z=>eReal ‖dval p z‖⁻¹)).sum
private lemma arcChartMeasure {n:ℕ} (hn:1≤n) {p:CP} (hdeg:(degP p)=n)
 {u v:R} (huv:u≤v) (hsub:Icc u v⊆Ioo (0:R) (2*piR))
 {θ:R} (B:RegularBranchBall n p θ) (hball:Icc u v⊆ball θ B.δ)
 {T:Set R} (hm:MeasSet T) (hT:T⊆Icc u v)
 {Ω:Set Cc} (hΩ:MeasSet Ω):
 lenμ (arcSet p T∩Ω)=∫⁻ t in T,regionalFiber p Ω t:=by
 classical
 let e (t:R):=cExp ((t:Cc)*cI)
 let γ (j:Fin n) (t:R):=B.g j (e t)
 let d (j:Fin n) (t:R):=(dval p (γ j t))⁻¹*(e t*cI)
 have he (j) {t} (ht:t∈Icc u v):p.eval (γ j t)=e t:=B.hev j _ (hball ht)
 have hd (j) (t) (ht:t∈Icc u v):hasDerAt (γ j) (d j t) t:=by
  have h1:hasDerAt (fun s:R=>(s:Cc)*cI) cI t:=by
   simpa using (ofReaCLM.hasDerivAt (x:=t)).mul_const cI
  exact (B.hder j t (hball ht)).comp t ((Complex.hasDerivAt_exp _).comp t h1)
 have hc j:conOn (γ j) (Icc u v):=fun t ht=>(hd j t ht).continuousAt.continuousWithinAt
 have hdc j:conOn (d j) (Icc u v):=(((dP p).continuous.comp_continuousOn (hc j)).inv₀
   (fun t ht=>B.hdne j t (hball ht))).mul (by dsimp [e]; fun_prop)
 have htin {i j x y} (hx:x∈Icc u v) (hy:y∈Icc u v) (h:γ i x=γ j y):x=y:=
  expMulIInjonIoo (hsub hx) (hsub hy) ((he i hx).symm.trans ((congrArg p.eval h).trans (he j hy)))
 let g j (t:R):=γ j (projIcc u v huv t)
 have hg j:Continuous (g j):=(contIffConDom.mp (hc j)).comp continuous_projIcc
 have hext j {t} (ht:t∈Icc u v):g j t=γ j t:=by simp [g,projIcc_of_mem huv ht]
 let S j:=T∩g j ⁻¹' Ω
 have hs j:MeasSet (S j):=hm.inter (hΩ.preimage (hg j).measurable)
 have hst j:S j⊆Icc u v:=interL.trans hT
 have hj (j):InjOn (γ j) (Icc u v):=fun _ hx _ hy h=>htin hx hy h
 have hpie:arcSet p T∩Ω=⋃ j,γ j '' S j:=by
  ext z
  constructor
  · rintro ⟨⟨t,ht,heq⟩,hz⟩
    have hnz:p-C (e t)≠0:=by
     have hdeg:(p-C (e t)).natDegree=n:=by rw [degSubC,hdeg]
     intro h; rw [h,degZero] at hdeg; omega
    have hz':z∈(p-C (e t)).roots:=(inRoots hnz).mpr (by simpa [IsRoot,subEqZero] using heq)
    rw [B.hroots _ (hball (hT ht))] at hz'
    obtain ⟨j,_,h⟩:=mMem.mp hz'
    change γ j t=z at h
    exact memIUni.mpr ⟨j,t,⟨ht,by change g j t∈Ω; rwa [hext j (hT ht),h]⟩,h⟩
  · intro h
    obtain ⟨j,t,ht,rfl⟩:=memIUni.mp h
    exact ⟨⟨t,ht.1,he j (hst j ht)⟩,hext j (hst j ht) ▸ ht.2⟩
 have hdis:Pairwise (Function.onFun Disjoint fun j=>γ j '' S j):=by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  obtain rfl:=htin (hst j hy) (hst i hx) hyx
  exact hij (B.hinj _ (hball (hst i hx)) hyx.symm)
 let F j (t:R):=eReal ‖dval p (g j t)‖⁻¹
 have hF j:Measurable (F j):=by dsimp [F]; fun_prop
 have hfib (t) (ht:t∈T):regionalFiber p Ω t=∑ j,(g j ⁻¹' Ω).indicator (F j) t:=by
  unfold regionalFiber
  rw [B.hroots _ (hball (hT ht)),mapMap]
  change (∑ j,Ω.indicator _ (γ j t))=_
  apply sumEq rfl
  intro j _
  simp [indicator,F,hext j (hT ht)]
 rw [show arcSet p T∩Ω=_ from hpie,
  measure_iUnion hdis (fun j=>(hs j).image_of_continuousOn_injOn ((hc j).mono (hst j)) ((hj j).mono (hst j))),tsum_fintype]
 rw [setLConFun hm hfib,lintegral_finsetSum _ (fun j _=>(hF j).indicator (hΩ.preimage (hg j).measurable))]
 apply sumEq rfl
 intro j _
 rw [curve_length_measurable (hj j) (hd j) (hdc j) (hs j) (hst j),setLInd (hΩ.preimage (hg j).measurable)]
 rw [inter_comm (g j ⁻¹' Ω) T]
 apply setLConFun (hs j)
 intro t ht
 simp [F,hext j (hst j ht),d,e]
end
section
theorem regional_arclength {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic) (hd:(degP p)=n)
 {Ω:Set Cc} (hΩ:MeasSet Ω):
 lenμ (levelSet p∩Ω) =
 ∫⁻ t in Ioo (0:R) (2*piR),regionalFiber p Ω t:=by
 classical
 let I:=Ioo (0:R) (2*piR)
 let e (t:R):=cExp ((t:Cc)*cI)
 have hc:Continuous e:=by dsimp [e]; fun_prop
 let f:=I.domRestrict e
 have he:MeasurableEmbedding f:=conOn.measurableEmbedding msIoo hc.continuousOn expMulIInjonIoo
 let ρ:=(lenμ.restrict Ω).map p.eval
 let μ:=(ρ.comap f).map ((↑):I→R)
 let ν:=(volμ.withDensity (regionalFiber p Ω)).restrict I
 have ha (S:Set R):arcSet p S=p.eval ⁻¹' (e '' S):=by ext z; simp [arcSet,e,eq_comm]
 have meas {S:Set R} (hs:MeasSet S) (hS:S⊆I):MeasSet (e '' S):=
  hs.image_of_continuousOn_injOn hc.continuousOn (expMulIInjonIoo.mono hS)
 have hμ {S:Set R} (hs:MeasSet S):μ S=lenμ (arcSet p (I∩S)∩Ω):=by
  rw [show μ S=_ from mapApp measSubCoe hs,
   Measure.comap_apply f he.injective (fun s h=>he.measurableSet_image.mpr h) _
    (hs.preimage measSubCoe)]
  have hIm:f '' ((↑):I→R) ⁻¹' S=e '' (I∩S):=by
   rw [←Subtype.image_preimage_coe I S,image_image]; rfl
  have hE:=meas (msIoo.inter hs) (show I∩S⊆I from interL)
  rw [hIm,ha,show ρ (e '' (I∩S))=_ from mapApp p.continuous.measurable hE,
   restApp (hE.preimage p.continuous.measurable)]
 have hν {S:Set R} (hs:MeasSet S):ν S=∫⁻ t in I∩S,regionalFiber p Ω t:=by
  dsimp only [ν]
  rw [restApp hs,withApp _ (hs.inter msIoo),inter_comm]
 let Good:={t∈I | e t∉ critVals p}
 have loc (x:Good):∃V:Set R,IsOpen V∧(x:R)∈V∧μ.restrict V=ν.restrict V:=by
  obtain ⟨B⟩:=existsRegularbranchball hn hp hd x.val x.property.2
  have hope:IsOpen (I∩ball x.val B.δ):=isOpen_Ioo.inter isOpen_ball
  obtain ⟨r,hr,hrsub⟩:=isOpen_iff.mp hope x.val ⟨x.property.1,mem_ball_self B.hδ_pos⟩
  let V:=ball x.val (r/2)
  let J:=Icc (x.val-r/2) (x.val+r/2)
  have hJV:V⊆J:=by simpa [V,J,←Real.closedBall_eq_Icc] using (ball_subset_closedBall:V⊆disk x.val (r/2))
  have hJ:J⊆I∩ball x.val B.δ:=by
   rw [show J=disk x.val (r/2) by rw [Real.closedBall_eq_Icc]]
   exact (closedBall_subset_ball (by linarith:r/2<r)).trans hrsub
  refine ⟨V,isOpen_ball,mem_ball_self (half_pos hr),?_⟩
  ext S hS
  rw [restApp hS,restApp hS,hμ (hS.inter isOpen_ball.measurableSet),hν (hS.inter isOpen_ball.measurableSet)]
  have hs:I∩(S∩V)⊆J:=interR.trans (interR.trans hJV)
  exact arcChartMeasure hn hd (u:=x.val-r/2) (v:=x.val+r/2) (by linarith) (hJ.trans interL) B (hJ.trans interR)
   (msIoo.inter (hS.inter isOpen_ball.measurableSet)) hs hΩ
 choose V hV hv hrest using loc
 obtain ⟨K,hK,hcover⟩:=isOpIUnCou V hV
 let W:=⋃ i∈K,V i
 have hW:MeasSet W:=(isOpen_biUnion (fun i _=>hV i)).measurableSet
 have hgoo:Good⊆W:=by
  intro x hx
  change x∈⋃ i∈K,V i
  rw [hcover]; exact memIUni.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩
 have hbad:(I∩Wᶜ).Finite:=(badAnglesFinite hn hp hd le_rfl le_rfl).subset (by
  intro x hx; exact ⟨hx.1,by_contra fun h=>hx.2 (hgoo ⟨hx.1,h⟩)⟩)
 have hzμ:μ Wᶜ=0:=by
  rw [hμ hW.compl,ha]
  exact hausdorffMeasure_one_finite_eq_zero ((finitePreimageEval hn hp hd (hbad.image e)).subset interL)
 have hzν:ν Wᶜ=0:=by
  rw [hν hW.compl]; exact setLMeaZer _ _ (hbad.measure_zero _)
 have heq:=(Measure.restrict_biUnion_congr (μ:=μ) (ν:=ν) hK).mpr (fun i _=>hrest i)
 change μ.restrict W=ν.restrict W at heq
 rw [restEqSelOfAeMem (ae_iff.mpr hzμ),restEqSelOfAeMem (ae_iff.mpr hzν)] at heq
 have htot:=(hμ MeasSet.univ).symm.trans ((congrArg (fun m:Measure R=>m univ) heq).trans (hν MeasSet.univ))
 rw [inter_univ] at htot
 have harc:arcSet p I=ᵐ[lenμ] levelSet p:=by
  exact arcAeLevel hn hp hd
 exact (measure_congr (harc.inter (EventuallyEq.rfl (f:=Ω)))).symm.trans htot
end
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
section
noncomputable def poleDefect (a b z:Cc):R:=
 ‖(z-a)⁻¹‖+‖(z-b)⁻¹‖-‖(z-a)⁻¹+(z-b)⁻¹‖
private lemma poleDefectNonneg (a b z:Cc):0≤poleDefect a b z:=
 subNN.mpr (normAddLe ..)
private lemma poleDefectFraction {z:Cc} (hz:z≠0) (hz':z-1≠0):
 poleDefect 0 1 z=(‖z‖+‖z-1‖-‖z+(z-1)‖)/(‖z‖*‖z-1‖):=by
 simp only [poleDefect,sub_zero,show z⁻¹+(z-1)⁻¹=(z+(z-1))/(z*(z-1)) by field_simp; ring,
  normDiv,norm_inv,normMul]
 field_simp [normNeZeroIff.mpr hz,normNeZeroIff.mpr hz']; ring
private lemma normalizedPoledefectIntegrable:Integrable (poleDefect 0 1):=by
 let D:=ball (0:Cc) 2
 have hms:Measurable (poleDefect 0 1):=by unfold poleDefect; fun_prop
 have hnea:IgOn (poleDefect 0 1) D:=by
  have h (a:Cc):=(riesz_potential_bound a (by norm_num:0≤(2:R)) (E:=D) le_rfl).1
  refine ((h 0).add (h 1)).mono' hms.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
  rw [rAbs,absNN (poleDefectNonneg ..)]
  simp only [poleDefect,norm_inv,Pi.add_apply]
  linarith [nNN ((z-0)⁻¹+(z-1)⁻¹)]
 have hfar:IgOn (poleDefect 0 1) Dᶜ:=by
  have hi:Integrable (fun z:Cc=>(1+‖z‖)^(-(3:R))):=integrable_one_add_norm (by norm_num)
  refine (hi.const_mul 16).integrableOn.mono' hms.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (show MeasSet Dᶜ from msBall.compl)] with z hz
  have h2:2≤‖z‖:=by simpa [D,memBal] using hz
  have h3:‖z‖≤‖z-1‖+1:=by simpa using normAddLe (z-1) (1:Cc)
  have h4:‖z‖≤‖z+(z-1)‖:=by
   have H:=normAddLe (z+(z-1)) (1:Cc)
   rw [show z+(z-1)+1=2*z by ring,normMul] at H
   norm_num at H; linarith
  have hz0:0<‖z‖:=by linarith
  have hz1:0<‖z-1‖:=by linarith
  have H:=parallelogram_law_with_norm R z (z-1)
  rw [show z-(z-1)=1 by ring,norm_one] at H
  let N:=‖z‖+‖z-1‖-‖z+(z-1)‖
  have hN:0≤N:=subNN.mpr (normAddLe ..)
  have hN':N*‖z‖≤1:=calc
   _≤N*((‖z‖+‖z-1‖)+‖z+(z-1)‖):=by gcongr; linarith [nNN (z+(z-1))]
   _≤1:=by dsimp [N]; nlinarith [sqNN (‖z‖-‖z-1‖)]
  rw [rAbs,absNN (poleDefectNonneg ..),poleDefectFraction (normPosIff.mp hz0) (normPosIff.mp hz1)]
  change N/(‖z‖*‖z-1‖)≤16*(1+‖z‖)^(-(3:R))
  rw [rPowNeg (by positivity),show (1+‖z‖)^(3:R)=(1+‖z‖)^3 by norm_cast]
  calc
   N/(‖z‖*‖z-1‖)≤(1/‖z‖)/(‖z‖*(‖z‖/2)):=by
    gcongr
    · exact (leDivI hz0).mpr hN'
    · linarith
   _=2/‖z‖^3:=by ring
   _≤16/(1+‖z‖)^3:=by
    rw [divLeDivIff₀ (by positivity) (by positivity)]
    have hpow:(1+‖z‖)^3≤(2*‖z‖)^3:=by gcongr; linarith
    nlinarith
   _=_:=by ring
 simpa using (integrableOn_union.mpr ⟨hnea,hfar⟩)
end
section
private lemma normalizedPoledefectPositive {r:R} (hr:0<r):
 0 < ∫ z in ball (0:Cc) r,poleDefect 0 1 z:=by
 let t:=min (r/2) (1/4)
 have ht:0<t:=lt_min (half_pos hr) (by norm_num)
 have ht':t≤1/4:=minLeR ..
 have hz:(t:Cc)≠0:=oRNeZero.mpr ht.ne'
 have hz':(t:Cc)-1≠0:=by
  rw [←oROne,←oRSub]
  exact oRNeZero.mpr (by linarith)
 have hpos:0<poleDefect 0 1 (t:Cc):=by
  rw [poleDefectFraction hz hz',←oROne,←oRSub,←oRAdd]
  simp only [cReal,rAbs,absPos ht,abs_of_neg (show t-1<0 by linarith),
   abs_of_neg (show t+(t-1)<0 by linarith)]
  apply div_pos <;> nlinarith [mul_pos ht (show 0<1-t by linarith)]
 have hc:conAt (poleDefect 0 1) (t:Cc):=by
  unfold poleDefect; simp only [sub_zero]; fun_prop (disch:=assumption)
 have hb:(t:Cc)∈ball (0:Cc) r:=by
  simp only [memBal,dist_zero_right,cReal,rAbs,absPos ht]
  linarith [show t≤ r/2 from min_le_left ..]
 apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (poleDefectNonneg 0 1))
   normalizedPoledefectIntegrable.integrableOn).mpr
 apply Measure.measure_pos_of_mem_nhds
 exact inter_mem (hc.eventually_ne hpos.ne') (isOpen_ball.mem_nhds hb)
private lemma poleDefectAffineIntegral (a k:Cc) (hk:k≠0) {T:Set Cc} (hT:MeasSet T):
 (∫ z in (fun x=>a+k*x) '' T,poleDefect a (a+k) z)=‖k‖*∫ w in T,poleDefect 0 1 w:=by
 have hd (x:Cc):hasDerAt (fun y=>a+k*y) k x:=by
  simpa using ((hasDerivAt_id x).const_mul k).const_add a
 have hi:Function.Injective (fun x:Cc=>a+k*x):=fun _ _ h=>mul_left_cancel₀ hk (add_left_cancel h)
 have H:=integral_image_eq_integral_abs_det_fderiv_smul volμ hT
  (fun x (_:x∈T)=>((hd x).hasFDerivAt.restrictScalars R).hasFDerivWithinAt) hi.injOn (poleDefect a (a+k))
 simp [ContinuousLinearMap.det,detRes,normCxEq,
  normSqEq] at H
 rw [H,←intCMul]
 apply setIConFun hT
 intro x _
 simp [poleDefect,show a+k*x-(a+k)=k*(x-1) by ring,←add_mul,field]
theorem averaged_pole_defect {C:R} (hC:0<C):
 ∃l>(0:R),∃u:R,∀{z₀ a b:Cc} {r:R},0<r→
 a∈ball z₀ (r/2)→b∈ball z₀ (C*r)→
 l*‖b-a‖≤(∫ z in ball z₀ r,poleDefect a b z)∧
 (∫ z in ball z₀ r,poleDefect a b z)≤u*‖b-a‖:=by
 let s:=(2*(C+1))⁻¹
 have hs:0<s:=by dsimp [s]; positivity
 refine ⟨_,normalizedPoledefectPositive hs,∫ w,poleDefect 0 1 w,?_⟩
 intro z₀ a b r hr ha hb
 let k:=b-a
 by_cases hk:k=0
 · have he:b=a:=subEqZero.mp hk
   subst b
   have hz (z:Cc):poleDefect a a z=0:=by
    simp [poleDefect,←two_mul]
   simp [hz]
 have hab:‖k‖≤(C+1)*r:=calc
  _≤‖b-z₀‖+‖a-z₀‖:=by simpa [k] using normSubLe (b-z₀) (a-z₀)
  _≤_:=by rw [memBal,disEqNorm] at ha hb; nlinarith
 have hsc:s*‖k‖≤ r/2:=by
  dsimp [s]; rw [inv_mul_eq_div,divLeI (by positivity)]; linarith
 let f (x:Cc):=a+k*x
 let T:=f ⁻¹' ball z₀ r
 have hT:MeasSet T:=msBall.preimage (by dsimp [f]; fun_prop)
 have hf:f '' T=ball z₀ r:=by
  apply image_preimage_eq_of_subset
  intro z _
  exact ⟨(z-a)/k,by dsimp [f]; field_simp; ring⟩
 have hsub:ball (0:Cc) s⊆T:=by
  intro z hz
  rw [memBal,dist_zero_right] at hz
  change dist (a+k*z) z₀<r
  rw [disEqNorm,show a+k*z-z₀=k*z+(a-z₀) by ring]
  refine (normAddLe ..).trans_lt ?_
  rw [normMul]
  rw [memBal,disEqNorm] at ha
  nlinarith [mlL hz.le (nNN k)]
 have H:=poleDefectAffineIntegral a k hk hT
 rw [show (fun x=>a+k*x) '' T=_ from hf,show a+k=b by dsimp [k]; ring] at H
 rw [H]
 constructor
 · rw [mulComm _ ‖b-a‖]
   apply mlL _ (nNN _)
   exact setIMonSet normalizedPoledefectIntegrable.integrableOn
    (Eventually.of_forall (poleDefectNonneg 0 1)) hsub.eventuallyLE
 · rw [mulComm _ ‖b-a‖]
   exact mlL (setILeInt normalizedPoledefectIntegrable
    (Eventually.of_forall (poleDefectNonneg 0 1))) (nNN _)
end
section
open Finset
theorem disk_pole_dispersion_bound {C:Rr} (hC:0<C):
 ∃l>(0:Rr),∀{ι:Type} [Fintype ι] [DecidableEq ι] {k:ℕ},
 Fintype.card ι=k+1→∀(c:ι→Cc) (I J:Finset ι) {z₀:Cc} {r R:Rr} {E:Set Cc},
 0<r→0≤R→ball z₀ r⊆E→volμ E≤volμ (ball (0:Cc) R)→
 (∀i∈I,c i∈ball z₀ (r/2))→(∀j∈J,c j∈ball z₀ (C*r))→
 l*(∑ i∈I,∑ j∈J,‖c j-c i‖)≤
 (2*k:Rr)*((k+1:Rr)*(2*piR*R) - ∫ z in E,‖∑ i,(z-c i)⁻¹‖):=by
 obtain ⟨l,hl,_,H⟩:=averaged_pole_defect hC
 refine ⟨l,hl,?_⟩
 intro ι _ _ k hk c I J z₀ r R E hr hR hE harea hi hj
 let v (i:ι) (z:Cc):=(z-c i)⁻¹
 have hv i:IgOn (v i) E:=by
  refine (riesz_potential_bound (c i) hR harea).1.mono' (by dsimp [v]; fun_prop) (Eventually.of_forall fun z=>?_)
  simp [v]
 have hd i j:IgOn (poleDefect (c i) (c j)) E:=((hv i).norm.add (hv j).norm).sub ((hv i).add (hv j)).norm
 have hadd (i j:ι) (hx:i∈I) (hy:j∈J):
   l*‖c j-c i‖≤∫ z in E,poleDefect (c i) (c j) z:=
  (H hr (hi i hx) (hj j hy)).1.trans (setIMonSet (hd i j)
    (Eventually.of_forall (poleDefectNonneg (c i) (c j))) hE.eventuallyLE)
 have hpt (z:Cc):
   (∑ i∈I,∑ j∈J,poleDefect (c i) (c j) z)≤
   (2*k:Rr)*((∑ i,‖v i z‖)-‖∑ i,v i z‖):=by
  calc
   _≤∑ i,∑ j,poleDefect (c i) (c j) z:=by
    exact (sumLe (fun _ _=>sum_le_univ_sum_of_nonneg fun _=>poleDefectNonneg ..)).trans
     (sum_le_univ_sum_of_nonneg fun _=>Finset.sum_nonneg fun _ _=>poleDefectNonneg ..)
   _=∑ i,∑ j∈univ.erase i,poleDefect (c i) (c j) z:=by
    apply sumEq rfl
    intro i _
    rw [←sum_erase_add _ _ (mem_univ i)]
    simp [poleDefect,←two_mul]
   _≤_:=pairwise_triangle_defect hk (fun i=>v i z)
 have h1:=igSum univ (fun i _=>(hv i).norm)
 have h2:=(igSum univ (fun i _=>hv i)).norm
 have HB:=intMon (igSum I (fun i _=>igSum J (fun j _=>hd i j)))
  ((h1.sub h2).const_mul (2*k:Rr)) hpt
 rw [intCMul] at HB
 simp only [Pi.sub_apply] at HB
 rw [integral_sub h1 h2,intFinSum I (fun i _=>igSum J (fun j _=>hd i j))] at HB
 have hrow i:=intFinSum (μ:=volμ.restrict E) J (fun j (_:j∈J)=>hd i j)
 simp_rw [hrow] at HB
 calc
  _=∑ i∈I,∑ j∈J,l*‖c j-c i‖:=by simp_rw [mul_sum]
  _≤_:=(sumLe fun i hx=>sumLe fun j hy=>hadd i j hx hy).trans (HB.trans (by
   apply mlL _ (by positivity)
   apply sub_le_sub_right
   simpa only [card_univ,hk,castAdd,castOne,norm_inv,v] using summed_riesz_bound univ c hR harea))
end
section
theorem projection_count_lower {E:Set Cc} (hE:MeasSet E) {f:Cc→R}
 (hf:lipWit 1 f) (F:R→Finset Cc)
 (hF:∀r z,z∈F r→z∈E∧f z=r):
 (∫⁻ r,((F r).card:ENN))≤lenμ E:=by
 classical
 obtain ⟨A,hA,hsep⟩:=MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Cc
 let tag (n:ℕ) (x:Cc) (j:Fin n):=A x j
 have htag n:Measurable (tag n):=measurable_pi_lambda _ (fun j=>(measurable_pi_apply j.val).comp hA)
 let cell n (v:Fin n→Bool):=E∩tag n ⁻¹' {v}
 have hm n v:MeasSet (cell n v):=hE.inter ((measurableSet_singleton v).preimage (htag n))
 have hdis n:Pairwise (Function.onFun Disjoint (cell n)):=by
  intro i j hij; apply disjoint_left.mpr
  intro z hi hj; exact hij (hi.2.symm.trans hj.2)
 have hcov n:(⋃ v,cell n v)=E:=by
  ext x; exact ⟨fun h=>(memIUni.mp h).elim (fun _ hv=>hv.1),fun h=>memIUni.mpr ⟨tag n x,h,rfl⟩⟩
 let S n v:=toMeasurable volμ (f '' cell n v)
 let w n (v:Fin n→Bool):=(S n v).indicator (fun _:R=>(1:ENN))
 let W n (r:R):=∑ v,w n v r
 have hw n v:Measurable (w n v):=measCst.indicator (measurableSet_toMeasurable ..)
 have hW n:Measurable (W n):=Finset.measurable_fun_sum _ (fun v _=>hw n v)
 have hbd n:(∫⁻ r,W n r)≤lenμ E:=by
  dsimp only [W]
  rw [lintegral_finsetSum _ (fun v _=>hw n v),←hcov n,measure_iUnion (hdis n) (hm n),tsum_fintype]
  apply sumLe
  intro v _
  dsimp only [w]
  rw [lintInd (measurableSet_toMeasurable ..)]
  simpa [S,hMeasReal] using hf.hausdorffMeasure_image_le (d:=1) zeroLeOne (cell n v)
 have heve (r:R):∀ᶠ n:ℕ in atTop,((F r).card:ENN)≤W n r:=by
  have hpai (x y:Cc):∀ᶠ n:ℕ in atTop,tag n x=tag n y→x=y:=by
   by_cases h:x=y
   · exact Eventually.of_forall fun _ _=>h
   obtain ⟨j,hj⟩:∃j,A x j≠A y j:=not_forall.mp (fun h'=>h (hsep (funext h')))
   filter_upwards [evenGtAtT j] with n hn H
   exact (hj (congrFun H ⟨j,hn⟩)).elim
  have Hp:∀ᶠ n:ℕ in atTop,∀x∈F r,∀y∈F r,tag n x=tag n y→x=y:=
   (F r).eventually_all.mpr (fun x _=>(F r).eventually_all.mpr (fun y _=>hpai x y))
  filter_upwards [Hp] with n hn
  have htag1 (x) (hx:x∈F r):w n (tag n x) r=1:=by
   apply indMem
   obtain ⟨hxE,hxr⟩:=hF r x hx
   exact subset_toMeasurable _ _ ⟨x,⟨hxE,rfl⟩,hxr⟩
  calc
   _=∑ x∈F r,w n (tag n x) r:=by simp [sumEq rfl (fun x hx=>htag1 x hx)]
   _=∑ v∈(F r).image (tag n),w n v r:=by rw [Finset.sum_image (fun x hx y hy h=>hn x hx y hy h)]
   _≤_:=Finset.sum_le_univ_sum_of_nonneg (f:=fun v=>w n v r) (fun _=>bot_le)
 calc
  _≤∫⁻ r,liminf (fun n=>W n r) atTop:=lintegral_mono (fun r=>le_liminf_of_le (by isBoundedDefault) (heve r))
  _≤liminf (fun n=>∫⁻ r,W n r) atTop:=lintegral_liminf_le hW
  _≤_:=liminf_le_of_frequently_le' (Eventually.of_forall hbd).frequently
end
section
open Real
theorem stokes_phase_primitive:
 ∃F:R→R,Function.Periodic F (2*piR)∧
 ∀t:R,hasDerAt F (max (-cosR t) 0-1/piR) t:=by
 let f (t:R):=max (-cosR t) 0
 have hf:Continuous f:=by dsimp [f]; fun_prop
 have hp:Function.Periodic f (2*π):=by intro x; simp [f,cos_add_two_pi]
 have h₁:(∫ x in -(π/2)..π/2,f x)=0:=by
  calc
   _=∫ _ in -(π/2)..π/2,(0:R):=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [piPos])]
    exact fun x hx=>max_eq_right (neg_nonpos.mpr (cos_nonneg_of_mem_Icc hx))
   _=_:=by simp
 have h₂:(∫ x in π/2..π+π/2,f x)=2:=by
  calc
   _=∫ x in π/2..π+π/2,-cos x:=by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith [piPos])]
    exact fun x hx=>max_eq_left (neg_nonneg.mpr (cos_nonpos_of_pi_div_two_le_of_le hx.1 hx.2))
   _=_:=by rw [intervalIntegral.integral_neg,integral_cos,sin_add]; norm_num
 have hful:=hp.intervalIntegral_add_eq (0:R) (-(π/2))
 rw [zero_add,show -(π/2)+2*π=π+π/2 by ring,
  ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-(π/2)) (π/2)) (hf.intervalIntegrable (π/2) (π+π/2)),h₁,h₂,zero_add] at hful
 let g (x:R):=f x-1/π
 have hg:Continuous g:=hf.sub contCst
 have hgp:Function.Periodic g (2*π):=fun x=>by simp [g,hp x]
 have hzr:(∫ x in (0:R)..2*π,g x)=0:=by
  rw [show g=(fun x=>f x-1/π) from rfl,intervalIntegral.integral_sub (hf.intervalIntegrable _ _) inteCon,
   hful,intCst,sub_zero,smulEqMul]; field_simp; ring
 refine ⟨fun t=>∫ x in (0:R)..t,g x,?_,fun t=>intervalIntegral.integral_hasDerivAt_right
   (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt⟩
 intro t
 simpa [hzr] using hgp.intervalIntegral_add_eq_add 0 t hg.intervalIntegrable
end
section
open Complex
open scoped ComplexConjugate
noncomputable section
private def reflectedFactor (R:Rr) (d:Cc):CP:=
 if ‖d‖≤R then C (R:Cc)+C (conj d)*X else C d+C (R:Cc)*X
private lemma reflectedFactorZero {R:Rr} (hR:0≤R) (d:Cc):
 ‖(reflectedFactor R d).eval 0‖=max R ‖d‖:=by
 by_cases h:‖d‖≤R
 · simp [reflectedFactor,h,absNN hR]
 · simp [reflectedFactor,h,max_eq_right (le_of_not_ge h)]
private lemma reflectedFactorBoundary (R:Rr) (d u:Cc) (hu:‖u‖=1):
 ‖(reflectedFactor R d).eval u‖=‖d+(R:Cc)*u‖:=by
 by_cases h:‖d‖≤R
 · have hu':u*conj u=1:=by
     rw [mulConj,←sqNorm,hu]; norm_num
   have he:(R:Cc)+conj d*u=u*conj (d+(R:Cc)*u):=by
     simp only [map_add,map_mul,conj_ofReal]
     linear_combination -(R:Cc)*hu'
   simp only [reflectedFactor,if_pos h,eval_add,eval_C,eval_mul,eval_X,he,normMul,hu,OneMul,normCon]
 · simp [reflectedFactor,h]
theorem polynomial_circle_product_bound (q:CP) (b:Cc) {R M:Rr} (hR:0<R)
 (hM:∀w∈sphere b R,‖q.eval w‖≤M):
 ‖q.leadingCoeff‖*(q.roots.map (fun c=>max R ‖b-c‖)).prod≤M:=by
 let g:=C q.leadingCoeff*(q.roots.map (fun c=>reflectedFactor R (b-c))).prod
 have ge (u:Cc):‖g.eval u‖=‖q.leadingCoeff‖ *
     (q.roots.map (fun c=>‖(reflectedFactor R (b-c)).eval u‖)).prod:=by
   simp only [g,eval_mul,eval_C,normMul]
   congr 1
   induction q.roots using inductionM with
   | empty=>simp
   | cons c t ih=>simp [ih]
 have h0:‖g.eval 0‖≤M:=by
   apply Complex.norm_le_of_forall_mem_frontier_norm_le (U:=ball (0:Cc) 1)
     isBounded_ball g.differentiable.diffContOnCl
   · intro u hu
     have hus:=frontier_ball_subset_sphere hu
     have hu':‖u‖=1:=by simpa using hus
     have h:=hM (b+(R:Cc)*u) (by simp [hu',absPos hR])
     rw [(algSplit q).eval_eq_prod_roots,normMul] at h
     rw [ge]
     convert h using 1
     congr 1
     induction q.roots using inductionM with
     | empty=>simp
     | cons c t ih=>
       simp only [mCons,pCons,normMul,←ih,
        reflectedFactorBoundary R _ u hu']
       rw [show b-c+(R:Cc)*u=b+(R:Cc)*u-c by ring]
   · exact subset_closure (mem_ball_self (by norm_num))
 simpa only [ge,reflectedFactorZero hR.le] using h0
private lemma shiftedRootBound (r d:R) (hr:0≤ r) (hd:0<d) (u c:Cc) (hu:‖u‖=1):
 ‖(r:Cc)*u-c‖≤ rExp ((32*‖c‖-d)/(r+4*d)) *
 max d ‖((r+2*d:R):Cc)*u-c‖:=by
 let b:=((r+2*d:R):Cc)*u
 let D:=max d ‖b-c‖
 have hb:‖b‖=r+2*d:=by rw [show b=_ from rfl,normMul,cReal,rAbs,absNN (by positivity:0≤ r+2*d),hu,mul_one]
 have hD:‖b-c‖≤D:=LeMaxR ..
 have hdD:d≤D:=LeMaxL ..
 have hD0:=hd.trans_le hdD
 have hB:0<r+2*d:=by positivity
 have hT:0<r+4*d:=by positivity
 change _≤_*D
 apply le_trans _ (mlR (addOneExp _) hD0.le)
 by_cases h:4*‖c‖≤ r+2*d
 · have hnc:2*‖c‖≤D:=by
     have:=normSubNormLe b c
     rw [hb] at this
     linarith
   have hid:((r+2*d:R):Cc)*((r:Cc)*u-c) =
       (r:Cc)*(b-c)-((2*d:R):Cc)*c:=by simp [b]; ring
   have htri:=normSubLe ((r:Cc)*(b-c)) (((2*d:R):Cc)*c)
   rw [←hid] at htri
   simp only [normMul,cReal,rAbs,absNN hr,
     absPos hB] at htri
   norm_num [absPos hd] at htri
   have hsm:(r+2*d)*‖(r:Cc)*u-c‖≤(r+d)*D:=by
     nlinarith [mlL hD hr,mlL hnc hd.le]
   have h1:‖(r:Cc)*u-c‖≤((r+d)/(r+2*d))*D:=by
     rw [div_mul_eq_mul_div,leDivI hB]; linarith
   refine h1.trans (mlR ?_ hD0.le)
   rw [divLeI hB]
   field_simp
   nlinarith [mulNN (nNN c) hB.le,sqNN d]
 · have hz:‖(r:Cc)*u-b‖=2*d:=by
     rw [show (r:Cc)*u-b=-((2*d:R):Cc)*u by dsimp [b]; push_cast; ring]
     simp [hu,hd.le]
   have H:=norm_sub_le_norm_sub_add_norm_sub ((r:Cc)*u) b c
   rw [hz] at H
   apply (show ‖(r:Cc)*u-c‖≤3*D by linarith).trans
   apply mlR _ hD0.le
   suffices 2≤(32*‖c‖-d)/(r+4*d) by linarith
   rw [leDivI hT]
   linarith
private lemma shiftedProductBound (t:Multiset Cc) (r d:R) (hr:0≤ r)
 (hd:0<d) (u:Cc) (hu:‖u‖=1):
 ‖(t.map (fun c=>(r:Cc)*u-c)).prod‖≤
 rExp ((32*(t.map norm).sum-t.card*d)/(r+4*d)) *
 (t.map (fun c=>max d ‖((r+2*d:R):Cc)*u-c‖)).prod:=by
 induction t using inductionM with
 | empty=>simp
 | cons c t ih=>
   simp only [mCons,pCons,sCons,
    cCons,castAdd,castOne,normMul]
   have e:(32*(‖c‖+(t.map norm).sum)-((t.card:R)+1)*d)/(r+4*d) =
       (32*‖c‖-d)/(r+4*d)+(32*(t.map norm).sum-t.card*d)/(r+4*d):=by ring
   rw [e,Real.exp_add]
   exact (mulLeMul (shiftedRootBound r d hr hd u c hu) ih (nNN _)
     (mulNN (expPos _).le (hd.le.trans (LeMaxL ..)))).trans_eq (by ring)
theorem improved_cauchy_bound (p:CP) (z:Cc) {d M:Rr} (hd:0<d)
 (hM:∀w∈ball z (4*d),‖p.eval w‖≤M):
 ‖(dP p).eval z‖≤ rExp ((32*mass p-(dP p).natDegree*d)/
 (‖z‖+4*d))*(2*M/d):=by
 obtain ⟨u,hu,hzu⟩:∃u:Cc,‖u‖=1∧(‖z‖:Cc)*u=z:=by
   by_cases hz:z=0
   · exact ⟨1,norm_one,by simp [hz]⟩
   · refine ⟨z/(‖z‖:Cc),by simp [normNeZeroIff.mpr hz],?_⟩
     field_simp [normNeZeroIff.mpr hz]
 let b:=((‖z‖+2*d:Rr):Cc)*u
 have hb:dist b z=2*d:=by
   rw [disEqNorm,show b-z=((2*d:Rr):Cc)*u by
     dsimp [b]; push_cast; linear_combination hzu]
   simp [hu,hd.le]
 have hbd:∀w∈sphere b d,‖(dP p).eval w‖≤2*M/d:=by
   intro w hw
   have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
     (f:=p.eval) (c:=w) (R:=d/2) (by positivity) p.differentiable.diffContOnCl
     (fun v hv=>hM v (by
       rw [memBal]; rw [mem_sphere] at hw hv
       linarith [disTri v w z,disTri w b z]))
   rw [(p.hasDerivAt w).deriv] at h
   convert h using 1
   ring
 have HC:=polynomial_circle_product_bound (dP p) b hd hbd
 have H:=shiftedProductBound (dP p).roots ‖z‖ d (nNN _) hd u hu
 rw [hzu,←(algSplit (dP p)).natDegree_eq_card_roots] at H
 change ‖_‖≤ rExp ((32*mass p-_)/_)*(_:Rr) at H
 rw [(algSplit (dP p)).eval_eq_prod_roots,normMul]
 calc
   _≤_:=mlL H (nNN _)
   _=_:=mulLComm _ _ _
   _≤_:=mlL HC (expPos _).le
end
end
section
noncomputable section
def rootMean (t:Multiset Cc):Cc:=t.sum/t.card
def rootDispersion (t:Multiset Cc):R:=(t.map (fun c=>‖c-rootMean t‖)).sum
private lemma sumDistShift (t:Multiset Cc) (a b:Cc):
 (t.map (fun c=>‖c-a‖)).sum≤(t.map (fun c=>‖c-b‖)).sum+t.card*‖b-a‖:=by
 induction t using inductionM with
 | empty=>simp
 | cons c t ih=>
   simp only [mCons,sCons,cCons,castAdd,castOne]
   linarith [norm_sub_le_norm_sub_add_norm_sub c b a]
private lemma cardMulNormMean (t:Multiset Cc):(t.card:R)*‖rootMean t‖=‖t.sum‖:=by
 by_cases h:t.card=0
 · have:=Multiset.card_eq_zero.mp h; simp [this]
 · simp only [rootMean,normDiv,cNat]
   field_simp [h]
theorem centered_dispersion_split (inside outside:Multiset Cc)
 (hc:(inside+outside).sum=0):
 ((inside+outside).map norm).sum≤ rootDispersion inside+2*(outside.map norm).sum:=by
 have h:=sumDistShift inside 0 (rootMean inside)
 simp only [sub_zero,cardMulNormMean] at h
 have he:inside.sum=-outside.sum:=eq_neg_of_add_eq_zero_left (by simpa using hc)
 rw [he,norm_neg] at h
 simp only [mapAdd,sumAdd]
 unfold rootDispersion
 linarith [normMulSumLe outside]
theorem critical_mass_dispersion_split {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+2) (hc:p.coeff (k+1)=0) (r:R):
 mass p≤ rootDispersion ((dP p).roots.filter (fun c=>‖c‖<r)) +
 2*(((dP p).roots.filter (fun c=>¬ ‖c‖<r)).map norm).sum:=by
 let t:=(dP p).roots
 have h:=filterAddNot (fun c:Cc=>‖c‖<r) t
 simpa only [h,mass,t] using centered_dispersion_split _ _
   (show (t.filter (fun c=>‖c‖<r)+t.filter (fun c=>¬ ‖c‖<r)).sum=0 by
     rw [h]; exact critical_sum_zero hp hd hc)
end
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
open Complex
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
private lemma innerLogSpeed (z v:Cc) (hz:z≠0):
 (inner R z v)=‖z‖^2*(v/z).re:=by
 rw [real_inner_eq_re_inner Cc,Complex.div_re,sqNorm]
 change (v*conj z).re=_
 simp only [mulRe,Complex.conj_re,Complex.conj_im]
 field_simp [(Complex.normSq_eq_zero.not.mpr hz)]
 ring
theorem radial_branch_speed {p:CP} {γ:R→Cc} {v:Cc} {r:R} (hr:0<r)
 (hd:hasDerAt γ v r) (hrad:∀ᶠ t in 𝓝 r,‖γ t‖=t)
 (hcurve:∀ᶠ t in 𝓝 r,‖p.eval (γ t)‖=1) (hreg:dval p (γ r)≠0):
 ‖v‖=|sinR (arg (p.eval (γ r)/(γ r*dval p (γ r))))|⁻¹:=by
 let z:=γ r
 let w:=ev z p/(z*dval p z)
 let q:=dval p z*v/ev z p
 have hz:‖z‖=r:=hrad.self_of_nhds
 have hp:‖ev z p‖=1:=hcurve.self_of_nhds
 have hz0:z≠0:=normNeZeroIff.mp (hz.trans_ne hr.ne')
 have hp0:ev z p≠0:=normNeZeroIff.mp (hp.trans_ne OneNeZero)
 have h1:hasDerAt (fun t:R=>t^2) (2*(inner R z v)) r:=hd.norm_sq.congr_of_eventuallyEq
   (hrad.mono fun t ht=>by simp [ht])
 have h2:=h1.unique (hasDerivAt_pow 2 r)
 have h3:hasDerAt (fun _:R=>(1:R)) (2*(inner R (ev z p) (dval p z*v))) r:=
   ((p.hasDerivAt z).comp r hd).norm_sq.congr_of_eventuallyEq
     (hcurve.mono fun t ht=>by simp [ht])
 have h4:=h3.unique (hasDerAtC r (1:R))
 rw [innerLogSpeed _ _ hp0,hp] at h4
 have hq:q.re=0:=by dsimp [q]; linarith
 rw [innerLogSpeed _ _ hz0,hz] at h2
 norm_num at h2
 have hqv:q*w=v/z:=by
   have hn:dval p z≠0:=hreg
   dsimp [q,w]; field_simp [hp0,hz0,hn]
 have hdot:=congrArg re hqv
 simp only [mul_re,hq,zero_mul,zero_sub] at hdot
 have hpro:r*(q.im*w.im)=-1:=by
   rw [←hdot] at h2
   apply (mul_left_cancel₀ hr.ne' (b:=r*(q.im*w.im)) (c:=-1))
   nlinarith only [h2]
 have habs:=congrArg abs hpro
 simp only [abs_mul,absPos hr,abs_neg,abs_one] at habs
 have hwim:w.im≠0:=by intro h; simp [h] at hpro
 have hnq:‖q‖=|q.im|:=by
   rw [show q=(q.im:Cc)*I by apply Complex.ext <;> simp [hq]]
   simp
 have hv:q*w*z=v:=by rw [hqv,divMulCan₀ _ hz0]
 change ‖v‖=|sinR (arg w)|⁻¹
 rw [←hv,normMul,normMul,hnq,hz,sin_arg,abs_div,abs_norm,inv_div]
 apply (eq_div_iff (abs_ne_zero.mpr hwim)).mpr
 linear_combination ‖w‖*habs
end
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
section
open Finset
noncomputable section
private lemma esymmFactorialBound (t:Multiset Cc) (j:ℕ):
 (j.factorial:R)*‖t.esymm j‖≤(t.map norm).sum^j:=by
 induction t using inductionM generalizing j with
 | empty=>
   cases j <;> simp [esy,Multiset.powersetCard_zero_right]
 | cons c t ih=>
   cases j with
   | zero=>simp [esy]
   | succ j=>
     have he:(c::ₘ t).esymm (j+1)=t.esymm (j+1)+c*t.esymm j:=by
       simp [esy,mapMap,Multiset.sum_map_mul_left]
     rw [he,mCons,sCons,add_comm ‖c‖]
     have hS:0≤(t.map norm).sum:=sum_norm_nonneg _
     have h:=pow_add_mul_le_add_pow (b:=‖c‖) hS (by positivity) (j+1)
     have H:=normAddLe (t.esymm (j+1)) (c*t.esymm j)
     rw [normMul] at H
     have h1:=ih (j+1)
     simp only [Nat.factorial_succ,casMul,castSucc,Nat.add_sub_cancel] at *
     calc
       _≤_:=mlL H (by positivity)
       _≤_:=le_trans (b:=(t.map norm).sum^(j+1) +
           ((j:R)+1)*(t.map norm).sum^j*‖c‖) (by
             nlinarith only [h1,mlR (ih j)
               (mulNN (show 0≤(j:R)+1 by positivity) (nNN c))]) h
theorem critical_coefficient_bound {p:CP} {i j:ℕ} (hp:p.Monic)
 (hd:(degP p)=i+j+1):
 (j.factorial:R)*((i:R)+1)*‖p.coeff (i+1)‖≤
 ((i:R)+j+1)*mass p^j:=by
 have hdeg:(dP p).natDegree=i+j:=by rw [degDer,hd]; omega
 have hv:=coeff_eq_esymm_roots_of_splits (algSplit (dP p))
   (k:=i) (by omega)
 rw [hdeg,Nat.add_sub_cancel_left,coeDer,leadDer,
     hp.leadingCoeff,OneMul,hd] at hv
 rw [←castSucc] at hv
 have h:=congrArg norm hv
 simp only [normMul,normPow,norm_neg,norm_one,one_pow,mul_one,cNat] at h
 push_cast at h
 have H:=esymmFactorialBound (dP p).roots j
 change _≤ mass p^j at H
 calc
   _=(j.factorial:R)*(‖p.coeff (i+1)‖*((i:R)+1)):=by ring
   _=(j.factorial:R)*(((i:R)+j+1)*‖(dP p).roots.esymm j‖):=by rw [h]
   _≤_:=by nlinarith only [mlL H (show 0≤(i:R)+j+1 by positivity)]
private def radialRemainder (p:CP) (n:ℕ):CP:=
 C (n:Cc)*(p-C (ev 0 p))-X*(dP p)
private lemma radialRemainderZero (p:CP) (n:ℕ):(radialRemainder p n).coeff 0=0:=by
 simp [radialRemainder,coeff_zero_eq_eval_zero]
private lemma radialRemainderSucc (p:CP) (n i:ℕ):
 (radialRemainder p n).coeff (i+1)=((n:Cc)-(i+1))*p.coeff (i+1):=by
 simp [radialRemainder,coeff_X_mul,coeDer]; ring
private lemma remainderCoefficientBound {p:CP} {i j:ℕ} (hp:p.Monic)
 (hd:(degP p)=i+j+3):
 (j.factorial:R)*‖(radialRemainder p (i+j+3)).coeff (i+1)‖≤
 3*mass p^(j+2):=by
 have H:=critical_coefficient_bound (i:=i) (j:=j+2) hp (by omega)
 have hN:(i:R)+(j+2)+1≤((i:R)+1)*(j+3):=by nlinarith
 have hS:0≤ mass p:=massNonneg p
 simp only [Nat.factorial_succ,casMul,castAdd,Nat.cast_ofNat,castOne] at H
 rw [radialRemainderSucc,show ((↑(i+j+3):Cc)-(i+1))=((j+2:ℕ):Cc) by push_cast; ring,
   normMul,cNat,castAdd,Nat.cast_ofNat]
 have h:=H.trans (mlR hN (powNN hS _))
 have hi:0<(i:R)+1:=by positivity
 have h':((j:R)+2)*(j+1)*(j.factorial:R)*‖p.coeff (i+1)‖≤(j+3)*mass p^(j+2):=by
   apply le_of_mul_le_mul_left _ hi
   nlinarith only [h]
 apply le_of_mul_le_mul_left _ (show 0<(j:R)+1 by positivity)
 nlinarith only [h',mulNN (show 0≤(j:R) by positivity) (powNN hS (j+2))]
theorem polynomial_radial_approximation {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+3) (hc:p.coeff (k+2)=0) (z:Cc) (hz:z≠0):
 ‖((k+3:ℕ):Cc)*(ev z p-ev 0 p)-z*dval p z‖≤
 3*mass p^2*‖z‖^(k+1)*rExp (mass p/‖z‖):=by
 let q:=radialRemainder p (k+3)
 have hdeg:(degP q)≤k+1:=by
   apply natDegree_le_iff_coeff_eq_zero.mpr
   intro m hm
   obtain ⟨i,rfl⟩:=asSucc (show m≠0 by omega)
   rw [show q=_ from rfl,radialRemainderSucc]
   by_cases h:i+1=k+2
   · rw [h,hc,mul_zero]
   by_cases h':i+1=k+3
   · have he:((k+3:ℕ):Cc)=(i:Cc)+1:=by exact_mod_cast h'.symm
     rw [he,sub_self,zero_mul]
   · rw [coeff_eq_zero_of_natDegree_lt (by omega:(degP p)< i+1),mul_zero]
 have hS:0≤ mass p:=massNonneg p
 have hter (j:ℕ) (hj:j∈range (k+1)):
     ‖q.coeff ((k-j)+1)*z^((k-j)+1)‖≤3*mass p^2*‖z‖^(k+1) *
       ((mass p/‖z‖)^j/j.factorial):=by
   have hj':=mem_range.mp hj
   have hk:(k-j)+j+3=k+3:=by omega
   have H:=remainderCoefficientBound (i:=k-j) (j:=j) hp (hd.trans hk.symm)
   rw [hk] at H
   have he:‖z‖^(k+1)=‖z‖^((k-j)+1)*‖z‖^j:=by rw [←pow_add]; congr 1; omega
   rw [normMul,normPow,he,div_pow]
   rw [show mass p^(j+2)=mass p^j*mass p^2 by rw [pow_add]] at H
   field_simp [normNeZeroIff.mpr hz]
   dsimp only [q]
   nlinarith only [H]
 have heq:q.eval z=((k+3:ℕ):Cc)*(ev z p-ev 0 p)-z*dval p z:=by simp [q,radialRemainder]
 rw [←heq,eval_eq_sum_range' (n:=(k+1)+1) (by omega:(degP q)<(k+1)+1),
   Finset.sum_range_succ']
 simp only [show q.coeff 0=0 from radialRemainderZero _ _,zero_mul,add_zero]
 rw [←sum_range_reflect _ (k+1)]
 simp only [Nat.add_sub_cancel]
 calc
   _≤_:=norm_sum_le _ _
   _≤_:=sumLe hter
   _=_:=(mulSum ..).symm
   _≤_:=mlL (Real.sum_le_exp_of_nonneg
     (divNN hS (nNN z)) (k+1)) (by positivity)
private lemma productDistanceLower (t:Multiset Cc) (z:Cc) (hz:z≠0)
 (h:(t.map norm).sum≤‖z‖):
 ‖z‖^t.card*(1-(t.map norm).sum/‖z‖)≤‖(t.map (z-·)).prod‖:=by
 induction t using inductionM with
 | empty=>simp
 | cons c t ih=>
   simp only [mCons,sCons] at h
   have hS:0≤(t.map norm).sum:=sum_norm_nonneg _
   have hz':=normPosIff.mpr hz
   have ht:(t.map norm).sum≤‖z‖:=by linarith [nNN c]
   have hs:0≤1-(t.map norm).sum/‖z‖:=subNN.mpr ((divLeOne hz').mpr ht)
   have H:=mulLeMul (normSubNormLe z c) (ih ht) (mulNN (powNN (nNN _) _) hs) (nNN _)
   simp only [mCons,pCons,sCons,cCons,normMul,pow_succ]
   apply le_trans _ H
   field_simp
   nlinarith only [mulNN (nNN c) hS]
theorem derivative_exterior_lower {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+1)
 (z:Cc) (hz:z≠0) (hS:mass p≤‖z‖):
 ((k:R)+1)*‖z‖^k*(1-mass p/‖z‖)≤‖(dP p).eval z‖:=by
 have Q:=algSplit (dP p)
 have hc:(dP p).roots.card=k:=by rw [←Q.natDegree_eq_card_roots,degDer,hd]; simp
 have H:=productDistanceLower (dP p).roots z hz hS
 rw [hc] at H
 rw [Q.eval_eq_prod_roots,normMul,leadDer,hp.leadingCoeff,OneMul,hd,
  cNat,castSucc,mul_assoc]
 exact mlL H (by positivity)
theorem exterior_polynomial_formula {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+3) (hc:p.coeff (k+2)=0) (z:Cc) (hz:z≠0)
 {A:R} (hS:mass p≤A)
 (h0:((k+3:ℕ):R)*‖1+ev 0 p‖^(((k+3:ℕ):R)⁻¹)≤A)
 (hfar:2*A≤‖z‖):
 ‖(((k+3:ℕ):Cc)*(ev z p+1))/(z*dval p z)-1‖≤
 (6*rExp 1+2)*A^2/(((k+3:ℕ):R)*‖z‖^2):=by
 let n:=k+3
 let r:=‖z‖
 have hr:0<r:=normPosIff.mpr hz
 have hn:(1:R)≤n:=by dsimp [n]; exact_mod_cast (by omega:1≤k+3)
 have hn0:0<(n:R):=by linarith
 have hSn:0≤ mass p:=massNonneg p
 have hA:=hSn.trans hS
 have hAr:A≤ r:=by change 2*A≤ r at hfar; linarith
 have hAdi:A/(n:R)≤ r:=(divLe hA hn).trans hAr
 have h0':‖1+ev 0 p‖≤(A/(n:R))^n:=by
   rw [←rpowInvCastPow (nNN _) (show n≠0 by omega)]
   apply powLeL (rpowNN (nNN _) _)
   exact (leDivI hn0).mpr (by linarith only [h0])
 have hO:(n:R)*‖1+ev 0 p‖≤A^2*r^(k+1):=calc
   _≤(n:R)*(A/(n:R))^n:=by gcongr
   _=A^2/(n:R)*(A/(n:R))^(k+1):=by dsimp only [n]; rw [show k+3=(k+1)+2 by omega,pow_add]; field_simp
   _≤_:=mulLeMul (divLe (sqNN _) hn) (powLeL (by positivity) hAdi _)
     (by positivity) (sqNN _)
 have hQ:=polynomial_radial_approximation hp hd hc z hz
 have hrat:mass p/r≤1:=(divLeOne hr).mpr (hS.trans hAr)
 have hQ':‖(n:Cc)*(ev z p-ev 0 p)-z*dval p z‖≤
     3*A^2*r^(k+1)*rExp 1:=by
   refine hQ.trans (mulLeMul ?_ (expLe.mpr hrat) (expPos _).le (by positivity))
   gcongr
 have hnum:‖(n:Cc)*(ev z p+1)-z*dval p z‖≤
     (3*rExp 1+1)*A^2*r^(k+1):=by
   have he:(n:Cc)*(ev z p+1)-z*dval p z =
       ((n:Cc)*(ev z p-ev 0 p)-z*dval p z)+(n:Cc)*(1+ev 0 p):=by ring
   rw [he]
   apply (normAddLe ..).trans
   rw [normMul,cNat]
   nlinarith only [hQ',hO]
 have hder:=derivative_exterior_lower (k:=k+2) hp hd z hz (hS.trans hAr)
 have hhal:1/2≤1-mass p/r:=by
   have h:mass p/r≤1/2:=(divLeI hr).mpr (by dsimp [r]; linarith)
   linarith
 have hlow:(n:R)*r^(k+2)/2≤‖dval p z‖:=by
   apply le_trans _ hder
   change (n:R)*r^(k+2)/2≤((k+2:ℕ)+1:R)*r^(k+2)*(1-mass p/r)
   have he:((k+2:ℕ)+1:R)=n:=by dsimp [n]; push_cast; ring
   rw [he]; linarith only [mlL hhal (show 0≤(n:R)*r^(k+2) by positivity)]
 have hpos:0<‖dval p z‖:=(by positivity:0<(n:R)*r^(k+2)/2).trans_le hlow
 have hzD:=mul_ne_zero hz (normNeZeroIff.mp hpos.ne')
 change ‖(n:Cc)*(ev z p+1)/(z*dval p z)-1‖≤_/((n:R)*r^2)
 rw [show (n:Cc)*(ev z p+1)/(z*dval p z)-1 =
   ((n:Cc)*(ev z p+1)-z*dval p z)/(z*dval p z) by rw [sub_div,div_self hzD],normDiv,normMul]
 change _/(r*‖dval p z‖)≤_
 rw [divLeDivIff₀ (mul_pos hr hpos) (by positivity)]
 have H:=mlR hnum (show 0≤(n:R)*r^2 by positivity)
 have H':=mlL hlow (show 0≤(6*rExp 1+2)*A^2*r by positivity)
 rw [show k+2=(k+1)+1 by omega,pow_succ r (k+1)] at H'
 nlinarith only [H,H']
end
end
section
open Complex Real
theorem model_phase_cosine {v:Cc} (hv:‖v‖=1) (h:v+1≠0):
 cosR (arg (v/(v+1)))=‖v+1‖/2:=by
 have hv0:=normNeZeroIff.mp (hv.trans_ne OneNeZero)
 have hsq:v.re^2+v.im^2=1:=by
   have he:=sqNorm v
   rw [hv,one_pow,normSqApp] at he; nlinarith
 have hh:(v/(v+1)).re=1/2:=by
   rw [Complex.div_re,←add_div,div_eq_div_iff (Complex.normSq_eq_zero.not.mpr h) (by norm_num)]
   simp [normSqApp]; nlinarith only [hsq]
 rw [cosArg (div_ne_zero hv0 h),hh,normDiv,hv]
 field_simp
theorem perturbed_phase_cosine {v b:Cc} (hv:‖v‖=1) (h:v+1≠0)
 {ε:R} (he:‖b-1‖≤ε) (he':ε≤1/2):
 |cosR (arg ((v/(v+1))*b))|≤‖v+1‖+2*ε:=by
 let w:=v/(v+1)
 have hw:w≠0:=div_ne_zero (normNeZeroIff.mp (hv.trans_ne OneNeZero)) h
 have hwpo:=normPosIff.mpr hw
 have Hb:1/2≤‖b‖:=by
   have hh:=normSubNormLe (1:Cc) b
   rw [norm_one,norm_sub_rev] at hh; linarith
 have hbpo:0<‖b‖:=by linarith
 have hRe:|w.re|=‖w‖*(‖v+1‖/2):=by
   have H:=model_phase_cosine hv h
   change cosR (arg w)=_ at H
   rw [cosArg hw,div_eq_iff hwpo.ne'] at H
   rw [H,absNN (by positivity)]; ring
 have h':|(w*b).re|≤‖w‖*(‖v+1‖/2+ε):=calc
   _=|w.re+(w*(b-1)).re|:=by rw [←Complex.add_re]; congr 2; ring
   _≤|w.re|+|(w*(b-1)).re|:=abs_add_le ..
   _≤_:=by
     rw [hRe]
     have H:=Complex.abs_re_le_norm (w*(b-1))
     rw [normMul] at H; nlinarith [mlL he hwpo.le]
 rw [cosArg (mul_ne_zero hw (normNeZeroIff.mp hbpo.ne')),abs_div,abs_norm,normMul]
 apply (divLeI (mul_pos hwpo hbpo)).mpr
 have hε:0≤ε:=(nNN _).trans he
 nlinarith only [h',mlL Hb
   (mulNN (addNN (nNN (v+1)) (by positivity:0≤2*ε)) hwpo.le)]
end
section
open Complex
open scoped ComplexConjugate
noncomputable section
private def circleReflection (s:Multiset Cc) (r:R):CP:=
 (s.map (fun c=>C ((r:Cc)^2)-C (conj c)*X)).prod
private lemma circleReflectionDegree (s:Multiset Cc) (r:R):
 (circleReflection s r).natDegree≤ s.card:=by
 induction s using inductionM with
 | empty=>simp [circleReflection]
 | cons c s ih=>
   have h:(C ((r:Cc)^2)-C (conj c)*X).natDegree≤1:=by
     exact (natDegree_sub_le _ _).trans (max_le (by simp) (by compute_degree))
   simp only [circleReflection,mCons,pCons,cCons]
   change ((C ((r:Cc)^2)-C (conj c)*X)*circleReflection s r).natDegree≤ s.card+1
   exact natDegree_mul_le.trans (by omega)
private lemma circleReflectionEval (s:Multiset Cc) (r:R) (z:Cc) (hz:‖z‖=r):
 (circleReflection s r).eval z=z^s.card*conj ((s.map (z-·)).prod):=by
 have h:z*conj z=(r:Cc)^2:=by rw [mulConj,←sqNorm,hz]; push_cast; rfl
 induction s using inductionM with
 | empty=>simp [circleReflection]
 | cons c s ih=>
   simp only [circleReflection,mCons,pCons,cCons]
   change ((C ((r:Cc)^2)-C (conj c)*X)*circleReflection s r).eval z=_
   simp only [eval_mul,eval_sub,eval_C,eval_X,ih,pow_succ z,map_mul,map_sub]
   rw [←h]; ring
theorem circle_intersection_bound {p:CP} {n:ℕ} (hp:p.Monic) (hd:(degP p)=n)
 {r:R} (hr:0<r):
 (p=X^n∧sphere (0:Cc) r⊆levelSet p)∨∃F:Finset Cc,
 F.card≤2*n∧levelSet p∩sphere (0:Cc) r⊆F:=by
 classical
 let q:=p*circleReflection p.roots r-X^n
 have H:=algSplit p
 have hcd:p.roots.card=n:=H.natDegree_eq_card_roots.symm.trans hd
 have hev (z:Cc) (hz:z∈sphere (0:Cc) r):q.eval z=z^n*((‖ev z p‖^2:R)-1):=by
   have hh:=circleReflectionEval p.roots r z (by simpa using hz)
   have hpz:=H.eval_eq_prod_roots (x:=z)
   rw [hp.leadingCoeff,OneMul] at hpz
   simp only [q,eval_sub,eval_mul,hh,hcd,←hpz,eval_pow,eval_X,Complex.ofReal_pow]
   rw [show ((‖ev z p‖:Cc)^2)=ev z p*conj (ev z p) by
     rw [mulConj,←sqNorm,Complex.ofReal_pow]]
   ring
 by_cases hq:q=0
 · left
   have hf:p*circleReflection p.roots r=X^n:=subEqZero.mp hq
   refine ⟨(eq_of_monic_of_dvd_of_natDegree_le hp (monic_X_pow n)
     ⟨_,hf.symm⟩ (by rw [natDegree_X_pow,hd])).symm,?_⟩
   intro z hz
   have he:=hev z hz
   rw [hq,eval_zero] at he
   have hz':z≠0:=by intro he; subst z; simp at hz; linarith
   have hh:=(mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hz')
   have hh':‖ev z p‖^2=1:=by exact_mod_cast subEqZero.mp hh
   change ‖ev z p‖=1
   nlinarith [nNN (ev z p)]
 · right
   refine ⟨q.roots.toFinset,(toFinCarLe _).trans (q.card_roots'.trans ?_),?_⟩
   · apply (natDegree_sub_le _ _).trans (max_le _ _)
     · have:=circleReflectionDegree p.roots r
       exact natDegree_mul_le.trans (by omega)
     · rw [natDegree_X_pow]; omega
   · intro z hz
     apply memFin.mpr
     apply (inRoots hq).mpr
     change q.eval z=0
     rw [hev z hz.2,show ‖ev z p‖=1 from hz.1]; simp
end
end
section
noncomputable section
private lemma productPerturbation (a:Multiset Cc) (t:R) (ht:0≤t):
 ‖(a.map (fun x=>(t:Cc)+x)).prod-(t:Cc)^a.card‖≤
 (a.map (fun x=>t+‖x‖)).prod-t^a.card:=by
 induction a using inductionM with
 | empty=>simp
 | cons x a ih=>
   let P:=(a.map (fun x=>(t:Cc)+x)).prod
   let Q:=(a.map (fun x=>t+‖x‖)).prod
   have hP:‖P‖≤Q:=by
     have H:=normSubNormLe P ((t:Cc)^a.card)
     rw [normPow,cReal,rAbs,absNN ht] at H
     change ‖P-(t:Cc)^a.card‖≤Q-_ at ih
     linarith
   simp only [mCons,pCons,cCons,pow_succ]
   change ‖((t:Cc)+x)*P-(t:Cc)^a.card*t‖≤(t+‖x‖)*Q-t^a.card*t
   rw [show ((t:Cc)+x)*P-(t:Cc)^a.card*t=(t:Cc)*(P-(t:Cc)^a.card)+x*P by ring]
   apply (normAddLe ..).trans
   rw [normMul,normMul,cReal,rAbs,absNN ht]
   change ‖P-(t:Cc)^a.card‖≤Q-_ at ih
   nlinarith only [mlL ih ht,mlL hP (nNN x)]
private lemma multisetAmgmAux (t:Multiset R) (h:∀x∈t,0≤x) {u:R} (hu:0<u):
 t.prod≤u^t.card*rExp (t.sum/u-t.card):=by
 induction t using inductionM with
 | empty=>simp
 | cons a t ih=>
   simp only [pCons,cCons,sCons,castSucc,pow_succ]
   rw [show (a+t.sum)/u-((t.card:R)+1)=(a/u-1)+(t.sum/u-t.card) by ring,Real.exp_add]
   have h1:a≤u*rExp (a/u-1):=by
     have H:=addOneExp (a/u-1)
     rw [sub_add_cancel] at H
     exact (divLeI hu).mp H |>.trans_eq (mulComm ..)
   have h2:=ih (fun x hx=>h x (inCons hx))
   exact (mulLeMul h1 h2 (Multiset.prod_nonneg fun x hx=>h x (inCons hx))
     (by positivity)).trans_eq (by ring)
private lemma endpointProductError (a:Multiset Cc) {x t:R} (hx:0<x)
 (hm:(a.map norm).sum≤a.card*x) (ht:t∈Ico 0 1):
 ‖(a.map (fun b=>(t:Cc)+(1-t)*b)).prod-(t:Cc)^a.card‖≤
 (t+(1-t)*x)^a.card-t^a.card:=by
 have h1:=productPerturbation (a.map fun b=>(1-(t:Cc))*b) t ht.1
 have hrt:‖1-(t:Cc)‖=1-t:=by
   rw [←oROne,←oRSub,cReal,rAbs,absNN (by linarith [ht.2])]
 simp only [cardMap,mapMap,compDef,normMul,hrt] at h1
 apply h1.trans (sub_le_sub_right _ _)
 let s:=a.map (fun b=>t+(1-t)*‖b‖)
 have hs:∀y∈s,0≤y:=by
   intro y hy; obtain ⟨b,_,rfl⟩:=mMem.mp hy
   exact addNN ht.1 (mulNN (by linarith [ht.2]) (nNN _))
 have hp:0<t+(1-t)*x:=add_pos_of_nonneg_of_pos ht.1 (mul_pos (sub_pos.mpr ht.2) hx)
 have H:=multisetAmgmAux s hs hp
 have hsum:s.sum=a.card*t+(1-t)*(a.map norm).sum:=by
   dsimp only [s]
   clear*- a t
   induction a using inductionM with
   | empty=>simp
   | cons b a ih=>simp only [mCons,sCons,cCons,castSucc]; linarith [ih]
 have hcd:s.card=a.card:=cardMap ..
 rw [hcd] at H
 apply H.trans (mulLeLeOneR (powNN hp.le _) _)
 rw [Real.exp_le_one_iff,sub_nonpos,divLeI hp,hsum]
 nlinarith only [mlL hm (show 0≤1-t by linarith [ht.2])]
private lemma rootRatioProd (s:Multiset Cc) (z:Cc) (t:R)
 (h:∀c∈s,z-c≠0):
 (s.map (fun c=>(t:Cc)+(1-t)*(-c/(z-c)))).prod*(s.map (z-·)).prod =
 (s.map (fun c=>(t:Cc)*z-c)).prod:=by
 induction s using inductionM with
 | empty=>simp
 | cons c s ih=>
   simp only [mCons,pCons]
   rw [mul_mul_mul_comm,ih (fun a ha=>h a (inCons ha))]
   congr 1
   field_simp [h c (inHead ..)]; ring
theorem mean_pole_radial_approximation {p:CP} {k:ℕ} (hd:(degP p)=k+1)
 (z:Cc) (hz:z≠0) (hreg:dval p z≠0) {x:R}
 (hx:0<x) (hx':x<1)
 (hmean:((dP p).roots.map (fun c=>‖c/(z-c)‖)).sum≤k*x):
 ‖((k+1:ℕ):Cc)*(ev z p-ev 0 p)/(z*dval p z)-1‖≤x/(1-x):=by
 let q:=(dP p)
 let P (t:R):=((k+1:ℕ):Cc)*(p.eval ((t:Cc)*z)-ev 0 p)/(z*q.eval z)-(t:Cc)^(k+1)
 let B (t:R):=(t+(1-t)*x)^(k+1)/(1-x)-t^(k+1)
 have hq:q.eval z≠0:=hreg
 have hcd:q.roots.card=k:=by
   rw [←(algSplit q).natDegree_eq_card_roots,show q=(dP p) by rfl,degDer,hd]; simp
 have hrt:∀c∈q.roots,z-c≠0:=by
   intro c hc eq
   obtain rfl:=subEqZero.mp eq
   exact hq (isRootMemRoots hc)
 have hder (t:R):hasDerAt P (((k+1:ℕ):Cc)*(q.eval ((t:Cc)*z)/q.eval z-(t:Cc)^k)) t:=by
   have ht:=ofReaCLM.hasDerivAt (x:=t)
   have hz':hasDerAt (fun s:R=>(s:Cc)*z) z t:=by simpa using ht.mul_const z
   have he:=((p.hasDerivAt ((t:Cc)*z)).comp t hz').sub_const (ev 0 p)
   convert (((he.const_mul ((k+1:ℕ):Cc)).div_const (z*q.eval z)).sub (ht.pow (k+1))) using 1
   all_goals first | rfl | (simp [q]; field_simp [hz,hreg])
 have hBd (t:R):hasDerAt B (((k+1:ℕ):R)*((t+(1-t)*x)^k-t^k)) t:=by
   have ht:=hasDerivAt_id t
   have hlin:=ht.add (((hasDerAtC t (1:R)).sub ht).mul_const x)
   convert (((hlin.pow (k+1)).div_const (1-x)).sub (ht.pow (k+1))) using 1
   all_goals first | rfl | (simp; field_simp [sub_ne_zero.mpr hx'.ne']; ring)
 have bound (t:R) (ht:t∈Ico 0 1):
     ‖((k+1:ℕ):Cc)*(q.eval ((t:Cc)*z)/q.eval z-(t:Cc)^k)‖≤
       ((k+1:ℕ):R)*((t+(1-t)*x)^k-t^k):=by
   rw [normMul,cNat]
   apply mlL _ (castNN _)
   let a:=q.roots.map (fun c=>-c/(z-c))
   have ha:a.card=k:=(cardMap ..).trans hcd
   have hm:(a.map norm).sum≤a.card*x:=by
     simpa only [a,mapMap,compDef,neg_div,norm_neg,cardMap,hcd] using hmean
   have H:=endpointProductError a hx hm ht
   rw [ha] at H
   have he:(a.map (fun b=>(t:Cc)+(1-t)*b)).prod=q.eval ((t:Cc)*z)/q.eval z:=by
     apply (eq_div_iff hq).mpr
     rw [(algSplit q).eval_eq_prod_roots,(algSplit q).eval_eq_prod_roots]
     dsimp only [a]
     rw [mapMap,mulLComm,←mul_assoc]
     simp only [compDef]
     linear_combination q.leadingCoeff*rootRatioProd q.roots z t hrt
   rwa [he] at H
 have H:=image_norm_le_of_norm_deriv_right_le_deriv_boundary
   (a:=0) (b:=1) (f:=P) (B:=B)
   (fun t _=>(hder t).continuousAt.continuousWithinAt)
   (fun t _=>(hder t).hasDerivWithinAt) (by simp [P,B]; positivity)
   hBd bound (x:=1) (by norm_num)
 simp only [P,B,oROne,OneMul,one_pow,sub_self,zero_mul,add_zero] at H
 convert H using 1
 field_simp [sub_ne_zero.mpr hx'.ne']; ring
private lemma sumPoleRatioLe (s:Multiset Cc) (z:Cc) {d:R} (hd:0<d)
 (h:∀c∈s,d≤‖z-c‖):
 (s.map (fun c=>‖c/(z-c)‖)).sum≤(s.map norm).sum/d:=by
 induction s using inductionM with
 | empty=>simp
 | cons c s ih=>
   simp only [mCons,sCons,add_div,normDiv]
   exact addLeAdd (divLeL (nNN _) hd (h c (inHead ..)))
     (by simpa only [normDiv] using ih (fun c hc=>h c (inCons hc)))
theorem separated_critical_radial_approximation {p:CP} {k:ℕ} (hk:0<k)
 (hd:(degP p)=k+1) (z:Cc) (hz:z≠0) (hreg:dval p z≠0)
 {d:R} (hdist:0<d) (h:∀c∈(dP p).roots,d≤‖z-c‖)
 (hS:0< mass p) (hsmall:2*mass p≤k*d):
 ‖((k+1:ℕ):Cc)*(ev z p-ev 0 p)/(z*dval p z)-1‖≤
 2*mass p/(k*d):=by
 let x:=mass p/((k:R)*d)
 have hk':0<(k:R):=by exact_mod_cast hk
 have hx:0<x:=div_pos hS (mul_pos hk' hdist)
 have hx':x≤1/2:=(divLeI (mul_pos hk' hdist)).mpr (by linarith only [hsmall])
 have H:=sumPoleRatioLe (dP p).roots z hdist h
 have H':((dP p).roots.map (fun c=>‖c/(z-c)‖)).sum≤k*x:=by
   apply H.trans_eq
   change mass p/d=k*(mass p/(k*d))
   field_simp
 apply (mean_pole_radial_approximation hd z hz hreg hx (by linarith) H').trans
 change x/(1-x)≤_
 rw [show 2*mass p/((k:R)*d)=2*x by dsimp [x]; ring]
 rw [divLeI (by linarith:0<1-x)]
 nlinarith only [mulNN hx.le (subNN.mpr hx')]
private lemma productDistanceLowerExp (s:Multiset Cc) (z:Cc) (h:∀c∈s,z-c≠0):
 ‖z‖^s.card≤‖(s.map (z-·)).prod‖*rExp ((s.map (fun c=>‖c/(z-c)‖)).sum):=by
 induction s using inductionM with
 | empty=>simp
 | cons c s ih=>
   have hn:=h c (inHead ..)
   have he:z=(z-c)*(1+c/(z-c)):=by field_simp [hn]; ring
   have hc:‖z‖≤‖z-c‖*rExp ‖c/(z-c)‖:=calc
     _=‖z-c‖*‖1+c/(z-c)‖:=by conv_lhs=>rw [he,normMul]
     _≤_:=by
       apply mlL _ (nNN _)
       exact (normAddLe ..).trans (by simpa [add_comm] using addOneExp ‖c/(z-c)‖)
   have hs:=ih (fun c hc=>h c (inCons hc))
   simp only [cCons,pow_succ,mCons,pCons,normMul,sCons,Real.exp_add]
   exact (mulLeMul hs hc (nNN _) (by positivity)).trans_eq (by ring)
theorem separated_polynomial_formula {p:CP} {k:ℕ} (hk:0<k) (hp:p.Monic)
 (hd:(degP p)=k+1) (z:Cc) (hz:z≠0) (hreg:(dP p).eval z≠0)
 {d:R} (hdist:0<d) (h:∀c∈(dP p).roots,d≤‖z-c‖)
 (hS:0< mass p) (hsmall:2*mass p≤k*d)
 {A:R} (h0:((k+1:ℕ):R)*‖1+ev 0 p‖^(((k+1:ℕ):R)⁻¹)≤A)
 (hA:rExp 1*A≤((k+1:ℕ):R)*‖z‖):
 ‖((k+1:ℕ):Cc)*(ev z p+1)/(z*(dP p).eval z)-1‖≤
 2*mass p/(k*d)+(rExp 1*A/(((k+1:ℕ):R)*‖z‖))^2:=by
 let n:=k+1
 let r:=‖z‖
 let D:=‖(dP p).eval z‖
 have hn:0<(n:R):=by dsimp [n]; positivity
 have hr:0<r:=normPosIff.mpr hz
 have hD:0<D:=normPosIff.mpr hreg
 have hAn:0≤A:=(mulNN hn.le (rpowNN (nNN _) _)).trans h0
 have hp0:‖1+ev 0 p‖≤(A/(n:R))^n:=by
   rw [←rpowInvCastPow (nNN _) (show n≠0 by omega)]
   apply powLeL (rpowNN (nNN _) _)
   exact (leDivI hn).mpr (by linarith only [h0])
 let U:=((dP p).roots.map (fun c=>‖c/(z-c)‖)).sum
 have hU:U≤n:=by
   have H:=sumPoleRatioLe (dP p).roots z hdist h
   change U≤ mass p/d at H
   refine H.trans ((divLeI hdist).mpr ?_)
   dsimp [n]; push_cast; linarith only [hsmall,hS,hdist]
 have H:=productDistanceLowerExp (dP p).roots z (fun c hc=>
   normNeZeroIff.mp (hdist.trans_le (h c hc)).ne')
 have hs:=algSplit (dP p)
 have hc:(dP p).roots.card=k:=by rw [←hs.natDegree_eq_card_roots,degDer,hd]; simp
 rw [hc] at H
 have hDp:D=(n:R)*‖((dP p).roots.map (z-·)).prod‖:=by
   dsimp only [D,n]; rw [hs.eval_eq_prod_roots,normMul,leadDer,hp.leadingCoeff,OneMul,hd,cNat]
 have hpow:(n:R)*r^n≤ r*D*(rExp 1)^n:=by
   have he:rExp (n:R)=(rExp 1)^n:=by rw [←expNatMul,mul_one]
   have H':=H.trans (mlL ((expLe.mpr hU).trans_eq he) (nNN _))
   rw [hDp,show r^n=r^k*r by rfl]
   nlinarith only [mlL H' (mulNN hr.le hn.le)]
 have hOff:(n:R)*‖1+ev 0 p‖/(r*D)≤(rExp 1*A/((n:R)*r))^2:=by
   have ht:rExp 1*A/((n:R)*r)≤1:=(divLeOne (mul_pos hn hr)).mpr hA
   apply le_trans _ (pow_le_pow_of_le_one (by positivity) ht (show 2≤n by omega))
   rw [divLeI (mul_pos hr hD),show rExp 1*A/((n:R)*r)=A/(n:R)*rExp 1/r by ring,
     div_pow,mul_pow,div_mul_eq_mul_div,leDivI (pow_pos hr _)]
   have H1:=mlL hp0 (mulNN hn.le (powNN hr.le n))
   have H2:=mlL hpow (powNN (divNN hAn hn.le) n)
   nlinarith only [H1,H2]
 have Hsep:=separated_critical_radial_approximation hk hd z hz hreg hdist h hS hsmall
 let a:=(n:Cc)*(ev z p-ev 0 p)/(z*(dP p).eval z)-1
 let b:=(n:Cc)*(1+ev 0 p)/(z*(dP p).eval z)
 change ‖(n:Cc)*(ev z p+1)/(z*(dP p).eval z)-1‖≤_
 rw [show (n:Cc)*(ev z p+1)/(z*(dP p).eval z)-1=a+b by dsimp [a,b]; ring]
 apply (normAddLe ..).trans (addLeAdd Hsep _)
 simpa only [b,normDiv,normMul,cNat] using hOff
theorem intermediate_polynomial_formula {p:CP} {k:ℕ} (hk:0<k) (hp:p.Monic)
 (hd:(degP p)=k+1) (z:Cc) (hz:z≠0) (hreg:dval p z≠0)
 {d:R} (hdist:0<d) (h:∀c∈(dP p).roots,d≤‖z-c‖)
 (hS:0< mass p) (hsmall:2*mass p≤k*d)
 {A:R} (hSA:mass p≤A) (hrA:‖z‖≤2*A) (hdr:d≤‖z‖)
 (h0:((k+1:ℕ):R)*‖1+ev 0 p‖^(((k+1:ℕ):R)⁻¹)≤A)
 (hA:rExp 1*A≤((k+1:ℕ):R)*‖z‖):
 ‖((k+1:ℕ):Cc)*(ev z p+1)/(z*dval p z)-1‖≤
 (8+(rExp 1)^2)*A^2/(((k+1:ℕ):R)*‖z‖*d):=by
 have H:=separated_polynomial_formula hk hp hd z hz hreg hdist h hS hsmall h0 hA
 let N:R:=(k+1:ℕ)
 let r:=‖z‖
 have hAn:=(hS.trans_le hSA).le
 have hk':(1:R)≤k:=by exact_mod_cast hk
 have hN:(1:R)≤N:=by dsimp [N]; push_cast; linarith
 have hNk:N≤2*k:=by dsimp [N]; push_cast; linarith
 have hr:0<r:=normPosIff.mpr hz
 have hNd:0<N*r*d:=by positivity
 have h1:2*mass p/(k*d)≤8*A^2/(N*r*d):=by
   rw [divLeDivIff₀ (by positivity) hNd]
   calc
     _≤2*A*(2*(k:R)*(2*A)*d):=by gcongr
     _=_:=by ring
 have h2:(rExp 1*A/(N*r))^2≤(rExp 1)^2*A^2/(N*r*d):=by
   rw [div_pow,mul_pow]
   apply divLeL (by positivity) hNd
   calc
     N*r*d≤N*r*(N*r):=by
       apply mlL _ (by positivity)
       exact hdr.trans (LeMulOneLeL hr.le hN)
     _=_:=by ring
 exact H.trans ((addLeAdd h1 h2).trans_eq (by dsimp [N,r]; ring))
end
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
open Complex
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
private def radialCoordinates (p:CP) (z:Cc):R × R:=(‖z‖^2,‖ev z p‖^2)
private lemma radialCoordinatesSmooth (p:CP):conDif R 1 (radialCoordinates p):=by
 have hp:conDif R 1 p.eval:=(p.differentiable.contDiff (n:=1)).restrict_scalars R
 exact (contDiff_norm_sq R).prodMk (hp.norm_sq R)
private lemma radialCoordinatesRegular {p:CP} {z:Cc}
 (ht:(ev z p/(z*dval p z)).im≠0):
 ∃L:Cc ≃L[R] R × R,HasFDerivAt (radialCoordinates p) L.toContinuousLinearMap z:=by
 have hD:=((hasStrictFDerivAt_norm_sq z).hasFDerivAt).prodMk
   (((p.hasDerivAt z).hasFDerivAt.restrictScalars R).norm_sq)
 let L:=fderiv R (radialCoordinates p) z
 have hL:L=_:=hD.fderiv
 have hz:z≠0:=by rintro rfl; simp at ht
 have hp:ev z p≠0:=by intro h; simp [h] at ht
 have hd:dval p z≠0:=by intro h; simp [h] at ht
 have hker:L.ker=⊥:=by
   apply LinearMap.ker_eq_bot'.mpr
   intro v hv
   change L v=0 at hv
   rw [hL] at hv
   have h1:=congrArg Prod.fst hv
   have h2:=congrArg Prod.snd hv
   change (2:ℕ) • (inner R z v)=0 at h1
   change (2:ℕ) • (inner R (ev z p) (v*dval p z))=0 at h2
   simp only [two_nsmul] at h1 h2
   rw [ innerLogSpeed _ _ hz] at h1
   rw [innerLogSpeed _ _ hp] at h2
   let q:=v*dval p z/ev z p
   let w:=ev z p/(z*dval p z)
   have hq:q.re=0:=by
     dsimp [q]; rcases mul_eq_zero.mp (show ‖ev z p‖^2*(v*dval p z/ev z p).re=0 by linarith) with h | h
     · exact False.elim ((pow_ne_zero _ (normNeZeroIff.mpr hp)) h)
     · exact h
   have hvz:(v/z).re=0:=by
     exact (mul_eq_zero.mp (show ‖z‖^2*(v/z).re=0 by linarith)).resolve_left (pow_ne_zero _ (normNeZeroIff.mpr hz))
   have he:q*w=v/z:=by dsimp [q,w]; field_simp [hp,hz,hd]
   have h:=congrArg Complex.re he
   simp only [mul_re,hq,zero_mul,zero_sub,hvz,neg_eq_zero] at h
   have hqi:=(mul_eq_zero.mp h).resolve_right ht
   have hq0:q=0:=Complex.ext hq hqi
   exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hq0).resolve_right hp)).resolve_right hd
 have hsur:L.range=⊤:=by
   exact (LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank equivRealProdCLM.toLinearEquiv.finrank_eq).mp hker
 exact ⟨.ofBijective L hker hsur,by
   rw [ContinuousLinearEquiv.coe_ofBijective]; exact (radialCoordinatesSmooth p).differentiable (by simp) z |>.hasFDerivAt⟩
private structure RadialChart (p:CP) where
 U:Set Cc
 isOpen_U:IsOpen U
 a:Rr
 b:Rr
 a_pos:0<a
 γ:Rr→Cc
 smooth:∀r∈Icc a b,ContDiffAt Rr 1 γ r
 radius_eq:∀r∈Icc a b,∀ᶠ t in 𝓝 r,‖γ t‖=t
 level_eq:∀r∈Icc a b,∀ᶠ t in 𝓝 r,‖p.eval (γ t)‖=1
 reg:∀r∈Icc a b,dval p (γ r)≠0
 inverse:∀z∈U,‖ev z p‖=1→‖z‖∈Icc a b∧γ ‖z‖=z
private theorem existsRadialchart {p:CP} {z:Cc} (hpz:‖ev z p‖=1)
 (ht:(ev z p/(z*dval p z)).im≠0):
 ∃C:RadialChart p,z∈C.U:=by
 obtain ⟨L,hL⟩:=radialCoordinatesRegular ht
 have hF:=(radialCoordinatesSmooth p).contDiffAt (x:=z)
 let e:=hF.toOpenPartialHomeomorph _ hL (by simp)
 let ℓ (r:R):R × R:=(r^2,1)
 let γ (r:R):=e.symm (ℓ r)
 have hℓ:conDif R 1 ℓ:=by dsimp [ℓ]; fun_prop
 have he:e z=ℓ ‖z‖:=by change (_,‖ev z p‖^2)=(_,_); rw [hpz]; norm_num
 have hzU:z∈e.source:=hF.mem_toOpenPartialHomeomorph_source hL _
 have hzV:=e.map_source hzU
 rw [he] at hzV
 have hγ:γ ‖z‖=z:=by dsimp [γ]; rw [←he]; exact e.left_inv hzU
 have hsm:ContDiffAt R 1 γ ‖z‖:=by
   have H:=hF.to_localInverse hL (by simp)
   change ContDiffAt R 1 e.symm (e z) at H
   rw [he] at H
   exact H.comp _ hℓ.contDiffAt
 have hzpo:0<‖z‖:=normPosIff.mpr (by rintro rfl; simp at ht)
 have hreg:dval p (γ ‖z‖)≠0:=by
   rw [hγ]; intro h; simp [h] at ht
 have H:∀ᶠ r in 𝓝 ‖z‖,0<r∧ℓ r∈e.target∧ContDiffAt R 1 γ r∧
     dval p (γ r)≠0:=by
   filter_upwards [lt_mem_nhds hzpo,hℓ.continuous.continuousAt (e.open_target.mem_nhds hzV),
     hsm.eventually (by simp),
     ((dP p).continuous.continuousAt.comp hsm.continuousAt).eventually_ne hreg]
     with r h1 h2 h3 h4 using ⟨h1,h2,h3,h4⟩
 obtain ⟨d,hd,hball⟩:=Metric.mem_nhds_iff.mp H
 let a:=‖z‖-d/2
 let b:=‖z‖+d/2
 have hJ:Icc a b⊆ball ‖z‖ d:=by
   change Icc (‖z‖-d/2) (‖z‖+d/2)⊆_
   rw [←Real.closedBall_eq_Icc]; exact closedBall_subset_ball (by linarith)
 have hab:a≤b:=by dsimp [a,b]; linarith
 have hval {r:R} (hr:r∈ball ‖z‖ d):‖γ r‖=r∧‖p.eval (γ r)‖=1:=by
   have H':=e.right_inv (hball hr).2.1
   change (‖γ r‖^2,‖p.eval (γ r)‖^2)=(r^2,(1:R)) at H'
   have h1:=Prod.mk.inj H'
   exact ⟨by nlinarith [h1.1,nNN (γ r),(hball hr).1],
     by nlinarith [h1.2,nNN (p.eval (γ r))]⟩
 refine ⟨⟨e.source∩(norm ⁻¹' Ioo a b),e.open_source.inter (isOpen_Ioo.preimage contNorm),
   a,b,(hball (hJ (left_mem_Icc.mpr hab))).1,γ,fun r hr=>(hball (hJ hr)).2.2.1,
   fun r hr=>Filter.mem_of_superset (isOpen_ball.mem_nhds (hJ hr)) fun t ht'=>(hval ht').1,
   fun r hr=>Filter.mem_of_superset (isOpen_ball.mem_nhds (hJ hr)) fun t ht'=>(hval ht').2,
   fun r hr=>(hball (hJ hr)).2.2.2,?_⟩,hzU,by dsimp [a,b]; constructor <;> linarith⟩
 intro y hy hpy
 refine ⟨ooCC hy.2,?_⟩
 have he':e y=ℓ ‖y‖:=by change (_,‖p.eval y‖^2)=(_,_); rw [hpy]; norm_num
 dsimp [γ]; rw [←he']; exact e.left_inv hy.1
noncomputable def radialFiber (p:CP) (E:Set Cc) (r:R):ENN:=
 ∑' z:Cc,(E∩{z:Cc | ‖z‖=r}).indicator
   (fun y=>eReal |sinR (arg (p.eval y/(y*dval p y)))|⁻¹) z
private lemma radialChartPiece {p:CP} (C:RadialChart p) {S:Set Cc}
 (hm:MeasSet S) (hU:S⊆C.U) (hlev:S⊆levelSet p):
 Measurable (radialFiber p S)∧
 lenμ S=∫⁻ r,radialFiber p S r:=by
 classical
 let T:=norm '' S
 have hinv {z} (hz:z∈S):=C.inverse z (hU hz) (hlev hz)
 have hT:T⊆Icc C.a C.b:=by rintro _ ⟨x,hx,rfl⟩; exact (hinv hx).1
 have hmT:MeasSet T:=hm.image_of_continuousOn_injOn contNorm.continuousOn
   (fun x hx y hy h=>(hinv hx).2.symm.trans ((congrArg C.γ h).trans (hinv hy).2))
 have hST:C.γ '' T=S:=by
   ext z
   constructor
   · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩; rwa [(hinv hy).2]
   · intro hz; exact ⟨‖z‖,⟨z,hz,rfl⟩,(hinv hz).2⟩
 let f (r:R):=eReal ‖deriv C.γ r‖
 have hf:conOn f T:=fun r hr=>
   (contOR.continuousAt.comp
     (((C.smooth r (hT hr)).derivWithin (m:=0) (by simp)).continuousAt.norm)).continuousWithinAt
 have hdf (r) (hr:r∈Icc C.a C.b):=((C.smooth r hr).differentiableAt (by simp)).hasDerivAt
 have hEq:radialFiber p S=T.indicator f:=by
   funext r
   by_cases hr:r∈T
   · obtain ⟨z,hz,rfl⟩:=hr
     rw [indMem (show ‖z‖∈T from ⟨z,hz,rfl⟩)]
     unfold radialFiber
     rw [tsum_eq_single z,indMem (show z∈S∩{w:Cc | ‖w‖=‖z‖} from ⟨hz,rfl⟩)]
     · have h:=(hinv hz).1
       have he:=radial_branch_speed (C.a_pos.trans_le h.1) (hdf _ h)
         (C.radius_eq _ h) (C.level_eq _ h) (C.reg _ h)
       rw [(hinv hz).2] at he
       exact congrArg eReal he.symm
     · intro y hy
       apply indOut
       rintro ⟨hys,hyz⟩
       exact hy ((hinv hys).2.symm.trans ((congrArg C.γ hyz).trans (hinv hz).2))
   · rw [indOut hr]
     apply ENNReal.tsum_eq_zero.mpr
     intro z
     apply indOut
     rintro ⟨hz,he⟩; exact hr ⟨z,hz,he⟩
 rw [hEq]
 refine ⟨?_,?_⟩
 · exact hf.measurable_piecewise continuous_zero.continuousOn hmT
 · rw [lintInd hmT,←hST]
   exact curve_length_measurable
     (fun x hx y hy h=>(C.radius_eq x hx).self_of_nhds.symm.trans
       ((congrArg norm h).trans (C.radius_eq y hy).self_of_nhds))
     hdf (fun r hr=>((C.smooth r hr).derivWithin (m:=0) (by simp)).continuousAt.continuousWithinAt)
     hmT hT
theorem transverse_radial_arclength {p:CP} {E:Set Cc} (hm:MeasSet E)
 (hlev:E⊆levelSet p)
 (htrans:∀z∈E,(ev z p/(z*dval p z)).im≠0):
 Measurable (radialFiber p E)∧
 lenμ E=∫⁻ r,radialFiber p E r:=by
 classical
 rcases E.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
 · have h:radialFiber p ∅=0:=by funext r; simp [radialFiber]
   rw [h]; exact ⟨measCst,by simp⟩
 choose C hC using fun z:E=>existsRadialchart (hlev z.property) (htrans z z.property)
 obtain ⟨K,hK,hcov⟩:=isOpIUnCou (fun z=>(C z).U) (fun z=>(C z).isOpen_U)
 have hsub:E⊆⋃ z∈K,(C z).U:=by
   rw [hcov]; exact fun z hz=>memIUni.mpr ⟨⟨z,hz⟩,hC ⟨z,hz⟩⟩
 obtain ⟨i,hi⟩:=hK.exists_eq_range (by
   obtain ⟨i,hi⟩:=memIUni.mp (hsub hx)
   obtain ⟨hi,_⟩:=memIUni.mp hi
   exact ⟨i,hi⟩)
 let B (n:ℕ):=E∩(C (i n)).U
 let S:=disjointed B
 have hS:∀n,MeasSet (S n):=MeasSet.disjointed fun n=>hm.inter (C (i n)).isOpen_U.measurableSet
 have hsE (n):S n⊆E:=(disjointed_le B n).trans interL
 have hSE:⋃ n,S n=E:=by
   rw [show (⋃ n,S n)=⋃ n,B n from iUnion_disjointed]
   refine Subset.antisymm (iUnion_subset fun _=>interL) ?_
   intro z hz
   obtain ⟨j,hj⟩:=memIUni.mp (hsub hz)
   obtain ⟨hj,hU⟩:=memIUni.mp hj
   obtain ⟨n,rfl⟩:=hi ▸ hj
   exact memIUni.mpr ⟨n,hz,hU⟩
 have hpie (n):=radialChartPiece (C (i n)) (hS n)
   ((disjointed_le B n).trans interR) ((hsE n).trans hlev)
 have hsum:radialFiber p E=fun r=>∑' n,radialFiber p (S n) r:=by
   funext r
   unfold radialFiber
   rw [ENNReal.tsum_comm]
   apply tsum_congr
   intro z
   by_cases hz:z∈E
   · obtain ⟨j,hj⟩:=memIUni.mp (hSE.symm ▸ hz)
     rw [tsum_eq_single j]
     · by_cases he:‖z‖=r <;> simp [hz,hj,he,ind]
     · intro n hn
       apply indOut
       exact fun h=>(disjoint_left.mp (disjoint_disjointed B hn)) h.1 hj
   · have hnon (n):z∉ S n:=fun h=>hz (hsE n h)
     simp [indicator,hz,hnon]
 rw [hsum]
 refine ⟨Measurable.tsum fun n=>(hpie n).1,?_⟩
 rw [lintegral_tsum fun n=>(hpie n).1.aemeasurable,←hSE,
  measure_iUnion (disjoint_disjointed B) hS]
 exact tsum_congr fun n=>(hpie n).2
end
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
section
open Complex
noncomputable section
theorem exterior_inverse_germ {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0):
 ∃G:Cc→Cc,anaAt Cc G 0∧G 0=1∧hasDerAt G 0 0∧
 ∀ᶠ t in 𝓝[≠] (0:Cc),p.eval (G t/t)=t⁻¹^n:=by
 let q:=p.reverse
 have hq:q.eval 0=1:=by rw [←coeff_zero_eq_eval_zero,coeff_zero_reverse,hp.leadingCoeff]
 have hq':(dP q).eval 0=0:=by
   rw [←coeff_zero_eq_eval_zero,coeDer]; simpa [q,coeff_one_reverse,nextCoeff,hd,hn.ne'] using hc
 let B (u:Cc):=(q.eval u)^((n:Cc)⁻¹)
 have hB0:B 0=1:=by simp [B,hq]
 have hsl:q.eval 0∈slitPlane:=by simp [hq]
 have hqA:anaAt Cc q.eval 0:=q.differentiable.analyticAt _
 have hBA:anaAt Cc B 0:=hqA.cpow analyticAt_const hsl
 have hBD:hasDerAt B 0 0:=by
   simpa [B,hq'] using (q.hasDerivAt 0).cpow_const (c:=(n:Cc)⁻¹) hsl
 let F (u:Cc):=u/B u
 have hF0:F 0=0:=by simp [F]
 have hFA:anaAt Cc F 0:=analyticAt_id.div hBA (by simp [hB0])
 have hFD:hasDerAt F 1 0:=by
   simpa [F,hB0,Pi.div_def,id_def] using (hasDerivAt_id (0:Cc)).div hBD (by simp [hB0])
 have hFne:deriv F 0≠0:=hFD.deriv.trans_ne OneNeZero
 let H:=hFA.hasStrictDerivAt.localInverse F _ 0 hFne
 have hH0:H 0=0:=by
   have h:H (F 0)=0:=HasStrictFDerivAt.localInverse_apply_image ..
   rwa [hF0] at h
 have hHA:anaAt Cc H 0:=hF0 ▸ hFA.analyticAt_localInverse hFne
 have hInv:∀ᶠ t in 𝓝 (0:Cc),F (H t)=t:=by
   simpa only [hF0] using (hFA.hasStrictDerivAt.eventually_right_inverse hFne)
 let G (t:Cc):=(B (H t))⁻¹
 have hBA':anaAt Cc B (H 0):=by rw [hH0]; exact hBA
 have hBD':hasDerAt B 0 (H 0):=by rw [hH0]; exact hBD
 have hbh:B (H 0)=1:=by rw [hH0,hB0]
 refine ⟨G,(hBA'.comp hHA).inv (by simpa only [comApp,hbh] using OneNeZero),
   by simp [G,hbh],?_,?_⟩
 · simpa [G,Pi.inv_def,compDef] using (hBD'.comp 0 hHA.differentiableAt.hasDerivAt).inv (by simp [hbh])
 filter_upwards [hInv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht0
 have htne:t≠0:=ht0
 have hu:H t≠0:=by intro h; rw [h,hF0] at ht; exact htne ht.symm
 have hBne:B (H t)≠0:=by
   intro h; change H t/B (H t)=t at ht; rw [h,div_zero] at ht; exact htne ht.symm
 have hBpo:B (H t)^n=q.eval (H t):=by
   dsimp [B]; rw [←cpow_mul_nat,inv_mul_cancel₀ (castNZ.mpr hn.ne'),cpow_one]
 have hid:G t/t=(H t)⁻¹:=by
   change (B (H t))⁻¹/t=_
   conv_lhs=>arg 2; rw [←ht]
   dsimp [F]; field_simp
 rw [hid]
 let:Invertible (H t)⁻¹:=invertibleOfNonzero (inv_ne_zero hu)
 have hev:=p.eval₂_reverse_mul_pow (RingHom.id Cc) (H t)⁻¹
 simp only [invOf_eq_inv,inv_inv,eval₂_id,hd] at hev
 rw [←hev,←hBpo,←mul_pow]
 congr 1
 change H t/B (H t)=t at ht
 conv_rhs=>rw [←ht,inv_div]
 exact (divEqMulInv _ _).symm
end
end
section
open Complex
open scoped unitInterval
noncomputable section
theorem extend_exterior_branch {p:CP} {n:ℕ} (hn:0<n)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1)
 {R:Rr} (g:Cc→Cc) (hg:conOn g {w | R≤‖w‖})
 (hpg:∀w,R≤‖w‖→p.eval (g w)=w^n):
 ∃φ:Cc→Cc,anaOnNhd Cc φ {w | 1<‖w‖}∧
 (∀w,1<‖w‖→p.eval (φ w)=w^n)∧
 ∀w,1<‖w‖→R≤‖w‖→φ w=g w:=by
 let D:={w:Cc | 1<‖w‖}
 let P:=D.restrictPreimage p.eval
 have hc:IsCoveringMap P:=(p.isCoveringMapOn_eval.mono (s:=_) (t:=D) (by
   rintro _ h ⟨z,hz,rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
 let scale (w:D):Rr:=max 1 (R/‖(w:Cc)‖)
 have hwpo (w:D):0<‖(w:Cc)‖:=zLtOne.trans w.property
 have hsc:Continuous scale:=contCst.max
   (contCst.div (contNorm.comp continuous_subtype_val) fun w=>(hwpo w).ne')
 let m (v:unitInterval × D):=1+(1-(v.1:Rr))*(scale v.2-1)
 let T (v:unitInterval × D):Cc:=(m v:Cc)*(v.2:Cc)
 have hm (v:unitInterval × D):1≤ m v:=by
   have h:=mulNN (subNN.mpr v.1.property.2) (subNN.mpr (LeMaxL 1 (R/‖(v.2:Cc)‖)))
   dsimp [m,scale]; linarith
 have hT:Continuous T:=by dsimp [T,m]; fun_prop
 have hnm (v:unitInterval × D):‖T v‖=m v*‖(v.2:Cc)‖:=by
   simp [T,absPos (zLtOne.trans_le (hm v))]
 have hD (v:unitInterval × D):T v^n∈D:=by
   change 1<‖T v^n‖; rw [normPow,hnm]
   exact one_lt_pow₀ (v.2.property.trans_le (LeMulOneLeL (hwpo v.2).le (hm v))) hn.ne'
 have hR (w:D):R≤‖T (0,w)‖:=by
   rw [hnm,show m (0,w)=scale w by simp [m]]
   exact (divLeI (hwpo w)).mp (LeMaxR _ _)
 let H:C(unitInterval × D,D):=⟨fun v=>⟨T v^n,hD v⟩,(hT.pow n).subtype_mk _⟩
 let f (w:D):p.eval ⁻¹' D:=⟨g (T (0,w)),by
   change p.eval (g _)∈D; rw [hpg _ (hR w)]; exact hD _⟩
 have hf:Continuous f:=by
   apply Continuous.subtype_mk
   exact hg.comp_continuous (hT.comp (contCst.prodMk contId)) hR
 let f':C(D,p.eval ⁻¹' D):=⟨f,hf⟩
 have h0 (w:D):H (0,w)=P (f' w):=Subtype.ext (hpg _ (hR w)).symm
 let L:=hc.liftHomotopy H f' h0
 have hl (v:unitInterval × D):P (L v)=H v:=congr_fun (hc.liftHomotopy_lifts H f' h0) v
 let Φ (w:D):Cc:=L (1,w)
 have hΦ:Continuous Φ:=continuous_subtype_val.comp (L.continuous.comp (contCst.prodMk contId))
 let φ:Cc→Cc:=fun w=>if h:w∈D then Φ ⟨w,h⟩ else 0
 have hφ (w:D):φ w=Φ w:=dif_pos w.property
 have hCt:conOn φ D:=contIffConDom.mpr (by
   convert hΦ using 1; ext w; exact hφ w)
 have hpro (w:Cc) (hw:w∈D):p.eval (φ w)=w^n:=by
   rw [←Subtype.coe_mk w hw,hφ]; simpa [P,H,T,m,Φ] using congrArg Subtype.val (hl (1,⟨w,hw⟩))
 refine ⟨φ,?_,hpro,?_⟩
 · intro w hw
   have hop:IsOpen D:=isOpeLt contCst contNorm
   have hder:dval p (φ w)≠0:=by
     intro h
     have h':=hcrit _ h
     rw [hpro w hw,normPow] at h'
     exact (one_lt_pow₀ hw hn.ne').not_ge h'
   have hA:anaAt Cc p.eval (φ w):=p.differentiable.analyticAt _
   have hne:deriv p.eval (φ w)≠0:=(p.hasDerivAt _).deriv.trans_ne hder
   let j:=hA.hasStrictDerivAt.localInverse p.eval _ _ hne
   have hj:anaAt Cc j (w^n):=hpro w hw ▸ hA.analyticAt_localInverse hne
   have hpow:anaAt Cc (fun u:Cc=>u^n) w:=analyticAt_id.pow n
   apply (hj.comp (f:=fun u:Cc=>u^n) hpow).congr
   filter_upwards [hop.mem_nhds hw,(hCt.continuousAt (hop.mem_nhds hw)).eventually
     (hA.hasStrictDerivAt.eventually_left_inverse hne)] with u hu hinv
   change j (u^n)=φ u
   rwa [←hpro u hu]
 · intro w hw hRw
   let u:D:=⟨w,hw⟩
   have hscale:scale u=1:=max_eq_left ((divLeOne (hwpo u)).mpr hRw)
   have hTu (t:unitInterval):T (t,u)=w:=by simp [T,m,hscale,u]
   have eq:=hc.const_of_comp (g:=fun t:unitInterval=>L (t,u))
     (L.continuous.comp (contId.prodMk contCst)) (fun a b=>by
       rw [hl,hl]; apply Subtype.ext; change T (a,u)^n=T (b,u)^n; rw [hTu,hTu]) 1 0
   change φ u=g w
   rw [hφ]; change (L (1,u)).val=g w
   rw [eq,show L (0,u)=f' u from hc.liftHomotopy_zero ..]
   exact congrArg g (hTu 0)
theorem exterior_normalized_branch {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1):
 ∃φ G:Cc→Cc,anaOnNhd Cc φ {w | 1<‖w‖}∧
 (∀w,1<‖w‖→p.eval (φ w)=w^n)∧anaAt Cc G 0∧G 0=1∧
 hasDerAt G 0 0∧∀ᶠ w in Bornology.cobounded Cc,φ w=w*G w⁻¹:=by
 obtain ⟨G,hG,hG0,hG',hpow⟩:=exterior_inverse_germ hn hp hd hc
 let g (w:Cc):=w*G w⁻¹
 have hev:∀ᶠ w in Bornology.cobounded Cc,conAt g w∧p.eval (g w)=w^n:=by
   filter_upwards [tendsto_inv₀_cobounded.eventually hG.eventually_continuousAt,
    tendsto_inv₀_cobounded'.eventually hpow,eveCobLeNorm (E:=Cc) 1]
     with w h1 h2 hw
   have hw0:=normPosIff.mp (zLtOne.trans_le hw)
   exact ⟨continuousAt_id.mul (h1.comp (continuousAt_inv₀ hw0)),by
     simpa [g,divEqMulInv,mulComm] using h2⟩
 obtain ⟨R,_,hR⟩:=hasBasis_cobounded_norm.eventually_iff.mp hev
 obtain ⟨φ,hφ,he,hφg⟩:=extend_exterior_branch hn hcrit g (R:=R)
   (fun w hw=>(hR hw).1.continuousWithinAt) (fun w hw=>(hR hw).2)
 refine ⟨φ,G,hφ,he,hG,hG0,hG',?_⟩
 filter_upwards [eveCobLeNorm (E:=Cc) 2,eveCobLeNorm (E:=Cc) R]
   with w hw hwR using hφg w (by linarith) hwR
private theorem exteriorBranchInj {p:CP} {n:ℕ} (hn:0<n)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1)
 {φ G:Cc→Cc} (hc:conOn φ {w | 1<‖w‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n)
 (hG:conAt G 0) (hG0:G 0=1)
 (hinfty:∀ᶠ w in Bornology.cobounded Cc,φ w=w*G w⁻¹):
 InjOn φ {w | 1<‖w‖}:=by
 let D:={w:Cc | 1<‖w‖}
 have cov:IsCoveringMap (D.restrictPreimage p.eval):=
   (p.isCoveringMapOn_eval.mono (t:=D) (by
     rintro _ h ⟨z,hz,rfl⟩; exact (not_lt_of_ge (hcrit z hz)) h)).isCoveringMap_restrictPreimage
 let J:=Ici (1:R)
 have:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
 let W (w:Cc) (r:R):=(r:Cc)*w
 have hWD (w:D) (r:J):W w r∈D:=by
   change 1<‖(r.val:Cc)*w.val‖; rw [normMul,cReal,rAbs,absPos (zLtOne.trans_le r.property)]
   exact w.property.trans_le (LeMulOneLeL (nNN _) r.property)
 let F (w:D) (r:J):p.eval ⁻¹' D:=⟨φ (W w r),by
   change 1<‖p.eval (φ _)‖; rw [he _ (hWD w r),normPow]; exact one_lt_pow₀ (hWD w r) hn.ne'⟩
 have hF (w:D):Continuous (F w):=by
   apply Continuous.subtype_mk; apply hc.comp_continuous _ (hWD w); dsimp [W]; fun_prop
 have hlim (w:D):Tendsto (fun r:R=>φ (W w r)/(r:Cc)) atTop (𝓝 w.val):=by
   have hW:Tendsto (W w) atTop (Bornology.cobounded Cc):=by
     apply tendsto_norm_atTop_iff_cobounded.mp
     apply (tendsto_id.atTop_mul_const (zLtOne.trans w.property)).congr'
     filter_upwards [evenGeAtT (0:R)] with r hr
     simp [W,absNN hr]
   have hGli:=hG.tendsto.comp (tendsto_inv₀_cobounded.comp hW)
   have H:Tendsto (fun r=>w.val*G (W w r)⁻¹) atTop (𝓝 w.val):=by simpa [hG0] using hGli.const_mul w.val
   apply H.congr'
   filter_upwards [hW.eventually hinfty,evenGtAtT (0:R)] with r hr hr0
   rw [hr,eq_div_iff (oRNeZero.mpr hr0.ne')]; dsimp [W]; ring
 intro x hx y hy hxy
 let u:D:=⟨x,hx⟩
 let v:D:=⟨y,hy⟩
 have hpow:x^n=y^n:=(he x hx).symm.trans ((congrArg p.eval hxy).trans (he y hy))
 have hmap:F u=F v:=by
   apply cov.eq_of_comp_eq (hF u) (hF v) _ (⟨1,show (1:R)≤1 from le_rfl⟩:J)
   · apply Subtype.ext; simpa [F,W,u,v] using hxy
   · funext r; apply Subtype.ext
     change p.eval (φ (W u r))=p.eval (φ (W v r))
     rw [he _ (hWD u r),he _ (hWD v r)]; simp [W,u,v,mul_pow,hpow]
 apply tendsto_nhds_unique_of_eventuallyEq (hlim u) (hlim v)
 filter_upwards [evenGeAtT (1:R)] with r hr
 exact congrArg (fun a:p.eval ⁻¹' D=>a.val/(r:Cc)) (congrFun hmap ⟨r,hr⟩)
private theorem exteriorBranchSurj {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc} (hi:InjOn φ {w | 1<‖w‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n):
 SurjOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖}:=by
 classical
 intro z hz
 let b:=ev z p
 have hb:1<‖b‖:=hz
 have hb0:=normPosIff.mp (zLtOne.trans hb)
 let T:=(nthRoots n b).toFinset
 let U:=(p-C b).roots.toFinset
 have hpri:=Complex.isPrimitiveRoot_exp n hn.ne'
 have hc:T.card=n:=by
   rw [show T.card=(nthRoots n b).card from toFiCarNod (hpri.nthRoots_nodup hb0)]
   rw [hpri.card_nthRoots,if_pos ⟨b^((n:Cc)⁻¹),by rw [←cpow_mul_nat,inv_mul_cancel₀ (castNZ.mpr hn.ne'),cpow_one]⟩]
 have hpow {w} (hw:w∈T):w^n=b:=(mem_nthRoots hn).mp (memFin.mp hw)
 have hD {w} (hw:w∈T):1<‖w‖:=by
   by_contra! h
   have H:=pow_le_one₀ (nNN w) h (n:=n)
   rw [←normPow,hpow hw] at H
   exact hb.not_ge H
 have hdeg:(p-C b).natDegree=n:=by rw [degSubC,hd]
 have hne:p-C b≠0:=by intro h; rw [h,degZero] at hdeg; omega
 have hrt (y:Cc):y∈U↔p.eval y=b:=by
   simp [U,inRoots hne,IsRoot,subEqZero]
 have hTU:T.image φ⊆U:=by
   intro a ha
   obtain ⟨w,hw,rfl⟩:=memImg.mp ha
   exact (hrt _).mpr ((he _ (hD hw)).trans (hpow hw))
 have hcd:U.card≤(T.image φ).card:=by
   rw [Finset.card_image_of_injOn (hi.mono (fun w hw=>hD hw)),hc]
   exact (toFinCarLe _).trans ((card_roots' _).trans_eq hdeg)
 have heq:=Finset.eq_of_subset_of_card_le hTU hcd
 obtain ⟨w,hw,hwz⟩:=memImg.mp (heq.symm ▸ (hrt z).mpr rfl)
 exact ⟨w,hD hw,hwz⟩
theorem normalized_exterior_map {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1):
 ∃φ G:Cc→Cc,anaOnNhd Cc φ {w | 1<‖w‖}∧
 BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖}∧
 (∀w,1<‖w‖→p.eval (φ w)=w^n)∧anaAt Cc G 0∧G 0=1∧
 hasDerAt G 0 0∧∀ᶠ w in Bornology.cobounded Cc,φ w=w*G w⁻¹:=by
 obtain ⟨φ,G,hφ,he,hG,hG0,hG',hinfty⟩:=exterior_normalized_branch hn hp hd hc hcrit
 have hi:=exteriorBranchInj hn hcrit hφ.continuousOn he hG.continuousAt hG0 hinfty
 refine ⟨φ,G,hφ,⟨?_,hi,exteriorBranchSurj hd hn hi he⟩,he,hG,hG0,hG',hinfty⟩
 intro w hw; change 1<‖p.eval (φ w)‖; rw [he _ hw,normPow]; exact one_lt_pow₀ hw hn.ne'
theorem exterior_laurent_series {φ G:Cc→Cc}
 (hφ:anaOnNhd Cc φ {w | 1<‖w‖}) (hG:anaAt Cc G 0)
 (h0:G 0=1) (h1:hasDerAt G 0 0)
 (hinfty:∀ᶠ w in Bornology.cobounded Cc,φ w=w*G w⁻¹):
 ∃a:ℕ→Cc,a 0=1∧a 1=0∧∀w:Cc,1<‖w‖→
 HasSum (fun k=>w*(a k/w^k)) (φ w):=by
 let f (t:Cc):=if t=0 then 1 else t*φ t⁻¹
 have hfG:f=ᶠ[𝓝 0] G:=by
   apply _root_.eventually_nhds_iff.mpr
   have H:=tendsto_inv₀_nhdsNE_zero.eventually hinfty
   rw [eventually_nhdsWithin_iff] at H
   obtain ⟨V,hV,hVo,hz⟩:=_root_.eventually_nhds_iff.mp H
   refine ⟨V,fun t ht=>?_,hVo,hz⟩
   by_cases h:t=0
   · simp [h,f,h0]
   · have hh:=hV t ht h
     simp [f,h,hh]
 have hfD:DifferentiableOn Cc f (bal 0 1):=by
   intro t ht
   by_cases h:t=0
   · subst t; exact (hG.congr hfG.symm).differentiableAt.differentiableWithinAt
   · have hnm:‖t‖<1:=by simpa using ht
     have hwin:1<‖t⁻¹‖:=by rw [norm_inv]; exact one_lt_inv₀ (normPosIff.mpr h) |>.mpr hnm
     have H:=differentiableAt_id.mul ((hφ _ hwin).differentiableAt.comp t (differentiableAt_inv h))
     exact (H.congr_of_eventuallyEq ((eventually_ne_nhds h).mono fun u hu=>by simp [f,hu])).differentiableWithinAt
 let a (k:ℕ):=(k.factorial:Cc)⁻¹*iteratedDeriv k f 0
 refine ⟨a,by simp [a,f],by simp [a,(h1.congr_of_eventuallyEq hfG).deriv],?_⟩
 intro w hw
 have hw0:=normPosIff.mp (zLtOne.trans hw)
 have hbal:w⁻¹∈bal (0:Cc) 1:=by simpa [norm_inv] using (inv_lt_one_of_one_lt₀ hw)
 have H:=(Complex.hasSum_taylorSeries_on_ball hfD hbal).mul_left w
 have hval:w*f w⁻¹=φ w:=by simp [f,hw0]
 rw [hval] at H
 simpa only [a,sub_zero,smulEqMul,divEqMulInv,inv_pow,mul_assoc,mulLComm,mulComm] using H
theorem laurent_exterior_displacement {φ:Cc→Cc} {a:ℕ→Cc} (ha0:a 0=1)
   (ha1:a 1=0) (hseries:∀w:Cc,1<‖w‖→
     HasSum (fun k=>w*(a k/w^k)) (φ w)) {r:R} (hr:1<r):
   let M:=fun k:ℕ=>‖a (k+2)‖/r^(k+1)
   Summable M∧∀w:Cc,r≤‖w‖→‖φ w-w‖≤∑' k,M k:=by
 intro M
 have tail (w:Cc) (hw:1<‖w‖):
     HasSum (fun k:ℕ=>a (k+2)/w^(k+1)) (φ w-w):=by
   have H:=(hasSum_nat_add_iff' 2).mpr (hseries w hw)
   have hn:=normNeZeroIff.mp (zLtOne.trans hw).ne'
   have hfun:(fun k:ℕ=>w*(a (k+2)/w^(k+2)))=fun k:ℕ=>a (k+2)/w^(k+1):=by
     funext k; rw [show k+2=k+1+1 by omega,pow_succ]; field_simp
   rw [hfun] at H; simpa [sumRanSuc,ha0,ha1] using H
 have hM:Summable M:=by
   have H:=(tail r (by simpa [absPos (zLtOne.trans hr)] using hr)).summable.norm
   simpa [M,normDiv,normPow,absPos (zLtOne.trans hr)] using H
 refine ⟨hM,fun w hw=>(tail w (hr.trans_le hw)).norm_le_of_bounded hM.hasSum ?_⟩
 intro k
 rw [normDiv,normPow]
 exact divLeL (nNN _) (pow_pos (zLtOne.trans hr) _)
   (powLeL (zLtOne.trans hr).le hw _)
theorem exterior_sublevel_disk_inclusions {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc}
 (hs:SurjOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n)
 {r M:R} (hr:1<r) (hb:∀w,r≤‖w‖→‖φ w-w‖≤M):
 bal (0:Cc) (r-M)⊆{z | ‖ev z p‖<r^n}∧
 {z | ‖ev z p‖≤ r^n}⊆cBall (0:Cc) (r+M):=by
 have hrp:=one_lt_pow₀ hr hn.ne'
 have hpos:=zLtOne.trans hr
 have hp (w:Cc) (hw:1<‖w‖):‖p.eval (φ w)‖=‖w‖^n:=by rw [he _ hw,normPow]
 have hM:0≤M:=(nNN _).trans (hb (r:Cc) (by simp [absPos hpos]))
 constructor
 · intro z hz; change ‖ev z p‖<r^n
   by_contra! h
   obtain ⟨w,hw,rfl⟩:=hs (hrp.trans_le h)
   rw [hp w hw] at h
   have hwr:r≤‖w‖:=le_of_pow_le_pow_left₀ hn.ne' (nNN _) h
   have H:=normSubNormLe w (φ w)
   rw [norm_sub_rev] at H
   have hz':‖φ w‖<r-M:=by simpa using hz
   linarith [hb w hwr]
 · intro z hz
   change ‖ev z p‖≤ r^n at hz
   suffices H:‖z‖≤ r+M by simpa using H
   by_cases hzero:z=0
   · simp [hzero]; positivity
   let f (s:R):=‖p.eval ((s:Cc)*z)‖
   have hinf:Tendsto f atTop atTop:=by
     apply p.tendsto_norm_atTop (natDPosIffDegPos.mp (hd.symm ▸ hn))
     apply (tendsto_id.atTop_mul_const (normPosIff.mpr hzero)).congr'
     filter_upwards [evenGeAtT (0:R)] with t ht using by simp [absNN ht]
   obtain ⟨s,hs1,hsr⟩:=((evenGeAtT (1:R)).and (hinf.eventually_ge_atTop (r^n))).exists
   obtain ⟨t,ht,htval⟩:=intValIcc hs1 (f:=f) (by dsimp [f]; fun_prop)
     (show r^n∈Icc (f 1) (f s) from ⟨by simpa [f] using hz,hsr⟩)
   obtain ⟨w,hw,hw'⟩:=hs (show 1<‖p.eval ((t:Cc)*z)‖ from hrp.trans_eq htval.symm)
   have hnm:=hp w hw
   rw [hw',show ‖p.eval ((t:Cc)*z)‖=r^n from htval] at hnm
   have hwr:r=‖w‖:=(pow_left_inj₀ hpos.le (nNN _) hn.ne').mp hnm
   have H:=normSubNormLe (φ w) w
   have Hb:=hb w hwr.le
   rw [hw',normMul,cReal,rAbs,absPos (zLtOne.trans_le ht.1),←hwr] at H
   rw [hw'] at Hb
   linarith [LeMulOneLeL (nNN z) ht.1]
theorem exterior_level_perimeter {p:CP} {n:ℕ} (hn:0<n) {φ:Cc→Cc}
 (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n) {r:R} (hr:1<r):
 (μH[1]:MeasureTheory.Measure Cc) {z:Cc | ‖ev z p‖=r^n} =
 ∫⁻ θ in Ioc (0:R) (2*piR),eReal (r*‖deriv φ (circleMap 0 r θ)‖):=by
 let W:=circleMap 0 r
 let γ (θ:R):=φ (W θ)
 let v (θ:R):=deriv φ (W θ)*(W θ*cI)
 have hrp:=zLtOne.trans hr
 have hW (θ:R):‖W θ‖=r:=by simp [W,cirMapZero,absPos hrp]
 have hWin (θ):1<‖W θ‖:=hr.trans_eq (hW θ).symm
 have hd (θ:R):hasDerAt γ (v θ) θ:=
   ((hφ (W θ) (hWin θ)).differentiableAt.hasDerivAt).comp θ (hasDCir 0 r θ)
 have hv:Continuous v:=by
   apply contIffCon.mpr; intro θ
   exact (((hφ _ (hWin θ)).deriv.continuousAt.comp
     (hasDCir 0 r θ).continuousAt)).mul ((hasDCir 0 r θ).continuousAt.mul contAtC)
 have him:γ '' Ioc 0 (2*piR)={z:Cc | ‖ev z p‖=r^n}:=by
   rw [show γ '' Ioc 0 (2*piR)=φ '' (W '' Ioc 0 (2*piR)) from (image_image ..).symm,show W '' Ioc 0 (2*piR)=Metric.sphere 0 r from
     (image_circleMap_Ioc 0 r).trans (by rw [absPos hrp])]
   ext z
   constructor
   · rintro ⟨w,hw,rfl⟩
     have h:‖w‖=r:=by simpa using hw
     change ‖p.eval (φ w)‖=r^n
     rw [he _ (h.symm ▸ hr),normPow,h]
   · intro hz
     change ‖ev z p‖=r^n at hz
     obtain ⟨w,hw,rfl⟩:=hb.surjOn (show 1<‖ev z p‖ from (one_lt_pow₀ hr hn.ne').trans_eq hz.symm)
     rw [he w hw,normPow] at hz
     exact ⟨w,by simpa using (pow_left_inj₀ (nNN _) hrp.le hn.ne').mp hz,rfl⟩
 have hsam {x y:R} (h:γ x=γ y):W x=W y:=
   hb.injOn (hWin x) (hWin y) h
 have piece {a b:R} (hab:b-a<2*piR):
     (μH[1]:MeasureTheory.Measure Cc) (γ '' Ioc a b)=∫⁻ t in Ioc a b,eReal ‖v t‖:=by
   apply OMA.Erdos114Lemma4.curve_length_measurable (a:=a) (b:=b) _ (fun t _=>hd t)
     hv.continuousOn msIoc Ioc_subset_Icc_self
   rintro x ⟨hx1,hx2⟩ y ⟨hy1,hy2⟩ h
   exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith,by linarith⟩) (hsam h)
 have hg:Continuous γ:=contIffCon.mpr fun θ=>(hd θ).continuousAt
 have hi:InjOn γ (Ioc 0 (2*piR)):=by
   rintro x ⟨hx1,hx2⟩ y ⟨hy1,hy2⟩ h
   exact eq_of_circleMap_eq hrp.ne' (abs_lt.mpr ⟨by linarith,by linarith⟩) (hsam h)
 let A:=Ioc (0:R) piR
 let B:=Ioc piR (2*piR)
 have hAB:A∪B=Ioc 0 (2*piR):=Ioc_union_Ioc_eq_Ioc piPos.le (by linarith [piPos])
 have hA:A⊆Ioc 0 (2*piR):=hAB ▸ subset_union_left
 have hB:B⊆Ioc 0 (2*piR):=hAB ▸ subset_union_right
 have hdis:Disjoint A B:=disjoint_left.mpr fun _ h k=>k.1.not_ge h.2
 have hdis':Disjoint (γ '' A) (γ '' B):=by
   apply disjoint_left.mpr
   rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
   exact disjoint_left.mp hdis hx ((hi (hB hy) (hA hx) heq) ▸ hy)
 rw [←him,←hAB,image_union,measure_union hdis' (msIoc.image_of_continuousOn_injOn
   hg.continuousOn (hi.mono hB)),piece (a:=0) (b:=piR) (by linarith [piPos]),
   piece (a:=piR) (b:=2*piR) (by linarith [piPos]),lintegral_union msIoc hdis]
 simp only [v,normMul,hW,norm_I,OneMul,mulComm (a:=r)]
 rfl
theorem exterior_annulus_area {p:CP} {n:ℕ} (hn:0<n) {φ:Cc→Cc}
 (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n) {r R:Rr} (hr:1≤ r) (hR:0≤R):
 volμ {z:Cc | ‖ev z p‖∈Ioc (r^n) (R^n)} =
 ∫⁻ w in {w:Cc | ‖w‖∈Ioc r R},eReal (‖deriv φ w‖^2):=by
 let B:={w:Cc | ‖w‖∈Ioc r R}
 have hm:MeasSet B:=msIoc.preimage contNorm.measurable
 have hs:B⊆{w:Cc | 1<‖w‖}:=fun _ h=>hr.trans_lt h.1
 have him:φ '' B={z:Cc | ‖ev z p‖∈Ioc (r^n) (R^n)}:=by
   ext z
   constructor
   · rintro ⟨w,hw,rfl⟩
     change ‖p.eval (φ w)‖∈Ioc (r^n) (R^n)
     rw [he _ (hs hw),normPow]
     exact ⟨pow_lt_pow_left₀ hw.1 (zeroLeOne.trans hr) hn.ne',powLeL (nNN _) hw.2 _⟩
   · intro hz
     have H:1<‖ev z p‖:=(one_le_pow₀ hr).trans_lt hz.1
     obtain ⟨w,hw,rfl⟩:=hb.surjOn H
     change ‖p.eval (φ w)‖∈Ioc (r^n) (R^n) at hz
     rw [he w hw,normPow] at hz
     exact ⟨w,⟨lt_of_pow_lt_pow_left₀ n (nNN _) hz.1,
       le_of_pow_le_pow_left₀ hn.ne' hR hz.2⟩,rfl⟩
 rw [←him]
 have H:=lintegral_abs_det_fderiv_eq_addHaar_image volμ hm
   (fun w (hw:w∈B)=>(((hφ w (hs hw)).differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars Rr).hasFDerivWithinAt)
   (hb.injOn.mono hs)
 simpa [B,ContinuousLinearMap.det,detRes,normCxEq,
   normSqEq] using H.symm
end
end
section
open Complex
open scoped ComplexConjugate
noncomputable section
theorem exterior_second_order_tail {φ:Cc→Cc} {a:ℕ→Cc} (ha0:a 0=1)
 (ha1:a 1=0) (hseries:∀w:Cc,1<‖w‖→
 HasSum (fun k=>w*(a k/w^k)) (φ w)):
 ∃C:R,0≤C∧∀w:Cc,2≤‖w‖→‖φ w-w-a 2/w‖≤C/‖w‖^2:=by
 have tail (w:Cc) (hw:1<‖w‖):
     HasSum (fun k:ℕ=>a (k+3)/w^k) (w^2*(φ w-w-a 2/w)):=by
   have hw0:=normPosIff.mp (zLtOne.trans hw)
   have H:=((hasSum_nat_add_iff' 3).mpr (hseries w hw)).mul_left (w^2)
   have heq:(fun i:ℕ=>w^2*(w*(a (i+3)/w^(i+3)))) =
       fun i=>a (i+3)/w^i:=by
     funext i; rw [pow_add]; field_simp
   rw [heq] at H
   rw [show ∑ i∈fRange 3,w*(a i/w^i)=w+a 2/w by
     simp [sumRanSuc,ha0,ha1]; field_simp] at H
   rwa [sub_add_eq_sub_sub] at H
 let b (k:ℕ):=‖a (k+3)‖/2^k
 have hb:Summable b:=by
   simpa [b,normDiv,normPow] using (tail 2 (by norm_num)).summable.norm
 refine ⟨∑' k,b k,tsum_nonneg (fun k=>by dsimp [b]; positivity),?_⟩
 intro w hw
 have H:=(tail w (by linarith)).norm_le_of_bounded hb.hasSum (fun k=>by
   rw [normDiv,normPow]
   exact divLeL (nNN _) (by positivity:0<(2:R)^k)
     (powLeL (by norm_num) hw k))
 rw [normMul,normPow,mulComm] at H
 exact (leDivI (pow_pos (by linarith:0<‖w‖) _)).mpr H
private def ellipseCorrection (c:Cc):Cc→ₗ[R] Cc:=
 LinearMap.id-c • conjAe.toLinearEquiv.toLinearMap
private theorem ellipseCorrectionApply (c z:Cc):
 ellipseCorrection c z=z-c*conj z:=rfl
private theorem ellipseCorrectionDet (c:Cc):
 (ellipseCorrection c).det=1-‖c‖^2:=by
 rw [←LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two,←normSqEq]
 simp [LinearMap.toMatrix_apply,coe_basisOneI_repr,coe_basisOneI,
  ellipseCorrectionApply,normSqApp]
 ring
private theorem sublevelEllipseSandwich {p:CP} (hp:0<p.degree)
 (T:Cc→ₗ[R] Cc) {s l u:R} (hzero:‖ev 0 p‖≤ s) (hu:0≤u)
 (hboundary:∀z,‖ev z p‖=s→l≤‖T z‖∧‖T z‖≤u):
 T ⁻¹' bal 0 l⊆{z | ‖ev z p‖≤ s}∧
 {z | ‖ev z p‖≤ s}⊆T ⁻¹' cBall 0 u:=by
 constructor
 · intro z hz
   have hz':‖T z‖<l:=by simpa using hz
   by_contra! h
   obtain ⟨t,ht,heq⟩:=intValIcc (by norm_num:(0:R)≤1)
     (f:=fun t:R=>‖p.eval (t • z)‖) (by fun_prop)
     (show s∈Icc ‖p.eval ((0:R) • z)‖ ‖p.eval ((1:R) • z)‖ from
       ⟨by simpa using hzero,by simpa using LeLt (show s<‖ev z p‖ from LtNotGe h)⟩)
   have H:=(hboundary _ heq).1
   rw [map_smul,norm_smul,rAbs,absNN ht.1] at H
   linarith [mulLeLeOneL (nNN (T z)) ht.2]
 · intro z hz
   suffices H:‖T z‖≤u by simpa using H
   by_cases hz0:z=0
   · simpa [hz0] using hu
   have H:Tendsto (fun t:R=>‖p.eval (t • z)‖) atTop atTop:=by
     apply p.tendsto_norm_atTop hp
     apply (tendsto_id.atTop_mul_const (normPosIff.mpr hz0)).congr'
     filter_upwards [evenGeAtT (0:R)] with t ht using by simp [absNN ht]
   obtain ⟨b,hb,hbs⟩:=((evenGeAtT (1:R)).and (H.eventually_ge_atTop s)).exists
   obtain ⟨t,ht,heq⟩:=intValIcc hb (f:=fun t:R=>‖p.eval (t • z)‖)
     (by fun_prop) (show s∈Icc ‖p.eval ((1:R) • z)‖ ‖p.eval (b • z)‖ from
       ⟨by simpa using hz,hbs⟩)
   have H':=(hboundary _ heq).2
   rw [map_smul,norm_smul,rAbs,absPos (zLtOne.trans_le ht.1)] at H'
   exact (LeMulOneLeL (nNN _) ht.1).trans H'
private theorem ellipseBoundaryError {w z b:Cc} {R C:Rr} (hw:‖w‖=R)
 (hR:1≤R) (hb:‖b‖≤R^2)
 (he:‖z-w-b/w‖≤C/R^2):
 ‖ellipseCorrection (b/(R:Cc)^2) z-w‖≤(2*C+‖b‖^2)/R^2:=by
 let c:=b/(R:Cc)^2
 have hRp:0<R:=by linarith
 have hw0:=normNeZeroIff.mp (hw.trans_ne hRp.ne')
 have hc:‖c‖=‖b‖/R^2:=by simp [c,normPow,absPos hRp]
 have hc1:‖c‖≤1:=(hc.le.trans ((divLeOne (by positivity)).mpr hb))
 have hcw:c*conj w=b/w:=by
   have H:=mulCon w
   rw [hw] at H
   dsimp [c]; rw [←H]; field_simp [(_root_.map_ne_zero (starRingEnd Cc)).mpr hw0]
 let e:=z-w-b/w
 have heq:ellipseCorrection c z-w=e-c*conj (e+b/w):=by
   rw [ellipseCorrectionApply]
   have hz:z=w+(e+b/w):=by dsimp [e]; ring
   conv_lhs=>rw [hz,map_add,mul_add,hcw]
   ring
 rw [heq]
 calc
   _≤‖e‖+‖c‖*(‖e‖+‖b/w‖):=by
     grw [normSubLe,normMul,norm_conj,normAddLe]
   _=‖e‖+‖c‖*‖e‖+‖c‖*(‖b‖/R):=by rw [normDiv b w,hw]; ring
   _≤C/R^2+1*(C/R^2)+‖c‖*(‖b‖/1):=by
     gcongr
   _=_:=by rw [hc]; ring
private theorem ellipseAreaErrorLimit (K B σ:Rr):
 Tendsto (fun R:Rr=>((R+σ*K/R^2)^2/(1-B^2/R^4)-R^2)) atTop (𝓝 0):=by
 have h:=tendsto_inv_atTop_zero (𝕜:=Rr)
 have H:Tendsto (fun R:Rr=>
     ((2*σ*K)*R⁻¹+(σ*K)^2*(R⁻¹)^4+B^2*(R⁻¹)^2) /
     (1-B^2*(R⁻¹)^4)) atTop (𝓝 0):=by
   simpa [Pi.div_def] using ((((h.const_mul (2*σ*K)).add ((h.pow 4).const_mul ((σ*K)^2))).add
     ((h.pow 2).const_mul (B^2))).div
     (tendCstNhds.sub ((h.pow 4).const_mul (B^2))) (by norm_num:(1:Rr)-B^2*0^4≠0))
 apply H.congr'
 filter_upwards [evenGtAtT (max 1 |B|)] with R hR
 have h1:=(LeMaxL 1 |B|).trans_lt hR
 have h2:=(LeMaxR 1 |B|).trans_lt hR
 have hd:0<R^4-B^2:=by
   nlinarith [sq_abs B,sqNN (R^2-R),sqNN (R-|B|),
    mul_pos (sub_pos.mpr h2) (show 0<R+|B| by positivity),sqNN (R^2-1)]
 have hd':1-B^2/R^4≠0:=by
   apply ne_of_gt; rw [sub_pos,div_lt_one (by positivity)]; linarith
 field_simp
 ring
theorem exterior_sublevel_area_at_infinity {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc} (hs:SurjOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n)
 {a:ℕ→Cc} (ha0:a 0=1) (ha1:a 1=0)
 (hseries:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w)):
 Tendsto (fun R:Rr=>volμ.real {z:Cc | ‖ev z p‖≤R^n} - piR*R^2)
 atTop (𝓝 0):=by
 obtain ⟨C,hC,htail⟩:=exterior_second_order_tail ha0 ha1 hseries
 let b:=a 2
 let K:=2*C+‖b‖^2
 have hK:0≤K:=by dsimp [K]; positivity
 let f (σ R:Rr):=piR*((R+σ*K/R^2)^2/(1-‖b‖^2/R^4)-R^2)
 have hf (σ:Rr):Tendsto (f σ) atTop (𝓝 0):=by
   simpa [f] using (ellipseAreaErrorLimit K ‖b‖ σ).const_mul piR
 have bounds:∀ᶠ R:Rr in atTop,f (-1) R≤
     volμ.real {z:Cc | ‖ev z p‖≤R^n} - piR*R^2∧
     volμ.real {z:Cc | ‖ev z p‖≤R^n} - piR*R^2≤f 1 R:=by
   filter_upwards [evenGtAtT (2:Rr),evenGtAtT ‖b‖,
     evenGtAtT K,evenGtAtT ‖ev 0 p‖] with R hR hb hKR hp0
   have hRp:0<R:=by linarith
   have hR2:R<R^2:=by nlinarith
   let c:=b/(R:Cc)^2
   have hc:‖c‖=‖b‖/R^2:=by simp [c,normPow,absPos hRp]
   have hc1:‖c‖<1:=by rw [hc,div_lt_one (by positivity)]; linarith
   have hdet:0<(ellipseCorrection c).det:=by
     rw [ellipseCorrectionDet]; nlinarith [nNN c]
   have hdet':(ellipseCorrection c).det=1-‖b‖^2/R^4:=by
     rw [ellipseCorrectionDet,hc,div_pow]; ring
   have hRn:R≤R^n:=by simpa using powLePowR₀ (by linarith:1≤R) hn
   have hε:K/R^2≤K:=divLe hK (by nlinarith)
   have hlow:0≤R-K/R^2:=by linarith
   have hupp:0≤R+K/R^2:=by positivity
   obtain ⟨hl,hu⟩:=sublevelEllipseSandwich
     (natDPosIffDegPos.mp (hd.symm ▸ hn)) (ellipseCorrection c)
     (hp0.le.trans hRn) hupp (l:=R-K/R^2) (by
       intro z hz
       obtain ⟨w,hw,rfl⟩:=hs (show 1<‖ev z p‖ by rw [hz]; linarith)
       rw [he _ hw,normPow] at hz
       have hwR:=(pow_left_inj₀ (nNN _) hRp.le hn.ne').mp hz
       have H:=ellipseBoundaryError (b:=b) hwR (by linarith) (hb.trans hR2).le
         (hwR ▸ htail w (by rw [hwR]; linarith))
       have U:=normSubNormLe (ellipseCorrection c (φ w)) w
       have L:=normSubNormLe w (ellipseCorrection c (φ w))
       rw [norm_sub_rev] at L
       rw [hwR] at U L
       exact ⟨by linarith,by linarith⟩)
   have scale (t:Rr) (ht:0≤t):
       (eReal |(ellipseCorrection c).det⁻¹| *(eReal t^2*NNReal.pi)).toReal =
         piR*t^2/(1-‖b‖^2/R^4):=by
     rw [absPos (inv_pos.mpr hdet),tRMul,realOf (invNN.mpr hdet.le),
      tRMul,tRPow,realOf ht,hdet']
     simp [divEqMulInv]; ring
   have A:=μMono (μ:=volμ) hl
   have B:=μMono (μ:=volμ) hu
   rw [Measure.addHaar_preimage_linearMap volμ hdet.ne',ballVol] at A
   rw [Measure.addHaar_preimage_linearMap volμ hdet.ne',clBallVol] at B
   have hfin:eReal |(ellipseCorrection c).det⁻¹| *
       (eReal (R+K/R^2)^2*NNReal.pi)≠⊤:=by finiteness
   have L:=toRLe (ne_top_of_le_ne_top hfin B) A
   have U:=toRLe hfin B
   rw [scale _ hlow] at L
   rw [scale _ hupp] at U
   change _≤(volμ _).toReal-_∧(volμ _).toReal-_≤_
   simpa only [f,neg_one_mul,OneMul,neg_div,←sub_eq_add_neg,mul_sub,mul_div_assoc] using
     And.intro (sub_le_sub_right L (piR*R^2)) (sub_le_sub_right U (piR*R^2))
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (hf (-1)) (hf 1)
   (bounds.mono fun _ h=>h.1) (bounds.mono fun _ h=>h.2)
theorem exterior_derivative_series {φ:Cc→Cc} {a:ℕ→Cc}
 (hseries:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w))
 {w:Cc} (hw:1<‖w‖):
 HasSum (fun k:ℕ=>(1-(k:Cc))*a k/w^k) (deriv φ w):=by
 obtain ⟨r,hr,hrw⟩:=exists_between hw
 have hrp:=zLtOne.trans hr
 have hrc:1<‖(r:Cc)‖:=by simpa [absPos hrp] using hr
 let F (k:ℕ) (z:Cc):=z*(a k/z^k)
 let U:={z:Cc | r<‖z‖∧‖z‖<‖w‖+1}
 have ho:IsOpen U:=(isOpeLt contCst contNorm).inter (isOpeLt contNorm contCst)
 have hwU:w∈U:=⟨hrw,by linarith⟩
 have hi:Summable (fun k:ℕ=>‖a k‖/r^k):=by
   have H:=((hseries r hrc).mul_left (r:Cc)⁻¹).summable.norm
   simpa [←mul_assoc,hrp.ne',normPow,absPos hrp] using H
 have hd (k:ℕ) (z:Cc) (hz:z∈U):
     hasDerAt (F k) ((1-(k:Cc))*a k/z^k) z:=by
   have hz0:z≠0:=normPosIff.mp (hrp.trans hz.1)
   have H:=(hasDerivAt_id z).mul ((hasDerAtC z (a k)).div (hasDerivAt_pow k z) (pow_ne_zero _ hz0))
   apply H.congr_deriv
   dsimp only [id_eq,Pi.div_apply]
   cases k with
   | zero=>simp
   | succ k=>simp only [Nat.add_one_sub_one,pow_succ,castSucc]; field_simp; ring
 have hB (k:ℕ) (z:Cc) (hz:z∈U):
     ‖F k z‖≤(‖w‖+1)*(‖a k‖/r^k):=by
   simp only [F,normMul,normDiv,normPow]
   exact mulLeMul hz.2.le (divLeL (nNN _) (pow_pos hrp _)
     (powLeL hrp.le hz.1.le _)) (by positivity) (by positivity)
 have H:=Complex.hasSum_deriv_of_summable_norm (hi.mul_left (‖w‖+1))
   (fun k z hz=>(hd k z hz).differentiableAt.differentiableWithinAt) ho hB hwU
 have heq:(fun z=>∑' k,F k z)=ᶠ[𝓝 w] φ:=
   by filter_upwards [ho.mem_nhds hwU] with z hz using (hseries z (hr.trans hz.1)).tsum_eq
 simpa only [(hd _ w hwU).deriv,heq.deriv_eq] using H
theorem circle_power_series_energy {b:ℕ→Cc} (hb:Summable (fun k=>‖b k‖))
 {g:Cc→Cc} (hg:∀z:Cc,‖z‖=1→HasSum (fun k:ℕ=>b k*z^k) (g z)):
 HasSum (fun k=>‖b k‖^2) (circAvg (fun z=>‖g z‖^2) 0 1):=by
 classical
 let P (N:ℕ):CP:=∑ k∈fRange N,monomial k (b k)
 have hcf (N k:ℕ):(P N).coeff k=if k<N then b k else 0:=by
   simp [P,coeff_monomial,Finset.sum_ite_eq']
 have hEva (N:ℕ) (z:Cc):(P N).eval z=∑ k∈fRange N,b k*z^k:=by
   simp [P,eval_finsetSum]
 have hpol (N:ℕ):circAvg (fun z=>‖(P N).eval z‖^2) 0 1 =
     ∑ k∈fRange N,‖b k‖^2:=by
   rw [←sum_sq_norm_coeff_eq_circleAverage]
   have hs:(P N).support⊆fRange N:=by
     intro k hk; by_contra h
     exact (mem_support_iff.mp hk) (by simp [hcf,memRange.mpr.mt h])
   calc
     _=∑ k∈fRange N,‖(P N).coeff k‖^2:=Finset.sum_subset hs
       (fun k _ hk=>by simp [notMem_support_iff.mp hk])
     _=_:=sumEq rfl (fun k hk=>by rw [hcf,if_pos (memRange.mp hk)])
 let W:=circleMap 0 1
 let μ:=volμ.restrict (Ioc (0:R) (2*piR))
 have hw (t:R):‖W t‖=1:=by simp [W,cirMapZero]
 have hc (N:ℕ):Continuous (fun t:R=>‖(P N).eval (W t)‖^2):=by dsimp [W]; fun_prop
 have hbnd (N:ℕ) (t:R):‖(P N).eval (W t)‖≤∑' k,‖b k‖:=by
   rw [hEva]; apply (norm_sum_le ..).trans
   simpa [normMul,normPow,hw] using hb.sum_le_tsum (fRange N) (fun k _=>nNN _)
 have H:Tendsto (fun N=>∫ t,‖(P N).eval (W t)‖^2 ∂μ) atTop
     (𝓝 (∫ t,‖g (W t)‖^2 ∂μ)):=by
   apply tendIntDomCon (fun _=>(∑' k,‖b k‖)^2)
     (fun N=>(hc N).aestronglyMeasurable) (integrable_const _)
   · intro N; exact aeAll μ fun t=>by simp; gcongr; exact hbnd N t
   · exact aeAll μ fun t=>by
       simpa only [hEva] using ((hg (W t) (hw t)).tendsto_sum_nat.norm.pow 2)
 apply (hasSum_iff_tendsto_nat_of_nonneg (fun k=>sqNN _) _).mpr
 simp_rw [←hpol]
 simpa only [circAvg,intLe twoPiPos.le,smulEqMul] using
   H.const_mul (2*piR)⁻¹
theorem exterior_derivative_parseval {φ:Cc→Cc} {a:ℕ→Cc}
 (hseries:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w))
 {t:R} (ht:1<t):
 HasSum (fun k:ℕ=>‖(1-(k:Cc))*a k/(t:Cc)^k‖^2)
 (circAvg (fun z=>‖deriv φ z‖^2) 0 t):=by
 let b (k:ℕ):=(1-(k:Cc))*a k/(t:Cc)^k
 have htp:=zLtOne.trans ht
 have htc:1<‖(t:Cc)‖:=by simpa [absPos htp] using ht
 have H:=circle_power_series_energy (b:=b) (exterior_derivative_series hseries htc).summable.norm
   (g:=fun z=>deriv φ ((t:Cc)/z)) (by
     intro z hz
     have hz0:=normNeZeroIff.mp (hz.trans_ne OneNeZero)
     have hh:1<‖(t:Cc)/z‖:=by simpa [normDiv,hz] using htc
     convert exterior_derivative_series hseries hh using 1
     funext k; dsimp [b]; rw [div_pow]; field_simp)
 have hsc:circAvg (fun z=>‖deriv φ ((t:Cc)/z)‖^2) 0 1 =
     circAvg (fun z=>‖deriv φ z‖^2) 0 t:=by
   simp only [divEqMulInv]
   change circAvg ((fun z:Cc=>‖deriv φ ((t:Cc)*z)‖^2) ·⁻¹) 0 1=_
   rw [Real.circleAverage_zero_one_congr_inv (f:=fun z:Cc=>‖deriv φ ((t:Cc)*z)‖^2)]
   simp [circAvg,cirMapZero]
 rwa [hsc] at H
theorem exterior_perimeter_energy_bound {p:CP} {n:ℕ} (hn:0<n) {φ:Cc→Cc}
 (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n) {r:R} (hr:1<r):
 lenμ.real {z:Cc | ‖ev z p‖=r^n}≤
 2*piR*r*rSqrt (circAvg (fun z=>‖deriv φ z‖^2) 0 r):=by
 let D:=Ioc (0:R) (2*piR)
 let v (θ:R):=‖deriv φ (circleMap 0 r θ)‖
 have hrp:=zLtOne.trans hr
 have hct:Continuous v:=by
   apply contIffCon.mpr; intro θ
   exact ((hφ _ (by simpa [cirMapZero,absPos hrp] using hr)).deriv.continuousAt.comp
     (hasDCir 0 r θ).continuousAt).norm
 have h2:MemLp v 2 (volμ.restrict D):=
   (memLp_two_iff_integrable_sq hct.aestronglyMeasurable).mpr
     (((hct.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
 have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volμ.restrict D) Real.HolderConjugate.two_two
   (Eventually.of_forall (fun θ=>nNN (deriv φ (circleMap 0 r θ))))
   (Eventually.of_forall (fun _=>zeroLeOne)) (by simpa [v] using h2) (memLp_const (1:R))
 simp only [mul_one,Real.rpow_two,one_pow,MeasureTheory.integral_const,rea,restAppUni,
   smulEqMul,←Real.sqrt_eq_rpow,D,Real.volume_Ioc,sub_zero,realOf twoPiPos.le] at H
 rw [rea,exterior_level_perimeter hn hφ hb he hr,←integral_eq_lintegral_of_nonneg_ae
   (aeAll _ (fun θ=>mulNN hrp.le (nNN _))) (hct.const_mul r).aestronglyMeasurable,
   intCMul]
 apply (mlL H hrp.le).trans_eq
 rw [circAvg,intLe twoPiPos.le,smulEqMul,
  Real.sqrt_mul (invNN.mpr twoPiPos.le),Real.sqrt_inv]
 have h:=sqrtSq twoPiPos.le
 have hp:=sqrPos.mpr twoPiPos
 field_simp
 rw [h,mulComm]
theorem integral_annulus_circleAverage {f:Cc→Rr} {r R:Rr} (hr:0<r)
 (hf:conOn f {z:Cc | ‖z‖∈Icc r R}):
 (∫ z in {z:Cc | ‖z‖∈Ioc r R},f z) =
 ∫ t in Ioc r R,t*(2*piR*circAvg f 0 t):=by
 let A:={z:Cc | ‖z‖∈Ioc r R}
 let B:=Ioc r R ×ˢ Ioo (-piR) piR
 let V:=Ioi (0:Rr) ×ˢ Ioo (-piR) piR
 let g (p:Rr × Rr):=p.1*f (circleMap 0 p.1 p.2)
 have hA:MeasSet A:=msIoc.preimage contNorm.measurable
 have hB:MeasSet B:=msIoc.prod msIoo
 have hBV:B⊆V:=fun _ hx=>⟨hr.trans hx.1.1,hx.2⟩
 have hpc (p:Rr × Rr):Complex.polarCoord.symm p=circleMap 0 p.1 p.2:=by
   simp [cirMapZero,Complex.exp_mul_I]
 have hnm (t θ:Rr):‖circleMap 0 t θ‖=|t|:=by simp [cirMapZero]
 have hgi:IgOn g B:=by
   let D:=Icc r R ×ˢ Icc (-piR) piR
   have hct:conOn g D:=by
     apply contFst.continuousOn.mul
     apply hf.comp (by dsimp [circleMap]; fun_prop)
     intro p hp
     change ‖circleMap 0 p.1 p.2‖∈Icc r R
     simpa [hnm,absNN (hr.le.trans hp.1.1)] using hp.1
   exact (hct.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
     (fun _ h=>⟨⟨h.1.1.le,h.1.2⟩,⟨h.2.1.le,h.2.2.le⟩⟩)
 calc
   _=∫ p in V,p.1 • A.indicator f (Complex.polarCoord.symm p):=by
     rw [←intInd hA,←Complex.integral_comp_polarCoord_symm]; rfl
   _=∫ p in V,B.indicator g p:=by
     apply setIConFun (msIoi.prod msIoo)
     intro p hp
     have hmem:Complex.polarCoord.symm p∈A↔p∈B:=by
       simp only [A,B,mem_ofPred_eq,Complex.norm_polarCoord_symm,absPos (show 0<p.1 from hp.1),mem_prod]
       exact ⟨fun h=>⟨h,hp.2⟩,And.left⟩
     change p.1 • A.indicator f (Complex.polarCoord.symm p)=B.indicator g p
     by_cases h:p∈B
     · rw [indMem h,indMem (hmem.mpr h),hpc]; rfl
     · rw [indOut h,indOut (hmem.not.mpr h),smul_zero]
   _=∫ p in B,g p:=by rw [setIntInd hB,inter_eq_right.mpr hBV]
   _=∫ t in Ioc r R,∫ θ in Ioo (-piR) piR,g (t,θ):=setIntegral_prod _ hgi
   _=_:=by
     apply setIConFun msIoc
     intro t _
     dsimp only [g]
     rw [intCMul,←integral_Ioc_eq_integral_Ioo,←intLe (by linarith [piPos])]
     have hp:Function.Periodic (fun θ=>f (circleMap 0 t θ)) (2*piR):=
       fun θ=>congrArg f (periodic_circleMap 0 t θ)
     have H:=hp.intervalIntegral_add_eq (-piR) 0
     rw [show -piR+2*piR=piR by ring,zero_add] at H
     rw [H,circAvg,smulEqMul]
     field_simp
private theorem sublevelVolumeFinite {p:CP} (hp:0<p.degree) (s:R):
 volμ {z:Cc | ‖ev z p‖≤ s}≠⊤:=by
 have H:=(p.isProperMap_eval hp).isCompact_preimage (isCompact_closedBall (0:Cc) s)
 simpa [preimage] using (H.measure_lt_top (μ:=volμ)).ne
private theorem exteriorAnnulusRadial {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc} (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n) {r R:Rr} (hr:1<r) (hR:r≤R):
 volμ.real {z:Cc | ‖ev z p‖≤R^n} - volμ.real {z:Cc | ‖ev z p‖≤ r^n} =
 ∫ t in Ioc r R,t*(2*piR*circAvg (fun z=>‖deriv φ z‖^2) 0 t):=by
 have hrp:=zLtOne.trans hr
 have hc:conOn (fun z=>‖deriv φ z‖^2) {z:Cc | ‖z‖∈Icc r R}:=
   fun z hz=>(((hφ z (hr.trans_le hz.1)).deriv.continuousAt.norm.pow 2).continuousWithinAt)
 have hle:{z:Cc | ‖ev z p‖≤ r^n}⊆{z:Cc | ‖ev z p‖≤R^n}:=
   fun z hz=>hz.trans (powLeL hrp.le hR _)
 have hm:MeasSet {z:Cc | ‖z‖∈Ioc r R}:=msIoc.preimage contNorm.measurable
 rw [←integral_annulus_circleAverage hrp hc,integral_eq_lintegral_of_nonneg_ae
   (μ:=volμ.restrict {z:Cc | ‖z‖∈Ioc r R})
   (aeAll _ (fun z=>sqNN ‖deriv φ z‖)) ((hc.mono (fun z hz=>⟨hz.1.le,hz.2⟩)).aestronglyMeasurable
     hm),
   ←exterior_annulus_area hn hφ hb he hr.le (hrp.le.trans hR)]
 have hset:{z:Cc | ‖ev z p‖∈Ioc (r^n) (R^n)} =
     {z:Cc | ‖ev z p‖≤R^n} \ {z:Cc | ‖ev z p‖≤ r^n}:=by ext; simp [and_comm]
 rw [hset,←rea,measureReal_sdiff hle (msLe (by fun_prop) measCst)
   (sublevelVolumeFinite (natDPosIffDegPos.mp (hd.symm ▸ hn)) _)]
private theorem exterior_energy_tail {φ:Cc→Cc} {a:ℕ→Cc} (ha0:a 0=1) (ha1:a 1=0)
 (hs:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w)) {t:Rr} (ht:1<t):
 HasSum (fun k:ℕ=>((k:Rr)+1)^2*‖a (k+2)‖^2/t^(2*k+4))
 (circAvg (fun z=>‖deriv φ z‖^2) 0 t-1):=by
   have H:=(hasSum_nat_add_iff' 2).mpr (exterior_derivative_parseval hs ht)
   have htp:=zLtOne.trans ht
   have hter (k:ℕ):‖(1-((k+2:ℕ):Cc))*a (k+2)/(t:Cc)^(k+2)‖^2=((k:Rr)+1)^2*‖a (k+2)‖^2/t^(2*k+4):=by
     rw [show 1-((k+2:ℕ):Cc)=-((k:Cc)+1) by push_cast; ring]
     simp only [normDiv,normMul,norm_neg,normPow,cReal,rAbs,
       absPos htp,←Complex.ofReal_natCast,←oROne,←oRAdd,
       absNN (show 0≤(k:Rr)+1 by positivity)]
     rw [div_pow,mul_pow,←pow_mul,show (k+2)*2=2*k+4 by omega]
   simpa only [hter,sumRanSuc,Finset.sum_range_zero,ha0,ha1,Nat.cast_zero,
     castOne,sub_zero,sub_self,OneMul,zero_mul,pow_zero,div_one,zero_div,norm_zero,norm_one,
     zero_pow (by decide:2≠0),one_pow,zero_add,add_zero] using H
theorem exterior_gronwall_area {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc} (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n)
 {a:ℕ→Cc} (ha0:a 0=1) (ha1:a 1=0)
 (hs:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w))
 {r:Rr} (hr:1<r):
 HasSum (fun k:ℕ=>((k:Rr)+1)*‖a (k+2)‖^2/r^(2*k+2))
 (r^2-volμ.real {z:Cc | ‖ev z p‖≤ r^n}/piR):=by
 let E (t:Rr):=circAvg (fun z=>‖deriv φ z‖^2) 0 t
 let V (k:ℕ) (t:Rr):=((k:Rr)+1)^2*‖a (k+2)‖^2/t^(2*k+4)
 let G (k:ℕ) (t:Rr):=((k:Rr)+1)*‖a (k+2)‖^2/t^(2*k+2)
 let J (k:ℕ) (t:Rr):=-2*(((k:Rr)+1)^2*‖a (k+2)‖^2/t^(2*k+3))
 have vseries (t:Rr) (ht:1<t):HasSum (fun k=>V k t) (E t-1):=exterior_energy_tail ha0 ha1 hs ht
 have gsum (t:Rr) (ht:1<t):Summable (fun k=>G k t):=by
   apply Summable.of_nonneg_of_le (fun k=>by dsimp [G]; positivity) _ ((vseries t ht).summable.mul_left (t^2))
   intro k
   dsimp [G,V]
   rw [show 2*k+4=(2*k+2)+2 by omega,pow_add t (2*k+2) 2]
   have htp:=zLtOne.trans ht
   rw [mul_div_assoc',mulComm (t^2),mul_div_mul_right _ _ (pow_ne_zero 2 htp.ne')]
   gcongr
   nlinarith [castNN (α:=Rr) k]
 have jsum (t:Rr) (ht:1<t):HasSum (fun k=>J k t) (-2*t*(E t-1)):=by
   convert (vseries t ht).mul_left (-2*t) using 1
   congr 1; funext k; dsimp [J,V]
   rw [show 2*k+4=(2*k+3)+1 by omega,pow_succ]
   have htp:=zLtOne.trans ht
   field_simp
   rw [pow_succ t (2*k+3),mul_assoc]
 have gd (k:ℕ) (t:Rr) (ht:1<t):hasDerAt (G k) (J k t) t:=by
   have htp:=zLtOne.trans ht
   apply ((hasDerAtC t (((k:Rr)+1)*‖a (k+2)‖^2)).div
     (hasDerivAt_pow (2*k+2) t) (pow_ne_zero _ htp.ne')).congr_deriv
   dsimp [J]
   rw [show 2*k+3=(2*k+1)+2 by omega,
     show 2*k+2=(2*k+1)+1 by omega,pow_add t _ 2,pow_succ]
   push_cast
   field_simp
   ring
 have hdG (t:Rr) (ht:1<t):hasDerAt (fun x=>∑' k,G k x) (-2*t*(E t-1)) t:=by
   obtain ⟨s,hs1,hst⟩:=exists_between ht
   rw [←(jsum t ht).tsum_eq]
   apply hasDerivAt_tsum_of_isPreconnected (jsum s hs1).summable.norm isOpen_Ioi
     isPreconnected_Ioi (fun k y hy=>gd k y (hs1.trans hy)) _ hst (gsum t ht) hst
   intro k y hy
   dsimp [J]
   simp only [abs_mul,abs_div,abs_pow,absPos (zLtOne.trans hs1),
    absPos ((zLtOne.trans hs1).trans hy)]
   gcongr
   exact LeLt hy
 let F (t:Rr):=piR*(t^2 - ∑' k,G k t)
 have dF (t:Rr) (ht:1<t):hasDerAt F (t*(2*piR*E t)) t:=by
   apply (((hasDerivAt_pow 2 t).sub (hdG t ht)).const_mul piR).congr_deriv
   norm_num; ring
 let A (t:Rr):=volμ.real {z:Cc | ‖ev z p‖≤t^n}
 have diff (R:Rr) (hR:r≤R):A R-A r=F R-F r:=by
   rw [show A R-A r=_ from exteriorAnnulusRadial hd hn hφ hb he hr hR,
    ←intLe hR]
   apply inteEqSubHas
   · intro t ht
     rw [uIcc_of_le hR] at ht
     exact dF t (hr.trans_le ht.1)
   · apply conOn.intervalIntegrable
     rw [uIcc_of_le hR]
     apply contId.continuousOn.mul (continuousOn_const.mul _)
     apply Real.ContinuousOn.circleAverage _ (fun t ht=>(zLtOne.trans hr).le.trans ht.1)
     intro z hz
     have hz':‖z‖∈Icc r R:=by simpa using hz
     exact ((hφ z (hr.trans_le hz'.1)).deriv.continuousAt.norm.pow 2).continuousWithinAt
 have hlim:Tendsto (fun R=>∑' k,G k R) atTop (𝓝 0):=by
   have H:=tendsto_tsum_of_dominated_convergence (f:=fun R k=>G k R) (g:=fun _=>(0:Rr))
     (gsum r hr) (fun k=>by
       simpa [G,divEqMulInv] using ((tendsto_inv_atTop_zero (𝕜:=Rr)).pow (2*k+2)).const_mul
         (((k:Rr)+1)*‖a (k+2)‖^2)) (by
       filter_upwards [evenGeAtT r] with R hR k
       have hRp:=(zLtOne.trans hr).trans_le hR
       rw [rAbs,absNN (by dsimp [G]; positivity)]
       dsimp [G]; gcongr)
   simpa using H
 have H:=(exterior_sublevel_area_at_infinity hd hn hb.surjOn he ha0 ha1 hs).add (hlim.const_mul piR)
 have hcon:A r-F r=0:=by
   apply tendsto_nhds_unique (f:=fun _:Rr=>A r-F r) (l:=atTop) tendCstNhds
   simp only [mul_zero,add_zero] at H
   apply H.congr'
   filter_upwards [evenGeAtT r] with R hR
   have H':=diff R hR
   dsimp only [F,A] at H' ⊢
   linarith
 have hval:(∑' k,G k r)=r^2-A r/piR:=by
   dsimp [F] at hcon
   field_simp
   linarith
 exact hval ▸ (gsum r hr).hasSum
theorem exterior_coefficient_budget {p:CP} {n:ℕ} (hd:(degP p)=n)
 (hn:0<n) {φ:Cc→Cc} (hφ:anaOnNhd Cc φ {w | 1<‖w‖})
 (hb:BijOn φ {w | 1<‖w‖} {z | 1<‖ev z p‖})
 (he:∀w,1<‖w‖→p.eval (φ w)=w^n)
 {a:ℕ→Cc} (ha0:a 0=1) (ha1:a 1=0)
 (hs:∀w:Cc,1<‖w‖→HasSum (fun k=>w*(a k/w^k)) (φ w)):
 Summable (fun k:ℕ=>((k:R)+1)*‖a (k+2)‖^2)∧
 ∑' k:ℕ,((k:R)+1)*‖a (k+2)‖^2≤1:=by
 let b (k:ℕ):=((k:R)+1)*‖a (k+2)‖^2
 have hpos (k):0≤b k:=by dsimp [b]; positivity
 have hsum (s:Finset ℕ):∑ k∈s,b k≤1:=by
   have hc:conAt (fun r:R=>∑ k∈s,b k/r^(2*k+2)) 1:=by fun_prop (disch:=norm_num)
   apply le_of_tendsto_of_tendsto (f:=fun r:R=>∑ k∈s,b k/r^(2*k+2))
     (g:=fun r:R=>r^2) (b:=𝓝[>] (1:R))
     (by simpa using (hc.continuousWithinAt (s:=Ioi 1)).tendsto)
     (by simpa using ((show conAt (fun x:R=>x^2) 1 by fun_prop).continuousWithinAt (s:=Ioi 1)).tendsto)
   filter_upwards [self_mem_nhdsWithin] with r (hr:1<r)
   have H:=exterior_gronwall_area hd hn hφ hb he ha0 ha1 hs hr
   have L:=H.summable.sum_le_tsum s (fun k _=>by positivity)
   rw [H.tsum_eq] at L
   exact L.trans (sub_le_self _ (divNN (ENNReal.toReal_nonneg) piPos.le))
 exact ⟨summable_of_sum_le hpos hsum,Real.tsum_le_of_sum_le hpos hsum⟩
theorem sharp_exterior_sublevel_area {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1) {r:R} (hr:1≤ r):
 volμ.real {z:Cc | ‖ev z p‖≤ r^n}≤piR*r^2:=by
 obtain ⟨φ,G,hφ,hb,he,hG,h0,h1,hinf⟩:=normalized_exterior_map hn hp hd hc hcrit
 obtain ⟨a,ha0,ha1,hs⟩:=exterior_laurent_series hφ hG h0 h1 hinf
 apply ge_of_tendsto (f:=fun t:R=>piR*t^2) (x:=𝓝[>] r)
   ((show conAt (fun x:R=>piR*x^2) r by fun_prop).continuousWithinAt.tendsto)
 filter_upwards [self_mem_nhdsWithin] with t (ht:r<t)
 have hG:=exterior_gronwall_area hd hn hφ hb he ha0 ha1 hs (hr.trans_lt ht)
 have hnon:=hG.nonneg (fun k=>by have:0<t:=zLtOne.trans (hr.trans_lt ht); positivity)
 have hle:{z:Cc | ‖ev z p‖≤ r^n}⊆{z:Cc | ‖ev z p‖≤t^n}:=
   fun z hz=>hz.trans (powLeL (zeroLeOne.trans hr) ht.le _)
 apply (volRMono hle (sublevelVolumeFinite (natDPosIffDegPos.mp (hd.symm ▸ hn)) _)).trans
 rw [mulComm]
 exact (divLeI piPos).mp (subNN.mp hnon)
theorem periodic_phase_wirtinger {F:R→R} (hper:Function.Periodic F (2*piR))
   {q:Cc→Cc} {z v:Cc} (hq:hasDerAt q v z) (hz:q z≠0)
   {d:R} (hF:hasDerAt F d (q z).arg):
   let D:=fderiv R (fun w=>F (q w).arg) z
   ((D 1:R):Cc)-I*(D I:Cc)=(d:Cc)*(v/q z)/I:=by
 let u (w:Cc):=q w/q z
 have hu:u z=1:=div_self hz
 have hul:u z∈slitPlane:=hu ▸ one_mem_slitPlane
 have hlog:hasDerAt (fun w=>log (u w)) (v/q z) z:=by
   simpa only [hu,div_one] using (show hasDerAt u (v/q z) z from hq.div_const _).clog hul
 let L:=hlog.hasFDerivAt.restrictScalars R
 have hθ:=(imCLM.hasFDerivAt.comp z L).const_add (q z).arg
 have hbas:(q z).arg+imCLM (log (u z))=(q z).arg:=by simp [hu]
 have hcom:=(hbas.symm ▸ hF:hasDerAt F d ((q z).arg+imCLM (log (u z)))).comp_hasFDerivAt z hθ
 have heq:(fun w=>F (q w).arg)=ᶠ[𝓝 z]
     fun w=>F ((q z).arg+imCLM (log (u w))):=by
   filter_upwards [hq.continuousAt.eventually_ne hz] with w hw
   have H:((q w).arg:Real.Angle)=((q z).arg+(u w).arg:R):=by
     rw [Real.Angle.coe_add,show ((u w).arg:Real.Angle)=_ from arg_div_coe_angle hw hz]; abel
   obtain ⟨k,hk⟩:=Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp H
   have he:(q w).arg=((q z).arg+(u w).arg)+k • (2*piR):=by
     rw [zsmul_eq_mul]; linarith
   rw [he,hper.zsmul k,imCLM_apply,log_im]
 dsimp only
 simp only [compDef] at hcom
 rw [heq.fderiv_eq,hcom.fderiv]
 simp [compApply,Complex.ext_iff,mulRe,Complex.mul_im,
  div_I,mulComm]
end
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
section
open Complex
noncomputable def inverseAreaDensity (p:CP) (f:Cc→ENN) (w:Cc):=
 ((p-C w).roots.map (fun z=>eReal (‖(dval p z)⁻¹‖^2)*f z)).sum
private theorem inverseAreaLocal {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {f:Cc→ENN} (hf:Measurable f)
 (w:Cc) (hw:w∉ critVals p):∃V:Set Cc,IsOpen V∧w∈V∧
 ∀T⊆V,MeasSet T→
 (∫⁻ z in p.eval ⁻¹' T,f z)=∫⁻ t in T,inverseAreaDensity p f t:=by
 classical
 obtain ⟨V,g,hV,hwV,hi,he,_,hg,hr⟩:=regularFiberChart hn hp hd w hw
 refine ⟨V,hV,hwV,?_⟩
 intro T hTV hm
 let B j:=g j '' T
 have left (j):LeftInvOn p.eval (g j) T:=fun t ht=>he j t (hTV ht)
 have hc (j):conOn (g j) T:=fun t ht=>(hg j t (hTV ht)).continuousAt.continuousWithinAt
 have hB j:MeasSet (B j):=hm.image_of_continuousOn_injOn (hc j) (left j).injOn
 have hpai:Pairwise (Function.onFun Disjoint B):=by
   intro i j hij
   apply disjoint_left.mpr
   rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
   have hxy:y=x:=by simpa only [(left j) hy,(left i) hx] using congrArg p.eval hyx
   subst y
   exact hij (hi x (hTV hx) hyx.symm)
 have hcov:p.eval ⁻¹' T=⋃ j,B j:=by
   ext z
   constructor
   · intro hz
     have hdeg:(p-C (ev z p)).natDegree=n:=by rw [degSubC,hd]
     have hne:p-C (ev z p)≠0:=by intro h; rw [h,degZero] at hdeg; omega
     have hrt:z∈(p-C (ev z p)).roots:=(inRoots hne).mpr (by simp)
     rw [hr _ (hTV hz)] at hrt
     obtain ⟨j,_,hj⟩:=mMem.mp hrt
     exact memIUni.mpr ⟨j,_,hz,hj⟩
   · intro hz
     obtain ⟨j,t,ht,rfl⟩:=memIUni.mp hz
     simpa only [mem_preimage,(left j) ht] using ht
 let d (z:Cc):=eReal (‖(dval p z)⁻¹‖^2)*f z
 have hdm:Measurable d:=by dsimp [d]; fun_prop
 have hcha (j):(∫⁻ z in B j,f z)=∫⁻ t in T,d (g j t):=by
   have H:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volμ hm
     (fun t (ht:t∈T)=>((hg j t (hTV ht)).hasFDerivAt.restrictScalars R).hasFDerivWithinAt)
     (left j).injOn f
   simpa [B,d,ContinuousLinearMap.det,detRes,
     normCxEq,normSqEq] using H
 rw [hcov,lintegral_iUnion hB hpai,tsum_fintype]
 simp_rw [hcha]
 rw [←lintegral_finsetSum' (f:=fun j t=>d (g j t)) Finset.univ (fun j _=>hdm.comp_aemeasurable ((hc j).aemeasurable hm))]
 apply setLConFun hm
 intro t ht
 simp [inverseAreaDensity,hr t (hTV ht),d,compDef,Finset.sum]
theorem polynomial_inverse_area {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {f:Cc→ENN} (hf:Measurable f)
 {T:Set Cc} (hT:MeasSet T):
 (∫⁻ z in p.eval ⁻¹' T,f z)=∫⁻ t in T,inverseAreaDensity p f t:=by
 let μ:=(volμ.withDensity f).map p.eval
 let ν:=volμ.withDensity (inverseAreaDensity p f)
 have hμ {S:Set Cc} (hS:MeasSet S):μ S=∫⁻ z in p.eval ⁻¹' S,f z:=by
   rw [show μ S=_ from mapApp p.continuous.measurable hS,
    withApp _ (hS.preimage p.continuous.measurable)]
 have hν {S:Set Cc} (hS:MeasSet S):ν S=∫⁻ t in S,inverseAreaDensity p f t:=
   withApp _ hS
 have loc (w:↥((critVals p)ᶜ)):∃V:Set Cc,IsOpen V∧w.val∈V∧μ.restrict V=ν.restrict V:=by
   obtain ⟨V,hV,hw,H⟩:=inverseAreaLocal hn hp hd hf w.val w.property
   refine ⟨V,hV,hw,?_⟩
   ext S hS
   rw [restApp hS,restApp hS,hμ (hS.inter hV.measurableSet),
    hν (hS.inter hV.measurableSet),H _ interR (hS.inter hV.measurableSet)]
 choose V hV hwV hr using loc
 obtain ⟨J,hJ,hcover⟩:=isOpIUnCou V hV
 let W:=⋃ i∈J,V i
 have hsub:Wᶜ⊆critVals p:=by
   intro z hz
   by_contra h
   apply hz
   change z∈⋃ i∈J,V i
   rw [hcover]
   exact memIUni.mpr ⟨⟨z,h⟩,hwV ⟨z,h⟩⟩
 have hfn:=(critValsFinite hn hp hd).subset hsub
 have hnul:μ Wᶜ=0:=by
   rw [hμ hfn.measurableSet]
   exact setLMeaZer _ _ ((finitePreimageEval hn hp hd hfn).measure_zero _)
 have hnull':ν Wᶜ=0:=by
   rw [hν hfn.measurableSet]
   exact setLMeaZer _ _ (hfn.measure_zero _)
 have H:=(Measure.restrict_biUnion_congr (μ:=μ) (ν:=ν) hJ).mpr (fun i _=>hr i)
 change μ.restrict W=ν.restrict W at H
 rw [restEqSelOfAeMem (ae_iff.mpr hnul),
   restEqSelOfAeMem (ae_iff.mpr hnull')] at H
 rw [←hμ hT,H,hν hT]
theorem polynomial_energy_preimage {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {T:Set Cc} (hT:MeasSet T):
 (∫⁻ z in p.eval ⁻¹' T,eReal (‖dval p z‖^2))=n • volμ T:=by
 let f (z:Cc):=eReal (‖dval p z‖^2)
 rw [polynomial_inverse_area hn hp hd (f:=f) (by dsimp [f]; fun_prop) hT]
 have hnull:∀ᵐ t ∂volμ,t∉ critVals p:=complMemAeIff.mpr ((critValsFinite hn hp hd).measure_zero _)
 have dens:∀ᵐ t ∂volμ,inverseAreaDensity p f t=(n:ENN):=by
   filter_upwards [hnull] with t ht
   obtain ⟨V,g,_,hw,_,_,hne,_,hr⟩:=regularFiberChart hn hp hd t ht
   simp only [inverseAreaDensity,hr _ hw,mapMap,comApp]
   change (∑ j:Fin n,eReal (‖(dval p (g j t))⁻¹‖^2)*f (g j t))=_
   have one (j:Fin n):eReal (‖(dval p (g j t))⁻¹‖^2)*f (g j t)=1:=by
     dsimp only [f]
     rw [norm_inv,←ofMul (sqNN _),←mul_pow,inv_mul_cancel₀ (normNeZeroIff.mpr (hne j t hw))]
     simp
   simp only [one,sumCst,Finset.card_univ,Fintype.card_fin,nsmul_one]
 rw [lintegral_congr_ae (aeRestAe dens),lIntC,restAppUni,nsmul_eq_mul]
end
section
theorem sublevel_derivative_energy {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) {r:R} (hr:0≤ r):
 let E:=(sublevel p r)
 IgOn (fun z=>‖dval p z‖^2) E∧
 (∫ z in E,‖dval p z‖^2)=piR*n*r^2:=by
 intro E
 have he:E=p.eval ⁻¹' ball 0 r:=by ext; simp [E,memBal]
 have H:=polynomial_energy_preimage hn hp hd (T:=ball 0 r) msBall
 rw [←he,ballVol,nsmul_eq_mul] at H
 have hi:IgOn (fun z=>‖dval p z‖^2) E:=by
  refine ⟨by fun_prop,?_⟩
  change (∫⁻ z in E,‖‖dval p z‖^2‖ₑ) < ⊤
  simp_rw [Real.enorm_eq_ofReal (sqNN _)]
  rw [H]; finiteness
 refine ⟨hi,?_⟩
 rw [←oRIntEqLintOR hi (Eventually.of_forall fun z=>sqNN _) ] at H
 have hh:=congrArg ENNReal.toReal H
 rw [realOf (intNN fun _=>sqNN _)] at hh
 simpa [tRMul,tRPow,realOf hr,mulComm,mulLComm,mul_assoc] using hh
end
section
open Real
theorem sublevel_first_derivative_bound {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) {r:R} (hr:0≤ r) {E:Set Cc}
 (hE:E⊆(sublevel p r)) (hfin:volμ E≠⊤):
 (∫ z in E,‖dval p z‖)≤√(π*n*r^2)*√(volμ.real E):=by
 let f (z:Cc):=‖dval p z‖
 obtain ⟨hi,he⟩:=sublevel_derivative_energy hn hp hd hr
 have:IsFiniteMeasure (volμ.restrict E):=⟨by simpa using hfin.lt_top⟩
 have h2:MemLp f 2 (volμ.restrict E):=
  (memLp_two_iff_integrable_sq (by dsimp [f]; fun_prop)).mpr (hi.mono_set hE)
 have h:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volμ.restrict E) Real.HolderConjugate.two_two
  (Eventually.of_forall (fun z=>nNN (dval p z)))
  (Eventually.of_forall (fun _=>zeroLeOne)) (by simpa using h2)
  (memLp_const (1:R))
 simp only [mul_one,Real.rpow_two,one_pow,MeasureTheory.integral_const,rea,restAppUni,
  smulEqMul,←Real.sqrt_eq_rpow] at h
 refine h.trans ?_
 apply mlR _ (by positivity)
 apply sqrt_le_sqrt
 exact (setIMonSet hi (Eventually.of_forall fun _=>sqNN _) hE.eventuallyLE).trans_eq he
end
section
open Complex
theorem inverseAreaDensity_continuousAt {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {f:Cc→R} (hf:Continuous f)
 {w:Cc} (hw:w∉ critVals p):
 conAt (inverseAreaDensity p (fun z=>eReal (f z))) w:=by
 classical
 obtain ⟨V,g,hV,hwV,_,_,hne,hg,hr⟩:=regularFiberChart hn hp hd w hw
 let d j (t:Cc):=eReal (‖(dval p (g j t))⁻¹‖^2*max (f (g j t)) 0)
 have hloc:inverseAreaDensity p (fun z=>eReal (f z))=ᶠ[𝓝 w]
     fun t=>∑ j,d j t:=by
   filter_upwards [hV.mem_nhds hwV] with t ht
   unfold inverseAreaDensity
   rw [hr t ht,mapMap]
   change (∑ j,_)=_
   apply sumEq rfl
   intro j _
   simp [d,ENNReal.ofReal_max]
 apply conAt.congr_of_eventuallyEq _ hloc
 apply tendsto_finsetSum
 intro j _
 have hc:=(hg j w hwV).continuousAt
 have hD:=(((dP p).continuous.continuousAt.comp hc).inv₀ (hne j w hwV)).norm.pow 2
 exact contOR.continuousAt.comp (hD.mul ((hf.continuousAt.comp hc).max contAtC))
theorem inverseAreaDensity_measurable {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {f:Cc→R} (hf:Continuous f):
 Measurable (inverseAreaDensity p (fun z=>eReal (f z))):=by
 apply measurable_of_countable_not_continuousAt
 exact (critValsFinite hn hp hd).countable.mono (fun w hw=>by
   by_contra h
   exact hw (inverseAreaDensity_continuousAt hn hp hd hf h))
end
section
open Complex
noncomputable def radialAreaDensity (p:CP) (f:Cc→R) (r:R):ENN:=
 ∫⁻ t in Ioo (0:R) (2*piR),eReal r *
   inverseAreaDensity p (fun z=>eReal (f z)) (circleMap 0 r t)
theorem regional_arclength_le_radial_liminf {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {Ω:Set Cc} (hΩ:MeasSet Ω)
 {f:Cc→R} (hf:Continuous f)
 (htrace:∀z∈levelSet p∩Ω,‖dval p z‖≤f z):
 lenμ (levelSet p∩Ω)≤
 liminf (radialAreaDensity p f) (𝓝 (1:R)):=by
 let Iθ:=Ioo (0:R) (2*piR)
 let H (r t:R):=eReal r*inverseAreaDensity p
   (fun z=>eReal (f z)) (circleMap 0 r t)
 have hm (r:R):Measurable (H r):=
   measCst.mul ((inverseAreaDensity_measurable hn hp hd hf).comp (continuous_circleMap _ _).measurable)
 rw [regional_arclength hn hp hd hΩ]
 apply le_trans _ (lintegral_liminf_le (μ:=volμ.restrict Iθ) (u:=𝓝 (1:R)) hm)
 apply lintegral_mono_ae
 have hb:=badAnglesFinite hn hp hd (le_refl (0:R)) (le_refl (2*piR))
 rw [ae_restrict_iff' msIoo]
 filter_upwards [complMemAeIff.mpr (hb.measure_zero volμ)] with t ht htI
 have hreg:exp ((t:Cc)*I)∉ critVals p:=fun h=>ht ⟨htI,h⟩
 have he:circleMap 0 1 t=exp ((t:Cc)*I):=by simp [cirMapZero]
 have hct:=inverseAreaDensity_continuousAt hn hp hd hf hreg
 have hθ:conAt (fun r:R=>circleMap 0 r t) 1:=by dsimp [circleMap]; fun_prop
 rw [←he] at hct
 have hten:Tendsto (fun r=>H r t) (𝓝 1) (𝓝 (H 1 t)):=by
   exact ENNReal.Tendsto.mul (contOR.continuousAt.tendsto)
     (Or.inl (by simp)) (hct.tendsto.comp (f:=fun r:R=>circleMap 0 r t) hθ.tendsto) (Or.inr (by simp))
 rw [hten.liminf_eq]
 simp only [H,he,ENNReal.ofReal_one,OneMul,regionalFiber,inverseAreaDensity]
 apply Multiset.sum_map_le_sum_map
 intro z hz
 by_cases hzΩ:z∈Ω
 · rw [indMem hzΩ]
   have hzv:ev z p=exp ((t:Cc)*I):=by
     simpa [isRoo,subEqZero] using isRootMemRoots hz
   have hzL:z∈levelSet p:=by
     change ‖ev z p‖=1
     rw [hzv,norm_exp_ofReal_mul_I]
   have hne:dval p z≠0:=fun hh=>hreg ⟨z,hh,hzv⟩
   rw [←ofMul (sqNN _),norm_inv]
   apply ofLe
   calc
     _=‖dval p z‖⁻¹^2*‖dval p z‖:=by
       field_simp [normNeZeroIff.mpr hne]
     _≤_:=mlL (htrace z ⟨hzL,hzΩ⟩) (sqNN _)
 · simp [indOut hzΩ]
end
section
open Complex
private theorem polarLintegralAnnulus {f:Cc→ENN} (hf:Measurable f)
 {a b:R} (ha:0≤a):
 (∫⁻ z in {z:Cc | ‖z‖∈Ioc a b},f z) =
 ∫⁻ r in Ioc a b,∫⁻ θ in Ioo (0:R) (2*piR),
 eReal r*f (circleMap 0 r θ):=by
 let A:={z:Cc | ‖z‖∈Ioc a b}
 let B:=Ioc a b ×ˢ Ioo (-piR) piR
 let V:=Ioi (0:R) ×ˢ Ioo (-piR) piR
 let g (p:R × R):=eReal p.1*f (-circleMap 0 p.1 p.2)
 have hm:Measurable g:=by dsimp [g,circleMap]; fun_prop
 have hA:MeasSet A:=msIoc.preimage contNorm.measurable
 have hB:MeasSet B:=msIoc.prod msIoo
 have hBV:B⊆V:=fun _ hx=>⟨ha.trans_lt hx.1.1,hx.2⟩
 have hpc (p:R × R):Complex.polarCoord.symm p=circleMap 0 p.1 p.2:=by
   simp [cirMapZero,Complex.exp_mul_I]
 calc
   _=∫⁻ z,A.indicator f (-z):=by rw [lintegral_neg_eq_self,lintInd hA]
   _=∫⁻ p in V,eReal p.1*A.indicator f (-Complex.polarCoord.symm p):=
     (Complex.lintegral_comp_polarCoord_symm (fun z=>A.indicator f (-z))).symm
   _=∫⁻ p in V,B.indicator g p:=by
     apply setLConFun (msIoi.prod msIoo)
     intro p hp
     have he:-Complex.polarCoord.symm p∈A↔p∈B:=by
       simp only [A,B,mem_ofPred_eq,norm_neg,Complex.norm_polarCoord_symm,
        absPos (show 0<p.1 from hp.1),mem_prod]
       exact ⟨fun h=>⟨h,hp.2⟩,And.left⟩
     change eReal p.1*A.indicator f (-Complex.polarCoord.symm p)=B.indicator g p
     by_cases h:p∈B
     · rw [indMem h,indMem (he.mpr h),hpc]
     · rw [indOut h,indOut (he.not.mpr h),mul_zero]
   _=∫⁻ p in B,g p:=by rw [setLInd hB,inter_eq_left.mpr hBV]
   _=∫⁻ r in Ioc a b,∫⁻ θ in Ioo (-piR) piR,g (r,θ):=
     setLIntegral_prod _ hm.aemeasurable
   _=_:=by
     apply setLConFun msIoc
     intro r _
     let h (θ:R):=eReal r*f (circleMap 0 r θ)
     have H:=(measurePreserving_add_right (volμ:Measure R) piR).setLIntegral_comp_preimage
       (s:=Ioo 0 (2*piR)) msIoo (f:=h)
       (measCst.mul (hf.comp (continuous_circleMap _ _).measurable))
     have he:(fun θ:R=>θ+piR) ⁻¹' Ioo 0 (2*piR)=Ioo (-piR) piR:=by
       ext θ; simp only [mem_preimage,mem_Ioo]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
     rw [he] at H
     refine Eq.trans ?_ H
     apply setLConFun msIoo
     intro θ _
     simp [g,h,cirMapZero,add_mul,expAdd,Complex.exp_pi_mul_I]
theorem polynomial_band_area {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic)
   (hd:(degP p)=n) {f:Cc→R} (hf:Continuous f) {a b:R} (ha:0≤a):
   (∫⁻ z in {z:Cc | ‖ev z p‖∈Ioc a b},eReal (f z)) =
     ∫⁻ r in Ioc a b,radialAreaDensity p f r:=
 (polynomial_inverse_area hn hp hd (contOR.comp hf).measurable
   (msIoc.preimage contNorm.measurable)).trans
   (polarLintegralAnnulus (inverseAreaDensity_measurable hn hp hd hf) ha)
end
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
open Complex
open scoped ComplexConjugate RealInnerProductSpace
theorem sublevel_cutoff_wirtinger (p:CP) {b:R→R} {z:Cc} {v:R}
   (hb:hasDerAt b v (‖ev z p‖^2)):
   let g:=fun w:Cc=>(b (‖p.eval w‖^2):Cc)
   (fderiv R g z 1-I*fderiv R g z I)/2 =
     (v:Cc)*conj (ev z p)*dval p z:=by
 let L:=((p.hasDerivAt z).hasFDerivAt.restrictScalars R).norm_sq
 have H:=ofRealCLM.hasFDerivAt.comp z (hb.comp_hasFDerivAt z L)
 dsimp only
 rw [show fderiv R (fun w:Cc=>(b (‖p.eval w‖^2):Cc)) z=_ from H.fderiv]
 change ((v*((2:ℕ) • inner R (ev z p) (1*dval p z)):R) -
   I*(v*((2:ℕ) • inner R (ev z p) (I*dval p z)):R))/2=_
 have hi (u v:Cc):inner R u v=(v*conj u).re:=real_inner_eq_re_inner Cc u v
 apply Complex.ext <;> simp [hi,mulRe,Complex.mul_im,divOfNatRe,Complex.div_ofNat_im] <;> ring
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
open Complex
theorem regional_weighted_band_lower {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) {Ω:Set Cc} (hΩ:MeasSet Ω) {f:Cc→Rr}
 (hf:Continuous f) (htrace:∀z∈levelSet p∩Ω,‖dval p z‖≤f z)
 {c:ENN} (hc:c<lenμ (levelSet p∩Ω)):
 ∃R>(1:Rr),∀(b:Rr),b<R→∀k:Rr→Rr,Continuous k→(∀r,0≤k r)→
 c*(∫⁻ r in Ioc 1 b,eReal (k r))≤
 ∫⁻ z in {z:Cc | ‖ev z p‖∈Ioc 1 b},eReal (k ‖ev z p‖*f z):=by
 obtain ⟨l,R,hLR,hsub⟩:=(eventually_lt_of_lt_liminf (hc.trans_le
   (regional_arclength_le_radial_liminf hn hp hd hΩ hf htrace))).exists_Ioo_subset
 refine ⟨R,hLR.2,?_⟩
 intro b hb k hk hk0
 have hf':Continuous (fun z=>k ‖ev z p‖*f z):=(hk.comp p.continuous.norm).mul hf
 rw [polynomial_band_area hn hp hd hf' zeroLeOne,←lintegral_const_mul (f:=fun r=>eReal (k r)) c (contOR.comp hk).measurable]
 apply setLIntegral_mono' msIoc
 intro r hr
 have hkr:radialAreaDensity p (fun z=>k ‖ev z p‖*f z) r =
     eReal (k r)*radialAreaDensity p f r:=by
   unfold radialAreaDensity
   rw [←lintegral_const_mul (f:=fun t=>eReal r*inverseAreaDensity p (fun z=>eReal (f z)) (circleMap 0 r t)) _ (measCst.mul ((inverseAreaDensity_measurable hn hp hd hf).comp
     (continuous_circleMap _ _).measurable))]
   apply setLConFun msIoo
   intro θ _
   dsimp only
   rw [mulLComm (eReal (k r))]
   congr 1
   unfold inverseAreaDensity
   rw [←Multiset.sum_map_mul_left]
   apply congrArg Multiset.sum
   apply mapCongr rfl
   intro z hz
   have he:ev z p=circleMap 0 r θ:=by
     simpa [isRoo,subEqZero] using isRootMemRoots hz
   have hnm:‖ev z p‖=r:=by
     rw [he,cirMapZero,normMul,norm_exp_ofReal_mul_I,mul_one,cReal,rAbs,
      absPos (zLtOne.trans hr.1)]
   simp [hnm,ofMul (hk0 r),mulLComm]
 rw [hkr,mulComm c]
 exact mul_le_mul_right (LeLt (hsub ⟨hLR.1.trans hr.1,hr.2.trans_lt hb⟩)) _
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
section
open Complex
private noncomputable def lvlCut (R x:Rr):=
 1-Real.smoothTransition ((x-1)/(R^2-1))
private lemma lvlCutSmooth (R:Rr):conDif Rr 1 (lvlCut R):=by
 unfold lvlCut; fun_prop
private lemma lvlCutBounds (R x:Rr):lvlCut R x∈Icc (0:Rr) 1:=
 ⟨subNN.mpr (LeOne _),
   sub_le_self _ (NN _)⟩
private lemma lvlCutOne {R x:Rr} (hR:1<R) (hx:x≤1):lvlCut R x=1:=by
 have h:(x-1)/(R^2-1)≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by nlinarith)
 rw [lvlCut,zeroNP h,sub_zero]
private lemma lvlCutZero {R x:Rr} (hR:1<R) (hx:R^2≤x):lvlCut R x=0:=by
 have h:1≤(x-1)/(R^2-1):=(one_le_div (by nlinarith:0<R^2-1)).mpr (by linarith)
 rw [lvlCut,OneOneLe h,sub_self]
private lemma lvlCutAntitone {R:Rr} (hR:1<R):Antitone (lvlCut R):=by
 intro x y h
 apply sub_le_sub_left
 exact Real.smoothTransition.monotone (divLeDivNNR (sub_le_sub_right h 1) (by nlinarith))
private theorem levelCutoffDerivativeMass {R:Rr} (hR:1<R):
 (∫ r in Ioc 1 R,2*r*(-deriv (lvlCut R) (r^2)))=1:=by
 let b:=lvlCut R
 have hb:=lvlCutSmooth R
 have h (r:Rr):hasDerAt (fun r:Rr=>-(b (r^2))) (2*r*(-deriv b (r^2))) r:=by
   apply ((((hb.differentiable OneNeZero _).hasDerivAt).comp r (hasDerivAt_pow 2 r)).neg).congr_deriv
   norm_num; ring
 rw [←intLe hR.le,
   inteEqSubHas (fun r _=>h r)
     ((show Continuous (fun r:Rr=>2*r*(-deriv b (r^2))) from
       (contCst.mul contId).mul ((hb.continuous_deriv_one.comp (contId.pow 2)).neg)).intervalIntegrable _ _)]
 simp [b,lvlCutOne hR,lvlCutZero hR]
private theorem levelCutoffIntegralLimit {u:Cc→Rr} (hu:Integrable u) (p:CP) {R:ℕ→Rr}
 (hR:Tendsto R atTop (𝓝 1)) (hR1:∀i,1<R i):
 Tendsto (fun i=>∫ z,lvlCut (R i) (‖ev z p‖^2)*u z) atTop
 (𝓝 (∫ z in {z:Cc | ‖ev z p‖≤1},u z)):=by
 let A:={z:Cc | ‖ev z p‖≤1}
 let G (i:ℕ) (z:Cc):=lvlCut (R i) (‖ev z p‖^2)*u z
 have hA:MeasSet A:=msLe p.continuous.norm.measurable measCst
 have hm (i:ℕ):AEStronglyMeasurable (G i) volμ:=
   (((lvlCutSmooth (R i)).continuous.comp (p.continuous.norm.pow 2)).aestronglyMeasurable.mul hu.aestronglyMeasurable)
 have hb (i:ℕ) (z:Cc):‖G i z‖≤‖u z‖:=by
   dsimp only [G]
   rw [normMul,rAbs,absNN (lvlCutBounds (R i) (‖ev z p‖^2)).1]
   exact mulLeLeOneL (nNN _) (lvlCutBounds _ _).2
 have hlim (z:Cc):Tendsto (fun i=>G i z) atTop (𝓝 (A.indicator u z)):=by
   by_cases hz:z∈A
   · rw [indMem hz]
     have hx:‖ev z p‖≤1:=hz
     have hx2:‖ev z p‖^2≤1:=by nlinarith [nNN (ev z p)]
     apply tendCstNhds.congr'
     exact Eventually.of_forall fun i=>by simp only [G,lvlCutOne (hR1 i) hx2,OneMul]
   · rw [indOut hz]
     have hx:1<‖ev z p‖:=LtNotGe hz
     apply tendCstNhds.congr'
     filter_upwards [hR.eventually_lt_const hx] with i hi
     have hx2:(R i)^2≤‖ev z p‖^2:=powLeL (zLtOne.trans (hR1 i)).le hi.le 2
     simp only [G,lvlCutZero (hR1 i) hx2,zero_mul]
 have H:=tendIntDomCon (F:=G) (f:=A.indicator u)
   (fun z=>‖u z‖) hm hu.norm (fun i=>aeAll _ (hb i)) (aeAll _ hlim)
 rwa [intInd hA] at H
end
section
open Complex
open scoped ComplexConjugate
noncomputable def fieldD (s:Cc→Cc) (z:Cc):=
 (fderiv R s z 1-I*fderiv R s z I)/2
private lemma fieldDCont {s:Cc→Cc} (hs:conDif R 1 s):Continuous (fieldD s):=by
 have H (v:Cc):Continuous (fun z=>fderiv R s z v):=
   (hs.continuous_fderiv_apply OneNeZero).comp (contId.prodMk contCst)
 exact ((H 1).sub ((H I).const_mul I)).div_const _
private lemma fieldDCompact {s:Cc→Cc} (hs:hasComSup s):hasComSup (fieldD s):=by
 apply hasComSup.of_support_subset_isCompact hs
 intro z hz
 by_contra h
 exact hz (by simp [fieldD,fderNotTsu R h])
end
section
open Complex
theorem disk_cutoff_boundary_cost {a b:R} (ha:0<a) (hab:a≤b)
 {q:R→R} (hq:conDif R 1 q) (hanti:Antitone q):
 (∫ z in {z:Cc | ‖z‖∈Ioc a b},2*‖z‖*|deriv q (‖z‖^2)|)≤
 2*piR*b*(q (a^2)-q (b^2)):=by
 let v (r:R):=2*r*|deriv q (r^2)|
 have hv:Continuous v:=(contCst.mul contId).mul
   ((hq.continuous_deriv_one.comp (contId.pow 2)).abs)
 have hd (r:R):hasDerAt (fun t:R=>-q (t^2)) (v r) r:=by
   apply ((((hq.differentiable OneNeZero _).hasDerivAt).comp r (hasDerivAt_pow 2 r)).neg).congr_deriv
   simp [v,abs_of_nonpos hanti.deriv_nonpos]; ring
 have hmas:(∫ r in Ioc a b,v r)=q (a^2)-q (b^2):=by
   rw [←intLe hab,inteEqSubHas
     (fun t _=>hd t) (hv.intervalIntegrable _ _)]; ring
 change (∫ z in {z:Cc | ‖z‖∈Ioc a b},v ‖z‖)≤_
 rw [integral_annulus_circleAverage (f:=fun z:Cc=>v ‖z‖) ha (hv.comp contNorm).continuousOn,
  ←hmas,←intCMul]
 have hav (r:R) (hr:0≤ r):circAvg (fun z:Cc=>v ‖z‖) 0 r=v r:=by
   apply Real.circleAverage_const_on_circle
   intro z hz
   exact congrArg v (by simpa [mem_sphere,dist_zero_right,absNN hr] using hz)
 have he:(∫ r in Ioc a b,r*(2*piR*circAvg (fun z:Cc=>v ‖z‖) 0 r)) =
     ∫ r in Ioc a b,r*(2*piR*v r):=by
   apply setIConFun msIoc
   intro r hr
   dsimp only
   rw [hav r (ha.trans hr.1).le]
 rw [he]
 refine setIMonOn ?_ ?_ msIoc ?_
 · exact ((contId.mul (contCst.mul hv)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
 · exact ((contCst.mul hv).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
 · intro r hr
   have hv0:0≤v r:=mulNN (by linarith [hr.1]) (abs_nonneg _)
   calc
     _=(2*piR*r)*v r:=by ring
     _≤_:=mlR (mlL hr.2 (by positivity)) hv0
end
section
open Complex
open scoped ComplexConjugate
private lemma fieldDMul {f g:Cc→Cc} {z:Cc} (hf:difAt R f z)
 (hg:difAt R g z):
 fieldD (fun w=>f w*g w) z=f z*fieldD g z+fieldD f z*g z:=by
 have he:fderiv R (fun w=>f w*g w) z=_:=(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
 simp only [fieldD,he,add_apply,smul_apply,smulEqMul]
 ring
private lemma fieldDHolo {q:Cc→Cc} {z v:Cc} (h:hasDerAt q v z):fieldD q z=v:=by
 unfold fieldD
 rw [(h.hasFDerivAt.restrictScalars R).fderiv]
 change (1*v-I*(I*v))/2=_
 rw [←mul_assoc,I_mul_I]; ring
private lemma fieldDConjHolo {q:Cc→Cc} {z v:Cc} (h:hasDerAt q v z):
 fieldD (fun w=>conj (q w)) z=0:=by
 unfold fieldD
 rw [show fderiv R (fun w=>conj (q w)) z=_ from (conjCLE.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars R)).fderiv]
 change (conj (1*v)-I*conj (I*v))/2=_
 simp [←mul_assoc]
theorem normal_phase_wirtinger {q:Cc→Cc} {z v:Cc} (hq:hasDerAt q v z)
   (hz:q z≠0):
   let N:=fun w=>(‖q w‖:Cc)/q w
   (fderiv R N z 1-I*fderiv R N z I)/2=-(N z*v/(2*q z)):=by
 intro N
 have hqR:=(hq.hasFDerivAt.restrictScalars R).differentiableAt
 have hN:difAt R N z:=by
   change difAt R (fun w=>(‖q w‖:Cc)*(q w)⁻¹) z
   apply difAt.mul
   · exact ofRealCLM.differentiableAt.comp z (hqR.norm R hz)
   · exact ((hq.differentiableAt.inv hz).hasFDerivAt.restrictScalars R).differentiableAt
 have hsq (w:Cc):N w*N w*q w=conj (q w):=by
   by_cases h:q w=0
   · simp [N,h]
   · dsimp [N]
     field_simp [h]
     exact (mulCon _).symm
 have H:=congrArg (fun f=>fieldD f z) (funext hsq)
 change fieldD (fun w=>(N w*N w)*q w) z=fieldD (fun w=>conj (q w)) z at H
 rw [fieldDMul (f:=fun w=>N w*N w) (hN.mul hN) hqR,fieldDMul hN hN,fieldDHolo hq,fieldDConjHolo hq] at H
 have hN0:N z≠0:=div_ne_zero (oRNeZero.mpr (normNeZeroIff.mpr hz)) hz
 change fieldD N z=_
 field_simp [hz]
 apply mul_left_cancel₀ hN0
 linear_combination H
end
section
open Complex
open scoped ComplexConjugate
noncomputable def polynomialNormal (p:CP) (z:Cc):Cc:=
 (‖dval p z/ev z p‖:Cc)/(dval p z/ev z p)
private lemma normalPairing (p:CP) (z:Cc):
 conj (ev z p)*dval p z*polynomialNormal p z =
 (‖ev z p‖*‖dval p z‖:R):=by
 by_cases h:ev z p=0
 · simp [h]
 by_cases h':dval p z=0
 · simp [h']
 let q:=dval p z/ev z p
 have hq:q≠0:=div_ne_zero h' h
 have he:conj (ev z p)*dval p z=(‖ev z p‖:Cc)^2*q:=by
   rw [←mulCon]
   dsimp [q]
   field_simp
 change _*((‖q‖:Cc)/q)=_
 rw [he]
 dsimp [q]
 push_cast
 rw [normDiv,Complex.ofReal_div]
 field_simp
theorem polynomial_normal_derivative {p:CP} {z:Cc} (hp:ev z p≠0)
 (hd:(dP p).eval z≠0):
 fieldD (polynomialNormal p) z=-(polynomialNormal p z *
 (logDeriv (dP p).eval z-(dP p).eval z/ev z p))/2:=by
 let q:=fun w=>(dP p).eval w/p.eval w
 have H:=((dP p).hasDerivAt z).div (p.hasDerivAt z) hp
 have hq:difAt Cc q z:=H.differentiableAt
 have hn:=normal_phase_wirtinger hq.hasDerivAt (div_ne_zero hd hp)
 have he:deriv q z/q z=logDeriv (dP p).eval z-(dP p).eval z/ev z p:=by
   change logDeriv q z=_
   dsimp only [q]
   rw [logDeriv_div (f:=(dP p).eval) (g:=p.eval) z hd hp
     ((dP p).hasDerivAt _).differentiableAt (p.hasDerivAt _).differentiableAt,
     logDeriv_apply p.eval,(p.hasDerivAt z).deriv]
 change fieldD (polynomialNormal p) z=-(polynomialNormal p z*deriv q z/(2*q z)) at hn
 rw [hn,←he]
 ring
end
section
theorem log_derivative_area_bound (q:CP) {E:Set Cc} {R:Rr} (hR:0≤R)
 (hE:volμ E≤volμ (ball (0:Cc) R)):
 IgOn (fun z=>‖dval q z/q.eval z‖) E∧
 (∫ z in E,‖dval q z/q.eval z‖)≤(degP q)*(2*piR*R):=by
 let P (t:Multiset Cc) (z:Cc):=(t.map (fun c=>‖z-c‖⁻¹)).sum
 have aux (t:Multiset Cc):IgOn (P t) E∧(∫ z in E,P t z)≤t.card*(2*piR*R):=by
   induction t using inductionM with
   | empty=>simp [P]
   | cons c t ih=>
     obtain ⟨hi,hle⟩:=riesz_potential_bound c hR hE
     have he:P (c::ₘ t)=fun z=>‖z-c‖⁻¹+P t z:=by ext z; simp [P]
     rw [he,intAdd hi ih.1,cCons,castAdd,castOne,add_mul]
     exact ⟨hi.add ih.1,by linarith [ih.2]⟩
 have point (z:Cc):‖dval q z/q.eval z‖≤P q.roots z:=by
   by_cases hz:q.eval z=0
   · simp only [hz,div_zero,norm_zero]
     exact sumNN fun x hx=>by
       obtain ⟨c,_,rfl⟩:=mMem.mp hx
       positivity
   · rw [(algSplit q).eval_derivative_div_eval_of_ne_zero hz]
     simpa [P,mapMap,compDef] using
       (normMulSumLe ((q.roots.map (fun c=>1/(z-c)))))
 have hi:IgOn (fun z=>‖dval q z/q.eval z‖) E:=(aux q.roots).1.mono' ((dP q).continuous.measurable.div q.continuous.measurable).norm.aestronglyMeasurable (aeAll _ fun z=>by simpa using point z)
 exact ⟨hi,(intMon hi (aux q.roots).1 point).trans
   ((aux q.roots).2.trans_eq (by rw [←(algSplit q).natDegree_eq_card_roots]))⟩
theorem initial_main_term {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hcrit:∀z,dval p z=0→‖ev z p‖≤1):
 (∫ z in (sublevel p 2),‖(dP (dP p)).eval z/dval p z‖)
 ≤2*piR*n:=by
 let R:=1+(n:Rr)⁻¹
 have hn':0<(n:Rr):=by exact_mod_cast hn
 have hr:1≤R:=LeAddNNR (invNN.mpr hn'.le)
 have hpow:(2:Rr)≤R^n:=by
   simpa [R,hn'.ne',one_add_one_eq_two] using one_add_mul_le_pow
     (show -2≤(n:Rr)⁻¹ by linarith [invNN.mpr hn'.le]) n
 have H:=sharp_exterior_sublevel_area hn hp hd hc hcrit hr
 let E:=(sublevel p 2)
 have hsub:E⊆{z:Cc | ‖ev z p‖≤R^n}:=fun _ hz=>hz.le.trans hpow
 have hfin:=sublevelVolumeFinite (natDPosIffDegPos.mp (hd.symm ▸ hn)) (R^n)
 have har:=(volRMono hsub hfin).trans H
 have hEfi:=(μMono hsub).trans_lt hfin.lt_top
 have hvol:volμ E≤volμ (ball (0:Cc) R):=by
   rw [←ENNReal.ofReal_toReal hEfi.ne,ballVol]
   apply (ofLe har).trans_eq
   rw [ofMul piPos.le,ENNReal.ofReal_pow (zeroLeOne.trans hr),←NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal,mulComm]
 have hmai:=(log_derivative_area_bound (dP p) (zeroLeOne.trans hr) hvol).2
 rw [degDer,hd,castSub (by omega:1≤n),castOne] at hmai
 apply hmai.trans
 have hpro:((n:Rr)-1)*R≤n:=by
   dsimp [R]; field_simp; linarith
 nlinarith [mulNN (subNN.mpr hpro) piPos.le]
end
section
open Complex
open scoped ComplexConjugate
private theorem periodicArgSmooth {F:R→R} (hF:conDif R 1 F)
 (hper:Function.Periodic F (2*piR)) {q:Cc→Cc} {z:Cc}
 (hq:ContDiffAt R 1 q z) (hz:q z≠0):
 ContDiffAt R 1 (fun w=>F (q w).arg) z:=by
 let u:=fun w=>q w/q z
 have hu:u z=1:=div_self hz
 have hl:ContDiffAt R 1 (fun w=>log (u w)) z:=
   ((contDiffAt_log (hu ▸ one_mem_slitPlane)).restrict_scalars R).comp z (hq.div_const _)
 have hθ:ContDiffAt R 1 (fun w=>(q z).arg+imCLM (log (u w))) z:=
   contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp z hl)
 apply (hF.contDiffAt.comp z hθ).congr_of_eventuallyEq
 filter_upwards [hq.continuousAt.eventually_ne hz] with w hw
 have H:((q w).arg:Real.Angle)=((q z).arg+(u w).arg:R):=by
   rw [Real.Angle.coe_add,show ((u w).arg:Real.Angle)=_ from arg_div_coe_angle hw hz]; abel
 obtain ⟨j,hj⟩:=Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp H
 have h:(q w).arg=((q z).arg+(u w).arg)+j • (2*piR):=by rw [zsmul_eq_mul]; linarith
 change F (q w).arg=_
 rw [h,hper.zsmul j]
 simp only [comApp,imCLM_apply,log_im]
end
section
open Complex
theorem wirtinger_integral_zero_off_countable {F:Cc→Cc} {S:Set Cc} (hS:S.Countable)
 (hf:∀z∉ S,difAt R F z) (hi:Integrable F)
 (hx:Integrable (fun z=>fderiv R F z 1)) (hy:Integrable (fun z=>fderiv R F z I)):
 (∫ z,fieldD F z)=0:=by
 let e:=measurableEquivRealProd.symm
 let A:=fun z=>fderiv R F z 1
 let B:=fun z=>fderiv R F z I
 have mp:=volume_preserving_equiv_real_prod.symm
 have hi':Integrable (F ∘ e) ((volμ:Measure R).prod volμ):=
   mp.integrable_comp_of_integrable hi
 have hx':Integrable (A ∘ e) ((volμ:Measure R).prod volμ):=
   mp.integrable_comp_of_integrable hx
 have hy':Integrable (B ∘ e) ((volμ:Measure R).prod volμ):=
   mp.integrable_comp_of_integrable hy
 have hA:(∫ z,A z)=0:=by
   rw [←mp.integral_comp e.measurableEmbedding A]
   change (∫ t,(A ∘ e) t ∂(volμ:Measure R).prod volμ)=_
   rw [integral_prod_symm _ hx']
   apply integral_eq_zero_of_ae
   filter_upwards [complMemAeIff.mpr ((hS.image Complex.im).measure_zero volμ),
     hx'.prod_left_ae,hi'.prod_left_ae] with y hyS h1 h2
   apply integral_eq_zero_of_hasDerivAt_of_integrable _ h1 h2
   intro x
   have hne:e (x,y)∉ S:=fun h=>hyS ⟨e (x,y),h,rfl⟩
   have he:hasDerAt (fun t=>e (t,y)) 1 x:=by
     change hasDerAt (fun t=>equivRealProd.symm (t,y)) 1 x
     simp only [equivRealProd_symm_apply]
     simpa using (ofRealCLM.hasDerivAt (x:=x)).add_const ((y:Cc)*I)
   exact (hf _ hne).hasFDerivAt.comp_hasDerivAt x he
 have hB:(∫ z,B z)=0:=by
   rw [←mp.integral_comp e.measurableEmbedding B]
   change (∫ t,(B ∘ e) t ∂(volμ:Measure R).prod volμ)=_
   rw [integral_prod _ hy']
   apply integral_eq_zero_of_ae
   filter_upwards [complMemAeIff.mpr ((hS.image Complex.re).measure_zero volμ),
     hy'.prod_right_ae,hi'.prod_right_ae] with x hxS h1 h2
   apply integral_eq_zero_of_hasDerivAt_of_integrable _ h1 h2
   intro y
   have hne:e (x,y)∉ S:=fun h=>hxS ⟨e (x,y),h,rfl⟩
   have he:hasDerAt (fun t=>e (x,t)) I y:=by
     change hasDerAt (fun t=>equivRealProd.symm (x,t)) I y
     simp only [equivRealProd_symm_apply]
     simpa using
       ((ofRealCLM.hasDerivAt (x:=y)).mul_const I).const_add (x:Cc)
   exact (hf _ hne).hasFDerivAt.comp_hasDerivAt y he
 change (∫ z,(A z-I*B z)*(2:Cc)⁻¹)=0
 rw [integral_mul_const,integral_sub hx (hy.const_mul I),intCMul,hA,hB]
 simp
end
section
open Complex
open scoped ComplexConjugate
theorem normal_phase_cosine {φ:Cc} (hφ:φ≠0) (ψ:Cc):
 (((‖φ‖:Cc)/φ)*ψ).re=cosR (φ/ψ).arg*‖ψ‖:=by
 by_cases hψ:ψ=0
 · simp [hψ]
 let q:=φ/ψ
 have hq:q≠0:=div_ne_zero hφ hψ
 have hnm:‖q‖=‖φ‖/‖ψ‖:=normDiv _ _
 have he:((‖φ‖:Cc)/φ)*ψ=(‖φ‖:Cc)*q⁻¹:=by dsimp [q]; field_simp
 rw [he,re_ofReal_mul,show φ/ψ=q from rfl,cos_arg hq,inv_re,normSqEq]
 field_simp [normNeZeroIff.mpr hq]
 have h1:‖q‖*‖ψ‖=‖φ‖:=(eq_div_iff (normNeZeroIff.mpr hψ)).mp hnm
 rw [←h1]; ring
theorem phase_log_derivative_error {p:CP} {z:Cc} (hd:(dP p).eval z≠0)
   (hp:ev z p≠0) (hψ:logDeriv (dP p).eval z≠0):
   let ψ:=logDeriv (dP p).eval
   let q:=fun w=>(dP p).eval w/(p.eval w*ψ w)
   ‖deriv q z/q z-ψ z‖≤‖(dP p).eval z‖/‖ev z p‖+‖deriv ψ z‖/‖ψ z‖:=by
 intro ψ q
 have he:ψ=fun w=>(dP (dP p)).eval w/(dP p).eval w:=by
   funext w; rw [show ψ w=_ from logDeriv_apply (dP p).eval w,((dP p).hasDerivAt w).deriv]
 have hs:difAt Cc ψ z:=by
   rw [he]; exact ((dP (dP p)).hasDerivAt _).differentiableAt.div ((dP p).hasDerivAt _).differentiableAt hd
 have hx:deriv q z/q z-ψ z=-((dP p).eval z/ev z p+deriv ψ z/ψ z):=by
   change logDeriv q z-ψ z=_
   dsimp only [q]
   rw [logDeriv_div (f:=(dP p).eval) (g:=fun w=>p.eval w*ψ w) z hd (mul_ne_zero hp hψ)
     ((dP p).hasDerivAt _).differentiableAt ((p.hasDerivAt _).differentiableAt.mul hs),
     logDeriv_mul (f:=p.eval) (g:=ψ) z hp hψ (p.hasDerivAt _).differentiableAt hs,
     logDeriv_apply p.eval,(p.hasDerivAt z).deriv]
   rw [logDeriv_apply ψ]
   change ψ z-(_+_)-ψ z=_
   ring
 rw [hx,norm_neg,←normDiv,←normDiv]
 exact normAddLe _ _
end
section
open Complex
theorem wirtinger_by_parts_off_countable {F G:Cc→Cc} {S:Set Cc} (hS:S.Countable)
 (hF:∀z∉ S,difAt R F z) (hG:∀z∉ S,difAt R G z)
 (hFG:Integrable (fun z=>F z*G z))
 (hL:∀v∈({1,I}:Set Cc),Integrable (fun z=>F z*fderiv R G z v))
 (hR:∀v∈({1,I}:Set Cc),Integrable (fun z=>fderiv R F z v*G z)):
 (∫ z,F z*fieldD G z)=-(∫ z,fieldD F z*G z):=by
 let P:=fun z=>F z*G z
 have he (v:Cc):(fun z=>fderiv R P z v)=ᵐ[volμ]
     fun z=>F z*fderiv R G z v+fderiv R F z v*G z:=by
   filter_upwards [complMemAeIff.mpr (hS.measure_zero volμ)] with z hz
   dsimp only [P]
   rw [fdeFunMul (hF z hz) (hG z hz)]
   simp [mulComm]
 have hP v (hv:v∈({1,I}:Set Cc)):=((hL v hv).add (hR v hv)).congr (he v).symm
 have h0:=wirtinger_integral_zero_off_countable hS (fun z hz=>(hF z hz).mul (hG z hz))
   hFG (hP 1 (by simp)) (hP I (by simp))
 have hLs:Integrable (fun z=>F z*fieldD G z):=by
   have H:=((hL 1 (by simp)).sub ((hL I (by simp)).const_mul I)).mul_const (2:Cc)⁻¹
   exact H.congr (aeAll _ fun z=>by dsimp [fieldD]; ring)
 have hRs:Integrable (fun z=>fieldD F z*G z):=by
   have H:=((hR 1 (by simp)).sub ((hR I (by simp)).const_mul I)).mul_const (2:Cc)⁻¹
   exact H.congr (aeAll _ fun z=>by dsimp [fieldD]; ring)
 apply eq_neg_of_add_eq_zero_left
 rw [←intAdd hLs hRs,←h0]
 apply intConAe
 filter_upwards [complMemAeIff.mpr (hS.measure_zero volμ)] with z hz
 exact (fieldDMul (hF z hz) (hG z hz)).symm
end
section
open Complex
open scoped ComplexConjugate
private theorem integrableSmoothFactor {f g:Cc→ Cc} (hf:Integrable f)
 (hK:hasComSup f) (hg:Continuous g):Integrable (fun z=>g z*f z):=by
 apply (inteIffIntSupSub ((Function.support_mul_subset_right g f).trans (subTsu f))).mp
 exact IntegrableOn.continuousOn_mul hg.continuousOn hf.integrableOn hK
theorem quasismooth_cutoff_flux (p:CP) {b:R→ R} (hb:conDif R 1 b)
 {s:Cc→ Cc} {S:Set Cc} (hS:S.Countable) (hs:∀z∉ S,difAt R s z)
 (hK:hasComSup s) (hi:Integrable s)
 (hd:∀v∈({1,I}:Set Cc),Integrable (fun z=>fderiv R s z v)):
 (∫ z,b (‖ev z p‖^2)*(fieldD s z).re) =
 ∫ z,(-deriv b (‖ev z p‖^2))*(conj (ev z p)*dval p z*s z).re:=by
 let g:=fun z:Cc=>(b (‖ev z p‖^2):Cc)
 have hg:conDif R 1 g:=
   ofRealCLM.contDiff.comp (hb.comp (((p.differentiable.contDiff (n:=1)).restrict_scalars R).norm_sq R))
 have hdg v:Continuous (fun z=>fderiv R g z v):=
   (hg.continuous_fderiv_apply OneNeZero).comp (contId.prodMk contCst)
 have H:=wirtinger_by_parts_off_countable hS (fun z _=>hg.differentiable OneNeZero z) hs
   (integrableSmoothFactor hi hK hg.continuous)
   (fun v hv=>integrableSmoothFactor (hd v hv) (hK.fderiv_apply R v) hg.continuous)
   (fun v _=>integrableSmoothFactor hi hK (hdg v))
 have hu:Integrable (fieldD s):=
   ((hd 1 (by simp)).sub ((hd I (by simp)).const_mul I)).div_const 2
 have hL:=integrableSmoothFactor hu (fieldDCompact hK) hg.continuous
 have hR:=integrableSmoothFactor hi hK (fieldDCont hg)
 have hh:=congrArg Complex.re H
 change reCLM (∫ z,g z*fieldD s z)=(- (∫ z,fieldD g z*s z)).re at hh
 rw [neg_re,←reCLM_apply,←reCLM.integral_comp_comm hL,←reCLM.integral_comp_comm hR,←integral_neg] at hh
 calc
   _ = ∫ z,reCLM (g z*fieldD s z):=by simp [g]
   _=_:=hh.trans (intConAe (aeAll _ fun z=>by
     have he:fieldD g z=_:=sublevel_cutoff_wirtinger p ((hb.differentiable OneNeZero _).hasDerivAt)
     change -(fieldD g z*s z).re=_
     rw [he]
     simp [mul_assoc]))
theorem regional_quasismooth_divergence {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) {Ω:Set Cc} (hΩ:MeasSet Ω) {s:Cc→ Cc}
 {S:Set Cc} (hS:S.Countable) (hs:∀z∉ S,difAt Rr s z)
 (hK:hasComSup s) (hi:Integrable s)
 (hder:∀v∈({1,I}:Set Cc),Integrable (fun z=>fderiv Rr s z v))
 (hfc:Continuous (fun z=>(conj (ev z p)*dval p z*s z).re))
 (hpos:∀z,0≤(conj (ev z p)*dval p z*s z).re)
 (htrace:∀z∈levelSet p∩Ω,
 ‖dval p z‖≤(conj (ev z p)*dval p z*s z).re):
 lenμ (levelSet p∩Ω)≤eReal
 (2 * ∫ z in {z:Cc | ‖ev z p‖≤1},((fderiv Rr s z 1-I*fderiv Rr s z I)/2).re):=by
 let u z:=(fieldD s z).re
 let f (z:Cc):=(conj (ev z p)*dval p z*s z).re
 have hu:Integrable u:=(((hder 1 (by simp)).sub ((hder I (by simp)).const_mul I)).div_const (2:Cc)).re
 by_contra! h
 obtain ⟨c,hc,hc1,hc2⟩:=ENNReal.lt_iff_exists_real_btwn.mp h
 obtain ⟨M,hM,hband⟩:=Erdos114Lemma4.regional_weighted_band_lower hn hp hd hΩ hfc htrace hc2
 let R (i:ℕ):=1+1/((i:Rr)+1)
 have hR1 (i):1<R i:=by dsimp [R]; exact lt_add_of_pos_right _ (by positivity)
 have hR:Tendsto R atTop (𝓝 1):=by
   simpa [R] using (tendCstNhds (x:=(1:Rr))).add tendsto_one_div_add_atTop_nhds_zero_nat
 have hlim:=(hR.const_mul 2).mul (levelCutoffIntegralLimit hu p hR hR1)
 have bound:c≤2*1*(∫ z in {z:Cc | ‖ev z p‖≤1},u z):=by
   apply ge_of_tendsto hlim
   filter_upwards [hR.eventually_lt_const hM] with i hir
   let r:=R i
   have hr:1<r:=hR1 i
   let b:=lvlCut r
   have hb:conDif Rr 1 b:=lvlCutSmooth _
   let k (x:Rr):=-deriv b (x^2)
   have hk:Continuous k:=(hb.continuous_deriv_one.comp (contId.pow 2)).neg
   have hk0 x:0≤k x:=neg_nonneg.mpr (lvlCutAntitone hr).deriv_nonpos
   let K:=Ioc 1 r
   let B:={z:Cc | ‖ev z p‖∈K}
   have hki:IgOn k K:=(hk.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
   have hfi:Integrable (fun z=>k ‖ev z p‖*f z):=by
     have hKf:hasComSup f:=
       hK.mul_left.comp_left (g:=Complex.re) rfl
     exact ((hk.comp p.continuous.norm).mul hfc).integrable_of_hasCompactSupport hKf.mul_left
   have hband':=hband r hir k hk hk0
   rw [←oRIntEqLintOR hki (aeAll _ hk0),
     ←oRIntEqLintOR hfi.integrableOn (aeAll _ fun z=>mulNN (hk0 _) (hpos z)),
     ←ofMul hc] at hband'
   have hnon:=setIntegral_nonneg (μ:=(volμ:Measure Cc)) (s:=B) (msIoc.preimage p.continuous.norm.measurable) (fun z _=>mulNN (hk0 ‖ev z p‖) (hpos z))
   have hrea:=(ENNReal.ofReal_le_ofReal_iff hnon).mp hband'
   have hle:=hrea.trans (setILeInt hfi (aeAll _ fun z=>mulNN (hk0 _) (hpos z)))
   change c*(∫ x in K,k x)≤∫ z,(-deriv b (‖ev z p‖^2))*(conj (ev z p)*dval p z*s z).re at hle
   rw [←quasismooth_cutoff_flux p hb hS hs hK hi hder] at hle
   have hmas:1≤(2*r)*(∫ x in K,k x):=by
     rw [←levelCutoffDerivativeMass hr,←intCMul]
     refine setIMonOn ?_ ?_ msIoc ?_
     · exact ((contCst.mul contId).mul hk).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
     · exact hki.const_mul _
     · intro x hx
       exact mlR (by linarith [hx.2]) (hk0 x)
   change c≤(2*r)*(∫ z,b (‖ev z p‖^2)*u z)
   calc
     c=c*1:=(mul_one _).symm
     _≤c*((2*r)*∫ x in K,k x):=mlL hmas hc
     _=(2*r)*(c*∫ x in K,k x):=by ring
     _≤_:=mlL hle (by linarith)
 exact hc1.not_ge (ofLe (by simpa [u,fieldD] using bound))
private theorem polynomialEvalAeNe {p:CP} (hp:p≠0):
 ∀ᵐ z:Cc,ev z p≠0:=by
 filter_upwards [complMemAeIff.mpr (p.roots.toFinset.finite_toSet.measure_zero volμ)] with z hz
 exact fun h=>hz (memFin.mpr ((inRoots hp).mpr h))
theorem rational_log_derivative_area (a b:CP) {E:Set Cc} {R:Rr} (hR:0≤R)
   (hE:volμ E≤volμ (ball (0:Cc) R)):
   let ψ:=fun z=>a.eval z/b.eval z
   IgOn (fun z=>‖deriv ψ z/ψ z‖) E∧
     (∫ z in E,‖deriv ψ z/ψ z‖)≤((degP a)+(degP b):Rr)*(2*piR*R):=by
 intro ψ
 by_cases ha:a=0
 · simp [ψ,ha]; positivity
 by_cases hb:b=0
 · simp [ψ,hb]; positivity
 let A:=fun z=>dval a z/a.eval z
 let B:=fun z=>dval b z/b.eval z
 have eqn:∀ᵐ z:Cc,deriv ψ z/ψ z=A z-B z:=by
   filter_upwards [polynomialEvalAeNe ha,polynomialEvalAeNe hb] with z haz hbz
   change logDeriv (fun w=>a.eval w/b.eval w) z=_
   rw [logDeriv_div z haz hbz (a.hasDerivAt _).differentiableAt (b.hasDerivAt _).differentiableAt]
   simp [A,B,logDeriv_apply,(a.hasDerivAt z).deriv,(b.hasDerivAt z).deriv]
 have hA:=log_derivative_area_bound a hR hE
 have hB:=log_derivative_area_bound b hR hE
 have hsum:=hA.1.add hB.1
 have hm:Measurable (fun z=>‖deriv ψ z/ψ z‖):=by dsimp [ψ]; fun_prop
 have hle:∀ᵐ z ∂volμ.restrict E,‖deriv ψ z/ψ z‖≤‖A z‖+‖B z‖:=by
   filter_upwards [aeRestAe eqn] with z hz
   rw [hz]; exact normSubLe _ _
 have hi:=hsum.mono' hm.aestronglyMeasurable (by simpa [A,B] using hle)
 refine ⟨hi,(intMonAe hi hsum hle).trans ?_⟩
 simp only [Pi.add_apply]
 rw [intAdd hA.1 hB.1,add_mul]
 exact addLeAdd hA.2 hB.2
private theorem normalDirectionalBound {q:Cc→ Cc} {z d:Cc} (hq:hasDerAt q d z)
   (hz:q z≠0) (v:Cc):
   let N:=fun w=>(‖q w‖:Cc)/q w
   ‖fderiv R N z v‖≤‖v‖*‖d/q z‖:=by
 intro N
 have hqR:=(hq.hasFDerivAt.restrictScalars R).differentiableAt
 have hN:difAt R N z:=by
   change difAt R (fun w=>(‖q w‖:Cc)*(q w)⁻¹) z
   exact (ofRealCLM.differentiableAt.comp z (hqR.norm R hz)).mul
     ((hq.differentiableAt.inv hz).hasFDerivAt.restrictScalars R).differentiableAt
 have hsq (w:Cc):N w*N w*q w=conj (q w):=by
   by_cases h:q w=0
   · simp [N,h]
   · dsimp [N]; field_simp [h]; exact (mulCon _).symm
 have h1:‖N z‖=1:=by simp [N,hz]
 have H:=congrArg (fun f:Cc→ Cc=>fderiv R f z v) (funext hsq)
 rw [fdeFunMul (c:=fun w=>N w*N w) (hN.mul hN) hqR,fdeFunMul hN hN,
   show fderiv R (fun w=>conj (q w)) z=_ from
     (conjCLE.hasFDerivAt.comp z (hq.hasFDerivAt.restrictScalars R)).fderiv,
   (hq.hasFDerivAt.restrictScalars R).fderiv] at H
 change (N z*N z*(v*d)+q z*(N z*fderiv R N z v+N z*fderiv R N z v))=conj (v*d) at H
 have he:(2:Cc)*N z*q z*fderiv R N z v=conj (v*d)-N z*N z*(v*d):=by linear_combination H
 have Hle:=(congrArg norm he).le.trans (normSubLe _ _)
 simp only [normMul,h1,norm_conj,normTwo,mul_one,OneMul] at Hle
 rw [normDiv,←mul_div_assoc,leDivI (normPosIff.mpr hz)]
 linarith only [show 2*‖q z‖*‖fderiv R N z v‖≤‖v‖*‖d‖+‖v‖*‖d‖ from Hle,
  show ‖fderiv R N z v‖*‖q z‖=‖q z‖*‖fderiv R N z v‖ from mulComm _ _]
private theorem polynomialNormalRegular {p:CP} {z:Cc}
 (h₁:ev z p≠0) (h₂:dval p z≠0):
 difAt R (polynomialNormal p) z:=by
 let q:=fun t=>dval p t/p.eval t
 have hq:=((dP p).hasDerivAt z).div (p.hasDerivAt z) h₁
 have hn:q z≠0:=div_ne_zero h₂ h₁
 have h:=(hq.hasFDerivAt.restrictScalars R).differentiableAt
 change difAt R (fun t=>(‖q t‖:Cc)*(q t)⁻¹) z
 exact (ofRealCLM.differentiableAt.comp z (h.norm R hn)).mul (h.inv hn)
private theorem polynomialNormalNormLe (p:CP) (z:Cc):‖polynomialNormal p z‖≤1:=by
 unfold polynomialNormal
 rw [normDiv,cReal,rAbs,abs_norm]
 exact div_self_le_one _
private theorem polynomialNormalGradientIntegrable (p:CP) (hp:p≠0)
 (hd:(dP p)≠0) {K:Set Cc} (hK:isCom K) (v:Cc):
 IgOn (fun z=>fderiv Rr (polynomialNormal p) z v) K:=by
 obtain ⟨R,hR,hsub⟩:=hK.isBounded.subset_ball_lt 0 (0:Cc)
 have hA:=(log_derivative_area_bound (dP p) hR.le (μMono hsub)).1
 have hB:=(log_derivative_area_bound p hR.le (μMono hsub)).1
 apply ((hA.add hB).const_mul ‖v‖).mono' (measFdeAppC Rr _ v).aestronglyMeasurable
 filter_upwards [aeRestAe (polynomialEvalAeNe hp),aeRestAe (polynomialEvalAeNe hd)] with z h₁ h₂
 let q:=fun t=>(dP p).eval t/p.eval t
 have hq:difAt Cc q z:=(((dP p).hasDerivAt z).div (p.hasDerivAt z) h₁).differentiableAt
 apply (normalDirectionalBound hq.hasDerivAt (div_ne_zero h₂ h₁) v).trans
 apply mlL _ (nNN _)
 change ‖logDeriv q z‖≤_
 rw [logDeriv_div z h₂ h₁ ((dP p).hasDerivAt _).differentiableAt (p.hasDerivAt _).differentiableAt]
 simpa [logDeriv_apply,(p.hasDerivAt z).deriv,((dP p).hasDerivAt z).deriv] using
   normSubLe (logDeriv (dP p).eval z) (logDeriv p.eval z)
theorem weighted_normal_divergence_across_zeros {n:ℕ} (hn:1≤n) {p:CP}
 (hp:p.Monic) (hd:(degP p)=n) {Ω:Set Cc} (hΩ:MeasSet Ω) {w:Cc→ R}
 (hw:conDif R 1 w) (hK:hasComSup w) (hw0:∀z,0≤w z)
 (hone:∀z∈levelSet p∩Ω,1≤w z):
 lenμ (levelSet p∩Ω)≤eReal
 (2*∫ z in {z:Cc | ‖ev z p‖≤1},
 ((fieldD (fun t=>(w t:Cc)) z)*polynomialNormal p z -
 (w z:Cc)*polynomialNormal p z *
 (logDeriv (dP p).eval z-(dP p).eval z/ev z p)/2).re):=by
 let W:=fun z=>(w z:Cc)
 let N:=polynomialNormal p
 let s:=fun z=>W z*N z
 let K:=tsupport w
 have hW:conDif R 1 W:=ofRealCLM.contDiff.comp hw
 have hWK:hasComSup W:=hK.comp_left (g:=ofRea) (by simp)
 have hSK:hasComSup s:=hWK.mul_right
 have hNm:Measurable N:=by change Measurable (fun z=>(‖(dP p).eval z/ev z p‖:Cc)/((dP p).eval z/ev z p)); fun_prop
 have hsu:tsupport s⊆K:=(tsupport_mul_subset_left (f:=W) (g:=N)).trans (tsupport_comp_subset (g:=ofRea) (by simp) w)
 have hsI:Integrable s:=by
   apply (hW.continuous.integrable_of_hasCompactSupport hWK).mul_bdd hNm.aestronglyMeasurable
   exact aeAll _ (polynomialNormalNormLe p)
 have hdp:(dP p)≠0:=by
   intro h
   have H:=congrArg natDegree (eq_C_of_derivative_eq_zero h)
   simp [hd] at H
   omega
 let S:=(p.roots.toFinset:Set Cc)∪((dP p).roots.toFinset:Set Cc)
 have hS:S.Countable:=(p.roots.toFinset.finite_toSet.union (dP p).roots.toFinset.finite_toSet).countable
 have reg (z:Cc) (hz:z∉ S):ev z p≠0∧(dP p).eval z≠0:=
   ⟨fun h=>hz (Or.inl (memFin.mpr ((inRoots hp.ne_zero).mpr h))),
    fun h=>hz (Or.inr (memFin.mpr ((inRoots hdp).mpr h)))⟩
 have hN (z:Cc) (hz:z∉ S):=polynomialNormalRegular (reg z hz).1 (reg z hz).2
 have hWd:=hW.differentiable OneNeZero
 have hsi (v:Cc):Integrable (fun z=>fderiv R s z v):=by
   apply (inteIffIntSupSub (s:=K) ?_).mp
   · have ha:=IntegrableOn.continuousOn_mul hW.continuous.continuousOn (polynomialNormalGradientIntegrable p hp.ne_zero hdp hK v) hK
     have hc:Continuous (fun z=>fderiv R W z v):=
       (hW.continuous_fderiv_apply OneNeZero).comp (contId.prodMk contCst)
     have hb:=(hc.integrable_of_hasCompactSupport (μ:=volμ) (hWK.fderiv_apply R v)).mul_bdd hNm.aestronglyMeasurable (aeAll _ (polynomialNormalNormLe p))
     apply (ha.add hb.integrableOn).congr
     filter_upwards [aeRestAe (complMemAeIff.mpr (hS.measure_zero volμ))] with z hz
     dsimp only [s]
     rw [fdeFunMul (hWd z) (hN z hz)]
     simp [N,mulComm]
   · intro z hz
     by_contra h
     exact hz (by change fderiv R s z v=0; rw [fderNotTsu R (fun H=>h (hsu H))]; simp)
 have hpai z:(conj (ev z p)*(dP p).eval z*s z).re =
     w z*(‖ev z p‖*‖(dP p).eval z‖):=by
   rw [show conj (ev z p)*(dP p).eval z*s z =
     (w z:Cc)*(conj (ev z p)*(dP p).eval z*polynomialNormal p z) by dsimp [s,W,N]; ring,
     normalPairing,re_ofReal_mul,ofReal_re]
 have H:=regional_quasismooth_divergence (s:=s) hn hp hd hΩ hS (fun z hz=>(hWd z).mul (hN z hz))
   hSK hsI (fun v _=>hsi v) (by simp_rw [hpai]; fun_prop (disch:=exact hw.continuous))
   (fun z=>(hpai z).symm ▸ mulNN (hw0 _) (mulNN (nNN _) (nNN _)))
   (fun z hz=>by rw [hpai,show ‖ev z p‖=1 from hz.1,OneMul]; exact LeMulOneLeL (nNN _) (hone _ hz))
 apply H.trans_eq
 congr 2
 apply intConAe
 filter_upwards [aeRestAe (complMemAeIff.mpr (hS.measure_zero volμ))] with z hz
 change (fieldD s z).re=_
 rw [show fieldD s z=_ from fieldDMul (hWd z) (hN z hz),polynomial_normal_derivative (reg z hz).1 (reg z hz).2]
 congr 1
 dsimp [W,N]
 ring
end
section
open Complex
open scoped ComplexConjugate
noncomputable def radialCut:ContDiffBump (1:R):=
 ⟨1/4,1/2,by norm_num,by norm_num⟩
end
section
open Complex
open scoped ComplexConjugate
theorem stokes_rational_oscillation:
   ∃B:Rr,0≤B∧∀(a b:CP) (g:Cc→ Cc) (S:Set Cc),
     S.Countable→ Measurable g→ hasComSup g→ (∃M:Rr,∀z,‖g z‖≤M)→
     (∀z∉ S,difAt Rr g z)→
     (∀v∈({1,I}:Set Cc),Integrable (fun z=>fderiv Rr g z v))→
     let q:=fun z=>a.eval z/b.eval z
     ‖∫ z,((max (-cosR (q z).arg) 0-1/piR:Rr):Cc) *
       (deriv q z/q z)*g z‖≤B * ∫ z,‖fieldD g z‖:=by
 obtain ⟨F,hper,hF⟩:=stokes_phase_primitive
 have hFc:conDif Rr 1 F:=contDiff_one_iff_deriv.mpr
   ⟨fun x=>(hF x).differentiableAt,by
     have he:deriv F=fun t=>max (-cosR t) 0-1/piR:=funext fun t=>(hF t).deriv
     rw [he]; fun_prop⟩
 obtain ⟨C,hC⟩:=(isCompact_Icc (α:=Rr) (a:=-piR) (b:=piR)).exists_bound_of_continuousOn hFc.continuous.continuousOn
 have hC0:0≤C:=(nNN (F 0)).trans (hC 0 ⟨by linarith [piPos],piPos.le⟩)
 refine ⟨2*C,by positivity,?_⟩
 intro a b g S hS hgm hK ⟨M,hM⟩ hg hgd q
 have hgD:Integrable (fieldD g):=((hgd 1 (by simp)).sub ((hgd I (by simp)).const_mul I)).div_const 2
 by_cases ha:a=0
 · simp [q,ha]; positivity
 by_cases hb:b=0
 · simp [q,hb]; positivity
 let T:=S∪(a.roots.toFinset:Set Cc)∪(b.roots.toFinset:Set Cc)
 have hT:T.Countable:=(hS.union a.roots.toFinset.finite_toSet.countable).union b.roots.toFinset.finite_toSet.countable
 have hr z (hz:z∉ T):ContDiffAt Cc 1 q z∧q z≠0:=by
   have h₁:a.eval z≠0:=fun h=>hz (Or.inl (Or.inr (memFin.mpr ((inRoots ha).mpr h))))
   have h₂:b.eval z≠0:=fun h=>hz (Or.inr (memFin.mpr ((inRoots hb).mpr h)))
   exact ⟨a.differentiable.contDiff.contDiffAt.div b.differentiable.contDiff.contDiffAt h₂,div_ne_zero h₁ h₂⟩
 let V:=fun z=>F (q z).arg
 let U:=fun z=>(V z:Cc)
 let c:=fun z=>max (-cosR (q z).arg) 0-1/piR
 have hc z:|c z|≤1:=by
   have h1:1/piR≤1:=(divLeOne piPos).mpr (by linarith [piGtThr])
   apply abs_le.mpr
   constructor
   · dsimp [c]; linarith [LeMaxR (-cosR (q z).arg) 0]
   · dsimp [c]; have hle:max (-cosR (q z).arg) 0≤1:=max_le (by linarith [Real.neg_one_le_cos (q z).arg]) zeroLeOne
     linarith [one_div_pos.mpr piPos]
 have hUm:Measurable U:=by
   apply Complex.continuous_ofReal.measurable.comp
   exact hFc.continuous.measurable.comp (Complex.measurable_arg.comp (a.continuous.measurable.div b.continuous.measurable))
 have hUb z:‖U z‖≤C:=by simpa [U,V] using hC (q z).arg ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩
 have hV z (hz:z∉ T):=(periodicArgSmooth hFc hper ((hr z hz).1.restrict_scalars Rr) (hr z hz).2).differentiableAt OneNeZero
 have hU z (hz:z∉ T):HasFDerivAt U _ z:=ofRealCLM.hasFDerivAt.comp z (hV z hz).hasFDerivAt
 have eqn z (hz:z∉ T):
     let L:=fderiv Rr V z
     (L 1:Cc)-I*(L I:Cc)=(c z:Cc)*(deriv q z/q z)/I:=
   periodic_phase_wirtinger hper ((hr z hz).1.differentiableAt OneNeZero).hasDerivAt (hr z hz).2 (hF (q z).arg)
 have hDU z (hz:z∉ T):(2*I)*fieldD U z=(c z:Cc)*(deriv q z/q z):=by
   unfold fieldD
   rw [(hU z hz).fderiv]
   change 2*I*((((fderiv Rr V z 1:Rr):Cc)-I*((fderiv Rr V z I:Rr):Cc))/2)=_
   rw [eqn z hz]
   field_simp
 have bound z (hz:z∉ T) v (hv:v∈({1,I}:Set Cc)):
     ‖fderiv Rr U z v‖≤‖deriv q z/q z‖:=by
   let A:=fderiv Rr V z 1
   let B:=fderiv Rr V z I
   have H:‖(A:Cc)-I*(B:Cc)‖≤‖deriv q z/q z‖:=by
     rw [show (A:Cc)-I*(B:Cc)=_ from eqn z hz,normDiv,norm_I,div_one,normMul,cReal,rAbs]
     exact mulLeLeOneL (nNN _) (hc z)
   rw [(hU z hz).fderiv]
   rcases hv with hv | hv
   · change v=1 at hv
     subst v
     change ‖(A:Cc)‖≤_
     apply le_trans _ H
     simpa using Complex.abs_re_le_norm ((A:Cc)-I*(B:Cc))
   · change v=I at hv
     subst v
     change ‖(B:Cc)‖≤_
     apply le_trans _ H
     simpa using Complex.abs_im_le_norm ((A:Cc)-I*(B:Cc))
 obtain ⟨R,hR,hsub⟩:=hK.isBounded.subset_ball_lt 0 (0:Cc)
 have hqI:=(rational_log_derivative_area a b hR.le (μMono hsub)).1
 have hgI:Integrable g:=by
   apply (inteIffIntSupSub (subTsu g)).mp
   exact (igOnCst (C:=M) hK.measure_lt_top.ne).mono' hgm.aestronglyMeasurable (aeAll _ hM)
 have hL v (hv:v∈({1,I}:Set Cc)):=(hgd v hv).bdd_mul hUm.aestronglyMeasurable (aeAll _ hUb)
 have hR' v (hv:v∈({1,I}:Set Cc)):Integrable (fun z=>fderiv Rr U z v*g z):=by
   apply (inteIffIntSupSub ((Function.support_mul_subset_right _ _).trans (subTsu g))).mp
   apply (hqI.mul_const M).mono' ((measFdeAppC Rr U v).mul hgm).aestronglyMeasurable
   filter_upwards [aeRestAe (complMemAeIff.mpr (hT.measure_zero volμ))] with z hz
   change ‖fderiv Rr U z v*g z‖≤_
   rw [normMul]
   exact mulLeMul (bound z hz v hv) (hM z) (nNN _) (nNN _)
 have H:=wirtinger_by_parts_off_countable hT (fun z hz=>(hU z hz).differentiableAt)
   (fun z hz=>hg z (fun h=>hz (Or.inl (Or.inl h)))) (hgI.bdd_mul hUm.aestronglyMeasurable (aeAll _ hUb)) hL hR'
 have he:(∫ z,(c z:Cc)*(deriv q z/q z)*g z)=(2*I)*∫ z,fieldD U z*g z:=by
   rw [←intCMul]
   apply intConAe
   filter_upwards [complMemAeIff.mpr (hT.measure_zero volμ)] with z hz
   rw [←mul_assoc,hDU z hz]
 rw [he,←neg_eq_iff_eq_neg.mpr H,normMul,norm_neg]
 simp only [normMul,norm_I,mul_one,Complex.norm_ofNat]
 have hi:=hgD.bdd_mul hUm.aestronglyMeasurable (aeAll _ hUb)
 have hle:=intMon hi.norm (hgD.norm.const_mul C) (fun z=>by
   change ‖U z*fieldD g z‖≤C*‖fieldD g z‖
   rw [normMul]; exact mlR (hUb z) (nNN _))
 rw [intCMul] at hle
 linarith [norm_integral_le_integral_norm (fun z=>U z*fieldD g z) (μ:=volμ)]
end
section
open Complex
open scoped ComplexConjugate
noncomputable def logPhaseCut (x:R):=Real.smoothTransition (1+x/logR 2)
theorem logPhaseCut_bounds:conDif R 1 logPhaseCut∧
 (∀x,logPhaseCut x∈Icc (0:R) 1)∧
 (∀x≤-logR 2,logPhaseCut x=0)∧
 (∀x≥0,logPhaseCut x=1)∧
 ∃M:R,0≤M∧∀x,|deriv logPhaseCut x|≤M:=by
 have h2:=Real.log_pos (by norm_num:(1:R)<2)
 have hs:conDif R 1 logPhaseCut:=by unfold logPhaseCut; fun_prop
 have h0 (x:R) (hx:x≤-logR 2):logPhaseCut x=0:=by
   apply zeroNP
   linarith [(divLeI h2).mpr (show x≤-1*logR 2 by linarith)]
 have h1 (x:R) (hx:0≤x):logPhaseCut x=1:=
   OneOneLe (LeAddNNR (divNN hx h2.le))
 refine ⟨hs,fun x=>⟨NN _,LeOne _⟩,h0,h1,?_⟩
 obtain ⟨M,hM⟩:=(isCompact_Icc (α:=R) (a:=-logR 2) (b:=0)).exists_bound_of_continuousOn hs.continuous_deriv_one.continuousOn
 have hM0:=(nNN _).trans (hM 0 ⟨by linarith,le_rfl⟩)
 refine ⟨M,hM0,fun x=>?_⟩
 by_cases hx:x < -logR 2
 · have he:logPhaseCut=ᶠ[𝓝 x] fun _=>(0:R):=(gt_mem_nhds hx).mono (fun t ht=>h0 t ht.le)
   simpa [he.deriv_eq] using hM0
 by_cases hx':0<x
 · have he:logPhaseCut=ᶠ[𝓝 x] fun _=>(1:R):=(lt_mem_nhds hx').mono (fun t ht=>h1 t ht.le)
   simpa [he.deriv_eq] using hM0
 exact hM x ⟨le_of_not_gt hx,le_of_not_gt hx'⟩
noncomputable def phaseAmplitude (ψ:Cc→ Cc) (l:Cc→ R) (z:Cc):Cc:=
 (logPhaseCut (logR ‖ψ z‖-logR (l z)):Cc)*((‖ψ z‖:Cc)/ψ z)
theorem phase_amplitude_estimate:∃C:R,0≤C∧
 ∀(ψ:Cc→ Cc) (l:Cc→ R) (z v:Cc),difAt Cc ψ z→
 difAt R l z→ 0<l z→ ψ z≠0→
 difAt R (phaseAmplitude ψ l) z∧‖phaseAmplitude ψ l z‖≤1∧
 (‖ψ z‖<l z/2→ fderiv R (phaseAmplitude ψ l) z v=0)∧
 (l z≤‖ψ z‖→ phaseAmplitude ψ l z=(‖ψ z‖:Cc)/ψ z)∧
 ‖fderiv R (phaseAmplitude ψ l) z v‖≤C *
 (‖v‖*‖deriv ψ z/ψ z‖+ |fderiv R l z v| / l z):=by
 obtain ⟨hc,h01,hlo,hhi,M,hM0,hM⟩:=logPhaseCut_bounds
 refine ⟨M+1,by positivity,?_⟩
 intro ψ l z v hψ hl hl0 hψ0
 let t:=fun w=>logR ‖ψ w‖-logR (l w)
 let u:=fun w=>‖ψ w‖
 let N:=fun w=>(‖ψ w‖:Cc)/ψ w
 let A:=fun w=>(logPhaseCut (t w):Cc)
 have hn:0<‖ψ z‖:=normPosIff.mpr hψ0
 have hr:=hψ.hasDerivAt.hasFDerivAt.restrictScalars R
 have hnm:difAt R u z:=hr.differentiableAt.norm R hψ0
 have hN:difAt R N z:=
   (ofRealCLM.differentiableAt.comp z hnm).mul (hr.differentiableAt.inv hψ0)
 have hNz:‖N z‖=1:=by simp [N,hψ0]
 have hu:=(Real.hasDerivAt_log hn.ne').comp_hasFDerivAt z hnm.hasFDerivAt
 have hl':=(Real.hasDerivAt_log hl0.ne').comp_hasFDerivAt z hl.hasFDerivAt
 have ht:HasFDerivAt t _ z:=hu.sub hl'
 have hA:=ofRealCLM.hasFDerivAt.comp z (((hc.differentiable OneNeZero _).hasDerivAt).comp_hasFDerivAt z ht.differentiableAt.hasFDerivAt)
 have hA1:‖A z‖≤1:=by simpa [A,absNN (h01 _).1] using (h01 (t z)).2
 change difAt R (fun w=>A w*N w) z∧_
 refine ⟨hA.differentiableAt.mul hN,by change ‖A z*N z‖≤1; simpa [normMul,hNz] using hA1,?_,?_,?_⟩
 · intro hx
   have hh:t z < -logR 2:=by
     have H:=Real.log_lt_log hn hx
     rw [Real.log_div hl0.ne' (by norm_num)] at H
     dsimp [t]; linarith
   have he:phaseAmplitude ψ l=ᶠ[𝓝 z] 0:=by
     filter_upwards [ht.continuousAt.eventually_lt_const hh] with x hx
     change (logPhaseCut (t x):Cc)*N x=0
     simp [hlo _ hx.le]
   rw [he.fderiv_eq]; simp
 · intro hx
   change (logPhaseCut (t z):Cc)*N z=N z
   rw [hhi (t z) (subNN.mpr (Real.log_le_log hl0 hx))]; simp
 · have hdir:‖fderiv R u z v‖≤‖v‖*‖deriv ψ z‖:=by
     have hnD:=(contDiffAt_norm R hψ0 (n:=1)).differentiableAt OneNeZero
     rw [show fderiv R u z=_ from (hnD.hasFDerivAt.comp z hr).fderiv]
     change ‖fderiv R norm (ψ z) (v*deriv ψ z)‖≤_
     apply ((fderiv R norm (ψ z)).le_opNorm _).trans
     rw [normMul]
     exact mulLeLeOneL (by positivity) (norm_fderiv_norm hnD).le
   let T:=‖v‖*‖deriv ψ z/ψ z‖+ |fderiv R l z v|/l z
   have htd:|fderiv R t z v|≤T:=by
     rw [ht.fderiv]
     change |(‖ψ z‖)⁻¹*fderiv R u z v-(l z)⁻¹*fderiv R l z v|≤_
     rw [←rAbs]
     apply (normSubLe _ _).trans
     dsimp [T]
     simp only [abs_mul,abs_inv,absPos hn,absPos hl0,normDiv,←mul_div_assoc]
     rw [mulComm ‖ψ z‖⁻¹,mulComm (l z)⁻¹]
     exact addLeAdd (mlR hdir (invNN.mpr hn.le)) le_rfl
   have had:‖fderiv R A z v‖≤M*T:=by
     rw [show fderiv R A z=_ from hA.fderiv]
     change ‖((deriv logPhaseCut (t z)*fderiv R t z v:R):Cc)‖≤_
     rw [cReal,rAbs,abs_mul]
     exact mulLeMul (hM _) htd (abs_nonneg _) hM0
   change ‖fderiv R (fun w=>A w*N w) z v‖≤_
   rw [fdeFunMul (c:=A) (d:=N) hA.differentiableAt hN]
   change ‖A z*fderiv R N z v+N z*fderiv R A z v‖≤_
   apply (normAddLe _ _).trans
   rw [normMul,normMul,hNz,OneMul]
   have hD:=(mulLeLeOneL (nNN _) hA1).trans (normalDirectionalBound hψ.hasDerivAt hψ0 v)
   dsimp only [T] at had
   nlinarith only [hD,had,divNN (abs_nonneg (fderiv R l z v)) hl0.le]
end
section
open Complex
private noncomputable def scaledCap (s:R) (k:ℕ) (c z:Cc):R:=
 min ((‖z-c‖⁻¹)^2) (4^k/s^2)
private theorem scaledCapArea {s:R} (hs:0<s) (c:Cc) {E:Set Cc} (hE:volμ E≠⊤) (k:ℕ):
 IgOn (scaledCap s k c) E∧
 (∫ z in E,scaledCap s k c z)≤volμ.real E/s^2+k*(4*piR):=by
 have hi i:IgOn (scaledCap s i c) E:=by
   apply (igOnCst (C:=(4:R)^i/s^2) hE).mono' (by unfold scaledCap; fun_prop)
   exact aeAll _ fun z=>by rw [rAbs,absNN (by unfold scaledCap; positivity)]; exact minLeR _ _
 refine ⟨hi k,?_⟩
 induction k with
 | zero=>
   have H:=intMon (hi 0) (igOnCst (C:=(1:R)/s^2) hE) (fun z=>show scaledCap s 0 c z≤1/s^2 by simp [scaledCap])
   simpa [divEqMulInv] using H
 | succ k ih=>
   let r:R:=s/(2^k)
   let B:=ball c r
   let U:=B.indicator (fun _:Cc=>(4:R)^(k+1)/s^2)
   have hr:0<r:=by dsimp [r]; positivity
   have hUi:Integrable U:=(igOnCst (C:=(4:R)^(k+1)/s^2) μBallLtTop.ne).integrable_indicator msBall
   have hU0 z:0≤U z:=indNN (fun _ _=>by positivity) _
   have hste z:scaledCap s (k+1) c z≤ scaledCap s k c z+U z:=by
     by_cases hz:z∈B
     · rw [show U z=_ from indMem hz _]
       exact (minLeR _ _).trans (LeAddNNL (by unfold scaledCap; positivity))
     · rw [show U z=_ from indOut hz _,add_zero]
       have hd:r≤‖z-c‖:=by simpa [B,memBal,disEqNorm] using hz
       have hx:‖z-c‖⁻¹≤2^k/s:=by simpa [r] using inv_anti₀ hr hd
       have hy:‖z-c‖⁻¹^2≤4^k/s^2:=by
         calc
           _≤((2:R)^k/s)^2:=powLeL (by positivity) hx 2
           _=_:=by rw [div_pow,←pow_mul,mulComm k,pow_mul]; norm_num
       exact (min_le_left _ _).trans_eq (min_eq_left hy).symm
   have HU:(∫ z,U z)=4*piR:=by
     rw [show (∫ z,U z)=_ from intInd msBall,setIntC,smulEqMul]
     simp only [B,rea,ballVol,tRMul,tRPow,realOf hr.le,ENNReal.coe_toReal,NNReal.coe_real_pi]
     dsimp [r]
     rw [show (4:R)^(k+1)=(((2:R)^k)^2)*4 by rw [pow_succ,←pow_mul,mulComm k,pow_mul]; norm_num]
     field_simp
   have H:=intMon (hi _) ((hi k).add hUi.integrableOn) hste
   simp only [Pi.add_apply] at H
   rw [intAdd (hi k) hUi.integrableOn] at H
   have Hu:=(setILeInt (s:=E) hUi (aeAll _ hU0)).trans_eq HU
   push_cast
   linarith
theorem derivative_log_pole_squares (a:CP) {z:Cc} (hz:a.eval z≠0):
 ‖deriv (fun w=>dval a w/a.eval w) z‖≤
 (a.roots.map (fun c=>(‖z-c‖⁻¹)^2)).sum:=by
 let F:=fun (s:Multiset Cc) (w:Cc)=>(s.map (fun c=>1/(w-c))).sum
 let G:=fun (s:Multiset Cc)=>(s.map (fun c=>-(1/(z-c)^2))).sum
 have der (s:Multiset Cc) (h:∀c∈s,z≠c):hasDerAt (F s) (G s) z:=by
   induction s using inductionM with
   | empty=>simpa [F,G] using hasDerAtC z (0:Cc)
   | cons c s ih=>
     have h₁:=h c (inHead ..)
     have h₂:=ih (fun b hb=>h b (inCons hb))
     have hc:=((hasDerivAt_id z).sub_const c).inv (sub_ne_zero.mpr h₁)
     simpa [F,G,one_div,divEqMulInv,add_comm,Pi.add_def,Pi.inv_def] using hc.add h₂
 have he:(fun w=>dval a w/a.eval w)=ᶠ[𝓝 z] F a.roots:=
   (a.continuous.continuousAt.eventually_ne hz).mono (fun w hw=>(algSplit a).eval_derivative_div_eval_of_ne_zero hw)
 have ha:∀c∈a.roots,z≠c:=fun c hc h=>hz (h ▸ isRootMemRoots hc)
 rw [he.deriv_eq,(der a.roots ha).deriv]
 apply (normMulSumLe (a.roots.map (fun c=>-(1/(z-c)^2)))).trans_eq
 rw [mapMap]
 congr 1
 apply mapCongr rfl
 intro c _
 simp
end
section
open Complex
open scoped ComplexConjugate
theorem cutoff_phase_cancellation:∃B:R,0≤B∧∀(a b u v:CP) (l w:Cc→ R),
   a≠0→ b≠0→ conDif R 1 l→ (∀z,0<l z)→
   conDif R 1 w→ hasComSup w→ (∀z,0≤w z)→
   let ψ:=fun z=>a.eval z/b.eval z
   let q:=fun z=>u.eval z/v.eval z
   let g:=fun z=>(w z:Cc)*phaseAmplitude ψ l z
   let H:={z:Cc | l z/2≤‖ψ z‖}
   let grad:=fun (f:Cc→ R) z=>|fderiv R f z 1|+|fderiv R f z I|
   ‖∫ z,((max (-cosR (q z).arg) 0-1/piR:R):Cc)*(deriv q z/q z)*g z‖≤
     B * ∫ z,grad w z+w z*H.indicator (fun t=>‖deriv ψ t/ψ t‖+grad l t/l t) z:=by
 obtain ⟨C,hC,hA⟩:=phase_amplitude_estimate
 obtain ⟨B,hB,hOsc⟩:=stokes_rational_oscillation
 refine ⟨B*(1+2*C),by positivity,?_⟩
 intro a b u v l w ha hb hl hlpos hw hK hw0 ψ q g H grad
 let A:=phaseAmplitude ψ l
 let W:=fun z=>(w z:Cc)
 let J:=fun z=>‖deriv ψ z/ψ z‖+grad l z/l z
 let E:=fun z=>grad w z+w z*H.indicator J z
 have hW:conDif R 1 W:=ofRealCLM.contDiff.comp hw
 have hWk:hasComSup W:=hK.comp_left (g:=ofRea) (by simp)
 have hgK:hasComSup g:=hWk.mul_right
 have hψm:Measurable ψ:=a.continuous.measurable.div b.continuous.measurable
 have hAm:Measurable A:=by
   have hcut:=logPhaseCut_bounds.1.continuous.measurable
   apply Measurable.mul
   · apply Complex.continuous_ofReal.measurable.comp
     apply hcut.comp
     exact (measLog.comp hψm.norm).sub (measLog.comp hl.continuous.measurable)
   · exact (Complex.continuous_ofReal.measurable.comp hψm.norm).div hψm
 have hgm:Measurable g:=hW.continuous.measurable.mul hAm
 have hAm1 z:‖A z‖≤1:=by
   dsimp only [A,phaseAmplitude]
   rw [normMul,cReal,rAbs,absNN (logPhaseCut_bounds.2.1 _).1]
   have hN:‖(‖ψ z‖:Cc)/ψ z‖≤1:=by rw [normDiv,cReal,rAbs,abs_norm]; exact div_self_le_one _
   exact mul_le_one₀ (logPhaseCut_bounds.2.1 _).2 (nNN _) hN
 obtain ⟨M,hM⟩:=hK.exists_bound_of_continuousOn hw.continuous.continuousOn
 have hwM z:‖w z‖≤ max M 0:=by
   by_cases hz:z∈tsupport w
   · exact (hM _ hz).trans (LeMaxL _ _)
   · simp [image_eq_zero_of_notMem_tsupport hz]
 have hgM z:‖g z‖≤ max M 0:=by
   change ‖W z*A z‖≤_
   rw [normMul]
   exact (mulLeLeOneR (nNN _) (hAm1 z)).trans (by simpa [W] using hwM z)
 let S:=(a.roots.toFinset:Set Cc)∪(b.roots.toFinset:Set Cc)
 have hS:S.Countable:=(a.roots.toFinset.finite_toSet.union b.roots.toFinset.finite_toSet).countable
 have hreg z (hz:z∉ S):difAt Cc ψ z∧ψ z≠0:=by
   have h₁:a.eval z≠0:=fun h=>hz (Or.inl (memFin.mpr ((inRoots ha).mpr h)))
   have h₂:b.eval z≠0:=fun h=>hz (Or.inr (memFin.mpr ((inRoots hb).mpr h)))
   exact ⟨a.differentiable.differentiableAt.div b.differentiable.differentiableAt h₂,div_ne_zero h₁ h₂⟩
 have prop z (hz:z∉ S) (d:Cc):=hA ψ l z d (hreg _ hz).1 (hl.differentiable OneNeZero z) (hlpos _) (hreg _ hz).2
 have hg z (hz:z∉ S):difAt R g z:=(hW.differentiable OneNeZero z).mul (prop z hz 1).1
 have hgc (f:Cc→ R) (hf:conDif R 1 f):Continuous (grad f):=by
   have D (d:Cc):Continuous (fun z=>fderiv R f z d):=(hf.continuous_fderiv_apply OneNeZero).comp (contId.prodMk contCst)
   exact (D 1).abs.add (D I).abs
 have hg0 f z:0≤grad f z:=addNN (abs_nonneg _) (abs_nonneg _)
 have hHm:MeasSet H:=msLe (hl.continuous.measurable.div_const _) hψm.norm
 have hJm:Measurable J:=((measurable_deriv _).div hψm).norm.add ((hgc _ hl).measurable.div hl.continuous.measurable)
 have hJ0 z:0≤J z:=addNN (nNN _) (divNN (hg0 _ _) (hlpos _).le)
 have hJin z:0≤H.indicator J z:=indNN (fun z _=>hJ0 z) _
 have hEi:Integrable E:=by
   have hgi:Integrable (grad w):=(hgc _ hw).integrable_of_hasCompactSupport
     (((hK.fderiv_apply R (1:Cc)).comp_left (g:=abs) abs_zero).add ((hK.fderiv_apply R I).comp_left (g:=abs) abs_zero))
   apply hgi.add
   apply (inteIffIntSupSub ((suppMulSubL _ _).trans (subTsu w))).mp
   obtain ⟨r,hr,hsub⟩:=hK.isBounded.subset_ball_lt 0 (0:Cc)
   have hji:IgOn J (tsupport w):=((rational_log_derivative_area a b hr.le (μMono hsub)).1).add
     (((hgc _ hl).div hl.continuous (fun z=>(hlpos z).ne')).continuousOn.integrableOn_compact hK)
   exact IntegrableOn.continuousOn_mul hw.continuous.continuousOn (hji.indicator hHm) hK
 have hE0 z:0≤E z:=addNN (hg0 _ _) (mulNN (hw0 _) (hJin _))
 have bound z (hz:z∉ S) d (hd:d∈({1,I}:Set Cc)):
     ‖fderiv R g z d‖≤grad w z+C*(w z*H.indicator J z):=by
   have hd1:‖d‖=1:=by rcases hd with he | he <;> change d=_ at he <;> subst d <;> simp
   have hdg f:|fderiv R f z d|≤grad f z:=by
     rcases hd with hd | hd
     · change d=1 at hd; subst d; exact LeAddNNR (abs_nonneg _)
     · change d=I at hd; subst d; exact LeAddNNL (abs_nonneg _)
   have hdA:‖fderiv R A z d‖≤C*H.indicator J z:=by
     by_cases h:z∈H
     · rw [indMem h]
       apply (prop z hz d).2.2.2.2.trans
       rw [hd1,OneMul]
       exact mlL (add_le_add_right (divLeDivNNR (hdg l) (hlpos _).le) _) hC
     · rw [indOut h,(prop z hz d).2.2.1 (LtNotGe h)]
       simp
   change ‖fderiv R (fun z=>W z*A z) z d‖≤_
   rw [fdeFunMul (hW.differentiable OneNeZero z) (prop z hz d).1]
   change ‖W z*fderiv R A z d+A z*fderiv R W z d‖≤_
   apply (normAddLe _ _).trans
   rw [normMul,normMul,show fderiv R W z=_ from (ofRealCLM.hasFDerivAt.comp z (hw.differentiable OneNeZero z).hasFDerivAt).fderiv]
   change ‖(w z:Cc)‖*_+‖A z‖*‖((fderiv R w z d:R):Cc)‖≤_
   rw [cReal,rAbs,absNN (hw0 _),cReal,rAbs]
   nlinarith only [mlL hdA (hw0 z),(mulLeLeOneL (abs_nonneg _) (hAm1 z)).trans (hdg w)]
 have hbas z (hz:z∉ S) d (hd:d∈({1,I}:Set Cc)):‖fderiv R g z d‖≤(1+2*C)*E z:=by
   apply (bound z hz d hd).trans
   dsimp only [E]
   nlinarith only [hg0 w z,hC,mulNN hC (hg0 w z),mulNN (hw0 z) (hJin z),mulNN hC (mulNN (hw0 z) (hJin z))]
 have hi d (hd:d∈({1,I}:Set Cc)):Integrable (fun z=>fderiv R g z d):=by
   apply (hEi.const_mul (1+2*C)).mono' (measFdeAppC R _ d).aestronglyMeasurable
   filter_upwards [complMemAeIff.mpr (hS.measure_zero volμ)] with z hz
   exact hbas z hz d hd
 have Hosc:=hOsc u v g S hS hgm hgK ⟨_,hgM⟩ hg hi
 apply Hosc.trans
 rw [mul_assoc]
 apply mlL _ hB
 rw [←intCMul]
 apply intMonAe (((hi 1 (by simp)).sub ((hi I (by simp)).const_mul I)).div_const (2:Cc)).norm (hEi.const_mul _)
 filter_upwards [complMemAeIff.mpr (hS.measure_zero volμ)] with z hz
 change ‖(fderiv R g z 1-I*fderiv R g z I)/2‖≤_
 rw [normDiv,normTwo,divLeI (by norm_num:(0:R)<2)]
 apply (normSubLe _ _).trans
 rw [normMul,norm_I,OneMul]
 linarith [hbas z hz 1 (by simp),hbas z hz I (by simp)]
end
section
open Complex
theorem polynomial_phase_mean_majorant (p:CP) (l:Cc→ R) (z:Cc)
   (hp:ev z p≠0) (hd:(dP p).eval z≠0)
   (hψ:logDeriv (dP p).eval z≠0) (hl:0<l z):
   let ψ:=logDeriv (dP p).eval
   let φ:=fun w=>(dP p).eval w/p.eval w
   let q:=fun w=>(dP p).eval w/(p.eval w*ψ w)
   let c:=max (-cosR (q z).arg) 0
   let A:=phaseAmplitude ψ l z
   c*‖ψ z‖≤‖ψ z‖/piR +
     (if ‖ψ z‖≤l z then ‖ψ z‖ else 0) +
     (if l z/2≤‖ψ z‖ then ‖φ z‖+‖deriv ψ z/ψ z‖ else 0) +
     (((c-1/piR:R):Cc)*(deriv q z/q z)*A).re:=by
 intro ψ φ q c A
 change ψ z≠0 at hψ
 let m:=1/piR
 let s:=logPhaseCut (logR ‖ψ z‖-logR (l z))
 obtain ⟨_,hs,hlo,hhi,_⟩:=logPhaseCut_bounds
 have hs0:0≤ s:=(hs _).1
 have hs1:s≤1:=(hs _).2
 have hm:0≤ m:=(one_div_pos.mpr piPos).le
 have hm1:m≤1:=(divLeOne piPos).mpr (by linarith [piGtThr])
 have hc0:0≤c:=LeMaxR _ _
 have hc1:c≤1:=max_le (by linarith [Real.neg_one_le_cos (q z).arg]) zeroLeOne
 have hab:|c-m|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
 have hN:‖A‖≤1:=by
   change ‖(s:Cc)*((‖ψ z‖:Cc)/ψ z)‖≤1
   simpa [normMul,hψ,absNN hs0] using hs1
 have hid:(((c-m:R):Cc)*ψ z*A).re=(c-m)*s*‖ψ z‖:=by
   change (((c-m:R):Cc)*ψ z*((s:Cc)*((‖ψ z‖:Cc)/ψ z))).re=_
   rw [show ((c-m:R):Cc)*ψ z*((s:Cc)*((‖ψ z‖:Cc)/ψ z))=(((c-m)*s*‖ψ z‖:R):Cc) by push_cast; field_simp [hψ]]
   rfl
 have herr:(c-m)*s*‖ψ z‖-(((c-m:R):Cc)*(deriv q z/q z)*A).re≤
     if l z/2≤‖ψ z‖ then ‖φ z‖+‖deriv ψ z/ψ z‖ else 0:=by
   split_ifs with t
   · rw [←hid,←sub_re,show ((c-m:R):Cc)*ψ z*A-((c-m:R):Cc)*(deriv q z/q z)*A =
         -(((c-m:R):Cc)*(deriv q z/q z-ψ z)*A) by ring]
     apply (reLeNorm _).trans
     rw [norm_neg,normMul,normMul,cReal,rAbs]
     apply (mulLeLeOneR (mulNN (abs_nonneg _) (nNN _)) hN).trans
     apply (mulLeLeOneL (nNN _) hab).trans
     simpa [φ,normDiv] using phase_log_derivative_error hd hp hψ
   · have hz':=normPosIff.mpr hψ
     have hlog:=Real.log_lt_log hz' (LtNotGe t)
     rw [Real.log_div hl.ne' (by norm_num)] at hlog
     have h0:s=0:=hlo _ (by linarith)
     have hA0:A=0:=by change (s:Cc)*_=0; simp [h0]
     simp [h0,hA0]
 have hlow:(1-s)*(c-m)*‖ψ z‖≤ if ‖ψ z‖≤l z then ‖ψ z‖ else 0:=by
   split_ifs with t
   · apply mulLeLeOneL (nNN _)
     have hh:=mlL (show c-m≤1 by linarith) (subNN.mpr hs1)
     linarith
   · have hone:s=1:=hhi _ (subNN.mpr (Real.log_le_log hl (le_of_not_ge t)))
     simp [hone]
 have he:‖ψ z‖/piR=m*‖ψ z‖:=by dsimp [m]; ring
 rw [he]
 change c*‖ψ z‖≤ m*‖ψ z‖+_+_+(((c-m:R):Cc)*(deriv q z/q z)*A).re
 linarith only [herr,hlow]
end
section
open Complex
theorem weighted_polynomial_cosine_mean:∃B:Rr,0≤B∧
   ∀(p:CP) (l w:Cc→ Rr),p≠0→ (dP p)≠0→ (dP (dP p))≠0→
   conDif Rr 1 l→ (∀z,0<l z)→ conDif Rr 1 w→ hasComSup w→ (∀z,0≤w z)→
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let φ:=fun z=>dval p z/ev z p
   let q:=fun z=>φ z/ψ z
   let lo:={z | ‖ψ z‖≤l z}
   let hi:={z | l z/2≤‖ψ z‖}
   let grad:=fun (f:Cc→ Rr) z=>|fderiv Rr f z 1|+|fderiv Rr f z I|
   (∫ z,w z*(max (-cosR (q z).arg) 0)*‖ψ z‖)≤
     (∫ z,w z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z +
       hi.indicator (fun t=>‖φ t‖+‖deriv ψ t/ψ t‖) z)) +
     B*(∫ z,grad w z+w z*hi.indicator (fun t=>‖deriv ψ t/ψ t‖+grad l t/l t) z):=by
 obtain ⟨B,hB,hest⟩:=cutoff_phase_cancellation
 refine ⟨B,hB,?_⟩
 intro p l w hp hb ha hl hpos hw hK hw0 ψ φ q lo hi grad
 let a:=(dP (dP p))
 let b:=(dP p)
 let u:=b^2
 let v:=p*a
 have hψ:logDeriv (dP p).eval=ψ:=by funext z; exact congrArg (· / dval p z) ((dP p).hasDerivAt z).deriv
 have heq:(fun z=>u.eval z/v.eval z)=q:=by
   funext z; dsimp [u,v,q,φ,ψ,a,b]; simp [divEqMulInv,pow_two,mulComm,mulLComm,mul_assoc]
 have hqq:(fun z=>dval p z/(ev z p*ψ z))=q:=by funext z; dsimp [q,φ]; ring
 let A:=phaseAmplitude ψ l
 let c:=fun z=>max (-cosR (q z).arg) 0
 let osc:=fun z=>(((c z-1/piR:Rr):Cc)*(deriv q z/q z))*((w z:Cc)*A z)
 let R:=fun z=>w z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z +
       hi.indicator (fun t=>‖φ t‖+‖deriv ψ t/ψ t‖) z)
 let K:=tsupport w
 obtain ⟨r,hr,hsub⟩:=hK.isBounded.subset_ball_lt 0 (0:Cc)
 have hv:=μMono (μ:=volμ) hsub
 have hψi:=(log_derivative_area_bound b hr.le hv).1
 have hφi:=(log_derivative_area_bound p hr.le hv).1
 have hri:=(rational_log_derivative_area a b hr.le hv).1
 have hqi:IgOn (fun z=>‖deriv q z/q z‖) K:=heq ▸ (rational_log_derivative_area u v hr.le hv).1
 have weighted {f:Cc→ Rr} (hf:IgOn f K):Integrable (fun z=>w z*f z):=by
   exact (inteIffIntSupSub ((suppMulSubL _ _).trans (subTsu w))).mp
     (IntegrableOn.continuousOn_mul hw.continuous.continuousOn hf hK)
 have hψm:Measurable ψ:=a.continuous.measurable.div b.continuous.measurable
 have hφm:Measurable φ:=b.continuous.measurable.div p.continuous.measurable
 have hqm:=hφm.div hψm
 have hcm:Measurable c:=((Real.continuous_cos.measurable.comp (Complex.measurable_arg.comp hqm)).neg.max measCst)
 have hAm:Measurable A:=by
   apply Measurable.mul
   · apply Complex.continuous_ofReal.measurable.comp
     exact logPhaseCut_bounds.1.continuous.measurable.comp ((measLog.comp hψm.norm).sub (measLog.comp hl.continuous.measurable))
   · exact (Complex.continuous_ofReal.measurable.comp hψm.norm).div hψm
 have hA1 z:‖A z‖≤1:=by
   dsimp only [A,phaseAmplitude]
   rw [normMul,cReal,rAbs,absNN (logPhaseCut_bounds.2.1 _).1]
   have hN:‖(‖ψ z‖:Cc)/ψ z‖≤1:=by rw [normDiv,cReal,rAbs,abs_norm]; exact div_self_le_one _
   exact mul_le_one₀ (logPhaseCut_bounds.2.1 _).2 (nNN _) hN
 have hcn z:‖c z‖≤1:=by
   rw [rAbs,absNN (LeMaxR _ _)]
   exact max_le (by linarith [Real.neg_one_le_cos (q z).arg]) zeroLeOne
 have hci z:|c z-1/piR|≤1:=by
   apply abs_le.mpr
   have hp1:1/piR≤1:=(divLeOne piPos).mpr (by linarith [piGtThr])
   constructor
   · linarith [show 0≤c z from LeMaxR _ _]
   · linarith [(le_abs_self (c z)).trans (hcn z),one_div_pos.mpr piPos]
 have hfi:Integrable (fun z=>w z*c z*‖ψ z‖):=by
   simpa only [mul_assoc] using weighted (hψi.bdd_mul hcm.aestronglyMeasurable (aeAll _ hcn))
 have hRi:Integrable R:=weighted (((hψi.div_const piR).add
   (hψi.indicator (msLe hψm.norm hl.continuous.measurable))).add
   ((hφi.add hri).indicator (msLe (hl.continuous.measurable.div_const _) hψm.norm)))
 have hoi:Integrable osc:=by
   let J:=fun z=>w z*‖deriv q z/q z‖
   have hJi:Integrable J:=weighted hqi
   apply hJi.mono' ?_ (aeAll _ fun z=>?_)
   · apply Measurable.aestronglyMeasurable
     exact ((Complex.continuous_ofReal.measurable.comp (hcm.sub measCst)).mul ((measurable_deriv q).div hqm)).mul
       ((Complex.continuous_ofReal.measurable.comp hw.continuous.measurable).mul hAm)
   · change ‖(((c z-1/piR:Rr):Cc)*(deriv q z/q z))*((w z:Cc)*A z)‖≤_
     simp only [normMul,cReal,rAbs,absNN (hw0 z),J]
     calc
       _≤‖deriv q z/q z‖*(w z*1):=mulLeMul
         (mulLeLeOneL (nNN _) (hci z)) (mlL (hA1 z) (hw0 z))
         (mulNN (hw0 z) (nNN _)) (nNN _)
       _=_:=by ring
 have hpoi:∀ᵐ z:Cc,w z*c z*‖ψ z‖≤R z+(osc z).re:=by
   filter_upwards [polynomialEvalAeNe hp,polynomialEvalAeNe hb,polynomialEvalAeNe ha] with z h₁ h₂ h₃
   have h₄:ψ z≠0:=div_ne_zero h₃ h₂
   have H:=polynomial_phase_mean_majorant p l z h₁ h₂ (hψ.symm ▸ h₄) (hpos _)
   dsimp only at H
   rw [hψ] at H
   change max (-cosR ((fun z=>dval p z/(ev z p*ψ z)) z).arg) 0*‖ψ z‖≤_ at H
   simp_rw [hqq] at H
   rw [show dval p z/(ev z p*ψ z)=q z from congrFun hqq z] at H
   have H':=mlL H (hw0 z)
   dsimp only [R,osc]
   rw [show ((c z-1/piR:Rr):Cc)*(deriv q z/q z)*((w z:Cc)*A z)=(w z:Cc)*(((c z-1/piR:Rr):Cc)*(deriv q z/q z)*A z) by ring,re_ofReal_mul]
   simpa only [mul_assoc,mul_add,lo,hi,indicator_apply,mem_ofPred_eq,c,A] using H'
 have hle:=intMonAe hfi (hRi.add hoi.re) hpoi
 simp only [Pi.add_apply] at hle
 rw [intAdd hRi hoi.re] at hle
 have Hosc:=hest a b u v l w ha hb hl hpos hw hK hw0
 dsimp only at Hosc
 rw [heq] at Hosc
 simp_rw [show ∀z,u.eval z/v.eval z=q z from fun z=>congrFun heq z] at Hosc
 have hrea:∫ z,(osc z).re=(∫ z,osc z).re:=reCLM.integral_comp_comm hoi
 apply hle.trans
 apply addLeAdd le_rfl
 change (∫ z,(osc z).re)≤_
 rw [hrea]
 exact (reLeNorm _).trans Hosc
end
section
open Complex
theorem weighted_regional_stokes:∃B:R,0≤B∧
   ∀{n:ℕ},1≤n→ ∀(p:CP),p.Monic→ (degP p)=n→
   (dP p)≠0→ (dP (dP p))≠0→
   ∀(Ω:Set Cc) (l w:Cc→ R),MeasSet Ω→ conDif R 1 l→
   (∀z,0<l z)→ conDif R 1 w→ hasComSup w→ (∀z,0≤w z)→
   (∀z∈levelSet p∩Ω,1≤w z)→
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let φ:=fun z=>dval p z/ev z p
   let lo:={z | ‖ψ z‖≤l z}
   let hi:={z | l z/2≤‖ψ z‖}
   let grad:=fun (f:Cc→ R) z=>|fderiv R f z 1|+|fderiv R f z I|
   lenμ (levelSet p∩Ω)≤eReal
     ((∫ z,w z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z +
       hi.indicator (fun t=>‖φ t‖+‖deriv ψ t/ψ t‖) z)) +
      B*(∫ z,grad w z+w z*hi.indicator (fun t=>‖deriv ψ t/ψ t‖+grad l t/l t) z) +
      ∫ z,grad w z+w z*‖φ z‖):=by
 obtain ⟨B,hB,hmean⟩:=weighted_polynomial_cosine_mean
 refine ⟨B,hB,?_⟩
 intro n hn p hp hd hb ha Ω l w hΩ hl hpos hw hK hw0 hone ψ φ lo hi grad
 have H:=weighted_normal_divergence_across_zeros hn hp hd hΩ hw hK hw0 hone
 apply H.trans
 apply ofLe
 let C:=fun z=>max (-cosR (φ z/ψ z).arg) 0
 let F:=fun z=>w z*C z*‖ψ z‖
 let G:=fun z=>grad w z+w z*‖φ z‖
 let N:=polynomialNormal p
 let D:=fieldD (fun z=>(w z:Cc))
 let L:=fun z=>(D z*N z-(w z:Cc)*N z*(ψ z-φ z)/2).re
 let E:={z:Cc | ‖ev z p‖≤1}
 have hψ:logDeriv (dP p).eval=ψ:=by funext z; exact congrArg (· / dval p z) ((dP p).hasDerivAt z).deriv
 rw [hψ]
 change 2*(∫ z in E,L z)≤_
 apply le_trans _ (add_le_add_left (hmean p l w hp.ne_zero hb ha hl hpos hw hK hw0) (∫ z,G z))
 obtain ⟨r,hr,hsub⟩:=hK.isBounded.subset_ball_lt 0 (0:Cc)
 have weighted {f:Cc→ R} (hf:IgOn f (tsupport w)):Integrable (fun z=>w z*f z):=
   (inteIffIntSupSub ((suppMulSubL _ _).trans (subTsu w))).mp
     (IntegrableOn.continuousOn_mul hw.continuous.continuousOn hf hK)
 have hψi:=(log_derivative_area_bound (dP p) hr.le (μMono hsub)).1
 have hφi:=(log_derivative_area_bound p hr.le (μMono hsub)).1
 have hcm:Measurable C:=by dsimp [C,φ,ψ]; fun_prop
 have hfi:Integrable F:=by
   have h:=weighted (hψi.bdd_mul (c:=1) hcm.aestronglyMeasurable (aeAll _ fun z=>by
     rw [rAbs,absNN (LeMaxR _ _)]
     exact max_le (by linarith [Real.neg_one_le_cos (φ z/ψ z).arg]) zeroLeOne))
   simpa only [F,mul_assoc] using h
 have hwi d:Integrable (fun z=>|fderiv R w z d|):=by
   have hwc:Continuous (fun z=>fderiv R w z d):=(hw.continuous_fderiv_apply OneNeZero).comp (contId.prodMk contCst)
   exact (hwc.integrable_of_hasCompactSupport (hK.fderiv_apply R d)).abs
 have hgi:Integrable G:=((hwi 1).add (hwi I)).add (weighted hφi)
 have hfg z:0≤F z+G z:=by
   dsimp [F,G,grad,C]; have hh:=hw0 z; positivity
 calc
   2*(∫ z in E,L z)≤∫ z in E,F z+G z:=by
     by_cases hLi:IgOn L E
     · rw [←intCMul]
       apply setIMonOn (hLi.const_mul _) (hfi.add hgi).integrableOn
         (msLe p.continuous.norm.measurable measCst)
       intro z _
       have hnN:=polynomialNormalNormLe p z
       have hWD:2*‖D z‖≤grad w z:=by
         dsimp only [D,fieldD]
         rw [normDiv,normTwo]
         rw [←mul_div_assoc,mul_div_cancel_left₀ _ (by norm_num:(2:R)≠0)]
         apply (normSubLe _ _).trans
         rw [normMul,norm_I,OneMul,show fderiv R (fun t=>(w t:Cc)) z=_ from
           (ofRealCLM.hasFDerivAt.comp z (hw.differentiable OneNeZero z).hasFDerivAt).fderiv]
         change ‖((fderiv R w z 1:R):Cc)‖+‖((fderiv R w z I:R):Cc)‖≤_
         simp [grad,rAbs]
       have hDN:(D z*N z).re≤‖D z‖:=(reLeNorm _).trans (by rw [normMul]; exact mulLeLeOneR (nNN _) hnN)
       have hNφ:(N z*φ z).re≤‖φ z‖:=(reLeNorm _).trans (by rw [normMul]; exact mulLeLeOneL (nNN _) hnN)
       have hOsc:-(N z*ψ z).re≤C z*‖ψ z‖:=by
         by_cases hφ:φ z=0
         · have h:N z=0:=by change (‖φ z‖:Cc)/φ z=0; simp [hφ]
           rw [h,zero_mul,zero_re,neg_zero]; dsimp [C]; positivity
         rw [show (N z*ψ z).re=_ from normal_phase_cosine hφ (ψ z),←neg_mul]
         exact mlR (LeMaxL _ _) (nNN _)
       have he:2*L z=2*(D z*N z).re+w z*(N z*φ z).re-w z*(N z*ψ z).re:=by
         dsimp only [L]; rw [mul_sub,sub_div,mul_assoc,mul_assoc,sub_re,sub_re,divOfNatRe,divOfNatRe,re_ofReal_mul,re_ofReal_mul]; ring
       rw [he]; dsimp only [F,G,Pi.add_apply]
       nlinarith only [hDN,hWD,mlL hNφ (hw0 z),mlL hOsc (hw0 z)]
     · rw [integral_undef hLi,mul_zero]; exact intNN hfg
   _≤∫ z,F z+G z:=setILeInt (hfi.add hgi) (aeAll _ hfg)
   _=_:=intAdd hfi hgi
end
section
open Complex
private theorem globalRadialWeight:∃K:R,0≤K∧∀(p:CP),0<p.degree→
 ∃w:Cc→ R,conDif R 1 w∧hasComSup w∧(∀z,w z∈Icc (0:R) 1)∧
 (∀z∈levelSet p,w z=1)∧
 (∀z∈tsupport w,‖ev z p‖<2)∧
 (∀z,w z*‖dval p z/ev z p‖≤2*‖dval p z‖)∧
 ∀z,|fderiv R w z 1|+|fderiv R w z I|≤K*‖dval p z‖:=by
 have hb:conDif R 1 (radialCut:R→ R):=radialCut.contDiff
 obtain ⟨M,hM⟩:=(isCompact_Icc (α:=R) (a:=0) (b:=4)).exists_bound_of_continuousOn hb.continuous_deriv_one.continuousOn
 have hM0:=(nNN _).trans (hM 0 (by simp))
 refine ⟨8*M,by positivity,?_⟩
 intro p hp
 let w:=fun z=>radialCut (‖ev z p‖^2)
 have hw:conDif R 1 w:=hb.comp (((p.differentiable.contDiff (n:=1)).restrict_scalars R).norm_sq R)
 have hs:tsupport w⊆{z:Cc | ‖ev z p‖≤3/2}:=by
   apply closure_minimal _ (isClosed_le p.continuous.norm contCst)
   intro z hz
   have h:‖ev z p‖^2∈ball (1:R) radialCut.rOut:=radialCut.support_eq ▸ hz
   change |‖ev z p‖^2-1| < 1/2 at h
   change ‖ev z p‖≤3/2
   nlinarith [(abs_lt.mp h).2,sqNN (‖ev z p‖-1)]
 have hK:hasComSup w:=by
   apply isClosedSub _ (isCloTsu _) hs
   simpa [preimage] using (p.isProperMap_eval hp).isCompact_preimage (isCompact_closedBall (0:Cc) (3/2))
 refine ⟨w,hw,hK,fun _=>⟨radialCut.nonneg,radialCut.le_one⟩,?_,?_,?_,?_⟩
 · intro z hz; simp [w,show ‖ev z p‖=1 from hz,radialCut.one_of_mem_closedBall (Metric.mem_closedBall_self radialCut.rIn_pos.le)]
 · exact fun z hz=>(hs hz).trans_lt (by norm_num)
 · intro z
   by_cases h:w z=0
   · simp [h]
   have hh:‖ev z p‖^2∈ball (1:R) radialCut.rOut:=radialCut.support_eq ▸ h
   change |‖ev z p‖^2-1| < 1/2 at hh
   have hx:1/2<‖ev z p‖:=by nlinarith [(abs_lt.mp hh).1,nNN (ev z p),sqNN (‖ev z p‖-1/2)]
   apply (mulLeLeOneL (nNN _) radialCut.le_one).trans
   rw [normDiv,divLeI (by linarith:0<‖ev z p‖)]
   nlinarith [mulNN (nNN (dval p z)) (by linarith:0≤‖ev z p‖-1/2)]
 · intro z
   by_cases hz:z∈tsupport w
   · have hp2:‖ev z p‖≤2:=by linarith [show ‖ev z p‖≤3/2 from hs hz]
     have hd:=((p.hasDerivAt z).hasFDerivAt.restrictScalars R).norm_sq
     have he:fderiv R w z=_:=((hb.differentiable OneNeZero _).hasDerivAt.comp_hasFDerivAt z hd).fderiv
     have hbz:=hM _ ⟨sqNN _,by nlinarith [nNN (ev z p)]⟩
     have bound (v:Cc) (hv:‖v‖=1):|fderiv R w z v|≤4*M*‖dval p z‖:=by
       rw [he]
       change |deriv (radialCut:R→ R) (‖ev z p‖^2)*(2 • inner R (ev z p) (v*dval p z))|≤_
       rw [two_nsmul,←two_mul,abs_mul,abs_mul,absPos (by norm_num:(0:R)<2)]
       have hI:=abs_real_inner_le_norm (ev z p) (v*dval p z)
       rw [normMul,hv,OneMul] at hI
       calc
         _≤M*(2*(2*‖dval p z‖)):=mulLeMul hbz (by gcongr; exact hI.trans (mlR hp2 (nNN _))) (by positivity) hM0
         _=_:=by ring
     linarith [bound 1 (by simp),bound I norm_I]
   · rw [fderNotTsu R hz]; simp; positivity
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
theorem lemniscateLength_lt_top {n:ℕ} (hn:1≤n) {p:CP} (hp:p.Monic) (hd:(degP p)=n):
 levelLen p < ⊤:=by
 obtain ⟨_,_,H⟩:=Erdos114HighDegree.globalRadialWeight
 obtain ⟨w,hw,hK,hpos,hone,_⟩:=H p (natDPosIffDegPos.mp (hd.symm ▸ hn))
 have hb:=Erdos114HighDegree.weighted_normal_divergence_across_zeros hn hp hd MeasSet.univ hw hK
   (fun z=>(hpos z).1) (fun z hz=>(hone z hz.1).ge)
 rw [inter_univ] at hb
 exact hb.trans_lt ENNReal.ofReal_lt_top
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
/- Critical point concentration. -/
section
theorem two_power_sublevel_contained {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hv:∀z,dval p z=0→ ‖ev z p‖≤1):
 {z:Cc | ‖ev z p‖≤2^n}⊆disk 0 3:=by
 obtain ⟨φ,G,hφ,hb,he,hG,h0,h1,hinf⟩:=normalized_exterior_map hn hp hd hc hv
 obtain ⟨a,ha0,ha1,hs⟩:=exterior_laurent_series hφ hG h0 h1 hinf
 obtain ⟨hsum,hbudget⟩:=exterior_coefficient_budget hd hn hφ hb he ha0 ha1 hs
 have ha k:‖a (k+2)‖≤1:=by
   have H:=(hsum.le_tsum k (fun j _=>by positivity)).trans hbudget
   nlinarith [nNN (a (k+2)),mulNN (castNN (α:=R) k) (sqNN ‖a (k+2)‖)]
 obtain ⟨hM,hdisp⟩:=laurent_exterior_displacement ha0 ha1 hs (r:=2) (by norm_num)
 have bound:(∑' k:ℕ,‖a (k+2)‖/(2:R)^(k+1))≤1:=by
   rw [←tsum_geometric_two' 1]
   apply hM.tsum_le_tsum _ (hasSum_geometric_two' 1).summable
   intro k
   rw [pow_succ,←div_div]
   simpa only [div_right_comm] using divLeDivNNR
     (divLeDivNNR (ha k) (by positivity:(0:R)≤2^k)) (by norm_num:(0:R)≤2)
 have H:=(exterior_sublevel_disk_inclusions hd hn hb.surjOn he (r:=2) (M:=1) (by norm_num)
   (fun w hw=>(hdisp w hw).trans bound)).2
 norm_num at H
 exact H
theorem two_sublevel_contained {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hv:∀z,dval p z=0→ ‖ev z p‖≤1):
 {z:Cc | ‖ev z p‖≤2}⊆disk 0 3:=by
 have H:=two_power_sublevel_contained hn hp hd hc hv
 exact fun z hz=>H ((show ‖ev z p‖≤2 from hz).trans
   (by simpa using (powLePowR₀ (by norm_num:(1:R)≤2) hn:(2:R)^1≤2^n)))
private theorem complexBallReal (a:Cc) {r:R} (hr:0≤ r):
 volμ.real (ball a r)=r^2*piR:=by
 simp [rea,ballVol,realOf hr]
theorem missing_pole_integral {E:Set Cc} (hm:MeasSet E) {R:Rr}
 (hR:1≤R) (hE:volμ E≤volμ (ball (0:Cc) R)) (a:Cc):
 (∫ z in ball a (1/2) \ E,‖z-a‖⁻¹)≤
 2*(2*piR*R - ∫ z in E,‖z-a‖⁻¹):=by
 let F:=ball a (1/2) \ E
 let s:=volμ.real F/(2*piR*R)
 have hR0:0<R:=lt_of_lt_of_le zLtOne hR
 have hs:0≤ s:=divNN volRNN (by positivity)
 have hefi:volμ E≠⊤:=(hE.trans_lt μBallLtTop).ne
 have hffi:volμ F≠⊤:=((μMono (show F⊆ball a (1/2) from sdiff_subset)).trans_lt μBallLtTop).ne
 have hufi:volμ (E∪F)≠⊤:=(measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hefi.lt_top,hffi.lt_top⟩) |>.ne
 have area:volμ.real E≤R^2*piR:=(toRLe μBallLtTop.ne hE).trans_eq (complexBallReal _ hR0.le)
 have heq:s*(2*piR*R)=volμ.real F:=divMulCan₀ _ (by positivity)
 have huni:volμ (E∪F)≤volμ (ball (0:Cc) (R+s)):=by
   apply (tRLeTR hufi μBallLtTop.ne).mp
   change volμ.real _≤volμ.real _
   rw [complexBallReal _ (by positivity)]
   nlinarith only [measureReal_union_le (μ:=volμ) E F,area,heq,mulNN (sqNN s) piPos.le]
 have H:=riesz_potential_bound a (addNN hR0.le hs) huni
 have hFi:=H.1.mono_set (s:=F) subset_union_right
 have hEi:=H.1.mono_set (s:=E) subset_union_left
 have J:=H.2
 have hFm:MeasSet F:=msBall.diff hm
 rw [setIntegral_union (Set.disjoint_left.mpr (fun _ h₁ h₂=>h₂.2 h₁)) hFm hEi hFi] at J
 have hnea:2*volμ.real F≤∫ z in F,‖z-a‖⁻¹:=by
   have hi:=setIntegral_mono_on_ae (igOnCst (C:=(2:Rr)) hffi) hFi hFm
   rw [←show (∫ _:Cc in F,(2:Rr))=2*volμ.real F by simp [mulComm]]
   apply hi
   filter_upwards [complMemAeIff.mpr (measure_singleton a:volμ {a} = 0)] with z hz h
   have hd:‖z-a‖<1/2:=by simpa [memBal,disEqNorm] using h.1
   rw [le_inv_comm₀ (by norm_num) (normPosIff.mpr (sub_ne_zero.mpr (show z≠a from hz)))]
   linarith
 have hsR:s≤ s*R:=le_mul_of_one_le_right hs hR
 change (∫ z in F,‖z-a‖⁻¹)≤_
 nlinarith only [J,hnea,heq,mlL hsR piPos.le]
theorem paired_pole_loss:∃l:Rr,0<l∧∀{E:Set Cc},MeasSet E→
 ∀{R:Rr},1≤R→ volμ E≤volμ (ball (0:Cc) R)→
 ∀a b:Cc,‖b-a‖≤6→
 l*‖b-a‖≤2*(2*piR*R) - ∫ z in E,‖(z-a)⁻¹+(z-b)⁻¹‖:=by
 obtain ⟨c,hc,_,hpair⟩:=averaged_pole_defect (C:=14) (by norm_num)
 refine ⟨c/4,by positivity,?_⟩
 intro E hm R hR hE a b hab
 let D:=ball a (1/2)
 let v (a z:Cc):=(z-a)⁻¹
 let d:=poleDefect a b
 have integr {T:Set Cc} (ht:volμ T≤volμ (ball (0:Cc) R)) (x:Cc):
     IgOn (v x) T:=by
   apply (riesz_potential_bound x (by linarith) ht).1.mono' (by dsimp [v]; fun_prop)
   exact aeAll _ (fun z=>by simp [v])
 have hd {T:Set Cc} (ht:volμ T≤volμ (ball (0:Cc) R)):IgOn d T:=
   (((integr ht a).norm.add (integr ht b).norm).sub ((integr ht a).add (integr ht b)).norm)
 have hD:volμ D≤volμ (ball (0:Cc) R):=by
   rw [show volμ D=volμ (ball (0:Cc) (1/2)) by simp [D]]
   exact μMono (ball_subset_ball (by linarith))
 have hn z:0≤d z:=subNN.mpr (normAddLe ..)
 have lower:=(hpair (z₀:=a) (a:=a) (b:=b) (r:=1/2) (by norm_num)
   (mem_ball_self (by norm_num)) (by rw [memBal,disEqNorm]; linarith)).1
 change _≤∫ z in D,d z at lower
 have hpar:=integral_inter_add_sdiff hm (hd hD)
 have inside:=setIMonSet (hd hE) (aeAll _ hn)
   (show D∩E⊆E from interR).eventuallyLE
 have outside:(∫ z in D \ E,d z)≤2*∫ z in D \ E,‖z-a‖⁻¹:=by
   rw [←intCMul]
   apply intMon ((hd hD).mono_set sdiff_subset)
     (((riesz_potential_bound a (by linarith) hD).1.mono_set sdiff_subset).const_mul _)
   intro z
   have H:=normSubLe ((z-a)⁻¹+(z-b)⁻¹) ((z-a)⁻¹)
   rw [add_sub_cancel_left] at H
   simpa [d,poleDefect,norm_inv] using (show
     ‖(z-a)⁻¹‖+‖(z-b)⁻¹‖-‖(z-a)⁻¹+(z-b)⁻¹‖≤2*‖(z-a)⁻¹‖ by linarith)
 have hmis:=missing_pole_integral hm hR hE a
 change (∫ z in D \ E,_)≤_ at hmis
 have heq:(∫ z in E,d z)=(∫ z in E,‖z-a‖⁻¹)+(∫ z in E,‖z-b‖⁻¹)-
     ∫ z in E,‖(z-a)⁻¹+(z-b)⁻¹‖:=by
   rw [show (∫ z in E,d z)=_ from integral_sub
     ((integr hE a).norm.add (integr hE b).norm) ((integr hE a).add (integr hE b)).norm,
     intAdd (integr hE a).norm (integr hE b).norm]
   simp [v]
 have hdpo:=intNN (f:=d) (μ:=volμ.restrict E) hn
 linarith only [lower,hpar,inside,outside,hmis,heq,hdpo,(riesz_potential_bound b (by linarith) hE).2]
open Finset in
theorem centered_pole_loss:∃l:Rr,0<l∧∀{m:ℕ},0< m→
 ∀(c:Fin m→ Cc),(∑ i,c i)=0→ (∀i,‖c i‖≤3)→
 ∀{E:Set Cc},MeasSet E→ ∀{R:Rr},1≤R→
 volμ E≤volμ (ball (0:Cc) R)→
 l*(∑ i,‖c i‖)≤ m*(2*piR*R) - ∫ z in E,‖∑ i,(z-c i)⁻¹‖:=by
 obtain ⟨l,hl,H⟩:=paired_pole_loss
 refine ⟨l/2,by positivity,?_⟩
 intro m hm c hsum hc E hEm R hR hE
 let A:=2*piR*R
 let v (i:Fin m) (z:Cc):=(z-c i)⁻¹
 let w (i j:Fin m) (z:Cc):=‖v i z+v j z‖
 have hi i:IgOn (v i) E:=by
   apply (riesz_potential_bound (c i) (by linarith) hE).1.mono' (by dsimp [v]; fun_prop)
   exact aeAll _ (fun z=>by simp [v])
 have hw i j:IgOn (w i j) E:=((hi i).add (hi j)).norm
 have Hpair i j:l*‖c j-c i‖+(∫ z in E,w i j z)≤2*A:=by
   have hd:=(normSubLe (c j) (c i)).trans (addLeAdd (hc _) (hc _))
   exact (le_sub_iff_add_le.mp (H hEm hR hE _ _ (by linarith)))
 have hsep j:(m:Rr)*‖c j‖≤∑ i,‖c j-c i‖:=by
   have T:=norm_sum_le univ (fun i=>c j-c i)
   simpa [sum_sub_distrib,hsum,nsmul_eq_mul,normMul] using T
 have hdis:(m:Rr)*(∑ j,‖c j‖)≤∑ i,∑ j,‖c j-c i‖:=by
   rw [mul_sum,sum_comm (f:=fun i j=>‖c j-c i‖)]
   exact sumLe fun j _=>hsep j
 have hp z:(2*(m:Rr))*‖∑ i,v i z‖≤∑ i,∑ j,w i j z:=by
   have h:=(norm_sum_le univ (fun i=>∑ j,(v i z+v j z))).trans
     (sumLe (fun i _=>norm_sum_le univ (fun j=>v i z+v j z)))
   simp only [sum_add_distrib,sumCst,card_univ,Fintype.card_fin,←Finset.smul_sum] at h
   rw [←two_nsmul,nsmul_eq_mul,nsmul_eq_mul,normMul,normMul,cNat] at h
   simpa [w,mul_assoc] using h
 have hh:=intMon ((igSum univ (fun i _=>hi i)).norm.const_mul (2*(m:Rr)))
   (igSum univ (fun i _=>igSum univ (fun j _=>hw i j))) hp
 rw [intCMul,intFinSum univ (fun i _=>igSum univ (fun j _=>hw i j))] at hh
 simp_rw [intFinSum univ (fun j (_:j∈(Finset.univ:Finset (Fin m)))=>hw _ j)] at hh
 have total:=sumLe (s:=univ) (fun i _=>sumLe (s:=univ) (fun j _=>Hpair i j))
 simp only [sum_add_distrib,←mul_sum,sumCst,card_univ,Fintype.card_fin,nsmul_eq_mul] at total
 have hr:0<(m:Rr):=by exact_mod_cast hm
 apply (mul_le_mul_iff_right₀ hr).mp
 change _≤(m:Rr)*(m*A - ∫ z in E,‖∑ i,v i z‖)
 nlinarith only [total,hh,mlL hdis hl.le]
private theorem rootEnumeration (s:Multiset Cc):
 ∃(m:ℕ) (c:Fin m→ Cc),m=s.card∧(∀i,c i∈s)∧
 ∀{α:Type} [AddCommMonoid α] (f:Cc→ α),(s.map f).sum = ∑ i,f (c i):=by
 obtain ⟨t,ht⟩:=Quotient.exists_rep s
 change (t:Multiset Cc)=s at ht
 subst s
 refine ⟨t.length,t.get,rfl,fun i=>List.get_mem ..,?_⟩
 intro α _ f
 change (t.map f).sum=_
 conv_lhs=>rw [←List.ofFn_get t,List.map_ofFn,List.sum_ofFn]
 rfl
theorem critical_mass_main_gap:∃l:Rr,0<l∧
 ∀{n:ℕ},3≤n→ ∀p:CP,p.Monic→ (degP p)=n→
 p.coeff (n-1)=0→ (∀z,dval p z=0→ ‖ev z p‖≤1)→
 l*mass p≤2*n -
 (∫ z in (sublevel p 2),‖(dP (dP p)).eval z/dval p z‖)/piR:=by
 obtain ⟨l,hl,H⟩:=centered_pole_loss
 refine ⟨l/piR,by positivity,?_⟩
 intro n hn p hp hd hc hv
 have hn0:0<n:=by omega
 have hnR:0<(n:Rr):=by exact_mod_cast hn0
 let E:=(sublevel p 2)
 let R:=1+(n:Rr)⁻¹
 have hR:1≤R:=LeAddNNR (invNN.mpr hnR.le)
 have hpow:(2:Rr)≤R^n:=by
   simpa [R,hnR.ne',one_add_one_eq_two] using one_add_mul_le_pow
     (show -2≤(n:Rr)⁻¹ by linarith [invNN.mpr hnR.le]) n
 have hsub:E⊆{z:Cc | ‖ev z p‖≤R^n}:=fun _ hz=>hz.le.trans hpow
 have hcom:isCom {z:Cc | ‖ev z p‖≤R^n}:=by
   simpa [preimage] using (p.isProperMap_eval (natDPosIffDegPos.mp (hd.symm ▸ hn0))).isCompact_preimage
     (isCompact_closedBall (0:Cc) (R^n))
 have har:=(volRMono hsub hcom.measure_lt_top.ne).trans (sharp_exterior_sublevel_area hn0 hp hd hc hv hR)
 have hEfi:=(μMono hsub).trans_lt (hcom.measure_lt_top (μ:=volμ))
 have hEr:volμ E≤volμ (ball (0:Cc) R):=by
   apply (tRLeTR hEfi.ne μBallLtTop.ne).mp
   change volμ.real E≤volμ.real _
   rw [complexBallReal _ (zeroLeOne.trans hR),mulComm]
   exact har
 obtain ⟨m,c,hm,hmem,hsum⟩:=rootEnumeration (dP p).roots
 rw [←(algSplit (dP p)).natDegree_eq_card_roots,degDer,hd] at hm
 have hcen:(∑ i,c i)=0:=by
   have hh:=hsum (fun z=>z)
   simp only [Multiset.map_id'] at hh
   rw [←hh]
   apply critical_sum_zero (k:=n-2) hp (by rw [hd]; omega)
   simpa [show n-2+1=n-1 by omega] using hc
 have hb:=two_sublevel_contained hn0 hp hd hc hv
 have hnm i:‖c i‖≤3:=by
   have H':=hb ((hv _ (isRootMemRoots (hmem i))).trans (by norm_num))
   simpa [memCloBal] using H'
 have B:=H (by omega:0< m) c hcen hnm (isOpeLt p.continuous.norm contCst).measurableSet hR hEr
 have hi i:IgOn (fun z=>(z-c i)⁻¹) E:=by
   apply (riesz_potential_bound (c i) (zeroLeOne.trans hR) hEr).1.mono' (by fun_prop)
   exact aeAll _ (fun z=>by simp)
 have J:=intMon (log_derivative_area_bound (dP p) (zeroLeOne.trans hR) hEr).1
   (igSum Finset.univ (fun i _=>hi i)).norm (fun z=>(show
     ‖(dP (dP p)).eval z/dval p z‖≤‖∑ i,(z-c i)⁻¹‖ by
     by_cases hz:dval p z=0
     · simp [hz]
     · rw [(algSplit (dP p)).eval_derivative_div_eval_of_ne_zero hz,hsum]
       simp [one_div]))
 have hpro:(m:Rr)*R≤n:=by
   rw [hm,castSub (by omega:1≤n),castOne]
   dsimp [R]; field_simp; linarith
 change (l/piR)*((dP p).roots.map _).sum≤_
 rw [hsum]
 rw [div_mul_eq_mul_div,le_sub_iff_add_le,←add_div,divLeI piPos]
 nlinarith only [B,J,mlR hpro piPos.le]
end
/- Perimeter at the square of the exterior radius. -/
section
open Complex
theorem exterior_perimeter_from_area {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
 (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
 (hv:∀z,dval p z=0→ ‖ev z p‖≤1) {r:R} (hr:1<r):
 lenμ.real {z:Cc | ‖ev z p‖=(r^2)^n}≤
 2*piR*r^2*rSqrt (1+(r^2-volμ.real {z:Cc | ‖ev z p‖≤ r^n}/piR)/(r-1)):=by
 obtain ⟨φ,G₀,hφ,hb,he,hG,h0,h1,hinf⟩:=normalized_exterior_map hn hp hd hc hv
 obtain ⟨a,ha0,ha1,hs⟩:=exterior_laurent_series hφ hG h0 h1 hinf
 let E (t:R):=circAvg (fun z=>‖deriv φ z‖^2) 0 t
 let V (k:ℕ) (t:R):=((k:R)+1)^2*‖a (k+2)‖^2/t^(2*k+4)
 let G (k:ℕ) (t:R):=((k:R)+1)*‖a (k+2)‖^2/t^(2*k+2)
 have vseries (t:R) (ht:1<t):HasSum (fun k=>V k t) (E t-1):=exterior_energy_tail ha0 ha1 hs ht
 have hr0:=zLtOne.trans hr
 have hr2:1<r^2:=one_lt_pow₀ hr (by decide)
 have hg:=exterior_gronwall_area hd hn hφ hb he ha0 ha1 hs hr
 have hsc (k:ℕ):((k:R)+1)*(r-1)≤ r^(2*k+6):=by
   have h:=one_add_mul_le_pow (show -2≤ r-1 by linarith) (k+1)
   rw [show 1+(r-1)=r by ring,castSucc] at h
   exact (by linarith:((k:R)+1)*(r-1)≤ r^(k+1)).trans (powLePowR₀ hr.le (by omega))
 have hter k:V k (r^2)≤G k r/(r-1):=by
   dsimp [V,G]
   rw [←pow_mul,leDivI (sub_pos.mpr hr)]
   rw [div_mul_eq_mul_div,divLeDivIff₀ (by positivity) (by positivity)]
   rw [show 2*(2*k+4)=(2*k+6)+(2*k+2) by omega,pow_add r (2*k+6) (2*k+2)]
   nlinarith only [mlR (hsc k)
     (by positivity:0≤(((k:R)+1)*‖a (k+2)‖^2*r^(2*k+2)))]
 have Hv:=vseries (r^2) hr2
 have Hg:=hg.div_const (r-1)
 have H:=Hv.summable.tsum_le_tsum hter Hg.summable
 rw [Hv.tsum_eq,Hg.tsum_eq] at H
 apply (exterior_perimeter_energy_bound hn hφ hb he hr2).trans
 apply mlL (sqrLeSqr (by linarith [H]:E (r^2)≤_)) (by positivity)
end
/- Quantitative inner and outer radii from the area defect. -/
section
open scoped Topology
theorem exterior_roundness_from_area {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
   (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
   (hv:∀z,dval p z=0→ ‖ev z p‖≤1) {r:R} (hr:1<r):
   let Δ:=r^2-volμ.real {z:Cc | ‖ev z p‖≤ r^n}/piR
   let d:=rSqrt (Δ*(-logR (1-(r^2)⁻¹)))
   ball (0:Cc) (r^2-d)⊆{z:Cc | ‖ev z p‖<(r^2)^n}∧
     {z:Cc | ‖ev z p‖≤(r^2)^n}⊆disk 0 (r^2+d):=by
 intro Δ d
 obtain ⟨φ,G,hφ,hb,he,hG,h0,h1,hinf⟩:=normalized_exterior_map hn hp hd hc hv
 obtain ⟨a,ha0,ha1,hs⟩:=exterior_laurent_series hφ hG h0 h1 hinf
 let u (k:ℕ):=((k:R)+1)*‖a (k+2)‖^2/r^(2*k+2)
 let v (k:ℕ):=((r^2)⁻¹)^(k+1)/((k:R)+1)
 let m (k:ℕ):=‖a (k+2)‖/(r^2)^(k+1)
 have hr0:=zLtOne.trans hr
 have hsq:1<r^2:=one_lt_pow₀ hr (by decide)
 have hu:HasSum u Δ:=exterior_gronwall_area hd hn hφ hb he ha0 ha1 hs hr
 have hv':HasSum v (-logR (1-(r^2)⁻¹)):=Real.hasSum_pow_div_log_of_abs_lt_one
   (by rw [absPos (by positivity:0<(r^2)⁻¹)]; exact inv_lt_one_of_one_lt₀ hsq)
 have u0 k:0≤u k:=by dsimp [u]; positivity
 have v0 k:0≤v k:=by dsimp [v]; positivity
 have huv k:(m k)^2≤u k*v k:=by
   apply le_of_eq
   dsimp [m,u,v]
   rw [←pow_mul r 2 (k+1),show 2*k+2=2*(k+1) by omega,inv_pow,←pow_mul r 2 (k+1)]
   field_simp
 have hM:=laurent_exterior_displacement ha0 ha1 hs hsq
 apply exterior_sublevel_disk_inclusions hd hn hb.surjOn he hsq
 intro w hw
 apply (hM.2 w hw).trans
 apply Real.tsum_le_of_sum_le (fun k=>by positivity)
 intro s
 apply Real.le_sqrt_of_sq_le
 exact (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun i _=>u0 i) (fun i _=>v0 i)
   (fun i _=>huv i)).trans (mulLeMul ((hu.summable.sum_le_tsum s (fun i _=>u0 i)).trans_eq hu.tsum_eq) ((hv'.summable.sum_le_tsum s (fun i _=>v0 i)).trans_eq hv'.tsum_eq)
     (Finset.sum_nonneg fun i _=>v0 i) (hu.nonneg u0))
end
/- Low-phase error for a radial threshold. -/
section
open Complex
theorem radial_low_phase_error (a:CP) {u:R} (hu:0≤u) (hu':u≤1/4)
 {E:Set Cc} (hm:MeasSet E)
 (hphase:∀z∈E,‖dval a z/a.eval z‖*‖z‖≤u*(degP a)):
 (∫ z in E,‖dval a z/a.eval z‖)≤64*piR*u*(a.roots.map norm).sum:=by
 let f (c:Cc):=(ball (0:Cc) (4*‖c‖)).indicator (fun z=>‖z‖⁻¹+‖z-c‖⁻¹)
 let P (s:Multiset Cc) z:=(s.map (fun c=>f c z)).sum
 let V (s:Multiset Cc) (z:Cc):=(s.map (fun c=>(z-c)⁻¹)).sum
 have nn c z:0≤f c z:=indNN (fun z _=>by positivity) _
 have hi c:Integrable (f c)∧(∫ z,f c z)≤16*piR*‖c‖:=by
   let D:=ball (0:Cc) (4*‖c‖)
   have hr:0≤4*‖c‖:=by positivity
   have h₀:=riesz_potential_bound 0 hr (E:=D) le_rfl
   simp only [sub_zero] at h₀
   have h₁:=riesz_potential_bound c hr (E:=D) le_rfl
   refine ⟨(h₀.1.add h₁.1).integrable_indicator msBall,?_⟩
   change (∫ z,D.indicator _ z)≤_
   rw [intInd msBall,intAdd h₀.1 h₁.1]
   linarith only [h₀.2,h₁.2]
 have onePole c (z:Cc) (hz:z≠0):1/2≤(z*(z-c)⁻¹).re+‖z‖*f c z:=by
   have hr:=normPosIff.mpr hz
   by_cases h:z∈ball (0:Cc) (4*‖c‖)
   · rw [show f c z=_ from indMem h _,mul_add,mul_inv_cancel₀ hr.ne']
     have H:=neg_le_of_abs_le (abs_re_le_norm (z*(z-c)⁻¹))
     rw [normMul,norm_inv] at H
     linarith
   · rw [show f c z=0 from indOut h _,mul_zero,add_zero]
     have hc:4*‖c‖≤‖z‖:=by simpa [memBal] using h
     have ht:=normSubNormLe z c
     have hp:0<‖z-c‖:=by linarith
     have hg:‖c/(z-c)‖≤1/2:=by
       rw [normDiv,divLeI hp]; linarith
     have he:z*(z-c)⁻¹=1+c/(z-c):=by
       rw [←divEqMulInv]; field_simp [normNeZeroIff.mp hp.ne']; ring
     rw [he,add_re,one_re]
     linarith [neg_le_of_abs_le (abs_re_le_norm (c/(z-c)))]
 have allPole (s:Multiset Cc) (z:Cc) (hz:z≠0):
     (s.card:R)/2≤(z*V s z).re+‖z‖*P s z:=by
   induction s using inductionM with
   | empty=>simp [V,P]
   | cons c s ih=>
     simp only [V,P,mCons,sCons,cCons,castAdd,castOne,mul_add,add_re] at *
     linarith only [ih,onePole c z hz]
 have psum (s:Multiset Cc):Integrable (P s)∧(∫ z,P s z)≤16*piR*(s.map norm).sum:=by
   induction s using inductionM with
   | empty=>simp [P]
   | cons c s ih=>
     have h:P (c::ₘ s)=fun z=>f c z+P s z:=by ext; simp [P]
     rw [h,intAdd (hi c).1 ih.1,mCons,sCons]
     exact ⟨(hi c).1.add ih.1,by linarith only [(hi c).2,ih.2]⟩
 have pnn (s:Multiset Cc) z:0≤P s z:=sumNN fun x hx=>by
   obtain ⟨c,_,rfl⟩:=mMem.mp hx
   exact nn c z
 let ψ:=fun z=>dval a z/a.eval z
 have hle:∀ᵐ z ∂volμ.restrict E,‖ψ z‖≤(4*u)*P a.roots z:=by
   filter_upwards [ae_restrict_mem hm,aeRestAe (complMemAeIff.mpr (measure_singleton (0:Cc):volμ ({0}:Set Cc)=0))] with z hz hz0
   by_cases hz':a.eval z=0
   · simp only [ψ,hz',div_zero,norm_zero]
     exact mulNN (by positivity) (pnn _ _)
   have he:ψ z=V a.roots z:=by
     rw [show ψ z=_ from (algSplit a).eval_derivative_div_eval_of_ne_zero hz']
     simp [V,one_div]
   have hs:=allPole a.roots z (show z≠0 from hz0)
   rw [←he,←(algSplit a).natDegree_eq_card_roots] at hs
   have hre:=reLeNorm (z*ψ z)
   rw [normMul] at hre
   have hsm:‖ψ z‖*‖z‖≤u*(degP a):=hphase z hz
   have hroo:((degP a):R)/4≤‖z‖*P a.roots z:=by
     nlinarith only [hs,hre,hsm,mlR hu' (castNN (degP a))]
   apply (mul_le_mul_iff_left₀ (normPosIff.mpr (show z≠0 from hz0))).mp
   nlinarith only [hsm,mlL hroo hu]
 have H:=intMonoNN (f:=fun z=>‖ψ z‖) (aeAll _ fun z=>nNN _)
   ((psum a.roots).1.integrableOn.const_mul (4*u)) hle
 rw [intCMul] at H
 have hI:=setILeInt (s:=E) (psum a.roots).1 (aeAll _ (pnn _))
 nlinarith only [H,mlL (hI.trans (psum a.roots).2) (by positivity:0≤4*u)]
end
/- The high-phase error with a radial threshold. -/
section
theorem radial_third_error (a:CP) {E:Set Cc} (hm:MeasSet E)
   {R:Rr} (hR:0≤R) (hE:volμ E≤volμ (ball (0:Cc) R)) {t:Rr} (ht:0<t) (k:ℕ) {s:Rr} (hs:0<s):
   let ψ:=fun z=>dval a z/a.eval z
   (∀z∈E,t≤‖ψ z‖*‖z‖)→
   (∫ z in E,‖deriv ψ z/ψ z‖)≤
     (degP a)*(((dP a).natDegree+(degP a):Rr)*(2*piR*(s/2^k))+(2*piR*R)/t) +
       (a.roots.map norm).sum*((volμ.real E/s^2+k*(4*piR))/t):=by
 intro ψ hψ
 by_cases ha:a=0
 · simp [ψ,ha]
 let r:Rr:=s/2^k
 let err:=fun z=>‖deriv ψ z/ψ z‖
 let D:=((dP a).natDegree+(degP a):Rr)*(2*piR*r)
 let A:=2*piR*R
 let B:=volμ.real E/s^2+k*(4*piR)
 let K:=fun c z=>(ball c r).indicator err z+(‖z-c‖⁻¹+‖c‖*scaledCap s k c z)/t
 have hf:volμ E≠⊤:=(hE.trans_lt μBallLtTop).ne
 have hr:0<r:=by dsimp [r]; positivity
 have hX z:0≤err z:=nNN _
 have kc c z:0≤ scaledCap s k c z:=le_min (sqNN _) (by positivity)
 have kpos c z:0≤K c z:=addNN (indNN (fun z _=>hX z) _)
   (divNN (addNN (invNN.mpr (nNN _)) (mulNN (nNN _) (kc _ _))) ht.le)
 have kint c:IgOn (K c) E∧(∫ z in E,K c z)≤D+A/t+‖c‖*(B/t):=by
   have Hd:=rational_log_derivative_area (dP a) a hr.le (E:=ball c r) (by simp)
   have Hi:=Hd.1.integrable_indicator msBall
   have Hle:=(setILeInt (s:=E) Hi (aeAll _ (indNN (fun z _=>hX z)))).trans_eq
     (intInd msBall)
   have hdiv:=riesz_potential_bound c hR hE
   have hcap:=scaledCapArea hs c hf k
   change IgOn (scaledCap s k c) E∧(∫ z in E,scaledCap s k c z)≤B at hcap
   have hsum:=hdiv.1.fun_add (hcap.1.const_mul ‖c‖)
   refine ⟨Hi.integrableOn.add (hsum.div_const _),?_⟩
   dsimp only [K]
   rw [intAdd Hi.integrableOn (hsum.div_const t),integral_div,
    intAdd hdiv.1 (hcap.1.const_mul _),intCMul]
   apply (addLeAdd (Hle.trans Hd.2) (divLeDivNNR
     (addLeAdd hdiv.2 (mlL hcap.2 (nNN _))) ht.le)).trans_eq
   dsimp only [D,A,B]; ring
 let P:=fun (s:Multiset Cc) z=>(s.map (fun c=>K c z)).sum
 have sum (s:Multiset Cc):IgOn (P s) E∧
     (∫ z in E,P s z)≤ s.card*(D+A/t)+(s.map norm).sum*(B/t):=by
   induction s using inductionM with
   | empty=>simp [P]
   | cons c s ih=>
     have he:P (c::ₘ s)=fun z=>K c z+P s z:=by ext; simp [P]
     rw [he,intAdd (kint c).1 ih.1,cCons,castAdd,castOne,mCons,sCons]
     exact ⟨(kint c).1.add ih.1,by linarith [(kint c).2,ih.2]⟩
 have hae:∀ᵐ z:Cc,a.eval z≠0:=by
   filter_upwards [complMemAeIff.mpr (a.roots.toFinset.finite_toSet.measure_zero volμ)] with z hz
   exact fun h=>hz (memFin.mpr ((inRoots ha).mpr h))
 have hle:∀ᵐ z ∂volμ.restrict E,err z≤P a.roots z:=by
   filter_upwards [ae_restrict_mem hm,aeRestAe hae] with z hz hz'
   by_cases near:∃c∈a.roots,z∈ball c r
   · obtain ⟨c,hc,hzB⟩:=near
     have hcs:K c z∈a.roots.map (fun c=>K c z):=mMem.mpr ⟨c,hc,rfl⟩
     apply le_trans _ (Multiset.single_le_sum (fun x hx=>by obtain ⟨d,_,rfl⟩:=mMem.mp hx; exact kpos d z) _ hcs)
     dsimp only [K]
     rw [indMem hzB]
     exact LeAddNNR (by have:=kc c z; positivity)
   · have hper (c) (hc:c∈a.roots):(‖z-c‖⁻¹)^2*(‖z‖/t)≤K c z:=by
       have hn:z∉ ball c r:=fun h=>near ⟨c,hc,h⟩
       have hd:r≤‖z-c‖:=by simpa [memBal,disEqNorm] using hn
       have hx:‖z-c‖⁻¹≤2^k/s:=by simpa [r] using inv_anti₀ hr hd
       have hd0:=hr.trans_le hd
       have hcap:(‖z-c‖⁻¹)^2≤(4:Rr)^k/s^2:=
         (powLeL (by positivity) hx 2).trans_eq (by rw [div_pow,←pow_mul,mulComm k,pow_mul]; norm_num)
       dsimp only [K,scaledCap]
       rw [min_eq_left hcap,indOut hn,zero_add,←mul_div_assoc,div_le_div_iff_of_pos_right ht]
       calc
         _≤(‖z-c‖⁻¹)^2*(‖z-c‖+‖c‖):=mlL
           (by simpa using (normAddLe (z-c) c)) (sqNN _)
         _=_:=by field_simp
     have hden:0<‖ψ z‖:=by
       by_contra! h
       have he:=le_antisymm h (nNN _)
       simpa [he,ht.not_ge] using hψ z hz
     have hinv:‖ψ z‖⁻¹≤‖z‖/t:=by
       rw [leDivI ht,inv_mul_eq_div,divLeI hden,mulComm]
       exact hψ z hz
     calc
       err z=‖deriv ψ z‖*‖ψ z‖⁻¹:=by simp [err,divEqMulInv]
       _≤(a.roots.map (fun c=>(‖z-c‖⁻¹)^2)).sum*(‖z‖/t):=
         mulLeMul (derivative_log_pole_squares a hz') hinv (by positivity) (sumNN
           fun x hx=>by obtain ⟨_,_,rfl⟩:=mMem.mp hx; positivity)
       _≤P a.roots z:=by
         rw [←Multiset.sum_map_mul_right]
         exact Multiset.sum_map_le_sum_map _ _ hper
 have hi:IgOn err E:=(sum a.roots).1.mono' (by apply Measurable.aestronglyMeasurable; dsimp [err,ψ]; fun_prop)
   (by simpa only [rAbs,absNN (hX _)] using hle)
 exact (intMonAe hi (sum a.roots).1 hle).trans (by
   simpa only [D,A,B,r,(algSplit a).natDegree_eq_card_roots] using (sum a.roots).2)
end
/- Neighborhoods of compact connected plane sets. -/
section
open scoped NNReal
theorem connected_tube_area {S:Set Cc} (hc:isCom S) (hp:IsPreconnected S)
 (hf:lenμ S≠⊤) {r:R} (hr:0<r):
 volμ.real (thickening r S)≤9*piR*r*(lenμ.real S+r):=by
 classical
 let μ:Measure Cc:=μH[1]
 have ha (x:Cc) {s:R} (hs:0≤ s):volμ.real (ball x s)=s^2*piR:=by
   simp [rea,ballVol,realOf hs]
 by_cases wide:∀x∈S,∃y∈S,r≤dist y x
 · let ε:ℝ≥0:=⟨r,hr.le⟩
   obtain ⟨C,_,hC,hcov⟩:=exists_finite_isCover_of_totallyBounded (ε:=ε)
     (show ε≠0 from ne_of_gt (show 0<ε from hr)) hc.totallyBounded
   have hnum:packingNumber (2*ε) S≠⊤:=
     ((packingNumber_two_mul_le_externalCoveringNumber ε S).trans_lt
       (hcov.externalCoveringNumber_le_encard.trans_lt hC.encard_lt_top)).ne
   let N:=maximalSeparatedSet (2*ε) S
   have hN:N.Finite:=encard_ne_top_iff.mp ((encard_maximalSeparatedSet hnum).trans_ne hnum)
   let T:=hN.toFinset
   have hn {x:Cc} (hx:x∈T):x∈S:=maximalSeparatedSet_subset (hN.mem_toFinset.mp hx)
   let A (x:Cc):=S∩ball x r
   have hd:PairwiseDisjoint (T:Set Cc) A:=by
     intro x hx y hy hxy
     have sep:=(isSeparated_maximalSeparatedSet (ε:=2*ε) (A:=S)) (hN.mem_toFinset.mp hx) (hN.mem_toFinset.mp hy) hxy
     have sep':2*r<dist x y:=by
       exact (show 2*ε<nndist x y from ENNReal.coe_lt_coe.mp sep)
     apply Set.disjoint_left.mpr
     intro z hz₁ hz₂
     have h₁:dist z x<r:=hz₁.2
     have h₂:dist z y<r:=hz₂.2
     linarith [dist_triangle_left x y z,dist_comm z x,dist_comm z y]
   have hms x:MeasSet (A x):=hc.measurableSet.inter msBall
   have hF x:μ (A x)≠⊤:=((μMono interL).trans_lt hf.lt_top).ne
   have hpar x (hx:x∈T):r≤μ.real (A x):=by
     let f (z:Cc):=dist z x
     obtain ⟨y,hy,hfar⟩:=wide x (hn hx)
     have hlip:lipWit 1 f:=lipWit.of_dist_le_mul (fun u v=>by
       simpa [f,disEq] using abs_dist_sub_le u v x)
     have H:=hlip.lipschitzOnWith.hausdorffMeasure_image_le (s:=A x) (show (0:R)≤1 by norm_num)
     have sub:Ioo (0:R) r⊆f '' A x:=by
       intro t ht
       obtain ⟨z,hz,he⟩:=hp.intermediate_value (hn hx) hy hlip.continuous.continuousOn
         (show t∈Icc (f x) (f y) from ⟨by simpa [f] using ht.1.le,ht.2.le.trans hfar⟩)
       exact ⟨z,⟨hz,show dist z x<r from he.trans_lt ht.2⟩,he⟩
     have h:volμ (Ioo (0:R) r)≤μ (A x):=(μMono sub).trans (by
       simpa [μ,hMeasReal] using H)
     simpa [rea,Real.volume_Ioo,hr.le] using toRLe (hF x) h
   have hsum:=sumLe (s:=T) hpar
   rw [←measureReal_biUnion_finset hd (fun x _=>hms x) (fun x _=>hF x)] at hsum
   have hs:⋃ x∈T,A x⊆S:=iUnion₂_subset fun _ _=>interL
   have hcd:T.card*r≤μ.real S:=by
     simpa using hsum.trans (volRMono hs hf)
   have cover:thickening r S⊆⋃ x∈T,ball x (3*r):=by
     intro z hz
     obtain ⟨y,hy,hzy⟩:=memThiIff.mp hz
     obtain ⟨x,hx,hxy⟩:=isCover_maximalSeparatedSet hnum hy
     have hxy':dist y x≤2*r:=by
       exact (show nndist y x≤2*ε from ENNReal.coe_le_coe.mp hxy)
     exact mem_iUnion₂.mpr ⟨x,hN.mem_toFinset.mpr hx,show dist z x<3*r by linarith [disTri z y x]⟩
   have hbnd:=(volRMono (μ:=volμ) cover (measure_biUnion_lt_top T.finite_toSet (fun _ _=>μBallLtTop)).ne).trans (measureReal_biUnion_finset_le T _)
   simp only [ha _ (by positivity:0≤3*r),sumCst,nsmul_eq_mul] at hbnd
   change _≤9*piR*r*(μ.real S+r)
   nlinarith only [hbnd,mlR hcd (by positivity:0≤9*piR*r),mulNN piPos.le (sqNN r)]
 · push Not at wide
   obtain ⟨x,_,h⟩:=wide
   have hsub:thickening r S⊆ball x (2*r):=by
     intro z hz
     obtain ⟨y,hy,hy'⟩:=memThiIff.mp hz
     exact (disTri z y x).trans_lt (by linarith [h y hy])
   have H:=volRMono (μ:=volμ) hsub μBallLtTop.ne
   rw [ha _ (by positivity)] at H
   nlinarith only [H,mulNN (by positivity:0≤9*piR*r) (volRNN (μ:=μ) (s:=S)),mulNN piPos.le (sqNN r)]
theorem integrate_tube_shells {S E:Set Cc} (hs:isCom S) (hconn:IsPreconnected S)
 (hfin:lenμ S≠⊤) (hm:MeasSet E) {f:Cc→ R} (hi:IgOn f E)
 {d H:R} (hd:0<d) (hH:0≤H) {N:ℕ} (hc:E⊆thickening (2^N*d) S)
 (hdecay:∀j:ℕ,∀z∈E,z∉ thickening (2^j*d) S→ f z≤H/d*(1/8)^j):
 (∫ z in E,f z)≤(∫ z in E∩thickening d S,f z) +
 72*piR*H*(lenμ.real S+d):=by
 let P:=lenμ.real S
 let T (j:ℕ):=E∩thickening (2^j*d) S
 let C:=36*piR*H*(P+d)
 have hP:0≤P:=volRNN
 have hC:0≤C:=by dsimp [C]; positivity
 have hTi j:IgOn f (T j):=hi.mono_set interL
 have hTm j:MeasSet (T j):=hm.inter isOpen_thickening.measurableSet
 have inc j:T j⊆T (j+1):=Set.inter_subset_inter_right _ (thickening_mono
   (by rw [pow_succ]; nlinarith only [mulNN (by positivity:(0:R)≤2^j) hd.le]) _)
 have step j:(∫ z in T (j+1),f z)≤(∫ z in T j,f z)+C*(1/2)^j:=by
   let A:=T (j+1) \ T j
   have hA:A⊆thickening (2^(j+1)*d) S:=sdiff_subset.trans interR
   have hfA:volμ (thickening (2^(j+1)*d) S)≠⊤:=
     (hs.isBounded.thickening.measure_lt_top).ne
   have hAfi:=((μMono hA).trans_lt hfA.lt_top).ne
   have hbd:=setIMonOn ((hTi (j+1)).mono_set (s:=A) sdiff_subset)
     (igOnCst (C:=H/d*(1/8)^j) hAfi) ((hTm _).diff (hTm _)) (fun z hz=>
       hdecay j z hz.1.1 (fun hz'=>hz.2 ⟨hz.1.1,hz'⟩))
   rw [setIntC,smulEqMul] at hbd
   have hpar:=setIntegral_sdiff (hTm j) (hTi (j+1)) (inc j)
   change (∫ z in A,f z)=_ at hpar
   have har:=(volRMono hA hfA).trans (connected_tube_area hs hconn hfin
     (show 0<(2:R)^(j+1)*d by positivity))
   have hmaj:=hbd.trans (mlR har (by positivity))
   have hsc:1≤(2:R)^j:=one_le_pow₀ (by norm_num)
   have hspl:(1/8:R)^j=(1/2)^j/((2:R)^j)^2:=by
     rw [←pow_mul,mulComm j _,pow_mul,←div_pow]; norm_num
   rw [hspl,pow_succ] at hmaj
   have alg:(9*piR*((2:R)^j*2*d)*(P+2^j*2*d))*(H/d*((1/2)^j/(2^j)^2))≤C*(1/2)^j:=by
     calc
       _=18*piR*H*(P/2^j+2*d)*(1/2)^j:=by field_simp; ring
       _≤C*(1/2)^j:=by
         apply mlR _ (by positivity)
         have hx:=divLe hP hsc
         dsimp [C]
         nlinarith only [mlL hx (by positivity:0≤18*piR*H),
           mulNN (by positivity:0≤18*piR*H) hP]
   linarith only [hpar,hmaj,alg]
 have bound j:(∫ z in T j,f z)≤(∫ z in T 0,f z)+2*C*(1-(1/2)^j):=by
   induction j with
   | zero=>simp
   | succ j ih=>rw [pow_succ]; linarith only [ih,step j]
 have HN:=bound N
 rw [show T N=E from inter_eq_left.mpr hc,show T 0=E∩thickening d S by simp [T]] at HN
 change _≤_+72*piR*H*(P+d)
 dsimp only [C] at HN hC
 nlinarith only [HN,mulNN hC (by positivity:0≤(1/2:R)^N)]
end
/- Spatial cutoffs for disks. -/
section
open Complex
open scoped RealInnerProductSpace Topology
noncomputable def gradSize (f:Cc→ R) (z:Cc):R:=|fderiv R f z 1|+|fderiv R f z I|
noncomputable abbrev spatialVariation (f:Cc→R) (z:Cc):= gradSize f z
theorem smooth_disk_mask {a b:R} (ha:0<a) (hab:a<b):
 ∃w:Cc→ R,conDif R 1 w∧hasComSup w∧(∀z,w z∈Icc (0:R) 1)∧
 (∀z,‖z‖≤a→ w z=1)∧(∀z,b≤‖z‖→ w z=0)∧
 Integrable (gradSize w)∧(∫ z,gradSize w z)≤4*piR*b:=by
 let q:=fun x:R=>1-Real.smoothTransition ((x-a^2)/(b^2-a^2))
 let w:=fun z:Cc=>q (‖z‖^2)
 have hb:=ha.trans hab
 have hden:0<b^2-a^2:=by nlinarith [mul_pos (sub_pos.mpr hab) (add_pos ha hb)]
 have hq:conDif R 1 q:=by dsimp [q]; fun_prop
 have hw:conDif R 1 w:=hq.comp ((contDiff_id (E:=Cc) (𝕜:=R)).norm_sq R)
 have hant:Antitone q:=fun _ _ h=>sub_le_sub_left
   (Real.smoothTransition.monotone (divLeDivNNR (sub_le_sub_right h _) hden.le)) _
 have h1 {x:R} (hx:x≤a^2):q x=1:=by
   dsimp only [q]
   rw [zeroNP (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hden.le),sub_zero]
 have h0 {x:R} (hx:b^2≤x):q x=0:=by
   dsimp only [q]
   rw [OneOneLe ((one_le_div hden).mpr (by linarith)),sub_self]
 have hi z (h:‖z‖≤a):w z=1:=h1 (powLeL (nNN _) h 2)
 have ho z (h:b≤‖z‖):w z=0:=h0 (powLeL hb.le h 2)
 have hK:hasComSup w:=by
   apply isClosedSub (isCompact_closedBall (0:Cc) b) (isCloTsu _)
   apply closure_minimal _ isClosed_closedBall
   intro z hz
   by_contra h
   exact hz (ho z (by simpa [memCloBal] using (LeLt (LtNotGe (show ¬ ‖z‖≤b by simpa using h)))))
 let S:={z:Cc | ‖z‖∈Ioc a b}
 have hSm:MeasSet S:=msIoc.preimage contNorm.measurable
 have grad_cont:Continuous (gradSize w):=
   ((hw.continuous_fderiv OneNeZero).clm_apply contCst).abs.add
     ((hw.continuous_fderiv OneNeZero).clm_apply contCst).abs
 have gK:hasComSup (gradSize w):=by
   apply isClosedSub hK (isCloTsu _)
   apply closure_minimal _ (isCloTsu _)
   intro z hz
   by_contra hz'
   exact hz (by simp [gradSize,fderNotTsu R hz'])
 have gi:Integrable (gradSize w):=grad_cont.integrable_of_hasCompactSupport gK
 refine ⟨w,hw,hK,fun z=>⟨subNN.mpr (LeOne _),
   sub_le_self _ (NN _)⟩,hi,ho,gi,?_⟩
 have spatial:(∫ z,gradSize w z) = ∫ z in S,gradSize w z:=by
   rw [←intInd hSm]
   apply intConAe
   filter_upwards [complMemAeIff.mpr (Measure.addHaar_sphere volμ (0:Cc) a)] with z hz
   by_cases h:z∈S
   · rw [indMem h]
   rw [indOut h]
   have hz':‖z‖≠a:=fun he=>hz (by simpa [mem_sphere] using he)
   have localC:∃c:R,w=ᶠ[𝓝 z] (fun _=>c):=by
     by_cases hin:‖z‖<a
     · exact ⟨1,(contNorm.continuousAt.eventually_lt_const hin).mono fun t ht=>hi t ht.le⟩
     have hout:b<‖z‖:=LtNotGe (fun hbz=>h ⟨LtLeNe (le_of_not_gt hin) hz'.symm,hbz⟩)
     exact ⟨0,(contNorm.continuousAt.eventually_const_lt hout).mono fun t ht=>ho t ht.le⟩
   obtain ⟨c,he⟩:=localC
   simp [gradSize,he.fderiv_eq]
 let g:=fun z:Cc=>2*‖z‖*|deriv q (‖z‖^2)|
 have hg:Continuous g:=(contCst.mul contNorm).mul
   ((hq.continuous_deriv_one.comp (contNorm.pow 2)).abs)
 have hgi:IgOn g S:=(hg.continuousOn.integrableOn_compact (isCompact_closedBall (0:Cc) b)).mono_set
   (fun z hz=>by simpa using hz.2)
 have deriv_bound (z v:Cc) (hv:‖v‖=1):|fderiv R w z v|≤g z:=by
   have he:=((hq.differentiable OneNeZero _).hasDerivAt.comp_hasFDerivAt z ((hasFDerivAt_id z).norm_sq)).fderiv
   rw [show fderiv R w z=_ from he]
   change |deriv q (‖z‖^2)*(2 • inner R z v)|≤_
   rw [two_nsmul,←two_mul,abs_mul,abs_mul,absPos (by norm_num:(0:R)<2)]
   have H:=abs_real_inner_le_norm z v
   rw [hv,mul_one] at H
   change |deriv q (‖z‖^2)| *(2*|inner R z v|)≤2*‖z‖*|deriv q (‖z‖^2)|
   nlinarith only [mlL H (abs_nonneg (deriv q (‖z‖^2)))]
 rw [spatial]
 have H:=setIMonOn gi.integrableOn (hgi.const_mul 2) hSm (fun z _=>by
   change gradSize w z≤2*g z
   unfold gradSize
   linarith [deriv_bound z 1 (by simp),deriv_bound z I norm_I])
 rw [intCMul] at H
 have cost:=disk_cutoff_boundary_cost ha hab.le hq hant
 rw [h1 le_rfl,h0 le_rfl,sub_zero,mul_one] at cost
 change (∫ z in S,g z)≤_ at cost
 linarith
def HasSpatialMasks (S:Set Cc) (P:R):Prop:=
 ∃(w:ℕ→ Cc→ R) (c:ℕ→ R),Tendsto c atTop (𝓝 P)∧
   (∀i,conDif R 1 (w i)∧(∀z,w i z∈Icc (0:R) 1)∧
     (∀z∈S,w i z=1)∧Integrable (gradSize (w i))∧(∫ z,gradSize (w i) z)≤c i)∧
   ∀z,∀ᶠ i in atTop,w i z=S.indicator (fun _=>(1:R)) z
theorem disk_spatial_masks {r:R} (hr:0<r):HasSpatialMasks (disk 0 r) (4*piR*r):=by
 let d (i:ℕ):R:=1/((i:R)+1)
 have hd i:0<d i:=by dsimp [d]; positivity
 have hlim:Tendsto (fun i=>r+d i) atTop (𝓝 r):=by
   simpa [d] using (tendCstNhds (x:=r)).add tendsto_one_div_add_atTop_nhds_zero_nat
 choose w hw _ h01 hi ho hgi hcost using fun i=>smooth_disk_mask hr (lt_add_of_pos_right r (hd i))
 refine ⟨w,fun i=>4*piR*(r+d i),hlim.const_mul _,fun i=>⟨hw i,h01 i,
   fun z hz=>hi i z (by simpa using hz),hgi i,hcost i⟩,?_⟩
 intro z
 by_cases h:z∈disk (0:Cc) r
 · exact Eventually.of_forall (fun i=>by rw [indMem h]; exact hi i z (by simpa using h))
 · filter_upwards [hlim.eventually_lt_const (show r<‖z‖ by simpa using h)] with i hb
   rw [ho i z hb.le,indOut h]
theorem regional_mask_limit {S:Set Cc} {P B:R} {L:ENN} {F:Cc→ R}
 (hm:MeasSet S) (hS:HasSpatialMasks S P) (hF:Integrable F) (hB:0≤B)
 (htest:∀w:Cc→ R,conDif R 1 w→ (∀z,w z∈Icc (0:R) 1)→ (∀z∈S,w z=1)→
 Integrable (gradSize w)→ L≤eReal ((∫ z,w z*F z)+B*∫ z,gradSize w z)):
 L≤eReal ((∫ z in S,F z)+B*P):=by
 obtain ⟨w,c,hc,hw,hlim⟩:=hS
 have conv:Tendsto (fun i=>∫ z,w i z*F z) atTop (𝓝 (∫ z in S,F z)):=by
   rw [←intInd hm]
   apply tendIntDomCon (fun z=>‖F z‖)
     (fun i=>(hw i).1.continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable) hF.norm
   · exact fun i=>aeAll _ fun z=>by
       change ‖w i z*F z‖≤‖F z‖
       rw [normMul,rAbs,absNN ((hw i).2.1 z).1]
       exact mulLeLeOneL (nNN _) ((hw i).2.1 z).2
   · apply aeAll _
     intro z
     apply tendCstNhds.congr'
     filter_upwards [hlim z] with i hi
     by_cases hz:z∈S <;> simp [hi,hz]
 apply ge_of_tendsto (contOR.continuousAt.tendsto.comp (conv.add (hc.const_mul B)))
 apply Eventually.of_forall
 intro i
 obtain ⟨ws,w01,wi,wg,wc⟩:=hw i
 exact (htest _ ws w01 wi wg).trans (ofLe (add_le_add_right (mlL wc hB) _))
private theorem variationMaskMul {w v:Cc→ R} (hw:conDif R 1 w) (hv:conDif R 1 v)
 (h01:∀z,w z∈Icc (0:R) 1) (h0:∀z,0≤v z) (z:Cc):
 gradSize (fun x=>w x*v x) z≤v z*gradSize w z+gradSize v z:=by
 have H h:|fderiv R (fun x=>w x*v x) z h|≤v z*|fderiv R w z h|+|fderiv R v z h|:=by
   rw [fdeFunMul (hw.differentiable OneNeZero z) (hv.differentiable OneNeZero z)]
   simp only [add_apply,smul_apply,smulEqMul]
   apply (abs_add_le ..).trans
   rw [abs_mul,abs_mul,absNN (h01 z).1,absNN (h0 z)]
   linarith only [mulLeLeOneL (abs_nonneg (fderiv R v z h)) (h01 z).2]
 unfold gradSize
 linarith only [H 1,H I]
theorem regional_stokes_from_masks:∃B:R,0≤B∧
   ∀{n:ℕ},1≤n→ ∀p:CP,p.Monic→ (degP p)=n→
   (dP p)≠0→ (dP (dP p))≠0→
   ∀(S:Set Cc) (P:R),MeasSet S→ HasSpatialMasks S P→
   ∀(l w:Cc→ R),conDif R 1 l→ (∀z,0<l z)→
   conDif R 1 w→ hasComSup w→ (∀z,w z∈Icc (0:R) 1)→
   (∀z∈levelSet p∩S,w z=1)→
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let φ:=fun z=>dval p z/ev z p
   let lo:={z | ‖ψ z‖≤l z}
   let hi:={z | l z/2≤‖ψ z‖}
   let F:=fun z=>w z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z +
     hi.indicator (fun t=>‖φ t‖+‖deriv ψ t/ψ t‖) z)
   let G:=fun z=>gradSize w z+w z*hi.indicator
     (fun t=>‖deriv ψ t/ψ t‖+gradSize l t/l t) z
   let Q:=fun z=>gradSize w z+w z*‖φ z‖
   lenμ (levelSet p∩S)≤eReal
     ((∫ z in S,F z+B*G z+Q z)+(B+1)*P):=by
 obtain ⟨B,hB,H⟩:=weighted_regional_stokes
 refine ⟨B,hB,?_⟩
 intro n hn p hp hd ha hb S P hm hS l w hl hlpos hw hk h01 hone ψ φ lo hi F G Q
 obtain ⟨r,hr,hsub⟩:=hk.isBounded.subset_ball_lt 0 (0:Cc)
 have weighted {f:Cc→ R} (hf:IgOn f (tsupport w)):Integrable (fun z=>w z*f z):=
   (inteIffIntSupSub ((suppMulSubL _ _).trans (subTsu w))).mp
     (IntegrableOn.continuousOn_mul hw.continuous.continuousOn hf hk)
 have hψi:=(log_derivative_area_bound (dP p) hr.le (μMono hsub)).1
 have hφi:=(log_derivative_area_bound p hr.le (μMono hsub)).1
 have hri:=(rational_log_derivative_area (dP (dP p)) (dP p) hr.le (μMono hsub)).1
 have hψm:Measurable ψ:=(dP (dP p)).continuous.measurable.div (dP p).continuous.measurable
 have hmlo:MeasSet lo:=msLe hψm.norm hl.continuous.measurable
 have hmhi:MeasSet hi:=msLe (hl.continuous.div_const _).measurable hψm.norm
 have D d:Integrable (fun z=>|fderiv R w z d|):=
   (((hw.continuous_fderiv OneNeZero).clm_apply contCst).integrable_of_hasCompactSupport (hk.fderiv_apply R d)).abs
 have wi:Integrable (gradSize w):=(D 1).add (D I)
 have li:Continuous (gradSize l):=
   ((hl.continuous_fderiv OneNeZero).clm_apply contCst).abs.add
     ((hl.continuous_fderiv OneNeZero).clm_apply contCst).abs
 have lj:=(li.div hl.continuous (fun z=>(hlpos z).ne')).continuousOn.integrableOn_compact (μ:=volμ) hk
 have fi:Integrable F:=weighted (((hψi.div_const piR).add (hψi.indicator hmlo)).add ((hφi.add hri).indicator hmhi))
 have gi:Integrable G:=wi.add (weighted ((hri.add lj).indicator hmhi))
 have qi:Integrable Q:=wi.add (weighted hφi)
 let T:=fun z=>F z+B*G z+Q z
 have ti:Integrable T:=(fi.add (gi.const_mul B)).add qi
 apply regional_mask_limit hm hS ti (by linarith:0≤B+1)
 intro v hv v01 vi vg
 let u:=fun z=>w z*v z
 have hu:conDif R 1 u:=hw.mul hv
 have uk:hasComSup u:=hk.mul_right
 have H':=H hn p hp hd ha hb S l u hm hl hlpos hu uk
   (fun z=>mulNN (h01 z).1 (v01 z).1) (fun z hz=>by simp [u,hone z hz,vi z hz.2])
 apply H'.trans
 apply ofLe
 let g:=fun z=>hi.indicator (fun t=>‖deriv ψ t/ψ t‖+gradSize l t/l t) z
 change (∫ z,_)+B*(∫ z,gradSize u z+u z*g z)+(∫ z,gradSize u z+u z*‖φ z‖)≤_
 have factor {f:Cc→ R} (h:Integrable f):Integrable (fun z=>v z*f z):=by
   apply h.bdd_mul hv.continuous.aestronglyMeasurable (c:=1)
   exact aeAll _ fun z=>by simpa [rAbs,absNN (v01 z).1] using (v01 z).2
 have first:(∫ z,u z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z +
     hi.indicator (fun t=>‖φ t‖+‖deriv ψ t/ψ t‖) z)) = ∫ z,v z*F z:=by
   apply intConAe; exact aeAll _ fun z=>by dsimp [u,F]; ring
 have V z:=variationMaskMul hw hv h01 (fun z=>(v01 z).1) z
 have pos f z:0≤ gradSize f z:=addNN (abs_nonneg _) (abs_nonneg _)
 have gu z:0≤u z:=mulNN (h01 z).1 (v01 z).1
 have bG:(∫ z,gradSize u z+u z*g z)≤(∫ z,v z*G z)+(∫ z,gradSize v z):=by
   rw [←intAdd (factor gi) vg]
   apply intMonoNN (aeAll _ (fun z=>addNN (pos _ _)
     (mulNN (gu z) (indNN (fun t _=>addNN (nNN _) (divNN (pos _ _) (hlpos t).le)) z)))) ((factor gi).add vg)
   exact aeAll _ fun z=>by change _≤v z*(gradSize w z+w z*g z)+gradSize v z; dsimp only [u]; linarith only [V z]
 have bQ:(∫ z,gradSize u z+u z*‖φ z‖)≤(∫ z,v z*Q z)+(∫ z,gradSize v z):=by
   rw [←intAdd (factor qi) vg]
   apply intMonoNN (aeAll _ (fun z=>addNN (pos _ _) (mulNN (gu z) (nNN _)))) ((factor qi).add vg)
   exact aeAll _ fun z=>by change _≤v z*(gradSize w z+w z*‖φ z‖)+gradSize v z; dsimp only [u]; linarith only [V z]
 have total:(∫ z,v z*T z)=(∫ z,v z*F z)+B*(∫ z,v z*G z)+(∫ z,v z*Q z):=by
   rw [←intCMul B,←intAdd (factor fi) ((factor gi).const_mul B),
    ←intAdd ((factor fi).fun_add ((factor gi).const_mul B)) (factor qi)]
   apply intConAe; exact aeAll _ fun z=>by dsimp [T]; ring
 rw [first,total]
 linarith only [mlL bG hB,bQ]
end
/- Radial length lost by the model inside a comparison circle. -/
section
open Complex
open scoped ComplexConjugate
private theorem modelRadialFiber {n:ℕ} (hn:0<n) {r:R} (hr:0<r) (hr1:r^n<2):
 ∃F:Finset Cc,F.card=2*n∧∀z∈F,‖z‖=r∧z∈levelSet (X^n-1):=by
 let x:=r^n
 let b:=x^2/2
 let c:=rSqrt (x^2-b^2)
 let w:Cc:=⟨b,c⟩
 have hx:0<x:=pow_pos hr n
 have hx1:x<2:=hr1
 have hb:0<b:=by dsimp [b]; positivity
 have hbx:b<x:=by dsimp [b]; nlinarith [mul_pos (sub_pos.mpr hx1) hx]
 have hh:0<x^2-b^2:=by nlinarith [mul_pos (sub_pos.mpr hbx) (add_pos hx hb)]
 have hc:0<c:=sqrPos.mpr hh
 have hc2:c^2=x^2-b^2:=sqrtSq hh.le
 have hw:‖w‖=x:=by
   have H:=sqNorm w
   change ‖w‖^2=b*b+c*c at H
   nlinarith [nNN w]
 have hw1:‖w-1‖=1:=by
   have H:=sqNorm (w-1)
   change ‖w-1‖^2=(b-1)*(b-1)+(c-0)*(c-0) at H
   dsimp only [b] at hc2 H
   nlinarith [nNN (w-1)]
 have hne:w≠conj w:=by
   intro h
   have H:=congrArg Complex.im h
   change c = -c at H
   linarith
 have hw0:=normNeZeroIff.mp (hw.trans_ne hx.ne')
 have hnC:(n:Cc)≠0:=castNZ.mpr hn.ne'
 have card (a:Cc) (ha:a≠0):(nthRootsFinset n a).card=n:=by
   rw [nthRootsFinset_def,nthRoots,toFiCarNod (nodup_roots (separable_X_pow_sub_C a hnC ha)),
    ←(algSplit _).natDegree_eq_card_roots,degXPowSubC]
 have dis:Disjoint (nthRootsFinset n w) (nthRootsFinset n (conj w)):=
   Finset.disjoint_left.mpr fun z hz hz'=>hne (((memNth hn _).mp hz).symm.trans ((memNth hn _).mp hz'))
 refine ⟨_,(Finset.card_union_of_disjoint dis).trans (by rw [card _ hw0,card _ (by simpa using hw0:conj w≠0),two_mul]),?_⟩
 intro z hz
 have alt:z^n=w∨z^n=conj w:=(Finset.mem_union.mp hz).imp ((memNth hn _).mp) ((memNth hn _).mp)
 have hpow:‖z‖^n=r^n:=by
   rw [←normPow]; rcases alt with h|h <;> simpa [h] using hw
 refine ⟨(pow_left_inj₀ (nNN _) hr.le hn.ne').mp hpow,?_⟩
 change ‖(X^n-1:CP).eval z‖=1
 simp only [eval_sub,eval_pow,eval_X,eval_one]
 rcases alt with h|h
 · rwa [h]
 · rw [h,show conj w-1=conj (w-1) by simp,norm_conj]; exact hw1
theorem model_annulus_length_lower_pow {n:ℕ} (hn:0<n) {a b:R} (ha:0≤a) (hb:b^n≤2):
 eReal (2*n*(b-a))≤lenμ
 (levelSet (X^n-1)∩{z:Cc | ‖z‖∈Ioo a b}):=by
 classical
 let S:=levelSet (X^n-1)∩{z:Cc | ‖z‖∈Ioo a b}
 have sm:MeasSet S:=(isClosed_eq (Polynomial.continuous (X^n-1:CP)).norm contCst).measurableSet.inter
   (msIoo.preimage contNorm.measurable)
 choose f hf using fun t:Ioo a b=>modelRadialFiber hn (ha.trans_lt t.property.1) ((pow_lt_pow_left₀ t.property.2 (ha.trans t.property.1.le) hn.ne').trans_le hb)
 let F (t:R):=if h:t∈Ioo a b then f ⟨t,h⟩ else ∅
 have H:=projection_count_lower sm (f:=fun z:Cc=>‖z‖) (by simpa using (lipschitzWith_one_norm:lipWit 1 (norm:Cc→ R))) F
   (fun t z hz=>by
     by_cases h:t∈Ioo a b
     · simp only [F,dif_pos h] at hz
       obtain ⟨he,hm⟩:=(hf ⟨t,h⟩).2 z hz
       exact ⟨⟨hm,show ‖z‖∈Ioo a b by rw [he]; exact h⟩,he⟩
     · simp only [F,dif_neg h,Finset.notMem_empty] at hz)
 have he:(fun t=>((F t).card:ENN))=(Ioo a b).indicator (fun _=>((2*n:ℕ):ENN)):=by
   funext t
   by_cases h:t∈Ioo a b
   · simp only [F,dif_pos h,indMem h,(hf ⟨t,h⟩).1]
   · simp only [F,dif_neg h,indOut h,Finset.card_empty,Nat.cast_zero]
 rw [he,lintInd msIoo,lIntC,restAppUni,Real.volume_Ioo] at H
 apply le_trans _ H
 rw [ofMul (by positivity),ofMul (by norm_num:(0:R)≤2)]
 simp
theorem model_annulus_length_lower {n:ℕ} (hn:0<n) {a b:R} (ha:0≤a) (hb:b≤1):
 eReal (2*n*(b-a))≤lenμ (levelSet (X^n-1)∩{z:Cc | ‖z‖∈Ioo a b}):=by
 by_cases h:0≤b
 · exact model_annulus_length_lower_pow hn ha ((pow_le_one₀ h hb).trans (by norm_num))
 · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
   exact zero_le

theorem model_shell_length_lower {n:ℕ} (hn:0<n) {σ:R} (hs:σ≤1)
    (hwidth:logR 2/(2*n)≤σ):
 eReal (2*n*σ+logR 2)≤lenμ (levelSet (X^n-1)∩{z:Cc | |‖z‖-1|≤σ}):=by
 let d:=logR 2/(2*n)
 have hN:0<(n:R):=by exact_mod_cast hn
 have hlog:0<logR 2:=Real.log_pos (by norm_num)
 have hpos:0<d:=div_pos hlog (by positivity)
 have hb:(1+d)^n≤2:=calc
   _≤(rExp d)^n:=powLeL (by linarith) (by linarith [addOneExp d]) n
   _=rExp ((n:R)*d):=(expNatMul ..).symm
   _≤rExp (logR 2):=expLe.mpr (by dsimp [d]; field_simp; linarith)
   _=2:=Real.exp_log (by norm_num)
 have h:=model_annulus_length_lower_pow hn (a:=1-σ) (by linarith) hb
 rw [show 2*(n:R)*(1+d-(1-σ))=2*n*σ+logR 2 by dsimp [d]; field_simp; ring] at h
 apply h.trans (μMono (inter_subset_inter_right _ ?_))
 intro z hz
 change |‖z‖-1|≤σ
 change ‖z‖∈Ioo (1-σ) (1+d) at hz
 change d≤σ at hwidth
 exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
theorem model_exterior_length_budget {n:ℕ} (hn:0<n) {r:R} (hr1:r≤1):
 eReal (2*n*r)+lenμ
 (levelSet (X^n-1)∩{z:Cc | r≤‖z‖})≤levelLen (X^n-1):=by
 let L:=levelSet (X^n-1)
 let A:=L∩{z:Cc | ‖z‖∈Ioo 0 r}
 let B:=L∩{z:Cc | r≤‖z‖}
 have hL:MeasSet L:=(isClosed_eq (Polynomial.continuous (X^n-1:CP)).norm contCst).measurableSet
 have hm:MeasSet B:=hL.inter (msLe measCst contNorm.measurable)
 have hd:Disjoint A B:=disjoint_left.mpr (fun _ hx hy=>hx.2.2.not_ge hy.2)
 have hl:eReal (2*n*r)≤lenμ A:=by
   simpa only [sub_zero] using model_annulus_length_lower hn (a:=0) le_rfl hr1
 exact (add_le_add_left hl (lenμ B)).trans ((measure_union hd hm).ge.trans (μMono (union_subset interL interL)))
end
/- Polynomial root counts for the radial intersection comparison. -/
section
open Classical Complex
open scoped Real Topology ComplexConjugate
theorem polynomial_circle_root_count (p:CP) (c:Cc) {r:R} (hr:0<r)
 (hn:∀z∈sphere c r,ev z p≠0):
 (∮ z in C(c,r),dval p z/ev z p) =
 ((p.roots.filter (fun z=>z∈ball c r)).card:Cc)*(2*piR*I):=by
 classical
 let K (a z:Cc):=(z-a)⁻¹
 let F (s:Multiset Cc) (z:Cc):=(s.map (fun a=>K a z)).sum
 have one (a:Cc) (ha:a∉ sphere c r):CircleIntegrable (K a) c r∧
     (∮ z in C(c,r),K a z)=if a∈ball c r then 2*piR*I else 0:=by
   have h:conOn (K a) (sphere c r):=(contId.sub contCst).continuousOn.inv₀
     (fun z hz=>sub_ne_zero.mpr (fun he=>ha ((show z=a from he) ▸ hz)))
   refine ⟨h.circleIntegrable hr.le,?_⟩
   by_cases inside:a∈ball c r
   · exact (circleIntegral.integral_sub_inv_of_mem_ball inside).trans (if_pos inside).symm
   rw [if_neg inside]
   have hout:r<dist a c:=LtLeNe (le_of_not_gt inside) (fun he=>ha he.symm)
   have hdif:DifferentiableOn Cc (K a) (disk c r):=
     (differentiable_id.sub_const a).differentiableOn.inv (fun z hz=>
       sub_ne_zero.mpr (fun he=>hout.not_ge (he ▸ hz)))
   exact (hdif.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
 have many (s:Multiset Cc) (hs:∀a∈s,a∉ sphere c r):
     CircleIntegrable (F s) c r∧(∮ z in C(c,r),F s z) =
       ((s.filter (fun z=>z∈ball c r)).card:Cc)*(2*piR*I):=by
   induction s using inductionM with
   | empty=>simp [F,circleIntegral]
   | cons a s ih=>
     have ha:=one a (hs a (inHead ..))
     have h:=ih (fun x hx=>hs x (inCons hx))
     have he:F (a::ₘ s)=fun z=>K a z+F s z:=by ext; simp [F]
     rw [he,circleIntegral.integral_add ha.1 h.1,ha.2,h.2]
     refine ⟨ha.1.add h.1,?_⟩
     by_cases hb:a∈ball c r
     · rw [if_pos hb,filConOfPos _ hb,cCons,castAdd,castOne,add_mul,OneMul,add_comm]
     · rw [if_neg hb,filConOfNeg _ hb,zero_add]
 have he:=(many p.roots fun a ha h=>hn a h (isRootMemRoots ha)).2
 refine (circleIntegral.integral_congr hr.le (fun z hz=>?_)).trans he
 simpa [F,K,one_div] using (algSplit p).eval_derivative_div_eval_of_ne_zero (hn z hz)
theorem polynomial_rouche (p q:CP) (c:Cc) {r:R} (hr:0<r)
 (h:∀z∈sphere c r,‖ev z p-q.eval z‖<‖q.eval z‖):
 (p.roots.filter (fun z=>z∈ball c r)).card=(q.roots.filter (fun z=>z∈ball c r)).card:=by
 have hq z (hz:z∈sphere c r):q.eval z≠0:=normPosIff.mp ((nNN _).trans_lt (h z hz))
 have hp z (hz:z∈sphere c r):ev z p≠0:=by
   intro he; have H:=h z hz; simp [he] at H
 let P:=fun z=>dval p z/ev z p
 let Q:=fun z=>dval q z/q.eval z
 have hi (a:CP) (hn:∀z∈sphere c r,a.eval z≠0):
     CircleIntegrable (fun z=>dval a z/a.eval z) c r:=
   ((dP a).continuous.continuousOn.div a.continuous.continuousOn hn).circleIntegrable hr.le
 have ht:(∮ z in C(c,r),P z-Q z)=0:=by
   apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt' (f:=fun z=>log (ev z p/q.eval z))
   intro z hz
   rw [absPos hr] at hz
   have H:‖ev z p/q.eval z-1‖<1:=by
     rw [div_sub_one (hq z hz),normDiv,div_lt_one (normPosIff.mpr (hq z hz))]
     exact h z hz
   have hRe:=(abs_re_le_norm (ev z p/q.eval z-1)).trans_lt H
   rw [sub_re,one_re,abs_lt] at hRe
   have hsl:ev z p/q.eval z∈slitPlane:=Or.inl (by linarith [hRe.1])
   have hd:=(hasDerivAt_log hsl).comp z ((p.hasDerivAt z).div (q.hasDerivAt z) (hq z hz))
   apply (hd.congr_deriv _).hasDerivWithinAt
   dsimp [P,Q]
   field_simp [hp z hz,hq z hz]
 rw [circleIntegral.integral_sub (hi p hp) (hi q hq)] at ht
 change (∮ z in C(c,r),dval p z/ev z p)-(∮ z in C(c,r),dval q z/q.eval z)=0 at ht
 rw [polynomial_circle_root_count p c hr hp,polynomial_circle_root_count q c hr hq,←sub_mul] at ht
 have h0:(2*piR*I:Cc)≠0:=by exact mul_ne_zero (mul_ne_zero (by norm_num) (oRNeZero.mpr piPos.ne')) I_ne_zero
 exact_mod_cast subEqZero.mp ((mul_eq_zero.mp ht).resolve_right h0)
theorem reflected_circle_count_of_rouche {p q:CP} {n:ℕ} {r R:Rr}
 (hr:0<r) (hR:r<R) (hd:(degP p)=n) {u:Cc} (hu:u≠0)
 (heval:∀z∈levelSet p∩sphere (0:Cc) r,q.eval z=0)
 (hcomp:∀z∈sphere (0:Cc) R,
 ‖q.eval z-u*z^(n+1)*dval p z‖<‖u*z^(n+1)*dval p z‖):
 ∃F:Finset Cc,F.card+((dP p).roots.filter (fun z=>z∉ ball (0:Cc) R)).card≤2*n∧
 levelSet p∩sphere (0:Cc) r⊆F:=by
 classical
 let g:=C u*X^(n+1)*(dP p)
 have H z (hz:z∈sphere (0:Cc) R):‖q.eval z-g.eval z‖<‖g.eval z‖:=by simpa [g] using hcomp z hz
 have hR0:=hr.trans hR
 have hz:(R:Cc)∈sphere (0:Cc) R:=by simp [absPos hR0]
 have Hg:g≠0:=by intro h; have h':=H _ hz; simp [h] at h'; exact (nNN _).not_gt h'
 have Hq:q≠0:=by intro h; have h':=H _ hz; simp [h] at h'
 have Hn:n≠0:=by
   intro h
   have hc:=eq_C_of_natDegree_eq_zero (hd.trans h)
   apply Hg
   have hdp:(dP p)=0:=by rw [hc,derivative_C]
   simp [g,hdp]
 let B:=ball (0:Cc) R
 let t:=q.roots.filter (fun z=>z∈B)
 have eqcard:=polynomial_rouche q g 0 hR0 H
 change t.card=(g.roots.filter (fun z=>z∈B)).card at eqcard
 have gR:g.roots=(n+1) • ({0}:Multiset Cc)+(dP p).roots:=by
   rw [show g.roots=_ from roots_mul Hg,roots_C_mul_X_pow hu]
 have h0:(0:Cc)∈B:=mem_ball_self hR0
 rw [gR,Multiset.filter_add,Multiset.filter_nsmul,Multiset.filter_singleton,if_pos h0,
     Multiset.card_add,Multiset.card_nsmul,Multiset.card_singleton,mul_one] at eqcard
 have htot:=congrArg Multiset.card (filterAddNot (fun z=>z∈B) (dP p).roots)
 rw [Multiset.card_add,←(algSplit (dP p)).natDegree_eq_card_roots,degDer,hd] at htot
 refine ⟨t.toFinset,?_,?_⟩
 · have hle:=toFinCarLe t
   change t.toFinset.card+((dP p).roots.filter (fun z=>z∉ B)).card≤_
   omega
 · intro z hz'
   apply memFin.mpr
   apply memFil.mpr
   exact ⟨(inRoots Hq).mpr (heval z hz'),show dist z 0<R from (show dist z 0=r from hz'.2).trans_lt hR⟩
noncomputable def reflectedLevelPolynomial (p:CP) (r:R):=
 p*(p.roots.map (fun c=>C ((r:Cc)^2)-C (conj c)*X)).prod-X^(degP p)
theorem reflectedLevelPolynomial_eval {p:CP} (hp:p.Monic) (r:R) {z:Cc} (hz:z≠0):
 (reflectedLevelPolynomial p r).eval z =
 z^(degP p)*(ev z p*conj (p.eval ((r:Cc)^2/conj z))-1):=by
 let v:=(r:Cc)^2/conj z
 have hzc:conj z≠0:=by simpa using hz
 have factors (s:Multiset Cc):
     ((s.map (fun c=>C ((r:Cc)^2)-C (conj c)*X)).prod).eval z =
       z^s.card*conj ((s.map (fun c=>v-c)).prod):=by
   induction s using inductionM with
   | empty=>simp
   | cons c s ih=>
     simp only [mCons,pCons,cCons,eval_mul,eval_sub,eval_C,eval_X,
      ih,map_mul,map_sub,pow_succ z]
     have hv:z*conj v=(r:Cc)^2:=by simp [v,map_div₀,map_pow]; field_simp
     rw [←hv]; ring
 have hs:=algSplit p
 have he:=hs.eval_eq_prod_roots (x:=v)
 rw [hp.leadingCoeff,OneMul] at he
 unfold reflectedLevelPolynomial
 rw [eval_sub,eval_mul,factors,←he,←hs.natDegree_eq_card_roots,eval_pow,eval_X]
 change _=z^(degP p)*(ev z p*conj (p.eval v)-1)
 ring
theorem reflectedLevelPolynomial_intersections {p:CP} (hp:p.Monic) {r R:Rr}
 (hr:0<r) (hR:r<R) {u:Cc} (hu:u≠0)
 (h:∀z∈sphere (0:Cc) R,‖(reflectedLevelPolynomial p r).eval z-u*z^((degP p)+1)*dval p z‖ <
 ‖u*z^((degP p)+1)*dval p z‖):
 ∃F:Finset Cc,F.card+((dP p).roots.filter (fun z=>z∉ ball (0:Cc) R)).card≤2*(degP p)∧
 levelSet p∩sphere (0:Cc) r⊆F:=by
 apply reflected_circle_count_of_rouche hr hR rfl hu _ h
 intro z hz
 have hnm:‖z‖=r:=by simpa using hz.2
 have hz0:=normNeZeroIff.mp (hnm.trans_ne hr.ne')
 have he:(r:Cc)^2/conj z=z:=by
   apply (div_eq_iff (by simpa using hz0:conj z≠0)).mpr
   rw [mulCon,←hnm]
 rw [reflectedLevelPolynomial_eval hp r hz0,he,mulCon,show ‖ev z p‖=1 from hz.1]
 simp
end
section
open Complex
open scoped RealInnerProductSpace
theorem geometry_from_main_gap {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic)
   (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
   (hv:∀z,dval p z=0→ ‖ev z p‖≤1):
   let r:=1+(n:Rr)⁻¹
   let E:=(sublevel p 2)
   let K:=3+2*n-(∫ z in E,‖(dP (dP p)).eval z/dval p z‖)/piR
   let d:=rSqrt ((K/n)*logR (n+1))
   ball (0:Cc) (r^2-d)⊆{z:Cc | ‖ev z p‖<(r^2)^n}∧
     {z:Cc | ‖ev z p‖≤(r^2)^n}⊆disk (0:Cc) (r^2+d)∧
     lenμ.real {z:Cc | ‖ev z p‖=(r^2)^n}≤
       2*piR*r^2*rSqrt (1+K):=by
 intro r E K d
 have hnR:0<(n:Rr):=by exact_mod_cast hn
 have hn1:1≤(n:Rr):=by exact_mod_cast hn
 have hr:1<r:=lt_add_of_pos_right _ (inv_pos.mpr hnR)
 have hpow:(2:Rr)≤ r^n:=by
   simpa [r,hnR.ne',one_add_one_eq_two] using one_add_mul_le_pow
     (show -2≤(n:Rr)⁻¹ by linarith [invNN.mpr hnR.le]) n
 let U:={z:Cc | ‖ev z p‖≤ r^n}
 let R:=rSqrt (volμ.real U/piR)
 have hs:E⊆U:=fun _ hz=>hz.le.trans hpow
 have hfin:volμ U≠⊤:=by
   have H:=(p.isProperMap_eval (natDPosIffDegPos.mp (hd.symm ▸ hn))).isCompact_preimage
     (isCompact_closedBall (0:Cc) (r^n))
   have H':isCom U:=by simpa [U,preimage] using H
   exact H'.measure_lt_top.ne
 have hR0:0≤R:=sqrtNN _
 have hsq:R^2=volμ.real U/piR:=sqrtSq (divNN volRNN piPos.le)
 have har:volμ E≤volμ (ball (0:Cc) R):=by
   apply (μMono hs).trans
   apply (tRLeTR hfin μBallLtTop.ne).mp
   change volμ.real _≤volμ.real _
   rw [complexBallReal _ hR0,hsq,divMulCan₀ _ piPos.ne']
 have hmai:=(log_derivative_area_bound (dP p) hR0 har).2
 have hdeg:((dP p).natDegree:Rr)≤n:=by
   exact_mod_cast (by rw [degDer,hd]; omega:(dP p).natDegree≤n)
 have hh:(∫ z in E,‖(dP (dP p)).eval z/dval p z‖)/piR≤2*n*R:=by
   apply (divLeI piPos).mpr
   exact hmai.trans ((mlR hdeg (by positivity:0≤2*piR*R)).trans_eq (by ring))
 let Δ:=r^2-volμ.real U/piR
 have hΔ0:0≤Δ:=subNN.mpr ((divLeI piPos).mpr (by
   rw [mulComm]; exact sharp_exterior_sublevel_area hn hp hd hc hv hr.le))
 have scale:(n:Rr)*(r^2-1)≤3:=by
   dsimp [r]; field_simp; nlinarith
 have hΔ:(n:Rr)*Δ≤K:=by
   dsimp only [Δ,K]
   rw [←hsq]
   nlinarith only [scale,hh,mulNN hnR.le (sqNN (R-1))]
 have hlog:-logR (1-(r^2)⁻¹)≤logR (n+1):=by
   have hr':1≤ r:=hr.le
   have h:((n:Rr)+1)⁻¹≤1-(r^2)⁻¹:=by
     have H:=inv_anti₀ (zLtOne.trans hr) (by nlinarith [mulNN (zLtOne.trans hr).le (subNN.mpr hr')]:r≤ r^2)
     have he:((n:Rr)+1)⁻¹=1-r⁻¹:=by dsimp [r]; field_simp; ring
     linarith
   have H:=Real.log_le_log (by positivity) h
   rw [Real.log_inv] at H
   linarith
 have hrlo:0≤logR ((n:Rr)+1):=Real.log_nonneg (by linarith)
 have hbd:rSqrt (Δ*(-logR (1-(r^2)⁻¹)))≤d:=by
   apply sqrLeSqr
   exact (mlL hlog hΔ0).trans (mlR
     ((leDivI hnR).mpr (by linarith only [hΔ])) hrlo)
 obtain ⟨hinn,houter⟩:=exterior_roundness_from_area hn hp hd hc hv hr
 refine ⟨(ball_subset_ball (sub_le_sub_left hbd _)).trans hinn,
   houter.trans (closedBall_subset_closedBall (add_le_add_right hbd _)),?_⟩
 apply (exterior_perimeter_from_area hn hp hd hc hv hr).trans
 apply mlL (sqrLeSqr (add_le_add_right _ _)) (by positivity)
 change Δ/(r-1)≤K
 simpa [r,divEqMulInv,mulComm] using hΔ
theorem regular_level_connected {p:CP} {n:ℕ} (hn:0<n) (hp:p.Monic)
   (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
   (hv:∀z,dval p z=0→ ‖ev z p‖≤1) {s:R} (hs:1<s):
   let S:={z:Cc | ‖ev z p‖=s^n}
   isCom S∧IsConnected S∧lenμ S≠⊤:=by
 intro S
 obtain ⟨φ,_,hφ,hb,he,_⟩:=normalized_exterior_map hn hp hd hc hv
 have hs0:=zLtOne.trans hs
 have sub:sphere (0:Cc) s⊆{w:Cc | 1<‖w‖}:=fun w hw=>hs.trans_eq (show ‖w‖=s by simpa using hw).symm
 have hIm:φ '' sphere 0 s=S:=by
   ext z
   constructor
   · rintro ⟨w,hw,rfl⟩
     change ‖p.eval (φ w)‖=_
     rw [he w (sub hw),normPow,show ‖w‖=s by simpa using hw]
   · intro hz
     obtain ⟨w,hw,rfl⟩:=hb.surjOn ((one_lt_pow₀ hs hn.ne').trans_eq (show ‖ev z p‖=s^n from hz).symm)
     change ‖p.eval (φ w)‖=s^n at hz
     rw [he w hw,normPow] at hz
     exact ⟨w,by simpa using (pow_left_inj₀ (nNN _) hs0.le hn.ne').mp hz,rfl⟩
 have hct:=hφ.continuousOn.mono sub
 refine ⟨hIm ▸ (isCompact_sphere (0:Cc) s).image_of_continuousOn hct,
   hIm ▸ (isConnected_sphere (by simp:1<Module.rank R Cc) 0 hs0.le).image _ hct,?_⟩
 rw [show lenμ S=_ from exterior_level_perimeter hn hφ hb he hs]
 have hc':Continuous (fun θ=>s*‖deriv φ (circleMap 0 s θ)‖):=by
   apply contIffCon.mpr
   intro θ
   exact contAtC.mul (((hφ _ (by simpa [cirMapZero,absPos hs0] using hs)).deriv.continuousAt.comp
     (hasDCir (0:Cc) s θ).continuousAt).norm)
 have hi:=(hc'.continuousOn.integrableOn_compact (μ:=volμ) (isCompact_Icc (a:=(0:R)) (b:=2*piR))).mono_set Ioc_subset_Icc_self
 rw [←oRIntEqLintOR hi (aeAll _ (fun _=>mulNN hs0.le (nNN _)))]
 exact realFin
theorem derivative_integral_tube_bound {n:ℕ} (hn:3≤n) {p:CP} (hp:p.Monic)
   (hd:(degP p)=n) (hc:p.coeff (n-1)=0)
   (hv:∀z,dval p z=0→ ‖ev z p‖≤1):
   let r:=1+(n:R)⁻¹
   let S:={z:Cc | ‖ev z p‖=(r^2)^n}
   let P:=lenμ.real S
   let d:=4096*(mass p+1)/n
   (∫ z in (sublevel p 2),‖dval p z‖)≤
     rSqrt (piR*n*2^2)*rSqrt (9*piR*d*(P+d))+
       72*piR*(8*rExp 2)*(P+d):=by
 intro r S P d
 let E:=(sublevel p 2)
 let M:=mass p
 have hM:0≤M:=sumNN (fun x hx=>by
   obtain ⟨_,_,rfl⟩:=mMem.mp hx
   exact nNN _)
 have hnR:(3:R)≤n:=by exact_mod_cast hn
 have hn0:0<n:=by omega
 have hn':0<(n:R):=by positivity
 have hr:1<r:=lt_add_of_pos_right _ (inv_pos.mpr hn')
 have hr2:1<r^2:=one_lt_pow₀ hr (by decide)
 have hr':r≤4/3:=by
   dsimp [r]; have:=inv_anti₀ (by norm_num:(0:R)<3) hnR; linarith
 have hsm:r^2≤2:=by nlinarith [sqNN (r-1),mulNN (subNN.mpr hr') (show 0≤ r+4/3 by linarith)]
 have hpow:(2:R)≤ r^n:=by
   simpa [r,hn'.ne',one_add_one_eq_two] using one_add_mul_le_pow
     (show -2≤(n:R)⁻¹ by linarith [invNN.mpr hn'.le]) n
 have hlev:(2:R)≤(r^2)^n:=hpow.trans (powLeL (by linarith) (by nlinarith [sqNN (r-1)]) _)
 have hU:(r^2)^n≤ rExp 2:=by
   have hh:=addOneExp ((n:R)⁻¹)
   have HH:=powLeL (a:=r) (by linarith) (show r≤ rExp ((n:R)⁻¹) by simpa [r,add_comm] using hh) (2*n)
   rw [←expNatMul,show ((2*n:ℕ):R)*(n:R)⁻¹=2 by push_cast; field_simp] at HH
   rwa [←pow_mul]
 obtain ⟨hK,hconn,hfin⟩:=regular_level_connected hn0 hp hd hc hv hr2
 obtain ⟨y,hy⟩:=hconn.nonempty
 have hpla:=two_power_sublevel_contained hn0 hp hd hc hv
 have hy3:‖y‖≤3:=by
   have H:=hpla ((show ‖p.eval y‖=(r^2)^n from hy).le.trans (powLeL (sqNN _) hsm _))
   simpa using H
 have core (z) (hz:z∈E):‖z‖≤3:=by
   have h2n:(2:R)≤2^n:=by simpa using powLePowR₀ (by norm_num:(1:R)≤2) hn0
   simpa using hpla ((show ‖ev z p‖<2 from hz).le.trans h2n)
 have hd':0<d:=by change 0<4096*(M+1)/n; positivity
 have hdn:d*n=4096*(M+1):=divMulCan₀ _ hn'.ne'
 obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (6/d) (by norm_num:(1:R)<2)
 have h6:6<(2:R)^N*d:=(div_lt_iff₀ hd').mp hN
 have near z (hz:z∈E):dist z y≤6:=by rw [disEqNorm]; linarith [normSubLe z y,core z hz]
 have hcov:E⊆thickening ((2:R)^N*d) S:=fun z hz=>memThiIff.mpr ⟨y,hy,(near z hz).trans_lt h6⟩
 have hdec j z (hz:z∈E) (hout:z∉ thickening ((2:R)^j*d) S):
     ‖dval p z‖≤8*rExp 2/d*(1/8)^j:=by
   let t:=(2:R)^j*d
   have ht:0<t:=by dsimp [t]; positivity
   have ht6:t≤6:=(le_of_not_gt (fun h=>hout (memThiIff.mpr ⟨y,hy,h⟩))).trans (near z hz)
   have hbal:∀w∈ball z t,‖p.eval w‖≤ rExp 2:=by
     intro w hw
     apply le_trans _ hU
     by_contra! h
     have hzB:z∈ball z t:=mem_ball_self ht
     obtain ⟨v,hv',hv''⟩:=(convex_ball z t).isPreconnected.intermediate_value hzB hw
       p.continuous.norm.continuousOn (show (r^2)^n∈Icc ‖ev z p‖ ‖p.eval w‖ from ⟨(show ‖ev z p‖<2 from hz).le.trans hlev,h.le⟩)
     exact hout (memThiIff.mpr ⟨v,hv'',by simpa only [dist_comm z v] using (show dist v z<t from hv')⟩)
   have B:=improved_cauchy_bound p z (d:=t/4) (by positivity) (M:=rExp 2)
     (by simpa [show 4*(t/4)=t by ring] using hbal)
   have hdeg:((dP p).natDegree:R)=n-1:=by rw [degDer,hd,castSub (by omega),castOne]
   have hp2:1≤(2:R)^j:=one_le_pow₀ (by norm_num)
   have htde:0<‖z‖+4*(t/4):=by positivity
   have hneg:(32*M-(n-1)*(t/4))/(‖z‖+4*(t/4))≤-3*(2:R)^j:=by
     rw [divLeI htde]
     have hnt:(n:R)*t=(2:R)^j*(4096*(M+1)):=by dsimp [t]; rw [←hdn]; ring
     nlinarith only [hM,hnt,ht6,core z hz,hp2,mlL (core z hz) (zeroLeOne.trans hp2),
      mlL ht6 (zeroLeOne.trans hp2),mlL hp2 hM]
   have hj:(j:R)≤(2:R)^j:=by
     have H:=one_add_mul_le_pow (show (-2:R)≤1 by norm_num) j
     norm_num at H; linarith
   have hExp:rExp (-3*(2:R)^j)≤(1/8:R)^j:=by
     calc
       _≤ rExp ((j:R)*(-3)):=expLe.mpr (by linarith)
       _=(rExp (-3))^j:=expNatMul _ _
       _≤_:=by
         apply powLeL (expPos _).le
         rw [Real.exp_neg,←one_div,divLeDivIff₀ (expPos _) (by norm_num:(0:R)<8)]
         have he:=powLeL (by norm_num:(0:R)≤2)
           (show (2:R)≤ rExp 1 by linarith [addOneExp 1]) 3
         rw [←expNatMul] at he; norm_num at he ⊢; linarith
   have hfac:2*rExp 2/(t/4)≤8*rExp 2/d:=by
     rw [divLeDivIff₀ (by positivity) hd']
     nlinarith only [mlR (LeMulOneLeL hd'.le hp2) (expPos 2).le]
   rw [hdeg] at B
   exact B.trans ((mulLeMul ((expLe.mpr hneg).trans hExp) hfac (by positivity) (by positivity)).trans_eq (mulComm ..))
 have hcom:isCom {z:Cc | ‖ev z p‖≤2}:=by
   simpa [preimage] using (p.isProperMap_eval (natDPosIffDegPos.mp (hd.symm ▸ hn0))).isCompact_preimage (isCompact_closedBall (0:Cc) 2)
 have sub:E⊆{z:Cc | ‖ev z p‖≤2}:=fun z hz=>(show ‖ev z p‖<2 from hz).le
 have hi:=((dP p).continuous.norm.continuousOn.integrableOn_compact (μ:=volμ) hcom).mono_set sub
 have H:=integrate_tube_shells hK hconn.isPreconnected hfin (isOpeLt p.continuous.norm contCst).measurableSet
   hi hd' (by positivity:0≤8*rExp 2) hcov hdec
 apply H.trans (add_le_add_left _ _)
 have A:=Erdos114Lemma4.sublevel_first_derivative_bound hn0 hp hd (r:=2) (by norm_num)
   (E:=E∩thickening d S) interL ((μMono (interL.trans sub)).trans_lt hcom.measure_lt_top).ne
 apply A.trans
 apply mlL (sqrLeSqr _) (by positivity)
 exact (volRMono interR hK.isBounded.thickening.measure_lt_top.ne).trans
   (connected_tube_area hK hconn.isPreconnected hfin hd')
theorem sublinear_first_error:∃C:R,0≤C∧
   ∀{n:ℕ},3≤n→ ∀p:CP,p.Monic→ (degP p)=n→ p.coeff (n-1)=0→
   (∀z,dval p z=0→ ‖ev z p‖≤1)→
   let E:=(sublevel p 2)
   let K:=3+2*n-(∫ z in E,‖(dP (dP p)).eval z/dval p z‖)/piR
   let T:=rSqrt (1+K)
   (∫ z in E,‖dval p z‖)≤C*T*rSqrt T:=by
 obtain ⟨l,hl,hgap⟩:=critical_mass_main_gap
 let A:=4096*(l⁻¹+1)
 let B:=8*piR+3*A
 have hA:0≤A:=by dsimp [A]; positivity
 have hB:0≤B:=by dsimp [B]; positivity
 let C:=6*piR*rSqrt (A*B)+72*piR*(8*rExp 2)*B
 refine ⟨C,by dsimp [C]; positivity,?_⟩
 intro n hn p hp hd hc hv E K T
 have hn0:0<n:=by omega
 have hnR:(3:R)≤n:=by exact_mod_cast hn
 have hn':0<(n:R):=by positivity
 let m:=(∫ z in E,‖(dP (dP p)).eval z/dval p z‖)/piR
 have hm:0≤ m:=divNN (intNN fun _=>nNN _) piPos.le
 have hm':m≤2*n:=(divLeI piPos).mpr (by linarith [initial_main_term hn0 hp hd hc hv])
 have hK:3≤K:=by change 3≤3+2*n-m; linarith
 have hKn:K≤3*n:=by change 3+2*n-m≤3*n; linarith
 have hT:1≤T:=by apply oneLeSqr.mpr; linarith
 have hT2:T^2=1+K:=sqrtSq (by linarith)
 let r:=1+(n:R)⁻¹
 let S:={z:Cc | ‖ev z p‖=(r^2)^n}
 let P:=lenμ.real S
 let d:=4096*(mass p+1)/n
 have Mnn:0≤ mass p:=massNonneg p
 have hd0:0≤d:=by dsimp [d]; positivity
 have hgap':l*mass p≤2*n-m:=hgap hn p hp hd hc hv
 have hM:mass p≤K/l:=(leDivI hl).mpr (by change _≤3+2*n-m; linarith)
 have hnd:(n:R)*d≤A*K:=by
   dsimp only [d,A]
   rw [mulComm (n:R) _,divMulCan₀ _ hn'.ne']
   nlinarith only [hK,show mass p≤K*l⁻¹ by simpa only [divEqMulInv] using hM]
 have hd3:d≤3*A:=(le_of_mul_le_mul_left (a:=(n:R)) (by
   nlinarith only [hnd,mlL hKn hA]) hn')
 have hP:=(geometry_from_main_gap hn0 hp hd hc hv).2.2
 change P≤2*piR*r^2*T at hP
 have hr:r≤2:=by
   dsimp [r]; linarith [inv_anti₀ zLtOne (show (1:R)≤n by linarith)]
 have hr0:0≤ r:=by dsimp [r]; positivity
 have hr2:r^2≤4:=by nlinarith [mulNN (subNN.mpr hr) (addNN hr0 (by norm_num:(0:R)≤2))]
 have hPD:P+d≤B*T:=by
   dsimp only [B]
   nlinarith only [hP,hd3,mlR hr2 (mulNN piPos.le (zeroLeOne.trans hT)),
    mlL hT hA]
 have hpd0:0≤P+d:=addNN volRNN hd0
 have near:rSqrt (piR*n*2^2)*rSqrt (9*piR*d*(P+d))≤
     (6*piR*rSqrt (A*B))*T*rSqrt T:=by
   rw [←Real.sqrt_mul (by positivity)]
   apply (Real.sqrt_le_iff).mpr
   refine ⟨by positivity,?_⟩
   have hAB:(n:R)*d*(P+d)≤A*(T^2)*(B*T):=by
     apply mulLeMul _ hPD hpd0 (by positivity)
     exact hnd.trans (mlL (by linarith only [hT2]:K≤T^2) hA)
   have hS:=sqrtSq (mulNN hA hB)
   have hS':=sqrtSq (zeroLeOne.trans hT)
   simp only [mul_pow,hS,hS']
   nlinarith only [mlL hAB (sqNN (6*piR))]
 have far:=mlL hPD (by positivity:0≤72*piR*(8*rExp 2))
 have hrt:1≤ rSqrt T:=oneLeSqr.mpr hT
 have far':=mlL hrt (by positivity:0≤72*piR*(8*rExp 2)*B*T)
 have H:=derivative_integral_tube_bound hn hp hd hc hv
 change (∫ z in E,_)≤ rSqrt (piR*n*2^2)*rSqrt (9*piR*d*(P+d))+72*piR*(8*rExp 2)*(P+d) at H
 dsimp only [C]
 nlinarith only [H,near,far,far']
theorem regional_variable_threshold:∃C:R,0≤C∧
   ∀{n:ℕ},3≤n→ ∀p:CP,p.Monic→ (degP p)=n→
   ∀(S:Set Cc) (P:R),MeasSet S→ HasSpatialMasks S P→ 0≤P→
   ∀l:Cc→ R,conDif R 1 l→ (∀z,0<l z)→
   let E:=S∩(sublevel p 2)
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let lo:={z | ‖ψ z‖≤l z}
   let hi:={z | l z/2≤‖ψ z‖}
   lenμ (levelSet p∩S)≤eReal
     ((∫ z in E,‖ψ z‖)/piR+C*((∫ z in E,‖dval p z‖)+
       (∫ z in E∩lo,‖ψ z‖)+(∫ z in E∩hi,‖deriv ψ z/ψ z‖)+(∫ z in E,gradSize l z/l z)+P)):=by
 obtain ⟨K,hK,W⟩:=globalRadialWeight
 obtain ⟨B,hB,H⟩:=regional_stokes_from_masks
 let C:=5+K+B*K+B
 refine ⟨C,by dsimp [C]; positivity,?_⟩
 intro n hn p hp hd S P hSm hmask hP l hl hpos E ψ lo hi
 let U₂:=(sublevel p 2)
 have hn0:0<n:=by omega
 have hpde:=natDPosIffDegPos.mp (hd.symm ▸ hn0)
 have hD:(dP p)≠0:=by
   intro h; have H:=degDer (p:=p); rw [h,degZero,hd] at H; omega
 have hDD:(dP (dP p))≠0:=by
   intro h; have H:=degDer (p:=(dP p)); rw [h,degZero,degDer,hd] at H; omega
 obtain ⟨w,hw,hk,h01,hone,hsupp,hφ,hgrad⟩:=W p hpde
 have HB:=H (show 1≤n by omega) p hp hd hD hDD S P hSm hmask l w hl hpos hw hk h01
   (fun z hz=>hone z hz.1)
 apply HB.trans
 apply ofLe
 let φ:=fun z=>dval p z/ev z p
 let j:=fun z=>‖deriv ψ z/ψ z‖
 let v:=fun z=>gradSize l z/l z
 let f:=fun z=>‖dval p z‖
 let V:=gradSize w
 let F:=fun z=>w z*(‖ψ z‖/piR+lo.indicator (fun t=>‖ψ t‖) z+hi.indicator (fun t=>‖φ t‖+j t) z)
 let G:=fun z=>V z+w z*hi.indicator (fun t=>j t+v t) z
 let Q:=fun z=>V z+w z*‖φ z‖
 let U:=fun z=>‖ψ z‖/piR+C*(f z+lo.indicator (fun t=>‖ψ t‖) z+hi.indicator j z+v z)
 have vn z:0≤v z:=divNN (addNN (abs_nonneg _) (abs_nonneg _)) (hpos z).le
 have Vn z:0≤V z:=addNN (abs_nonneg _) (abs_nonneg _)
 have jn z:0≤j z:=nNN _
 have pos z:0≤F z+B*G z+Q z:=by
   have Fi:=addNN (addNN (divNN (nNN (ψ z)) piPos.le)
     (indNN (fun t (_:t∈lo)=>nNN (ψ t)) z))
     (indNN (fun t (_:t∈hi)=>addNN (nNN (φ t)) (jn t)) z)
   have Gi:=addNN (Vn z) (mulNN (h01 z).1 (indNN (fun t (_:t∈hi)=>addNN (jn t) (vn t)) z))
   exact addNN (addNN (mulNN (h01 z).1 Fi) (mulNN hB Gi))
     (addNN (Vn z) (mulNN (h01 z).1 (nNN _)))
 have bd z (hzS:z∈S):F z+B*G z+Q z≤E.indicator U z:=by
   by_cases hz:z∈E
   · rw [indMem hz]
     have hwm:=mulLeLeOneL (divNN (nNN (ψ z)) piPos.le) (h01 z).2
     have hwψ:=mulLeLeOneL (nNN (ψ z)) (h01 z).2
     have hwj:=mulLeLeOneL (jn z) (h01 z).2
     have hwv:=mulLeLeOneL (vn z) (h01 z).2
     have hφz:w z*‖φ z‖≤2*f z:=hφ z
     have hVz:V z≤K*f z:=hgrad z
     have fn:0≤f z:=nNN _
     have c1:1≤C:=by dsimp [C]; linarith [mulNN hB hK]
     have cb:B+1≤C:=by dsimp [C]; nlinarith only [hK,mulNN hB hK]
     have cf:4+K+B*K≤C:=by dsimp [C]; linarith
     have H₀:0≤lo.indicator (fun t=>‖ψ t‖) z:=indNN (fun _ _=>nNN _) _
     have H₁:0≤hi.indicator j z:=indNN (fun t _=>jn t) _
     have Hf:=mlR cf fn
     have Hl:=mlR c1 H₀
     have Hj:=mlR cb H₁
     have Hv:=mlR (by linarith:B≤C) (vn z)
     by_cases hL:z∈lo <;> by_cases hH:z∈hi <;>
       simp only [F,G,Q,U,indicator_apply,hL,hH,if_true,if_false,not_false_eq_true,mul_add,mul_zero,add_zero] at * <;>
       nlinarith only [hwm,hwψ,hwj,hφz,hVz,mlL hVz hB,
        mlL hwj hB,mlL hwv hB,Hf,Hl,Hj,Hv,mulNN hB (vn z),fn,jn z,hwv,vn z]
   · have hh:z∉ tsupport w:=fun h=>hz ⟨hzS,hsupp z h⟩
     simp [F,G,Q,U,V,gradSize,image_eq_zero_of_notMem_tsupport hh,fderNotTsu R hh,indOut hz]
 have hEm:MeasSet E:=hSm.inter (isOpeLt p.continuous.norm contCst).measurableSet
 have hψm:Measurable ψ:=(dP (dP p)).continuous.measurable.div (dP p).continuous.measurable
 have hlo:=msLe hψm.norm hl.continuous.measurable
 have hhi:=msLe (hl.continuous.div_const 2).measurable hψm.norm
 have hcom:isCom {z:Cc | ‖ev z p‖≤2}:=by
   simpa [preimage] using (p.isProperMap_eval hpde).isCompact_preimage (isCompact_closedBall (0:Cc) 2)
 have sub:E⊆{z:Cc | ‖ev z p‖≤2}:=fun z hz=>(show ‖ev z p‖<2 from hz.2).le
 obtain ⟨r,hr,hsub⟩:=hcom.isBounded.subset_ball_lt 0 (0:Cc)
 have hvol:=μMono (μ:=volμ) (sub.trans hsub)
 have Ji:IgOn j E:=(rational_log_derivative_area (dP (dP p)) (dP p) hr.le hvol).1
 have Pi:IgOn (fun z=>‖ψ z‖) E:=(log_derivative_area_bound (dP p) hr.le hvol).1
 have fi:IgOn f E:=((dP p).continuous.norm.continuousOn.integrableOn_compact hcom).mono_set sub
 have vc:Continuous v:=(((hl.continuous_fderiv OneNeZero).clm_apply contCst).abs.add
   ((hl.continuous_fderiv OneNeZero).clm_apply contCst).abs).div hl.continuous (fun z=>(hpos z).ne')
 have vi:IgOn v E:=(vc.continuousOn.integrableOn_compact hcom).mono_set sub
 have II:=((fi.fun_add (Pi.indicator hlo)).fun_add (Ji.indicator hhi)).fun_add vi
 have ui:IgOn U E:=(Pi.div_const _).add (II.const_mul _)
 have est:=intMonoNN (μ:=volμ.restrict S) (aeAll _ pos)
   (ui.integrable_indicator hEm).integrableOn ((ae_restrict_mem hSm).mono bd)
 rw [setIntInd hEm,inter_eq_right.mpr (show E⊆S from interL)] at est
 apply (addLeAdd est (mlR (show B+1≤C by
   dsimp [C]; nlinarith only [hK,mulNN hB hK]) hP)).trans_eq
 dsimp only [U]
 rw [intAdd (Pi.div_const _) (II.const_mul _),integral_div,intCMul,
   intAdd ((fi.fun_add (Pi.indicator hlo)).fun_add (Ji.indicator hhi)) vi,
   intAdd (fi.fun_add (Pi.indicator hlo)) (Ji.indicator hhi),intAdd fi (Pi.indicator hlo),
   setIntInd hlo,setIntInd hhi]
 ring
theorem global_variable_threshold:∃C:R,0≤C∧
   ∀{n:ℕ},3≤n→ ∀p:CP,p.Monic→ (degP p)=n→
   ∀l:Cc→ R,conDif R 1 l→ (∀z,0<l z)→
   let E:=(sublevel p 2)
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let lo:={z | ‖ψ z‖≤l z}
   let hi:={z | l z/2≤‖ψ z‖}
   levelLen p≤eReal
     ((∫ z in E,‖ψ z‖)/piR+C*((∫ z in E,‖dval p z‖)+
       (∫ z in E∩lo,‖ψ z‖)+(∫ z in E∩hi,‖deriv ψ z/ψ z‖)+(∫ z in E,gradSize l z/l z))):=by
 obtain ⟨C,hC,H⟩:=regional_variable_threshold
 refine ⟨C,hC,?_⟩
 intro n hn p hp hd l hl hpos
 have dz:gradSize (fun _=>(1:R))=fun _=>0:=by ext; simp [gradSize]
 have hm:HasSpatialMasks (Set.univ:Set Cc) 0:=
   ⟨fun _ _=>1,fun _=>0,tendCstNhds,fun _=>⟨conDifC,fun _=>by simp,
     fun _ _=>rfl,by rw [dz]; simp,by rw [dz]; simp⟩,fun _=>by simp⟩
 simpa only [levelLen,inter_univ,univ_inter,add_zero] using H hn p hp hd Set.univ 0 MeasSet.univ hm le_rfl l hl hpos
private theorem smoothRadialThreshold {δ t:Rr} (hδ:0<δ) (ht:0<t):
 ∃l:Cc→ Rr,conDif Rr 1 l∧(∀z,0<l z)∧(∀z,l z*‖z‖≤t)∧
 (∀z,δ≤‖z‖→ t≤2*l z*‖z‖)∧
 ∀z,z≠0→ gradSize l z/l z≤2*‖z‖⁻¹:=by
 let q (z:Cc):=‖z‖^2+δ^2
 let r z:=rSqrt (q z)
 let l z:=t/r z
 have hq z:0<q z:=add_pos_of_nonneg_of_pos (sqNN _) (sqPosPos hδ)
 have hr z:0<r z:=sqrPos.mpr (hq z)
 have hs z:(r z)^2=‖z‖^2+δ^2:=sqrtSq (hq z).le
 have hqc:conDif Rr 1 q:=((contDiff_id (E:=Cc) (𝕜:=Rr)).norm_sq Rr).add conDifC
 refine ⟨l,conDifC.div (hqc.sqrt (fun z=>(hq z).ne')) (fun z=>(hr z).ne'),
   fun z=>div_pos ht (hr z),?_,?_,?_⟩
 · intro z
   have h:‖z‖≤ r z:=by nlinarith [hs z,hr z,nNN z,sqNN δ]
   calc
     l z*‖z‖≤l z*r z:=mlL h (divNN ht.le (hr z).le)
     _=_:=divMulCan₀ _ (hr z).ne'
 · intro z hz
   have h:r z≤2*‖z‖:=by nlinarith [hs z,hr z,sq_le_sq' (by linarith:-‖z‖≤δ) hz,nNN z]
   calc
     t=l z*r z:=(divMulCan₀ _ (hr z).ne').symm
     _≤l z*(2*‖z‖):=mlL h (divNN ht.le (hr z).le)
     _=_:=by ring
 · intro z hz
   have hnm:=normPosIff.mpr hz
   have bound v (hv:‖v‖=1):|fderiv Rr l z v|≤l z*‖z‖⁻¹:=by
     have Q:=((hasFDerivAt_id z).norm_sq.add_const (δ^2))
     have R:=(Real.hasDerivAt_sqrt (hq z).ne').comp_hasFDerivAt z Q
     have hd:hasDerAt (fun x:Rr=>t/x) (-t/(r z)^2) (r z):=by
       simpa [Pi.div_def,id_def] using (hasDerAtC (r z) t).div (hasDerivAt_id (r z)) (hr z).ne'
     have he:=(hd.comp_hasFDerivAt z R).fderiv
     rw [show fderiv Rr l z=_ from he]
     change |(-t/(r z)^2)*((1/(2*r z))*(2 • inner Rr z v))|≤_
     rw [two_nsmul,←two_mul,abs_mul,abs_div,abs_neg,absPos ht,absNN (sqNN _),
      abs_mul,absPos (by positivity:0<1/(2*r z)),abs_mul,absPos (by norm_num:(0:Rr)<2)]
     have hh:=abs_real_inner_le_norm z v
     rw [hv,mul_one] at hh
     dsimp only [l]
     have hlt:|inner Rr z v| *‖z‖≤(r z)^2:=by
       nlinarith only [hs z,sqNN δ,mlR hh hnm.le]
     calc
       _=(t*|inner Rr z v|)/(r z)^3:=by field_simp
       _≤t/r z*‖z‖⁻¹:=by
         rw [←divEqMulInv,div_div,divLeDivIff₀ (by positivity) (by positivity)]
         nlinarith only [mlL hlt (mulNN ht.le (hr z).le)]
   apply (divLeI (div_pos ht (hr z))).mpr
   unfold gradSize
   linarith only [bound 1 (by simp),bound I norm_I]
private theorem dyadicCostSmall {u:Rr} (hu:0<u):
 ∀ᶠ n:ℕ in atTop,(9*piR+(2*((Nat.log 2 n:Rr)+1))*(4*piR))/(u*n/4)≤u:=by
 have hlog:=(Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 OneNeZero).comp
   (tendNatAtTAtT (R:=Rr))
 have hlog':Tendsto (fun n:ℕ=>Real.logb 2 n/(n:Rr)) atTop (𝓝 0):=by simpa [compDef] using hlog
 have hinv:Tendsto (fun n:ℕ=>(n:Rr)⁻¹) atTop (𝓝 0):=
   tendsto_inv_atTop_zero.comp tendNatAtTAtT
 have H:=(hinv.const_mul (17*piR)).add (hlog'.const_mul (8*piR))
 simp only [mul_zero,add_zero] at H
 filter_upwards [H.eventually_lt_const (show 0<u^2/4 by positivity),evenGeAtT 1] with n hn h1
 have hn0:0<(n:Rr):=by exact_mod_cast h1
 have hnat:=Real.natLog_le_logb n 2
 change 17*piR*(n:Rr)⁻¹+8*piR*(Real.logb 2 n/n)<_ at hn
 norm_num at hnat
 field_simp at hn
 rw [divLeI (by positivity)]
 nlinarith only [hn,mlL hnat piPos.le]
theorem length_with_radial_errors:∃C:R,0≤C∧∀{u:R},0<u→ u≤1/8→
   ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→ (degP p)=n→ p.coeff (n-1)=0→
   (∀z,dval p z=0→ ‖ev z p‖≤1)→
   let E:=(sublevel p 2)
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   levelLen p≤eReal ((∫ z in E,‖ψ z‖)/piR+
     C*((∫ z in E,‖dval p z‖)+(128*piR+1)*u*mass p+20*piR+24*piR/u)):=by
 obtain ⟨C,hC,H⟩:=global_variable_threshold
 refine ⟨C,hC,?_⟩
 intro u hu hu1
 filter_upwards [evenGeAtT 3,dyadicCostSmall hu] with n hn hsmall
 intro p hp hd hc hv E ψ
 have hn0:0<n:=by omega
 have hnr:0<(n:R):=by exact_mod_cast hn0
 let δ:=(n:R)⁻¹
 let t:=u*n
 have ht:0<t:=mul_pos hu hnr
 obtain ⟨l,hl,hpos,lupper,llower,lgrad⟩:=smoothRadialThreshold (inv_pos.mpr hnr) ht
 let lo:={z:Cc | ‖ψ z‖≤l z}
 let hi:={z:Cc | l z/2≤‖ψ z‖}
 have hm:MeasSet E:=(isOpeLt p.continuous.norm contCst).measurableSet
 have ψm:Measurable ψ:=(dP (dP p)).continuous.measurable.div (dP p).continuous.measurable
 have lm:MeasSet lo:=msLe ψm.norm hl.continuous.measurable
 have im:MeasSet hi:=msLe (hl.continuous.div_const _).measurable ψm.norm
 have hd':((dP p).natDegree:R)=n-1:=by rw [degDer,hd,castSub (by omega),castOne]
 have n3:(3:R)≤n:=by exact_mod_cast hn
 have x₂:=radial_low_phase_error (dP p) (u:=2*u) (by positivity) (by linarith) (hm.inter lm)
   (fun z hz=>(mlR hz.2 (nNN _)).trans ((lupper z).trans (by
     dsimp only [t]; rw [hd']; nlinarith [mulNN (show (0:R)≤n-2 by linarith) hu.le])))
 change (∫ z in E∩lo,‖ψ z‖)≤64*piR*(2*u)*mass p at x₂
 have hvol:volμ E≤volμ (ball (0:Cc) 3):=by
   have hs:E⊆disk (0:Cc) 3:=fun z hz=>two_sublevel_contained hn0 hp hd hc hv (show ‖ev z p‖≤2 from (show ‖ev z p‖<2 from hz).le)
   simpa using μMono (μ:=volμ) hs
 have x₄:(∫ z in E,gradSize l z/l z)≤12*piR:=by
   have hi:=riesz_potential_bound 0 (by norm_num:(0:R)≤3) hvol
   simp only [sub_zero] at hi
   have nz:∀ᵐ z:Cc,z≠0:=complMemAeIff.mpr (measure_singleton _)
   have h:=intMonoNN (μ:=volμ.restrict E)
     (aeAll _ (fun z=>divNN (show 0≤ gradSize l z from addNN (abs_nonneg _) (abs_nonneg _)) (hpos z).le))
     (hi.1.const_mul (2:R)) (aeRestAe (nz.mono (fun z hz=>lgrad z hz)))
   rw [intCMul] at h
   linarith only [h,hi.2]
 let j:=Nat.log 2 n+1
 let k:=j*2
 let T:=E∩hi
 let D:=ball (0:Cc) δ
 let f:=fun z=>‖deriv ψ z/ψ z‖
 have hf:IgOn f T:=(rational_log_derivative_area (dP (dP p)) (dP p)
   (by norm_num:(0:R)≤3) ((μMono interL).trans hvol)).1
 have hD:=rational_log_derivative_area (dP (dP p)) (dP p) (invNN.mpr hnr.le)
   (E:=D) le_rfl
 have hnea:=(setIMonSet hD.1 (aeAll _ (fun z=>nNN _))
   (show T∩D⊆D from interR).eventuallyLE).trans hD.2
 have hdeg:((dP p).natDegree:R)≤n:=by linarith
 have hdeg':((dP (dP p)).natDegree:R)≤n:=by exact_mod_cast (by rw [degDer,degDer,hd]; omega:(dP (dP p)).natDegree≤n)
 have near:(∫ z in T∩D,f z)≤4*piR:=by
   apply hnea.trans
   calc
     _≤((n:R)+n)*(2*piR*(n:R)⁻¹):=by gcongr
     _=_:=by field_simp; ring
 have hfar:volμ (T \ D)≤volμ (ball (0:Cc) 3):=
   (μMono (sdiff_subset.trans interL)).trans hvol
 have far:=radial_third_error (dP p) ((hm.inter im).diff msBall) (by norm_num:(0:R)≤3)
   hfar (show 0<t/4 by positivity) k (s:=1) (by norm_num) (fun z hz=>by
     have hδ:δ≤‖z‖:=by simpa [D] using hz.2
     have hg:=llower z hδ
     have hhi:l z/2≤‖ψ z‖:=hz.1.2
     nlinarith only [hg,mlR hhi (nNN z)])
 have hj:(n:R)≤2^j:=by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
 have hk:(n:R)^2≤2^k:=by rw [show (2:R)^k=(2^j)^2 from pow_mul ..]; exact powLeL hnr.le hj 2
 have rawn:(dP p).natDegree*(((dP (dP p)).natDegree+(dP p).natDegree:R)*(2*piR*(2^k)⁻¹))≤4*piR:=by
   calc
     _≤(n:R)*((n+n)*(2*piR*(2^k)⁻¹)):=by gcongr
     _=(n:R)^2/(2^k)*(4*piR):=by ring
     _≤_:=mulLeLeOneL (by positivity) ((divLeOne (by positivity)).mpr hk)
 have rawf:((dP p).natDegree:R)*((2*piR*3)/(t/4))≤24*piR/u:=by
   calc
     _≤(n:R)*((2*piR*3)/(t/4)):=by gcongr
     _=_:=by dsimp [t]; field_simp; ring
 have har:volμ.real (T \ D)≤9*piR:=by
   have h:=toRLe μBallLtTop.ne hfar
   norm_num [ballVol,tRMul,tRPow] at h
   exact h
 have small:(volμ.real (T \ D)+k*(4*piR))/(t/4)≤u:=by
   apply le_trans _ hsmall
   apply divLeDivNNR _ (by positivity)
   dsimp [k,j]; push_cast; linarith
 have hnM:0≤ mass p:=massNonneg p
 simp only [one_pow,div_one,one_div] at far
 change (∫ z in T \ D,f z)≤_+mass p*_ at far
 have hspl:=integral_inter_add_sdiff (t:=D) msBall hf
 have x₃:(∫ z in E∩hi,f z)≤8*piR+24*piR/u+u*mass p:=by
   change (∫ z in T,f z)≤_
   nlinarith only [far,rawn,rawf,mlL small hnM,hspl,near]
 apply (H hn p hp hd l hl hpos).trans (ofLe (add_le_add_right (mlL _ hC) _))
 change (∫ z in E,‖dval p z‖)+(∫ z in E∩lo,‖ψ z‖)+(∫ z in E∩hi,f z)+(∫ z in E,gradSize l z/l z)≤_
 linarith only [x₂,x₃,x₄]
theorem uniform_main_gap_and_mass:∃D:R,0≤D∧∀ᶠ n:ℕ in atTop,
   ∀p:CP,p.Monic→ (degP p)=n→ p.coeff (n-1)=0→
   (∀z,dval p z=0→ ‖ev z p‖≤1)→
   levelLen (X^n-1)≤levelLen p→
   let E:=(sublevel p 2)
   let m:=(∫ z in E,‖(dP (dP p)).eval z/dval p z‖)/piR
   2*n-m≤D∧mass p≤D:=by
 obtain ⟨l,hl,loss⟩:=critical_mass_main_gap
 obtain ⟨A,hA,first⟩:=sublinear_first_error
 obtain ⟨C,hC,est⟩:=length_with_radial_errors
 let a:=128*piR+1
 have ha:0<a:=by dsimp [a]; positivity
 let u:=min (1/8) (l/(2*(C+1)*a))
 have hu:0<u:=lt_min (by norm_num) (div_pos hl (by positivity))
 have huu:u≤1/8:=min_le_left _ _
 have hus:C*a*u≤l/2:=by
   have H:=(leDivI (by positivity:0<2*(C+1)*a)).mp (minLeR (1/8:R) (l/(2*(C+1)*a)))
   change u*(2*(C+1)*a)≤l at H
   nlinarith only [H,mulNN ha.le hu.le]
 let b:=20*piR+24*piR/u
 let V:=7+2*C*b+2*C*A
 have hb:0≤b:=by dsimp [b]; positivity
 have hV:0≤V:=by dsimp [V]; positivity
 let D:=max (V^4) (V^4/l)
 refine ⟨D,(powNN hV _).trans (LeMaxL _ _),?_⟩
 filter_upwards [evenGeAtT 3,est hu huu] with n hn H
 intro p hp hd hc hv hlen E m
 let x:=∫ z in E,‖dval p z‖
 let M:=mass p
 let K:=3+2*n-m
 let T:=rSqrt (1+K)
 let s:=rSqrt T
 have hM:0≤M:=sum_norm_nonneg _
 have hx:0≤x:=intNN fun _=>nNN _
 have hm:0≤ m:=divNN (intNN fun _=>nNN _) piPos.le
 have hgap:l*M≤2*n-m:=loss hn p hp hd hc hv
 have hK:3≤K:=by dsimp only [K]; linarith [mulNN hl.le hM]
 have hT:1≤T:=oneLeSqr.mpr (by linarith)
 have hs:1≤ s:=oneLeSqr.mpr hT
 have hs2:s^2=T:=sqrtSq (zeroLeOne.trans hT)
 have hs4:s^4=1+K:=by rw [show s^4=(s^2)^2 by ring,hs2,sqrtSq (by linarith:0≤1+K)]
 have hX:x≤A*T*s:=first hn p hp hd hc hv
 rw [←hs2] at hX
 have hlen':=hlen.trans (H p hp hd hc hv)
 change _≤eReal (m+C*(x+a*u*M+20*piR+24*piR/u)) at hlen'
 have hnn:0≤ m+C*(x+a*u*M+20*piR+24*piR/u):=by positivity
 have model:eReal (2*(n:R))≤levelLen (X^n-1):=by
   apply le_trans _ (μMono (μ:=lenμ) (interL (s:=levelSet (X^n-1)) (t:={z:Cc | ‖z‖∈Ioo 0 1})))
   simpa only [sub_zero,mul_one] using model_annulus_length_lower (n:=n) (by omega) (a:=0) (b:=1) le_rfl le_rfl
 have hlo:2*(n:R)≤ m+C*(x+a*u*M+20*piR+24*piR/u):=(ENNReal.ofReal_le_ofReal_iff hnn).mp (model.trans hlen')
 have hmai:s^4≤7+2*C*b+(2*C*A)*s^3:=by
   dsimp only [b]
   rw [hs4]
   dsimp only [K]
   nlinarith only [hlo,hgap,mlR hus hM,mlL hX hC]
 have hs3:1≤ s^3:=one_le_pow₀ hs
 have hsb:s≤V:=by
   apply (mul_le_mul_iff_left₀ (show 0<s^3 by positivity)).mp
   dsimp only [V]
   nlinarith only [hmai,mlL hs3 (by positivity:0≤7+2*C*b)]
 have hKd:2*n-m≤V^4:=by
   have hd:=powLeL (zeroLeOne.trans hs) hsb 4
   rw [hs4] at hd
   dsimp only [K] at hd
   linarith
 exact ⟨hKd.trans (LeMaxL ..),((leDivI hl).mpr (by linarith [hgap,hKd])).trans (LeMaxR ..)⟩
theorem uniform_normalized_size:∃B:R,0≤B∧∀ᶠ n:ℕ in atTop,
 ∀p:CP,p.Monic→ (degP p)=n→ p.coeff (n-1)=0→
 (ev 0 p).im=0→ (ev 0 p).re≤0→
 (∀z,dval p z=0→ z∈levelSet p)→
 levelLen (X^n-1)≤levelLen p→
 mass p+n*‖1+ev 0 p‖^(1/(n:R))≤B:=by
 obtain ⟨D,hD,H⟩:=uniform_main_gap_and_mass
 refine ⟨(1+4*rExp 1)*D,by positivity,?_⟩
 filter_upwards [H,evenGeAtT 2] with n hn h2
 intro p hp hd hc him hre hv hlen
 have hm:=(hn p hp hd hc (fun z hz=>(show ‖ev z p‖=1 from hv z hz).le) hlen).2
 obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
 have ho:=origin_size_le_mass (by omega:0<k) hp hd him hre hv
 push_cast
 linarith only [hm,ho,mlL hm (by positivity:0≤4*rExp 1)]
theorem radial_region_length:∃C:Rr,0≤C∧∀{n:ℕ},3≤n→
   ∀p:CP,p.Monic→ (degP p)=n→ ∀{u R P:Rr},0<u→ u≤1/8→ 0<R→
   ∀S:Set Cc,MeasSet S→ HasSpatialMasks S P→ 0≤P→
   let E:=S∩(sublevel p 2)
   E⊆disk (0:Cc) R→
   let ψ:=fun z=>(dP (dP p)).eval z/dval p z
   let k:=(Nat.log 2 n+1)*2
   lenμ (levelSet p∩S)≤eReal
     ((∫ z in E,‖ψ z‖)/piR+C*((∫ z in E,‖dval p z‖)+128*piR*u*mass p+
       12*piR*R+8*piR*R/u+mass p*((piR+k*(4*piR))/(u*n/4))+P)):=by
 obtain ⟨C,hC,H⟩:=regional_variable_threshold
 refine ⟨C,hC,?_⟩
 intro n hn p hp hd u R P hu hu1 hR S hS hmask hP E hE ψ
 dsimp only
 have hn0:0<n:=by omega
 have hnr:0<(n:Rr):=by exact_mod_cast hn0
 let δ:=R/n
 let t:=u*n
 have ht:0<t:=mul_pos hu hnr
 obtain ⟨l,hl,hpos,lupper,llower,lgrad⟩:=smoothRadialThreshold (div_pos hR hnr) ht
 let lo:={z:Cc | ‖ψ z‖≤l z}
 let hi:={z:Cc | l z/2≤‖ψ z‖}
 have hm:MeasSet E:=hS.inter (isOpeLt p.continuous.norm contCst).measurableSet
 have ψm:Measurable ψ:=(dP (dP p)).continuous.measurable.div (dP p).continuous.measurable
 have lm:MeasSet lo:=msLe ψm.norm hl.continuous.measurable
 have im:MeasSet hi:=msLe (hl.continuous.div_const _).measurable ψm.norm
 have hd':((dP p).natDegree:Rr)=n-1:=by rw [degDer,hd,castSub (by omega),castOne]
 have n3:(3:Rr)≤n:=by exact_mod_cast hn
 have x₂:=radial_low_phase_error (dP p) (u:=2*u) (by positivity) (by linarith) (hm.inter lm)
   (fun z hz=>(mlR hz.2 (nNN _)).trans ((lupper z).trans (by
     dsimp only [t]; rw [hd']; nlinarith [mulNN (show (0:Rr)≤n-2 by linarith) hu.le])))
 change (∫ z in E∩lo,‖ψ z‖)≤64*piR*(2*u)*mass p at x₂
 have hvol:volμ E≤volμ (ball (0:Cc) R):=by simpa using μMono (μ:=volμ) hE
 have x₄:(∫ z in E,gradSize l z/l z)≤4*piR*R:=by
   have hi:=riesz_potential_bound 0 hR.le hvol
   simp only [sub_zero] at hi
   have nz:∀ᵐ z:Cc,z≠0:=complMemAeIff.mpr (measure_singleton _)
   have h:=intMonoNN (μ:=volμ.restrict E)
     (aeAll _ (fun z=>divNN (show 0≤ gradSize l z from addNN (abs_nonneg _) (abs_nonneg _)) (hpos z).le))
     (hi.1.const_mul (2:Rr)) (aeRestAe (nz.mono (fun z hz=>lgrad z hz)))
   rw [intCMul] at h
   linarith only [h,hi.2]
 let j:=Nat.log 2 n+1
 let k:=j*2
 let T:=E∩hi
 let D:=ball (0:Cc) δ
 let f:=fun z=>‖deriv ψ z/ψ z‖
 have hf:IgOn f T:=(rational_log_derivative_area (dP (dP p)) (dP p)
   hR.le ((μMono interL).trans hvol)).1
 have hD:=rational_log_derivative_area (dP (dP p)) (dP p) (divNN hR.le hnr.le)
   (E:=D) le_rfl
 have hnea:=(setIMonSet hD.1 (aeAll _ (fun z=>nNN _))
   (show T∩D⊆D from interR).eventuallyLE).trans hD.2
 have hdeg:((dP p).natDegree:Rr)≤n:=by linarith
 have hdeg':((dP (dP p)).natDegree:Rr)≤n:=by exact_mod_cast (by rw [degDer,degDer,hd]; omega:(dP (dP p)).natDegree≤n)
 have near:(∫ z in T∩D,f z)≤4*piR*R:=by
   apply hnea.trans
   calc
     _≤((n:Rr)+n)*(2*piR*(R/n)):=by gcongr
     _=_:=by field_simp; ring
 have hfar:volμ (T \ D)≤volμ (ball (0:Cc) R):=
   (μMono (sdiff_subset.trans interL)).trans hvol
 have far:=radial_third_error (dP p) ((hm.inter im).diff msBall) hR.le
   hfar (show 0<t/4 by positivity) k (s:=R) hR (fun z hz=>by
     have hδ:δ≤‖z‖:=by simpa [D] using hz.2
     have hg:=llower z hδ
     have hhi:l z/2≤‖ψ z‖:=hz.1.2
     nlinarith only [hg,mlR hhi (nNN z)])
 have hj:(n:Rr)≤2^j:=by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
 have hk:(n:Rr)^2≤2^k:=by rw [show (2:Rr)^k=(2^j)^2 from pow_mul ..]; exact powLeL hnr.le hj 2
 have rawn:(dP p).natDegree*(((dP (dP p)).natDegree+(dP p).natDegree:Rr)*(2*piR*(R/2^k)))≤4*piR*R:=by
   calc
     _≤(n:Rr)*((n+n)*(2*piR*(R/2^k))):=by gcongr
     _=(n:Rr)^2/(2^k)*(4*piR*R):=by ring
     _≤_:=mulLeLeOneL (by positivity) ((divLeOne (by positivity)).mpr hk)
 have rawf:((dP p).natDegree:Rr)*((2*piR*R)/(t/4))≤8*piR*R/u:=by
   calc
     _≤(n:Rr)*((2*piR*R)/(t/4)):=by gcongr
     _=_:=by dsimp [t]; field_simp; ring
 have har:volμ.real (T \ D)≤R^2*piR:=(toRLe μBallLtTop.ne hfar).trans_eq (complexBallReal _ hR.le)
 have small:(volμ.real (T \ D)/R^2+k*(4*piR))/(t/4)≤
     (piR+k*(4*piR))/(t/4):=by
   gcongr
   exact (divLeI (sqPosPos hR)).mpr (by linarith)
 have hnM:0≤ mass p:=massNonneg p
 change (∫ z in T \ D,f z)≤_+mass p*_ at far
 have hspl:=integral_inter_add_sdiff (t:=D) msBall hf
 have x₃:(∫ z in E∩hi,f z)≤8*piR*R+8*piR*R/u+mass p*((piR+k*(4*piR))/(t/4)):=by
   change (∫ z in T,f z)≤_
   nlinarith only [far,rawn,rawf,mlL small hnM,hspl,near]
 apply (H hn p hp hd S P hS hmask hP l hl hpos).trans (ofLe (add_le_add_right (mlL _ hC) _))
 change (∫ z in E,‖dval p z‖)+(∫ z in E∩lo,‖ψ z‖)+(∫ z in E∩hi,f z)+(∫ z in E,gradSize l z/l z)+P≤_
 change _≤(∫ z in E,‖dval p z‖)+128*piR*u*mass p+12*piR*R+8*piR*R/u+
   mass p*((piR+k*(4*piR))/(t/4))+P
 linarith only [x₂,x₃,x₄]
end

section
open scoped ComplexConjugate
private theorem avoidRadii (s:Multiset R) {a b:R} (hab:a≤b):
 ∃x∈Icc a b,∀t∈s,(b-a)/4^s.card≤|x-t|:=by
 induction s using inductionM generalizing a b with
 | empty=>exact ⟨a,⟨le_rfl,hab⟩,by simp⟩
 | cons t s ih=>
   let w:=(b-a)/4
   have hw:0≤w:=by dsimp [w]; linarith
   have hpow:(1:R)≤4^s.card:=one_le_pow₀ (by norm_num)
   have small:w/(4:R)^s.card≤w:=divLe hw hpow
   have step:(b-a)/(4:R)^(t::ₘ s).card = w/4^s.card:=by
     rw [cCons,pow_succ]; dsimp [w]; ring
   by_cases ht:t≤(a+b)/2
   · obtain ⟨x,hx,H⟩:=ih (a:=b-w) (b:=b) (by linarith)
     refine ⟨x,⟨by dsimp [w] at hx; linarith [hx.1],hx.2⟩,?_⟩
     intro u hu
     rw [step]
     rcases Multiset.mem_cons.mp hu with rfl | hu
     · apply small.trans ((le_abs_self _).trans' _)
       dsimp [w] at *; linarith [hx.1]
     · simpa only [sub_sub_cancel] using H u hu
   · obtain ⟨x,hx,H⟩:=ih (a:=a) (b:=a+w) (by linarith)
     refine ⟨x,⟨hx.1,by dsimp [w] at hx; linarith [hx.2]⟩,?_⟩
     intro u hu
     rw [step]
     rcases Multiset.mem_cons.mp hu with rfl | hu
     · apply small.trans ((neg_le_abs _).trans' _)
       dsimp [w] at *; linarith [hx.2]
     · simpa only [add_sub_cancel_left] using H u hu
private theorem norm_tail_count (s:Multiset Cc) {e A:Rr} (he:0<e) (hM:(s.map norm).sum≤A*e):
 (s.filter (fun c=>e/2≤‖c‖)).card≤⌈2*A⌉₊:=by
 classical
 let t:=s.filter (fun c=>e/2≤‖c‖)
 have h₁:=Multiset.card_nsmul_le_sum (s:=t.map norm) (a:=e/2) (by
   intro x hx
   obtain ⟨c,hc,rfl⟩:=mMem.mp hx
   exact (memFil.mp hc).2)
 simp only [cardMap,nsmul_eq_mul] at h₁
 have h₂:(t.map norm).sum≤(s.map norm).sum:=sum_norm_mono (Multiset.filter_le ..)
 have h₃:(t.card:Rr)≤2*A:=(mulLeRCancel (a:=e) (by linarith only [h₁,h₂,hM]) he)
 exact_mod_cast h₃.trans (Nat.le_ceil (2*A))
theorem separated_comparison_circle (A:Rr):
 ∃d>(0:Rr),∀(p:CP) {r e:Rr},0<e→ e≤ r→ mass p≤A*e→
 ∃R∈Icc (r+e/4) (r+e/2),∀z∈sphere (0:Cc) R,
 ∀c∈(dP p).roots,d*e≤‖z-c‖:=by
 classical
 let K:=⌈2*A⌉₊
 let d:=1/(4*4^K:Rr)
 have hd:0<d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro p r e he her hM
 let s:=(dP p).roots
 let t:=s.filter (fun c=>e/2≤‖c‖)
 have hcd:t.card≤K:=norm_tail_count s he hM
 obtain ⟨R,hR,H⟩:=avoidRadii (t.map norm) (a:=r+e/4) (b:=r+e/2) (by linarith)
 refine ⟨R,hR,?_⟩
 have hp:(4:Rr)^t.card≤4^K:=powLePowR₀ (by norm_num) hcd
 have dh:d*e≤(e/4)/4^t.card:=by
   dsimp only [d]
   rw [div_mul_eq_mul_div,OneMul,div_div]
   exact divLeL he.le (by positivity) (by linarith)
 intro z hz c hc
 have hz':‖z‖=R:=by simpa using hz
 by_cases h:e/2≤‖c‖
 · have h':=H ‖c‖ (mMem.mpr ⟨c,memFil.mpr ⟨hc,h⟩,rfl⟩)
   rw [cardMap,show r+e/2-(r+e/4)=e/4 by ring,←hz'] at h'
   exact dh.trans (h'.trans (abs_norm_sub_norm_le _ _))
 · have h':(e/4)/(4:Rr)^t.card≤e/4:=divLe (by positivity) (one_le_pow₀ (by norm_num))
   apply (dh.trans h').trans ((normSubNormLe z c).trans' _)
   rw [hz']; linarith [hR.1]
end
section
open scoped ComplexConjugate
private theorem derivativePowerLower {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+1) (z:Cc) {d:R} (hd0:0<d)
 (h:∀c∈(dP p).roots,d≤‖z-c‖):
 ‖z‖^(k+1)≤‖z*(dP p).eval z/(k+1:Cc)‖*rExp (mass p/d):=by
 have hs:=algSplit (dP p)
 have hc:(dP p).roots.card=k:=by
   rw [←hs.natDegree_eq_card_roots,degDer,hd]; simp
 have H:=productDistanceLowerExp (dP p).roots z (fun c hc=>
   normNeZeroIff.mp (hd0.trans_le (h c hc)).ne')
 have J:=sumPoleRatioLe (dP p).roots z hd0 h
 change _≤ mass p/d at J
 rw [hc] at H
 have h₁:=H.trans (mlL (expLe.mpr J) (nNN _))
 have hD:‖(dP p).eval z‖ = (k+1:R)*‖((dP p).roots.map (z-·)).prod‖:=by
   rw [hs.eval_eq_prod_roots,normMul,leadDer,hp.leadingCoeff,OneMul,hd,cNat]
   push_cast; rfl
 rw [normDiv,normMul,hD,show (k+1:Cc)=((k+1:ℕ):Cc) by push_cast; rfl,cNat]
 push_cast
 rw [pow_succ]
 apply (mlR h₁ (nNN z)).trans_eq
 field_simp [show (k+1:R)≠0 by positivity]
private theorem reflectedBoundaryEstimate {p:CP} (hp:p.Monic) {n:ℕ}
 (hd:(degP p)=n) {r:R} {z:Cc} (hz:z≠0) (hn:(n:Cc)≠0)
 (hD:dval p z≠0)
 (ha:‖(n:Cc)*(ev z p+1)/(z*dval p z)-1‖≤1/4)
 (hb:‖ev z p‖*‖p.eval ((r:Cc)^2/(starRingEnd Cc) z)+1‖ <
 ‖z*dval p z/(n:Cc)‖/2):
 ‖(reflectedLevelPolynomial p r).eval z-(-(n:Cc)⁻¹)*z^((degP p)+1)*dval p z‖ <
 ‖(-(n:Cc)⁻¹)*z^((degP p)+1)*dval p z‖:=by
 let T:=z*dval p z/(n:Cc)
 let b:=p.eval ((r:Cc)^2/(starRingEnd Cc) z)
 have hT:T≠0:=div_ne_zero (mul_ne_zero hz hD) hn
 have h:‖(ev z p+1)-T‖≤‖T‖/4:=by
   have hh:((ev z p+1)-T)/T=(n:Cc)*(ev z p+1)/(z*dval p z)-1:=by
     dsimp [T]; field_simp
   rw [←hh,normDiv,divLeI (normPosIff.mpr hT)] at ha
   linarith
 have h':‖ev z p*conj b-1+T‖<‖T‖:=by
   rw [show ev z p*conj b-1+T=ev z p*conj (b+1)-((ev z p+1)-T) by
     simp only [map_add,map_one]; ring]
   apply (normSubLe ..).trans_lt
   rw [normMul,normCon]
   change ‖ev z p‖*‖b+1‖<‖T‖/2 at hb
   linarith [normPosIff.mpr hT]
 have prod:(-(n:Cc)⁻¹)*z^((degP p)+1)*dval p z = -(z^n*T):=by
   rw [hd,pow_succ]; dsimp [T]; ring
 rw [prod,norm_neg,reflectedLevelPolynomial_eval hp r hz,hd,sub_neg_eq_add,←mul_add,normMul,normMul]
 exact mul_lt_mul_of_pos_left h' (normPosIff.mpr (pow_ne_zero _ hz))
private theorem shiftedEvalBound {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+1)
 {R A:Rr} (hR:0<R) (hM:mass p≤A*R)
 (h0:‖ev 0 p+1‖≤R^(k+1)) (w:Cc) (hw:‖w‖≤R):
 ‖p.eval w+1‖≤(1+(k+1:Rr)*rExp A)*R^(k+1):=by
 have he:=expLe.mpr ((divLeI hR).mpr hM)
 have H:=(eval_disk_bound hp hd hR w hw).trans (mulLeMul
   (mlL he (by positivity)) hw (nNN _) (by positivity))
 rw [show p.eval w+1=(p.eval w-ev 0 p)+(ev 0 p+1) by ring]
 apply (normAddLe ..).trans
 rw [pow_succ] at h0 ⊢
 nlinarith only [H,h0]
end
section
open Complex
open scoped ComplexConjugate
theorem scaled_circle_intersection_deficit {A:Rr} (hA:1≤A):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→ (degP p)=n→
 ∀{e r:Rr},0<e→ e≤ r→ r≤A*e→ r+e/2≤3/4→
 0< mass p→ mass p≤A*e→
 (n:Rr)*‖1+ev 0 p‖^((n:Rr)⁻¹)≤A*e→
 ∃F:Finset Cc,F.card+((dP p).roots.filter (fun c=>r+e≤‖c‖)).card≤2*n∧
 levelSet p∩sphere (0:Cc) r⊆F:=by
 classical
 obtain ⟨d,hd,sep⟩:=separated_comparison_circle A
 let q:=A/(A+1/4)
 have hAp:0<A:=by linarith
 have hden:0<A+1/4:=by linarith
 have hq:0≤q:=divNN hAp.le hden.le
 have hq1:q<1:=(div_lt_one hden).mpr (by linarith)
 let B:=rExp A
 let D:=rExp (A/d)
 have hB:0<B:=expPos _
 have hD:0<D:=expPos _
 have vanish {x:Rr} (hx:0≤x) (hx':x<1):
     Tendsto (fun n:ℕ=>(1+(n:Rr)*B)*x^n) atTop (𝓝 0):=by
   have H:=(tendsto_pow_atTop_nhds_zero_of_lt_one hx hx').add
     ((tendsto_self_mul_const_pow_of_lt_one hx hx').const_mul B)
   simpa only [zero_mul,mul_zero,add_zero,add_mul,OneMul,mul_assoc,mulLComm B,mulComm B] using H
 have large (C:Rr):∀ᶠ n:ℕ in atTop,C≤(n:Rr):=
   (tendNatAtTAtT (R:=Rr)).eventually_ge_atTop C
 filter_upwards [evenGeAtT 2,large (1+16*A/d),large (4*rExp 1*A),large A,
   (vanish (by norm_num:0≤(3/4:Rr)) (by norm_num)).eventually_lt_const zLtOne,
   (vanish hq hq1).eventually_lt_const (by positivity:(0:Rr)<1/(4*D))]
   with n hn hn₁ hn₂ hnA houter hratio
 intro p hp hdeg e r he her hrA hrend hmass hM h0
 obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
 let N:Rr:=k+1
 have hN:0<N:=by dsimp [N]; positivity
 change 1+16*A/d≤((k+1:ℕ):Rr) at hn₁
 push_cast at hn₁ hn₂ hnA houter hratio h0
 change 4*rExp 1*A≤N at hn₂
 change A≤N at hnA
 change (1+N*B)*(3/4)^(k+1)<1 at houter
 change (1+N*B)*q^(k+1)<1/(4*D) at hratio
 change N*‖1+ev 0 p‖^N⁻¹≤A*e at h0
 obtain ⟨R,hR,hsep⟩:=sep p he her hM
 have hr:0<r:=he.trans_le her
 have hrR:r<R:=by linarith [hR.1]
 have hRp:=hr.trans hrR
 have hR1:R≤3/4:=hR.2.trans hrend
 have hsm:2*mass p≤k*(d*e):=by
   have hkd:16*A≤(k:Rr)*d:=(divLeI hd).mp (by linarith)
   nlinarith only [mlR hkd he.le,hM,hmass]
 have h1:2*mass p/(k*(d*e))≤1/8:=by
   have hkd:16*A≤(k:Rr)*d:=(divLeI hd).mp (by linarith)
   have hk:0<k:=by omega
   apply (divLeI (by positivity)).mpr
   nlinarith only [mlR hkd he.le,hM]
 have hpow:‖ev 0 p+1‖≤ r^(k+1):=by
   rw [add_comm]
   rw [←rpowInvCastPow (nNN (1+ev 0 p)) (show k+1≠0 by omega)]
   apply powLeL (rpowNN (nNN _) _)
   apply (le_of_mul_le_mul_left _ hN)
   push_cast
   exact h0.trans (mulLeMul hnA her he.le hN.le)
 have hqR:r≤q*R:=by
   dsimp only [q]; rw [div_mul_eq_mul_div,leDivI hden]
   nlinarith only [mlL hR.1 hAp.le,hrA]
 let u:=-((k+1:ℕ):Cc)⁻¹
 have hnc:((k+1:ℕ):Cc)≠0:=castNZ.mpr (by omega)
 have hu:u≠0:=neg_ne_zero.mpr (inv_ne_zero hnc)
 obtain ⟨F,hF,hsub⟩:=reflectedLevelPolynomial_intersections hp hr hrR hu (by
   intro z hz
   have hzR:‖z‖=R:=by simpa using hz
   have hz0:z≠0:=normPosIff.mp (hzR ▸ hRp)
   have hdis:=hsep z hz
   have hde:=mul_pos hd he
   have hd0:dval p z≠0:=by
     intro hz'
     have hp':(dP p)≠0:=by
       intro hh
       have:=congrArg natDegree hh
       rw [degDer,hdeg] at this
       simp at this; omega
     have hc:z∈(dP p).roots:=(inRoots hp').mpr hz'
     have:=hdis z hc
     simp at this
     linarith
   have hs:rExp 1*(A*e)≤N*‖z‖/4:=by
     rw [hzR]
     nlinarith only [mlR hn₂ he.le,
      mlL (her.trans hrR.le) hN.le]
   apply reflectedBoundaryEstimate hp hdeg hz0 hnc hd0
   · apply (separated_polynomial_formula (by omega) hp hdeg z hz0 hd0 hde hdis hmass hsm
       (A:=A*e) (by simpa [N] using h0) (by push_cast; linarith [hs,show 0≤N*‖z‖ by positivity])).trans
     push_cast
     have hv:rExp 1*(A*e)/(N*‖z‖)≤1/4:=
       (divLeI (mul_pos hN (normPosIff.mpr hz0))).mpr (by linarith)
     have hv':0≤ rExp 1*(A*e)/(N*‖z‖):=by positivity
     change _+ (rExp 1*(A*e)/(N*‖z‖))^2≤_
     nlinarith [mulNN (subNN.mpr hv) (addNN hv' (by norm_num:0≤(1/4:Rr)))]
   · let w:=(r:Cc)^2/conj z
     have hw:‖w‖≤ r:=by
       dsimp [w]; rw [normDiv,normPow,cReal,rAbs,absPos hr,normCon,hzR]
       exact (divLeI hRp).mpr (by nlinarith [mlL hrR.le hr.le])
     have hb:=shiftedEvalBound hp hdeg hr (hM.trans (mlL her hAp.le)) hpow w hw
     have ha:=shiftedEvalBound hp hdeg hRp (hM.trans (mlL (her.trans hrR.le) hAp.le))
       (hpow.trans (powLeL hr.le hrR.le _)) z hzR.le
     have hz2:‖ev z p‖≤2:=by
       have t:=ha.trans (mlL (powLeL hRp.le hR1 (k+1)) (by positivity))
       have v:=normSubLe (ev z p+1) 1
       simp only [add_sub_cancel_right,norm_one] at v
       change (1+N*B)*(3/4)^(k+1)<1 at houter
       linarith
     have hlow:=derivativePowerLower hp hdeg z hde hdis
     have hrat:mass p/(d*e)≤A/d:=by
       rw [divLeDivIff₀ hde hd]; nlinarith only [mlL hM hd.le]
     have hh:=hlow.trans (mlL (expLe.mpr hrat) (nNN _))
     rw [hzR] at hh
     have hb':=hb.trans (mlL (powLeL hr.le hqR (k+1)) (by positivity))
     rw [mul_pow] at hb'
     change _≤(1+N*B)*(q^(k+1)*R^(k+1)) at hb'
     have hv:=mulLeMul hz2 hb' (nNN _) (by norm_num)
     have ht:=(lt_div_iff₀ (by positivity:0<4*D)).mp hratio
     have hx:=mul_lt_mul_of_pos_right ht (pow_pos hRp (k+1))
     change _≤‖z*dval p z/(k+1:Cc)‖*D at hh
     push_cast
     change ‖ev z p‖*‖p.eval w+1‖<‖z*dval p z/(k+1:Cc)‖/2
     apply (mul_lt_mul_iff_left₀ hD).mp
     nlinarith only [mlR hv hD.le,hx,hh])
 refine ⟨F,?_,hsub⟩
 have hle:((dP p).roots.filter (fun c=>r+e≤‖c‖)).card≤
     ((dP p).roots.filter (fun z=>z∉ ball (0:Cc) R)).card:=by
   apply Multiset.card_le_card
   apply Multiset.monotone_filter_right
   intro c hc hball
   have:‖c‖<R:=by simpa using hball
   linarith [hR.2]
 rw [hdeg] at hF; omega
end
section
theorem mass_scale_inner_main:∃B:R,0≤B∧∀{u:R},0<u→ u≤1/8→
   ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→ (degP p)=n→ 0< mass p→
   let r:=u^2*mass p
   r≤1/2→ lenμ (levelSet p∩disk 0 r)≤
     eReal ((∫ z in disk (0:Cc) r,‖(dP (dP p)).eval z/dval p z‖)/piR +
       B*u*mass p):=by
 obtain ⟨C,hC,H⟩:=radial_region_length
 refine ⟨C*(153*piR+1),by positivity,?_⟩
 intro u hu hu1
 have hlim:=(tendsto_self_mul_const_pow_of_lt_one (by norm_num:(0:R)≤1/2)
   (by norm_num:(1/2:R)<1)).mul_const (rExp (1/u^2))
 simp only [zero_mul] at hlim
 filter_upwards [evenGeAtT 3,dyadicCostSmall hu,hlim.eventually_lt_const (by norm_num:(0:R)<1/2)]
   with n hn hlog hder
 intro p hp hd hM r hr
 let S:=disk (0:Cc) r
 let E:=S∩(sublevel p 2)
 have hr0:0<r:=by dsimp [r]; positivity
 have sub:E⊆S:=interL
 have hm:MeasSet E:=msCBall.inter (isOpeLt p.continuous.norm contCst).measurableSet
 have hvol:volμ E≤volμ (ball (0:Cc) r):=by simpa [S] using μMono (μ:=volμ) sub
 have hdv:∫ z in E,‖dval p z‖≤piR*r:=by
   have hi:=((dP p).continuous.norm.continuousOn.integrableOn_compact (μ:=volμ)
     (isCompact_closedBall (0:Cc) r)).mono_set sub
   have bound (z:Cc) (hz:z∈E):‖dval p z‖≤1:=by
     obtain ⟨j,rfl⟩:=asSucc (by omega:n≠0)
     apply (derivative_disk_bound hp hd hr0 z (by simpa [S] using sub hz)).trans
     rw [show mass p/r=1/u^2 by dsimp [r]; field_simp]
     apply (mlR (mlL (powLeL hr0.le hr j)
       (by positivity:0≤(j+1:R))) (expPos _).le).trans
     change ((j.succ:R)*(1/2:R)^j.succ)*rExp (1/u^2)<1/2 at hder
     rw [pow_succ] at hder
     push_cast at hder; linarith
   have J:=setIMonOn hi (igOnCst (C:=(1:R)) (hvol.trans_lt μBallLtTop).ne) hm bound
   rw [setIntC,smulEqMul,mul_one] at J
   have ar:=(toRLe μBallLtTop.ne hvol).trans_eq (complexBallReal _ hr0.le)
   change volμ.real E≤_ at ar
   have hh:r^2≤ r:=by nlinarith [mulNN hr0.le (show 0≤1-r by linarith)]
   nlinarith only [J,ar,mlR hh piPos.le]
 have vol:volμ S≤volμ (ball (0:Cc) r):=by simp [S]
 have hi:=(log_derivative_area_bound (dP p) hr0.le vol).1
 have J:=setIMonSet hi (aeAll _ (fun _=>nNN _)) sub.eventuallyLE
 have main:=divLeDivNNR J piPos.le
 have small:(piR+((Nat.log 2 n+1)*2:ℕ)*(4*piR))/(u*n/4)≤u:=by
   apply le_trans _ hlog
   apply divLeDivNNR _ (by positivity)
   push_cast; linarith [piPos]
 have rr:r≤u*mass p:=by
   apply mlR _ hM.le
   nlinarith [mulNN hu.le (show 0≤1-u by linarith)]
 have divr:8*piR*r/u = 8*piR*(u*mass p):=by dsimp [r]; field_simp
 apply (H hn p hp hd hu hu1 hr0 S msCBall (disk_spatial_masks hr0) (by positivity) sub).trans
 apply ofLe
 apply addLeAdd main
 rw [show C*(153*piR+1)*u*mass p=C*((153*piR+1)*(u*mass p)) by ring]
 apply mlL _ hC
 nlinarith only [hdv,divr,mlL rr piPos.le,
  mlL small hM.le]
end
section
theorem integrated_exterior_count (s:Multiset Cc) {e b K:R}
 (he:0<e) (heb:2*e≤b) (hK:1≤K) (hs:∀c∈s,‖c‖≤K*b):
 ((s.filter (fun c=>10*e≤‖c‖)).map norm).sum≤
 2*K*∫ r in Ioc e b,((s.filter (fun c=>r+e≤‖c‖)).card:R):=by
 classical
 have aux (t:Multiset Cc) (ht:∀c∈t,‖c‖≤K*b):
     IgOn (fun r:R=>((t.filter (fun c=>r+e≤‖c‖)).card:R)) (Ioc e b)∧
     ((t.filter (fun c=>10*e≤‖c‖)).map norm).sum≤
       2*K*∫ r in Ioc e b,((t.filter (fun c=>r+e≤‖c‖)).card:R):=by
   induction t using inductionM with
   | empty=>simp
   | cons c t ih=>
     obtain ⟨hi,H⟩:=ih fun z hz=>ht z (inCons hz)
     let f:=(Iic (‖c‖-e)).indicator (fun _:R=>(1:R))
     have hf:IgOn f (Ioc e b):=
       (igOnCst (C:=(1:R)) (measure_Ioc_lt_top (μ:=volμ)).ne).indicator measurableSet_Iic
     have eqn (r:R):(((c::ₘ t).filter (fun z=>r+e≤‖z‖)).card:R) =
         f r+ ((t.filter (fun z=>r+e≤‖z‖)).card:R):=by
       by_cases h:r+e≤‖c‖
       · rw [filConOfPos (p:=fun z=>r+e≤‖z‖) _ h]; simp [f,indMem (show r∈Iic (‖c‖-e) by exact le_sub_iff_add_le.mpr h),add_comm]
       · rw [filConOfNeg (p:=fun z=>r+e≤‖z‖) _ h]; simp [f,indOut (show r∉ Iic (‖c‖-e) by exact fun hh=>h (le_sub_iff_add_le.mp hh))]
     simp_rw [eqn]
     refine ⟨hf.add hi,?_⟩
     rw [intAdd hf hi]
     have val:∫ r in Ioc e b,f r = max (min b (‖c‖-e)-e) 0:=by
       dsimp only [f]
       rw [setIntInd measurableSet_Iic,Ioc_inter_Iic,setIntC,smulEqMul,mul_one,Real.volume_real_Ioc]
     rw [val,mul_add]
     by_cases hc:10*e≤‖c‖
     · simp only [filConOfPos (p:=fun z=>10*e≤‖z‖) _ hc,mCons,sCons]
       apply addLeAdd _ H
       have h₁:=ht c (inHead ..)
       have h₂:‖c‖≤2*K*(min b (‖c‖-e)-e):=by
         rcases le_total b (‖c‖-e) with hh | hh
         · rw [min_eq_left hh]; nlinarith only [h₁,mulNN (by linarith:0≤K) (subNN.mpr heb)]
         · rw [min_eq_right hh]; nlinarith only [hc,he,mulNN (subNN.mpr hK) (show 0≤‖c‖-e-e by linarith)]
       exact h₂.trans (mlL (LeMaxL ..) (by positivity))
     · simp only [filConOfNeg (p:=fun z=>10*e≤‖z‖) _ hc]
       exact H.trans (LeAddNNL (mulNN (by positivity) (LeMaxR ..)))
 exact (aux s hs).2
end
section
open Finset
private theorem dispersionAbout (s:Multiset Cc) (a:Cc):
 rootDispersion s≤2*(s.map (fun c=>‖c-a‖)).sum:=by
 by_cases hn:s.card=0
 · simp [Multiset.card_eq_zero.mp hn,rootDispersion]
 have hs (t:Multiset Cc):(t.map (fun c=>a-c)).sum=(t.card:Cc)*a-t.sum:=by
   induction t using inductionM with
   | empty=>simp
   | cons c t ih=>simp only [mCons,sCons,cCons,castAdd,castOne,ih]; ring
 have hh:=normMulSumLe (s.map (fun c=>a-c))
 rw [hs,show (s.card:Cc)*a-s.sum=(s.card:Cc)*(a-rootMean s) by
   unfold rootMean; field_simp [castNZ.mpr hn],normMul,cNat] at hh
 have hmap:((s.map (fun c=>a-c)).map norm).sum=(s.map (fun c=>‖c-a‖)).sum:=by
   simp only [mapMap,compDef,norm_sub_rev a]
 rw [hmap] at hh
 have H:=sumDistShift s (rootMean s) a
 unfold rootDispersion
 linarith
private theorem filteredMassSum {α β:Type} [AddCommMonoid β] (s:Multiset α)
 (P:α→ Prop) [DecidablePred P] (f:α→ β):
 ((s.filter P).map f).sum = (s.map (fun c=>if P c then f c else 0)).sum:=by
 induction s using inductionM with
 | empty=>simp
 | cons c s ih=>by_cases h:P c <;> simp [h,ih]
theorem local_main_dispersion:∃l>(0:R),∀{n:ℕ},3≤n→
 ∀p:CP,(degP p)=n→ ∀{r:R},0<r→ 4*mass p≤(n-1:R)*r→
 (∫ z in disk (0:Cc) r,‖(dP (dP p)).eval z/dval p z‖)/piR +
 l*rootDispersion ((dP p).roots.filter (fun c=>‖c‖<10*r))≤2*(n-1:R)*r:=by
 classical
 obtain ⟨l,hl,H⟩:=disk_pole_dispersion_bound (C:=10) (by norm_num)
 refine ⟨l/(8*piR),by positivity,?_⟩
 intro n hn p hd r hr hmass
 let s:=(dP p).roots
 obtain ⟨m,c,hm,_,sumrep⟩:=rootEnumeration s
 have hm':m=n-1:=by
   rw [hm]; dsimp [s]; rw [←(algSplit _).natDegree_eq_card_roots,degDer,hd]
 have hmR:(m:R)=n-1:=by rw [hm',castSub (by omega),castOne]
 have hm0:0<(m:R):=by exact_mod_cast (by omega:0< m)
 let I:=univ.filter (fun i=>‖c i‖<r/2)
 let J:=univ.filter (fun i=>‖c i‖<10*r)
 let t:=s.filter (fun c=>‖c‖<10*r)
 have hI:(m:R)≤2*I.card:=by
   let Q:=univ.filter (fun i=>¬ ‖c i‖<r/2)
   have hc:I.card+Q.card=m:=by
     simpa [I,Q] using Finset.card_filter_add_card_filter_not (s:=univ) (p:=fun i=>‖c i‖<r/2)
   have hsum:=sumrep norm
   change mass p = _ at hsum
   have hq:(Q.card:R)*(r/2)≤ mass p:=by
     rw [hsum,←nsmul_eq_mul,←sumCst]
     apply (sumLe (fun i (hi:i∈Q)=>le_of_not_gt (mem_filter.mp hi).2)).trans
     exact sum_le_univ_sum_of_nonneg fun i=>nNN _
   have hcR:(I.card:R)+Q.card=m:=by exact_mod_cast hc
   apply (mulLeRCancel (a:=r) _ hr)
   rw [←hmR] at hmass
   nlinarith only [hq,hmass,congrArg (fun x:R=>x*r) hcR]
 have hD (i:Fin m):rootDispersion t≤2*(∑ j∈J,‖c j-c i‖):=by
   apply (dispersionAbout t (c i)).trans_eq
   congr 1
   rw [show t=s.filter (fun x=>‖x‖<10*r) from rfl,filteredMassSum,sumrep]
   exact (Finset.sum_filter ..).symm
 have hsumD:=sumLe (s:=I) (fun i _=>hD i)
 simp only [sumCst,nsmul_eq_mul,←mul_sum] at hsumD
 have d0:0≤ rootDispersion t:=sumNN fun x hx=>by
   obtain ⟨_,_,rfl⟩:=mMem.mp hx; exact nNN _
 let E:=disk (0:Cc) r
 have har:volμ E≤volμ (ball (0:Cc) r):=by simp [E]
 have pair:=H (k:=m-1) (ι:=Fin m) (by simp; omega) c I J hr hr.le
   (E:=E) ball_subset_closedBall har (fun i hi=>by simpa using (mem_filter.mp hi).2)
   (fun i hi=>by simpa using (mem_filter.mp hi).2)
 have hi (i:Fin m):IgOn (fun z=>(z-c i)⁻¹) E:=by
   apply (riesz_potential_bound (c i) hr.le har).1.mono' (by fun_prop)
   exact aeAll _ (fun z=>by simp)
 have bound:=intMon (log_derivative_area_bound (dP p) hr.le har).1
   (igSum univ (fun i _=>hi i)).norm (fun z=>(show
     ‖(dP (dP p)).eval z/dval p z‖≤‖∑ i,(z-c i)⁻¹‖ by
     by_cases hz:dval p z=0
     · simp [hz]
     · rw [(algSplit _).eval_derivative_div_eval_of_ne_zero hz,sumrep]; simp [one_div]))
 rw [castSub (by omega:1≤ m),castOne] at pair
 let gap:=(m:R)*(2*piR*r) - ∫ z in E,‖∑ i,(z-c i)⁻¹‖
 have gap0:0≤gap:=by
   have nn:0≤l*(∑ i∈I,∑ j∈J,‖c j-c i‖):=by positivity
   exact nonneg_of_mul_nonneg_right (show 0≤2*((m:R)-1)*gap by dsimp [gap]; nlinarith only [pair,nn])
     (by have:(1:R)< m:=by exact_mod_cast (by omega:1< m)
         linarith)
 have pp:l*(∑ i∈I,∑ j∈J,‖c j-c i‖)≤2*m*gap:=by
   dsimp only [gap] at *
   nlinarith only [pair,gap0]
 have gain:l*rootDispersion t≤8*gap:=by
   apply mulLeRCancel (a:=(m:R)) _ hm0
   have h:=mlR hI d0
   nlinarith only [mlL h hl.le,mlL hsumD hl.le,pp]
 rw [←hmR]
 change _+ l/(8*piR)*rootDispersion t≤_
 rw [div_mul_eq_mul_div,←div_div,←add_div,divLeI piPos]
 dsimp only [gap] at gain
 nlinarith only [gain,bound]
end
section
theorem mass_scale_inner_length:∃l>(0:Rr),∃B:Rr,0≤B∧
   ∀{u:Rr},0<u→ u≤1/8→ ∀ᶠ n:ℕ in atTop,
   ∀p:CP,p.Monic→ (degP p)=n→ 0< mass p→
   let r:=u^2*mass p
   r≤1/2→ lenμ (levelSet p∩disk 0 r)≤eReal
     (2*(n-1:Rr)*r-l*rootDispersion ((dP p).roots.filter (fun c=>‖c‖<10*r))+ B*u*mass p):=by
 obtain ⟨l,hl,loss⟩:=local_main_dispersion
 obtain ⟨B,hB,H⟩:=mass_scale_inner_main
 refine ⟨l,hl,B,hB,?_⟩
 intro u hu hu1
 filter_upwards [H hu hu1,evenGeAtT 3,
   (tendNatAtTAtT (R:=Rr)).eventually_ge_atTop (1+4/u^2)] with n estimate hn hn'
 intro p hp hd hM r hr
 have h:4≤((n:Rr)-1)*u^2:=(divLeI (sqPosPos hu)).mp (by linarith)
 have hmas:4*mass p≤((n:Rr)-1)*r:=by
   dsimp only [r]; simpa only [mul_assoc] using mlR h hM.le
 have L:=loss hn p hd (by dsimp [r]; positivity:0<r) hmas
 exact (estimate p hp hd hM hr).trans (ofLe (add_le_add_left (le_sub_iff_add_le.mpr L) _))
end
section
theorem translated_disk_masks (a:Cc) {r:R} (hr:0<r):
 HasSpatialMasks (disk a r) (4*piR*r):=by
 obtain ⟨w,c,lim,H,J⟩:=disk_spatial_masks hr
 have mem (z:Cc):z-a∈disk (0:Cc) r↔z∈disk a r:=by simp [memCloBal,disEqNorm]
 have eqn (i:ℕ):gradSize (fun z=>w i (z-a)) = fun z=>gradSize (w i) (z-a):=by
   funext z; simp only [gradSize,fderiv_comp_sub]
 refine ⟨fun i z=>w i (z-a),c,lim,?_,?_⟩
 · intro i
   obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:=H i
   refine ⟨h₁.comp (contDiff_id.sub conDifC),fun z=>h₂ _,fun z hz=>h₃ _ ((mem z).mpr hz),?_,?_⟩
   · rw [eqn]; exact h₄.comp_sub_right _
   · rw [eqn,integral_sub_right_eq_self]; exact h₅
 · intro z
   filter_upwards [J (z-a)] with i hi
   by_cases h:z∈disk a r
   · simpa only [indMem h,indMem ((mem z).mpr h)] using hi
   · simpa only [indOut h,indOut (mt (mem z).mp h)] using hi
private theorem offCenterLogIntegral (p:CP) {E:Set Cc} (hm:MeasSet E)
 {a:Cc} {r:R} (hr:0<r) (ha:4*r≤‖a‖) (sub:E⊆disk a r):
 (∫ z in E,‖(dP (dP p)).eval z/dval p z‖)≤
 ((dP p).natDegree:R)*(4*volμ.real E/‖a‖)+ mass p*(4*piR*r/‖a‖):=by
 have hp:0<‖a‖:=by linarith
 have hv:volμ E≤volμ (ball (0:Cc) r):=by
   simpa [clBallVol,ballVol] using μMono (μ:=volμ) sub
 have hf:=hv.trans_lt μBallLtTop
 obtain ⟨m,c,hm',_,hs⟩:=rootEnumeration (dP p).roots
 let v (i:Fin m) (z:Cc):=‖z-c i‖⁻¹
 have hi (i:Fin m):IgOn (v i) E:=(riesz_potential_bound (c i) hr.le hv).1
 have hj (i:Fin m):∫ z in E,v i z≤4*volμ.real E/‖a‖+‖c i‖*(4*piR*r/‖a‖):=by
   by_cases h:‖a‖/2≤‖c i‖
   · apply (riesz_potential_bound (c i) hr.le hv).2.trans
     have hh:=mlR h (show 0≤4*piR*r/‖a‖ by positivity)
     have eqn:(‖a‖/2)*(4*piR*r/‖a‖)=2*piR*r:=by field_simp; ring
     rw [eqn] at hh
     exact hh.trans (LeAddNNL (by positivity))
   · have H:=setIMonOn (hi i) (igOnCst (C:=4/‖a‖) hf.ne) hm (fun z hz=>(show v i z≤4/‖a‖ by
       have hz':‖z-a‖≤ r:=by simpa [memCloBal,disEqNorm] using sub hz
       have h1:=abs_norm_sub_norm_le z a
       have h2:=normSubNormLe z (c i)
       have h3:‖a‖/4≤‖z-c i‖:=by linarith [(abs_le.mp (h1.trans hz')).1]
       have hh:=one_div_le_one_div_of_le (by positivity:0<‖a‖/4) h3
       dsimp only [v]; simpa [one_div,divEqMulInv,mulComm] using hh))
     rw [setIntC,smulEqMul] at H
     exact H.trans (by rw [←mul_div_assoc,mulComm (volμ.real E)]; exact LeAddNNR (by positivity))
 have hpt (z:Cc):‖(dP (dP p)).eval z/dval p z‖≤∑ i,v i z:=by
   by_cases hz:dval p z=0
   · simp only [hz,div_zero,norm_zero]; exact Finset.sum_nonneg fun i _=>invNN.mpr (nNN _)
   · rw [(algSplit _).eval_derivative_div_eval_of_ne_zero hz,hs]
     simpa [v] using (norm_sum_le Finset.univ (fun i=>1/(z-c i)))
 have H:=intMon (log_derivative_area_bound (dP p) hr.le hv).1 (igSum _ fun i _=>hi i) hpt
 rw [intFinSum _ (fun i _=>hi i)] at H
 apply H.trans ((sumLe fun i _=>hj i).trans_eq _)
 simp only [sumAddDis,sumCst,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←Finset.sum_mul]
 have hcd:(m:R)=((dP p).natDegree:R):=by exact_mod_cast hm'.trans (algSplit _).natDegree_eq_card_roots.symm
 rw [hcd]
 change _ = _+ ((dP p).roots.map norm).sum*_
 rw [hs]
end
section
theorem off_center_disk_integral_bound:∃C:R,0≤C∧∀{n:ℕ},3≤n→
   ∀p:CP,p.Monic→ (degP p)=n→ ∀{a:Cc} {r:R},0<r→ 4*r≤‖a‖→
   let k:=(Nat.log 2 n+1)*2
   lenμ (levelSet p∩disk a r)≤eReal
     (4*(n:R)*r^2/‖a‖+4*mass p*r/‖a‖+
      C*((∫ z in disk a r∩sublevel p 2,‖dval p z‖)+n/‖a‖*(r^2*piR)+16*piR*r+mass p*((piR+k*(4*piR))/(n/4)))):=by
 obtain ⟨C,hC,H⟩:=regional_variable_threshold
 refine ⟨C,hC,?_⟩
 intro n hn p hp hd a r hr ha k
 have hnr:0<(n:R):=by exact_mod_cast (by omega:0<n)
 have hap:0<‖a‖:=by linarith
 let S:=disk a r
 let E:=S∩(sublevel p 2)
 let ψ:=fun z=>(dP (dP p)).eval z/dval p z
 let l:=(n:R)/‖a‖
 let lo:=E∩{z | ‖ψ z‖≤l}
 let hi:=E∩{z | l/2≤‖ψ z‖}
 have hl:0<l:=div_pos hnr hap
 have hE:MeasSet E:=msCBall.inter (isOpeLt p.continuous.norm contCst).measurableSet
 have hψ:Measurable ψ:=(dP (dP p)).continuous.measurable.div (dP p).continuous.measurable
 have hhi:MeasSet hi:=hE.inter (msLe measCst hψ.norm)
 have hlo:MeasSet lo:=hE.inter (msLe hψ.norm measCst)
 have sub:E⊆disk a r:=interL
 have vol {T:Set Cc} (ht:T⊆E):volμ T≤volμ (ball (0:Cc) r):=by
   simpa [clBallVol,ballVol] using μMono (μ:=volμ) (ht.trans sub)
 have area {T:Set Cc} (ht:T⊆E):volμ.real T≤ r^2*piR:=
   (toRLe μBallLtTop.ne (vol ht)).trans_eq (complexBallReal _ hr.le)
 have cap {T:Set Cc} (ht:T⊆E) (hm:MeasSet T) {f:Cc→ R} (hf:IgOn f T)
     {v:R} (hv:0≤v) (bound:∀z∈T,f z≤v):∫ z in T,f z≤v*(r^2*piR):=by
   have J:=setIMonOn hf (igOnCst (C:=v) ((vol ht).trans_lt μBallLtTop).ne) hm bound
   rw [setIntC,smulEqMul,mulComm] at J
   exact J.trans (mlL (area ht) hv)
 have X₂:=cap (show lo⊆E from interL) hlo
   (log_derivative_area_bound (dP p) hr.le (vol (T:=lo) interL)).1 hl.le (fun _ hz=>hz.2)
 have deg:((dP p).natDegree:R)≤n:=by exact_mod_cast (by rw [degDer,hd]; omega:(dP p).natDegree≤n)
 have deg':((dP (dP p)).natDegree:R)≤n:=by
   exact_mod_cast (by rw [degDer,degDer,hd]; omega:(dP (dP p)).natDegree≤n)
 have main:=offCenterLogIntegral p hE hr ha sub
 have main':(∫ z in E,‖ψ z‖)/piR≤4*(n:R)*r^2/‖a‖+4*mass p*r/‖a‖:=by
   apply (divLeI piPos).mpr
   apply main.trans
   have h:=mulLeMul deg (divLeDivNNR (mlL (area Subset.rfl)
     (by norm_num:(0:R)≤4)) hap.le) (by positivity) hnr.le
   exact (add_le_add_left h _).trans_eq (by ring)
 have J:=radial_third_error (dP p) hhi hr.le (vol (T:=hi) interL)
   (show 0<(n:R)/4 by positivity) k hr (fun z hz=>by
     have hza:‖z-a‖≤ r:=by simpa [memCloBal,disEqNorm] using sub hz.1
     have hnm:‖a‖/2≤‖z‖:=by linarith [(abs_le.mp ((abs_norm_sub_norm_le z a).trans hza)).1]
     have h:=mulLeMul (show l/2≤‖ψ z‖ from hz.2) hnm (by positivity) (nNN _)
     have heq:l/2*(‖a‖/2)=(n:R)/4:=by dsimp [l]; field_simp; norm_num
     exact heq ▸ h)
 have hk:(n:R)^2≤2^k:=by
   have h:(n:R)≤2^(Nat.log 2 n+1):=by exact_mod_cast (Nat.lt_pow_succ_log_self (b:=2) (by decide) n).le
   rw [show (2:R)^k=(2^(Nat.log 2 n+1))^2 from pow_mul ..]; exact powLeL hnr.le h 2
 have near:(dP p).natDegree*(((dP (dP p)).natDegree+(dP p).natDegree:R)*(2*piR*(r/2^k)))≤4*piR*r:=by
   calc
     _≤(n:R)*((n+n)*(2*piR*(r/2^k))):=by gcongr
     _ = (n:R)^2/(2^k)*(4*piR*r):=by ring
     _≤_:=mulLeLeOneL (by positivity) ((divLeOne (by positivity)).mpr hk)
 have far:((dP p).natDegree:R)*(2*piR*r/(n/4))≤8*piR*r:=by
   calc
     _≤(n:R)*(2*piR*r/(n/4)):=by gcongr
     _ = _:=by field_simp; ring
 have small:(volμ.real hi/r^2+k*(4*piR))/(n/4)≤(piR+k*(4*piR))/(n/4):=by
   gcongr
   exact (divLeI (sqPosPos hr)).mpr (by linarith only [area (T:=hi) interL])
 have hM:0≤ mass p:=massNonneg p
 change _≤_+mass p*_ at J
 apply (H hn p hp hd S _ msCBall (translated_disk_masks a hr) (by positivity)
   (fun _=>l) conDifC (fun _=>hl)).trans
 apply ofLe
 apply addLeAdd main' (mlL _ hC)
 have vc:(∫ z in E,gradSize (fun _=>l) z/l)=0:=by simp [gradSize,fderiv_fun_const]
 change (∫ z in E,‖dval p z‖)+(∫ z in lo,‖ψ z‖)+(∫ z in hi,‖deriv ψ z/ψ z‖)+(∫ z in E,gradSize (fun _=>l) z/l)+4*piR*r≤_
 rw [vc,add_zero]
 dsimp only [l] at X₂
 nlinarith only [J,near,far,X₂,mlL small hM]
end
section
private theorem productQuadraticError (s:Multiset Cc):
   let M:=(s.map norm).sum
   M≤1/2→ let P:=(s.map (fun x=>1+x)).prod
     ‖P-1‖≤2*M∧‖P-1-s.sum‖≤M^2:=by
 induction s using inductionM with
 | empty=>simp
 | cons c s ih=>
   dsimp only
   simp only [mCons,sCons,pCons]
   intro h
   let P:=(s.map (fun x=>1+x)).prod
   let M:=(s.map norm).sum
   change ‖c‖+M≤1/2 at h
   obtain ⟨ha,hb⟩:=ih (show M≤1/2 by linarith [nNN c])
   change ‖P-1‖≤2*M at ha
   change ‖P-1-s.sum‖≤M^2 at hb
   have hP:‖P‖≤2:=by linarith [normSubNormLe P 1,norm_one (α:=Cc),nNN c]
   constructor
   · change ‖(1+c)*P-1‖≤_
     rw [show (1+c)*P-1=(P-1)+c*P by ring]
     apply (normAddLe ..).trans
     rw [normMul]
     linarith only [ha,mlL hP (nNN c)]
   · change ‖(1+c)*P-1-(c+s.sum)‖≤(‖c‖+M)^2
     rw [show (1+c)*P-1-(c+s.sum)=(P-1-s.sum)+c*(P-1) by ring]
     apply (normAddLe ..).trans
     rw [normMul]
     nlinarith only [hb,mlL ha (nNN c),sqNN ‖c‖]
theorem exterior_derivative_quadratic {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+2) (hc:p.coeff (k+1)=0) {z:Cc} (hz:z≠0)
 (hfar:2*mass p≤‖z‖):
 ‖(dP p).eval z / (((k+2:ℕ):Cc)*z^(k+1))-1‖≤(mass p/‖z‖)^2:=by
 let s:=(dP p).roots
 have sc:s.card=k+1:=by
   dsimp [s]; rw [←(algSplit _).natDegree_eq_card_roots,degDer,hd]; simp
 have facts (t:Multiset Cc):
     let b:=t.map (fun c=>-c/z)
     (b.map norm).sum = (t.map norm).sum/‖z‖∧
     b.sum = -t.sum/z∧(b.map (fun x=>1+x)).prod*z^t.card=(t.map (z-·)).prod:=by
   induction t using inductionM with
   | empty=>simp
   | cons c t ih=>
     obtain ⟨h₁,h₂,h₃⟩:=ih
     dsimp only at *
     refine ⟨?_,?_,?_⟩
     · simp only [mCons,sCons,h₁,normDiv,norm_neg,add_div]
     · simp only [mCons,sCons,h₂,neg_add_rev,add_div]; ring
     · simp only [mCons,pCons,cCons,pow_succ]
       rw [←h₃]
       have mul_eq (P:Cc):(1+ -c/z)*P*(z^t.card*z)=(z-c)*(P*z^t.card):=by field_simp; ring
       exact mul_eq _
 obtain ⟨h₁,h₂,h₃⟩:=facts s
 change _ = mass p/‖z‖ at h₁
 rw [show s.sum=0 from critical_sum_zero hp hd hc,neg_zero,zero_div] at h₂
 have h:=(productQuadraticError (s.map (fun c=>-c/z)) (h₁.trans_le
   ((divLeI (normPosIff.mpr hz)).mpr (by linarith)))).2
 rw [h₂,sub_zero,h₁] at h
 have he:=(algSplit (dP p)).eval_eq_prod_roots (x:=z)
 rw [leadDer,hp.leadingCoeff,OneMul,hd] at he
 have eqn:(dP p).eval z / (((k+2:ℕ):Cc)*z^(k+1)) =
     ((s.map (fun c=>-c/z)).map (fun x=>1+x)).prod:=by
   rw [div_eq_iff (mul_ne_zero (castNZ.mpr (by omega)) (pow_ne_zero _ hz)),he]
   change _ * (s.map (z-·)).prod = _
   rw [←h₃,sc]; ring
 rwa [eqn]
end
section
private theorem powerRelativeRadius {n:ℕ} {x η:R} (hx:0<x) (hη:η≤1/2)
 (h:|x^n-1|≤η):n*|x-1|≤2*η:=by
 have nn:=(abs_nonneg _).trans h
 have ⟨lo,hi⟩:=abs_le.mp h
 rcases le_total 1 x with hx' | hx'
 · rw [absNN (subNN.mpr hx')]
   have H:=one_add_mul_le_pow (show -2≤x-1 by linarith) n
   rw [add_sub_cancel] at H
   linarith
 · rw [abs_of_nonpos (sub_nonpos.mpr hx')]
   have H:=one_add_mul_le_pow (show -2≤x⁻¹-1 by linarith [inv_pos.mpr hx]) n
   rw [add_sub_cancel,inv_pow] at H
   have h':(x^n)⁻¹≤1+2*η:=(inv_le_iff_one_le_mul₀ (pow_pos hx n)).mpr (by
     nlinarith only [lo,mulNN (by linarith:0≤x^n-(1-η)) nn,mulNN nn (show 0≤1-2*η by linarith)])
   have h₁:1-x≤x⁻¹-1:=by
     have Hx:=sqNN (1-x)
     apply (mulLeRCancel (a:=x) _ hx)
     rw [sub_mul,sub_mul,inv_mul_cancel₀ hx.ne',OneMul]
     nlinarith only [Hx]
   linarith only [mlL h₁ (castNN (α:=R) n),H,h']
theorem exterior_radius_comparison {p:CP} {k:ℕ} (hp:p.Monic) (hd:(degP p)=k+3)
   (hc:p.coeff (k+2)=0) {z:Cc} (hz:z≠0) {A:R} (hm:mass p≤A)
   (h0:((k+3:ℕ):R)*‖1+ev 0 p‖^(((k+3:ℕ):R)⁻¹)≤A)
   (hfar:2*A≤‖z‖):
   let n:=k+3
   let η:=(12*rExp 1+5)*(A/‖z‖)^2
   η≤1/2→ (n:R)*|‖ev z p+1‖^((n:R)⁻¹)/‖z‖-1|≤2*η:=by
 intro n η hη
 let U:=(n:Cc)*(ev z p+1)/(z*dval p z)
 let V:=dval p z/((n:Cc)*z^(k+2))
 let x:=A/‖z‖
 have hM:0≤ mass p:=massNonneg p
 have hA:=hM.trans hm
 have hR:=normPosIff.mpr hz
 have hx:0≤x:=divNN hA hR.le
 have hx1:x≤1/2:=(divLeI hR).mpr (by linarith)
 have hn:1≤(n:R):=by dsimp [n]; push_cast; linarith [castNN (α:=R) k]
 have H:=exterior_polynomial_formula hp hd hc z hz hm h0 hfar
 have HU:‖U-1‖≤(6*rExp 1+2)*x^2:=by
   apply H.trans
   change _≤(6*rExp 1+2)*(A/‖z‖)^2
   rw [div_pow,←mul_div_assoc,divLeDivIff₀ (by positivity:0<((k+3:ℕ):R)*‖z‖^2) (sqPosPos hR)]
   nlinarith only [mlR (show 1≤((k+3:ℕ):R) from hn) (show 0≤((6*rExp 1+2)*A^2)*‖z‖^2 by positivity)]
 have HV:‖V-1‖≤x^2:=by
   have H':=exterior_derivative_quadratic (k:=k+1) hp hd hc hz (by linarith)
   exact H'.trans (powLeL (divNN hM hR.le) (divLeDivNNR hm hR.le) 2)
 have v2:‖V‖≤2:=by
   have h:=normSubNormLe V 1
   rw [norm_one] at h
   nlinarith [mulNN (subNN.mpr hx1) (by linarith:0≤1/2+x)]
 have V0:V≠0:=by
   intro h
   rw [h,zero_sub,norm_neg,norm_one] at HV
   nlinarith [mulNN (subNN.mpr hx1) (by linarith:0≤1/2+x)]
 have hd0:dval p z≠0:=fun h=>V0 (by simp [V,h])
 have hnc:(n:Cc)≠0:=castNZ.mpr (by dsimp [n]; omega)
 have uv:U*V=(ev z p+1)/z^n:=by
   dsimp only [U,V,n]; rw [show z^(k+3)=z^(k+2)*z from pow_succ ..]; field_simp
   exact (div_eq_iff hnc).mpr (mulComm ..)
 have bounds:‖(ev z p+1)/z^n-1‖≤η:=by
   rw [←uv,show U*V-1=(U-1)*V+(V-1) by ring]
   apply (normAddLe ..).trans
   rw [normMul]
   dsimp only [η]
   change _≤(12*rExp 1+5)*x^2
   nlinarith only [mulLeMul HU v2 (nNN _) (by positivity),HV]
 let y:=‖ev z p+1‖^((n:R)⁻¹)/‖z‖
 have eqn:y^n=‖(ev z p+1)/z^n‖:=by
   dsimp only [y]; rw [div_pow,rpowInvCastPow (nNN _) (by dsimp [n]; omega),normDiv,normPow]
 have rel:|y^n-1|≤η:=by
   rw [eqn]
   simpa only [norm_one] using (abs_norm_sub_norm_le ((ev z p+1)/z^n) 1).trans bounds
 have hy0:y≠0:=by
   intro h
   rw [h,zero_pow (by dsimp [n]; omega)] at rel
   norm_num at rel; linarith
 have hy:0≤y:=by dsimp [y]; positivity
 exact powerRelativeRadius (LtLeNe hy hy0.symm) hη rel
end
section
theorem exterior_inverse_speed_comparison {p:CP} {k:ℕ} (hp:p.Monic)
   (hd:(degP p)=k+3) (hc:p.coeff (k+2)=0) {z:Cc} (hz:z≠0) {A:R}
   (hm:mass p≤A) (h0:((k+3:ℕ):R)*‖1+ev 0 p‖^(((k+3:ℕ):R)⁻¹)≤A)
   (hfar:2*A≤‖z‖):
   let n:=k+3
   let η:=(12*rExp 1+5)*(A/‖z‖)^2
   η≤1/2→
   |n*‖ev z p+1‖/(‖dval p z‖*‖ev z p+1‖^((n:R)⁻¹))-1|≤6*η/n:=by
 intro n η hη
 let y:=‖ev z p+1‖^((n:R)⁻¹)/‖z‖
 have hn:(2:R)≤n:=by dsimp [n]; push_cast; linarith [castNN (α:=R) k]
 have hn0:0<(n:R):=by linarith
 have J:=exterior_radius_comparison hp hd hc hz hm h0 hfar hη
 change (n:R)*|y-1|≤2*η at J
 have hy:1/2≤y:=by
   nlinarith only [mlR hn (abs_nonneg (y-1)),neg_le_abs (y-1),hη,J]
 have hyp:0<y:=by linarith
 let U:=(n:Cc)*(ev z p+1)/(z*dval p z)
 have H:=exterior_polynomial_formula hp hd hc z hz hm h0 hfar
 have hR:=normPosIff.mpr hz
 have absU:|‖U‖-1|≤η/n:=by
   apply le_trans (by simpa only [norm_one] using abs_norm_sub_norm_le U 1:|‖U‖-1|≤‖U-1‖)
   apply H.trans
   dsimp only [η]
   rw [div_pow,divLeDivIff₀ (by positivity) hn0]
   field_simp
   nlinarith only [mulNN (sqNN A) (show 0≤(n:R)*(6*rExp 1+3) by positivity)]
 have eqn:(n:R)*‖ev z p+1‖/(‖dval p z‖*‖ev z p+1‖^((n:R)⁻¹))=‖U‖/y:=by
   dsimp only [U,y]; rw [normDiv,normMul,normMul,cNat]
   field_simp
 rw [eqn,div_sub_one hyp.ne',abs_div,absPos hyp]
 apply (divLeI hyp).mpr
 have L:=abs_sub_le (‖U‖) 1 y
 rw [abs_sub_comm 1 y] at L
 have hb:=(leDivI hn0).mp absU
 have hη0:0≤η:=by dsimp [η]; positivity
 apply (mulLeRCancel (a:=(n:R)) _ hn0)
 have hyη:=mlL hy hη0
 have heq:6*η/(n:R)*y*n=6*η*y:=by field_simp
 rw [heq]
 nlinarith only [mlR L hn0.le,hb,J,hyη]
end
section
open scoped Interval
theorem model_truncated_chord_error {n:ℕ} (hn:0<n) {r:R} (hr:0<r) (hr1:r≤1):
   let a:=-1-(n:R)⁻¹
   ∫⁻ t in Ioo (0:R) piR∩{t | r^n≤|2*sinR (t/2)|},
     eReal (|2*sinR (t/2)|^a)≤eReal (4*n/r):=by
 intro a
 have hnr:0<(n:R):=by exact_mod_cast hn
 have h1:1≤(n:R):=by exact_mod_cast hn
 have hinv:(n:R)⁻¹≤1:=inv_le_one_of_one_le₀ h1
 have hpow:0<r^n:=pow_pos hr _
 have hab:r^n≤piR:=(pow_le_one₀ hr.le hr1).trans (by linarith [piGtThr])
 let S:=Ioo (0:R) piR∩{t | r^n≤|2*sinR (t/2)|}
 have ha:a≤0:=by dsimp [a]; linarith [inv_pos.mpr hnr]
 have bounds (t:R) (ht:t∈Ioo (0:R) piR):t/2≤|2*sinR (t/2)|∧|2*sinR (t/2)|≤t:=by
   have hs:=Real.mul_le_sin (by linarith [ht.1]:0≤t/2) (by linarith [ht.2])
   have hsin:=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]:0≤t/2) (by linarith [ht.1,ht.2])
   rw [absNN (by positivity)]
   have hj:t≤piR*sinR (t/2):=by
     field_simp at hs; linarith
   constructor
   · linarith [mlR Real.pi_lt_four.le hsin]
   · linarith [Real.sin_le (by linarith [ht.1]:0≤t/2)]
 have sub:S⊆Icc (r^n) piR:=fun t ht=>⟨ht.2.trans (bounds t ht.1).2,ht.1.2.le⟩
 have hi:IgOn (fun t:R=>4*t^a) (Icc (r^n) piR):=by
   exact (continuousOn_const.mul (continuousOn_id.rpow_const (fun x hx=>Or.inl (hpow.trans_le hx.1).ne'))).integrableOn_compact isCompact_Icc
 have hS:MeasSet S:=msIoo.inter (msLe measCst (by fun_prop))
 have H:∫⁻ t in S,eReal (|2*sinR (t/2)|^a)≤∫⁻ t in Icc (r^n) piR,eReal (4*t^a):=by
   apply le_trans _ (lintegral_mono_set sub)
   apply setLIntegral_mono' hS
   intro t ht
   apply ofLe
   have h:=Real.rpow_le_rpow_of_nonpos (by linarith [ht.1.1]:0<t/2) (bounds t ht.1).1 ha
   rw [Real.div_rpow ht.1.1.le (by norm_num),divEqMulInv (t^a) ((2:R)^a),←rPowNeg (by norm_num:(0:R)≤2)] at h
   have h2:(2:R)^(-a)≤4:=by
     calc
       _≤(2:R)^(2:R):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [a]; linarith)
       _ = _:=by norm_num
   exact h.trans ((mlL h2 (rpowNN ht.1.1.le _)).trans_eq (mulComm ..))
 apply H.trans
 rw [←oRIntEqLintOR hi ((ae_restrict_mem msIcc).mono (fun t ht=>mulNN (by norm_num) (rpowNN (hpow.trans_le ht.1).le _)))]
 apply ofLe
 rw [intCMul,integral_Icc_eq_integral_Ioc,←intLe hab]
 have ha':a≠-1:=by dsimp [a]; linarith [inv_pos.mpr hnr]
 rw [integral_rpow (Or.inr ⟨ha',by rw [uIcc_of_le hab]; exact fun hx=>(not_le_of_gt hpow) hx.1⟩),
   show a+1=-(n:R)⁻¹ by dsimp [a]; ring]
 have heq:(r^n)^(-(n:R)⁻¹)=r⁻¹:=by
   rw [←Real.rpow_natCast r n,←Real.rpow_mul hr.le,show (n:R)*(-(n:R)⁻¹)=-1 by field_simp,Real.rpow_neg_one]
 rw [heq,div_neg,div_inv_eq_mul,divEqMulInv (4*(n:R)) r]
 nlinarith only [mulNN hnr.le (rpowNN piPos.le (-(n:R)⁻¹))]
end
end OMA.Erdos114HighDegree
namespace OMA.Erdos114Lemma4
theorem model_radial_length {n:ℕ} (hn:0<n) {A:Set R} (hA:MeasSet A):
 let p:CP:=X^n-1
 let e (t:R):=cExp ((t:Cc)*cI)
 lenμ (levelSet p∩{z:Cc | ‖z‖^n∈A}) =
 ∫⁻ t in Ioo (0:R) (2*piR)∩{t | ‖1+e t‖∈A},
  eReal (‖1+e t‖^(-((n-1:ℕ):R)/n)):=by
 classical
 intro p e
 have hp:p.Monic:=by dsimp [p]; rw [←C_1]; exact monic_X_pow_sub_C _ hn.ne'
 have hd:(degP p)=n:=by dsimp [p]; rw [←C_1,degXPowSubC]
 let Ω:={z:Cc | ‖z‖^n∈A}
 let T:={t:R | ‖1+e t‖∈A}
 have hm:MeasSet Ω:=hA.preimage (by fun_prop)
 have hT:MeasSet T:=hA.preimage (by dsimp [e]; fun_prop)
 rw [regional_arclength hn hp hd hm,inter_comm (Ioo _ _) T,←setLInd hT]
 apply lintegral_congr
 intro t
 let s:=(p-C (e t)).roots
 let g (z:Cc):=‖dval p z‖⁻¹
 have hnm (z) (hz:z∈s):‖z‖^n=‖1+e t‖:=by
  have H:=isRootMemRoots hz
  change (p-C (e t)).eval z=0 at H
  simp only [p,eval_sub,eval_pow,eval_X,eval_one,eval_C] at H
  rw [←normPow,show z^n=1+e t by linear_combination H]
 have hsum:=OMA.Erdos114HighDegree.model_fiber_sum hn (e t)
 change (s.map g).sum=_ at hsum
 change (s.map (Ω.indicator (fun z=>eReal (g z)))).sum=T.indicator _ t
 by_cases ht:t∈T
 · rw [indMem ht,←hsum,ofRealMultisetSumOfNonneg (fun v hv=>by
    obtain ⟨z,_,rfl⟩:=mMem.mp hv; exact invNN.mpr (nNN _)),mapMap]
   exact congrArg Multiset.sum (mapCongr rfl fun z hz=>indMem (show z∈Ω from by
    change ‖z‖^n∈A; rwa [hnm z hz]) _)
 · rw [indOut ht,mapCongr rfl (g:=fun _=>(0:ENN)) (fun z hz=>
    indOut (show z∉ Ω from by change ‖z‖^n∉ A; rwa [hnm z hz]) _)]
   simp
end OMA.Erdos114Lemma4
namespace OMA.Erdos114HighDegree
open OMA.Erdos114Lemma4
private theorem exteriorScalar {N D R L v t d:Rr}
 (hN:1≤N) (hD:0≤D) (hL:0<L) (hR:L≤R)
 (hsmall:D / L^2≤1/2)
 (hr:N * |t / R-1|≤2 * (D/R^2))
 (hspeed:|N*v/(d*t)-1|≤6*(D/R^2)/N)
 (hv:0<v) (ht:0<t):
 L-2*D/(N*L)≤t∧d⁻¹≤t/(N*v)+24*D/(N^2*v*t):=by
 have hRp:=hL.trans_le hR
 have hNp:0<N:=by linarith
 have hDR:D/R^2≤D/L^2:=by gcongr
 have hr':N * |t-R| * R≤2*D:=by
   rw [div_sub_one hRp.ne',abs_div,absPos hRp] at hr
   field_simp [hRp.ne'] at hr
   nlinarith only [hr]
 have lo:=mlR (mlL (neg_le_abs (t-R)) hNp.le) hRp.le
 have htl:R-2*D/(N*R)≤t:=by
   rw [sub_le_iff_le_add,←sub_le_iff_le_add',leDivI (mul_pos hNp hRp)]
   linarith only [lo,hr']
 constructor
 · have h:=divLeDivNNL (by positivity:0≤2*D) (mul_pos hNp hL) (by gcongr:N*L≤N*R)
   linarith
 · have ht2:t≤2*R:=by
     have hh:N*|t/R-1|≤1:=by linarith only [hr,hDR,hsmall]
     have:=(mlR hN (abs_nonneg (t/R-1)))
     have hh':t/R≤2:=by linarith [le_abs_self (t/R-1)]
     linarith [(divLeI hRp).mp hh']
   have he:=(abs_le.mp hspeed).2
   rw [show N*v/(d*t) = d⁻¹*(N*v/t) by ring] at he
   have hfac:=div_pos (mul_pos hNp hv) ht
   apply (mulLeRCancel (a:=N*v/t) _ hfac)
   have hsq:t^2≤4*R^2:=by nlinarith [mulNN (subNN.mpr ht2) (show 0≤2*R+t by positivity)]
   have herr:6*(D/R^2)/N≤24*D/(N*t^2):=by
     field_simp [hNp.ne',hRp.ne',ht.ne']
     nlinarith only [mlL hsq hD]
   calc
     _≤1+ 6*(D/R^2)/N:=by linarith only [he]
     _≤1+ 24*D/(N*t^2):=by linarith
     _ = _:=by field_simp
private theorem chordReflection (f:R→ ENN) {q:R} (hq:0<q):
    let v (x:R):=‖1+cExp ((x:Cc)*cI)‖
    let w (x:R):=|2*sinR (x/2)|
    ∫⁻ x in Ioo (0:R) (2*piR)∩{x | q≤v x},f (v x)≤
      2 * ∫⁻ x in Ioo (0:R) piR∩{x | q≤w x},f (w x):=by
 intro v w
 let S:=Ioo (0:R) piR∩{x | q≤w x}
 have eqp (x:R):v (x+piR) = w x:=by
   dsimp [v,w]
   rw [oRAdd,add_mul,expAdd,Complex.exp_pi_mul_I,mul_neg_one,
    ←sub_eq_add_neg,norm_sub_rev,mulComm (x:Cc),Complex.norm_exp_I_mul_ofReal_sub_one,rAbs]
 have eqm (x:R):v (piR-x) = w x:=by
   rw [show piR-x = -x+piR by ring,eqp]
   simp [w,neg_div]
 have sub:Ioo (0:R) (2*piR)∩{x | q≤v x}⊆
     (fun x=>piR-x) '' S∪(fun x=>x+piR) '' S:=by
   rintro x ⟨⟨h0,h2⟩,hv⟩
   rcases lt_trichotomy x piR with h | rfl | h
   · left
     refine ⟨piR-x,⟨⟨by linarith,by linarith⟩,?_⟩,by ring⟩
     change q≤w (piR-x)
     rwa [←eqm,sub_sub_cancel]
   · have hz:v piR = 0:=by simpa [w] using eqp 0
     exact False.elim ((not_le_of_gt hq) (hv.trans_eq hz))
   · right
     refine ⟨x-piR,⟨⟨by linarith,by linarith⟩,?_⟩,by ring⟩
     change q≤w (x-piR)
     rwa [←eqp,sub_add_cancel]
 apply (lintegral_mono_set sub).trans
 apply (lintegral_union_le _ _ _).trans
 rw [←(measurePreserving_add_right volμ piR).setLIntegral_comp_emb
     (measurableEmbedding_addRight _) (fun x=>f (v x)) S,
   ←(volμ.measurePreserving_sub_left piR).setLIntegral_comp_emb
     (by exact (Homeomorph.subLeft piR).measurableEmbedding) (fun x=>f (v x)) S]
 simp only [eqp,eqm,two_mul,S,le_refl]
private theorem regionalEnvelope {n:ℕ} (hn:0<n) {p:CP}
 (hp:p.Monic) (hd:(degP p) = n) {Ω:Set Cc} (hm:MeasSet Ω)
 (S:Set R) (hS:MeasSet S) (f:R→ R)
 (H:∀(θ:R) z,z∈Ω→ ev z p = cExp ((θ:Cc)*cI)→
 θ∈S∧(n:R)*‖dval p z‖⁻¹≤f θ):
 lenμ (levelSet p∩Ω)≤
 ∫⁻ θ in Ioo (0:R) (2*piR)∩S,eReal (f θ):=by
 classical
 rw [regional_arclength hn hp hd hm,inter_comm (Ioo _ _) S,←setLInd hS]
 apply lintegral_mono
 intro θ
 let s:=(p-C (cExp ((θ:Cc)*cI))).roots
 let g:=Ω.indicator (fun z=>eReal ‖dval p z‖⁻¹)
 have root (z) (hz:z∈s):ev z p = cExp ((θ:Cc)*cI):=by
   have hh:=isRootMemRoots hz
   exact subEqZero.mp (by simpa [IsRoot] using hh)
 change (s.map g).sum≤_
 by_cases hθ:θ∈S
 · rw [indMem hθ]
   have hn':0<(n:R):=by exact_mod_cast hn
   have hc:s.card = n:=by
     dsimp [s]
     rw [←(algSplit _).natDegree_eq_card_roots,degSubC,hd]
   have hb:=(s.map g).sum_le_card_nsmul (eReal (f θ/n)) (by
     intro x hx
     obtain ⟨z,hz,rfl⟩:=mMem.mp hx
     by_cases h:z∈Ω
     · rw [show g z = _ from indMem h _]
       apply ofLe
       rw [leDivI hn',mulComm]
       exact (H θ z h (root z hz)).2
     · simp [g,h])
   rw [cardMap,hc,nsmul_eq_mul,←ofReaNatCas,←ofMul (by positivity),
     show (n:R)*(f θ/n) = f θ by field_simp] at hb
   exact hb
 · rw [indOut hθ]
   apply le_of_eq
   rw [mapCongr rfl (g:=fun _=>(0:ENN)) (fun z hz=>
     indOut (show z∉ Ω from fun h=>hθ (H θ z h (root z hz)).1) _)]
   simp
theorem mass_exterior_length_comparison {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p) = k+3) (hc:p.coeff (k+2) = 0) {A L:Rr}
 (hm:mass p≤A)
 (h0:((k+3:ℕ):Rr)*‖1+ev 0 p‖^(((k+3:ℕ):Rr)⁻¹)≤A)
 (hL:0<L) (hL1:L≤1) (hfar:2*A≤L)
 (hsmall:(12*rExp 1+5)*A^2/L^2≤1/2):
 eReal (2*((k+3:ℕ):Rr)*L)+ lenμ (levelSet p∩{z | L≤‖z‖})≤
 levelLen (X^(k+3)-1)+ eReal (388*(12*rExp 1+5)*A^2/L):=by
 classical
 let n:=k+3
 let N:=(n:Rr)
 let D:=(12*rExp 1+5)*A^2
 let s:=L-2*D/(N*L)
 have hn:0<n:=by dsimp [n]; omega
 have hN:3≤N:=by dsimp [N,n]; push_cast; linarith [castNN (α:=Rr) k]
 have hNp:0<N:=by linarith
 have hD:0≤D:=by dsimp [D]; positivity
 change D/L^2≤1/2 at hsmall
 have hd2:=(divLeI (sqPosPos hL)).mp hsmall
 have hhal:L/2≤ s:=by
   dsimp only [s]; rw [le_sub_comm,divLeI (mul_pos hNp hL)]
   nlinarith only [hd2,mlR hN (sqNN L)]
 have hs:=(half_pos hL).trans_le hhal
 have hs1:s≤1:=by dsimp [s]; linarith only [hL1,divNN (by positivity:0≤2*D) (mul_pos hNp hL).le]
 let v (θ:Rr):=‖1+cExp ((θ:Cc)*cI)‖
 let S:={θ | s^n≤v θ}
 let a:=-((n-1:ℕ):Rr)/N
 let b:=-1-N⁻¹
 let c:=24*D/N
 have hc0:0≤c:=by dsimp [c]; positivity
 have hS:MeasSet S:=msLe measCst (by dsimp [v]; fun_prop)
 have point (θ:Rr) (z:Cc) (hzL:L≤‖z‖) (hzp:ev z p = cExp ((θ:Cc)*cI)):
     θ∈S∧N*‖dval p z‖⁻¹≤(v θ)^a+ c*(v θ)^b:=by
   let R:=‖z‖
   let t:=(v θ)^N⁻¹
   have hR:0<R:=hL.trans_le hzL
   have hz:=normPosIff.mp hR
   have hvz:‖ev z p+1‖ = v θ:=by rw [hzp,add_comm]
   have heta:(12*rExp 1+5)*(A/‖z‖)^2 = D/R^2:=by dsimp [D,R]; ring
   have he:(12*rExp 1+5)*(A/‖z‖)^2≤1/2:=by
     rw [heta]; exact (divLeDivNNL hD (sqPosPos hL) (by gcongr)).trans hsmall
   have hr:=exterior_radius_comparison hp hd hc hz hm h0 (hfar.trans hzL) he
   have hv:=exterior_inverse_speed_comparison hp hd hc hz hm h0 (hfar.trans hzL) he
   rw [heta,hvz] at hr hv
   change N*|t/R-1|≤2*(D/R^2) at hr
   have hv0:0<v θ:=by
     by_contra! hh
     have hzr:=le_antisymm hh (nNN _)
     have ht0:t = 0:=by simp [t,hzr,Real.zero_rpow (inv_pos.mpr hNp).ne']
     rw [ht0,zero_div,zero_sub,abs_neg,abs_one,mul_one] at hr
     linarith only [hr,heta ▸ he,hN]
   have ht:=Real.rpow_pos_of_pos hv0 N⁻¹
   obtain ⟨hcut,hbound⟩:=exteriorScalar (by linarith:1≤N) hD hL hzL hsmall hr hv hv0 ht
   constructor
   · exact (powLeL hs.le hcut n).trans_eq (rpowInvCastPow hv0.le hn.ne')
   · have hsub:((n-1:ℕ):Rr) = N-1:=by dsimp [N]; rw [castSub hn,castOne]
     have ha:(v θ)^a = t/(v θ):=by
       dsimp only [a,t]; rw [hsub,show -(N-1)/N=N⁻¹-1 by field_simp; ring]
       rw [Real.rpow_sub hv0,Real.rpow_one]
     have hb:(v θ)^b = 1/(v θ*t):=by
       dsimp only [b,t]; rw [show -1-N⁻¹=-(1+N⁻¹) by ring,rPowNeg hv0.le,Real.rpow_add hv0,Real.rpow_one,one_div]
     rw [ha,hb]
     apply (mlL hbound hNp.le).trans_eq
     dsimp [c]; field_simp
 let T:=Ioo (0:Rr) (2*piR)∩S
 have H:=regionalEnvelope hn hp hd (Ω:={z:Cc | L≤‖z‖})
   (msLe measCst contNorm.measurable) S hS
   (fun θ=>(v θ)^a+c*(v θ)^b) point
 have integralSplit:(∫⁻ θ in T,eReal ((v θ)^a+c*(v θ)^b)) =
     (∫⁻ θ in T,eReal ((v θ)^a))+ eReal c * ∫⁻ θ in T,eReal ((v θ)^b):=by
   have split (θ:Rr):=ofReaAdd (rpowNN (show 0≤v θ from nNN _) a)
     (mulNN hc0 (rpowNN (show 0≤v θ from nNN _) b))
   simp_rw [split,ofMul hc0]
   rw [lintegral_add_left (by dsimp [v]; fun_prop),lintegral_const_mul' _ _ realFin]
 have hmod:=model_radial_length hn (A:=Ici (s^n)) measurableSet_Ici
 have hset:{z:Cc | ‖z‖^n∈Ici (s^n)} = {z:Cc | s≤‖z‖}:=by
   ext z
   exact pow_le_pow_iff_left₀ hs.le (nNN _) hn.ne'
 change lenμ (levelSet (X^n-1)∩_) = ∫⁻ θ in T,eReal ((v θ)^a) at hmod
 rw [hset] at hmod
 have herr:=(chordReflection (fun x=>eReal (x^b)) (pow_pos hs n)).trans
   (mlL (model_truncated_chord_error hn hs hs1) (show (0:ENN)≤2 from zero_le))
 change (∫⁻ θ in T,eReal ((v θ)^b))≤2*eReal (4*n/s) at herr
 change _≤∫⁻ θ in T,_ at H
 rw [integralSplit,←hmod] at H
 have Herr:eReal c * (∫⁻ θ in T,eReal ((v θ)^b))≤eReal (192*D/s):=by
   apply (mlL herr (show 0≤eReal c from zero_le)).trans_eq
   rw [←ENNReal.ofReal_ofNat (n:=2),←ofMul (by norm_num),←ofMul hc0]
   congr 1
   change 24*D/N*(2*(4*N/s)) = 192*D/s
   field_simp; ring
 have hb:=model_exterior_length_budget hn hs1
 have heq:2*N*L=2*N*s+4*D/L:=by dsimp [s]; field_simp; ring
 have hsum:=addLeAdd (addLeAdd (le_refl (eReal (2*N*s))) (H.trans (addLeAdd le_rfl Herr))) (le_refl (eReal (4*D/L)))
 change eReal (2*N*L)+_≤_
 rw [heq,ofReaAdd (by positivity) (by positivity)]
 have cost:192*D/s+4*D/L≤388*D/L:=by
   have hh:=divLeDivNNL (by positivity:0≤192*D) (half_pos hL) hhal
   exact (addLeAdd hh (le_refl (4*D/L))).trans_eq (by ring)
 calc
   _≤(eReal (2*N*s)+lenμ (levelSet (X^n-1)∩{z | s≤‖z‖}))+
        (eReal (192*D/s)+eReal (4*D/L)):=by convert hsum using 1 <;> ac_rfl
   _≤_:=by
     apply addLeAdd hb
     rw [←ofReaAdd (by positivity) (by positivity)]
     exact ofLe (cost.trans_eq (by dsimp [D]; ring))
open Filter Metric in
noncomputable def criticalFactor (s:Multiset Cc):CP:=
  (s.map (fun c=>1-C c*X)).prod
private theorem criticalFactorEval (s:Multiset Cc) (x:Cc):
 (criticalFactor s).eval x = (s.map (fun c=>1-c*x)).prod:=by
 induction s using inductionM with
 | empty=>simp [criticalFactor]
 | cons c s ih=>
   rw [show criticalFactor (c::ₘs) = (1-C c*X)*criticalFactor s by simp [criticalFactor]]
   simp [ih]
theorem criticalFactor_mean (s:Multiset Cc):
 0≤circAvg (fun x=>logR ‖(criticalFactor s).eval x‖) 0 1:=by
 let g:=criticalFactor s
 have h0:g.coeff 0 = 1:=by simp [g,coeff_zero_eq_eval_zero,criticalFactorEval]
 change 0≤g.logMahlerMeasure
 rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure]
 apply Real.log_nonneg
 simpa [h0] using g.norm_coeff_le_choose_mul_mahlerMeasure 0
theorem criticalFactor_variation (s:Multiset Cc) {z w:Cc} (hz:z≠0)
 (hw:w≠0) {d:R} (hd:0<d) (hsep:∀c∈s,d≤‖w-c‖)
 (hsmall:(s.map norm).sum*(‖z-w‖/(‖z‖*d))≤1/2):
 ‖(criticalFactor s).eval z⁻¹/(criticalFactor s).eval w⁻¹-1‖≤
 2*((s.map norm).sum*(‖z-w‖/(‖z‖*d))):=by
 let v (c:Cc):=c*(z-w)/(z*(w-c))
 let X:=‖z-w‖/(‖z‖*d)
 have fact (t:Multiset Cc) (ht:∀c∈t,d≤‖w-c‖):
     (criticalFactor t).eval z⁻¹/(criticalFactor t).eval w⁻¹ = (t.map (fun c=>1+v c)).prod∧
       ((t.map v).map norm).sum≤(t.map norm).sum*X:=by
   induction t using inductionM with
   | empty=>simp [criticalFactor]
   | cons c t ih=>
     have hc:=ht c (inHead ..)
     have hc0:=normPosIff.mp (hd.trans_le hc)
     obtain ⟨hi,hj⟩:=ih fun a ha=>ht a (inCons ha)
     have eqc:(1-c*z⁻¹)/(1-c*w⁻¹)=1+v c:=by
       dsimp [v]
       rw [show 1-c*z⁻¹=(z-c)/z by field_simp,show 1-c*w⁻¹=(w-c)/w by field_simp]
       field_simp
       ring
     have hv:‖v c‖≤‖c‖*X:=by
       dsimp [v,X]
       rw [normDiv,normMul,normMul,←mul_div_assoc]
       exact divLeDivNNL (by positivity) (mul_pos (normPosIff.mpr hz) hd) (by gcongr)
     rw [criticalFactorEval,criticalFactorEval] at hi ⊢
     simp only [mCons,pCons,sCons,add_mul]
     exact ⟨by rw [mul_div_mul_comm,eqc,hi]; ring,addLeAdd hv hj⟩
 obtain ⟨hp,hv⟩:=fact s hsep
 have H:=(productQuadraticError (s.map v) (hv.trans hsmall)).1
 rw [mapMap] at H
 rw [hp]
 exact H.trans (mlL hv (by norm_num))
theorem derivative_criticalFactor {p:CP} {k:ℕ} (hp:p.Monic)
 (hd:(degP p)=k+1) {z:Cc} (hz:z≠0):
 dval p z = ((k+1:ℕ):Cc)*z^k*(criticalFactor (dP p).roots).eval z⁻¹:=by
 have hf (s:Multiset Cc):(s.map (z-·)).prod=z^s.card*(criticalFactor s).eval z⁻¹:=by
   rw [criticalFactorEval]
   induction s using inductionM with
   | empty=>simp
   | cons c s ih=>
     simp only [mCons,pCons,cCons,pow_succ,ih]
     field_simp
 have h:=(algSplit (dP p)).eval_eq_prod_roots (x:=z)
 rw [leadDer,hp.leadingCoeff,OneMul,hd,hf,←(algSplit (dP p)).natDegree_eq_card_roots,degDer,hd] at h
 simpa [mul_assoc] using h
open Metric in
theorem strict_of_mass_region_bounds {p:CP} {k:ℕ} (hp:p.Monic)
    (hd:(degP p)=k+3) (hc:p.coeff (k+2)=0) {A L:R}
    (hm:mass p≤A) (h0:((k+3:ℕ):R)*‖1+ev 0 p‖^(((k+3:ℕ):R)⁻¹)≤A)
    (hL:0<L) (hL1:L≤1) (hfar:2*A≤L) (hsmall:(12*rExp 1+5)*A^2/L^2≤1/2)
    (e l ε:R) (hl:0<l):
    let n:=k+3
    let M:=mass p
    let D:=rootDispersion ((dP p).roots.filter (fun c=>‖c‖<10*e))
    let Q:=(((dP p).roots.filter (fun c=>10*e≤‖c‖)).map norm).sum
    let I:=lenμ (levelSet p∩disk 0 e)
    let J:=lenμ (levelSet p∩{z | ‖z‖∈Ioc e L})
    I.toReal≤2*n*e-l*D+ε→
    J.toReal+Q/2≤2*n*(L-e)+ε→
    2*ε+388*(12*rExp 1+5)*A^2/L< min l (1/4)*M→
    levelLen p<levelLen (X^n-1):=by
 intro n M D Q I J hi hj herr
 let O:=lenμ (levelSet p∩{z | L≤‖z‖})
 have hn:0<n:=by dsimp [n]; omega
 have hf:=(lemniscateLength_lt_top hn hp hd).ne
 have modelMonic:(X^n-1:CP).Monic:=by rw [←C_1]; exact monic_X_pow_sub_C _ hn.ne'
 have modelDeg:(X^n-1:CP).natDegree=n:=by rw [←C_1,degXPowSubC]
 have hmf:=(lemniscateLength_lt_top hn modelMonic modelDeg).ne
 have finite (S:Set Cc):lenμ (levelSet p∩S)≠⊤:=
   (μMono interL).trans_lt (lt_top_iff_ne_top.mpr hf) |>.ne
 have hfI:I≠⊤:=finite _
 have hfJ:J≠⊤:=finite _
 have hfO:O≠⊤:=finite _
 have sum:levelLen p≤I+J+O:=by
   apply le_trans _ ((measure_union_le _ _).trans (addLeAdd (measure_union_le _ _) le_rfl))
   apply μMono
   intro z hz
   rcases le_or_gt ‖z‖ e with h | h
   · exact Or.inl (Or.inl ⟨hz,by simpa using h⟩)
   rcases le_or_gt ‖z‖ L with h' | h'
   · exact Or.inl (Or.inr ⟨hz,h,h'⟩)
   · exact Or.inr ⟨hz,h'.le⟩
 have total:=toRLe (addNeTop.mpr ⟨addNeTop.mpr ⟨hfI,hfJ⟩,hfO⟩) sum
 rw [tRAdd (addNeTop.mpr ⟨hfI,hfJ⟩) hfO,tRAdd hfI hfJ] at total
 have outer:=mass_exterior_length_comparison hp hd hc hm h0 hL hL1 hfar hsmall
 change eReal (2*n*L)+O≤levelLen (X^n-1)+eReal _ at outer
 have ho:=toRLe (addNeTop.mpr ⟨hmf,realFin⟩) outer
 rw [tRAdd realFin hfO,tRAdd hmf realFin,
   realOf (by positivity),realOf (by positivity)] at ho
 have loss:=critical_mass_dispersion_split (k:=k+1) hp hd hc (10*e)
 change M≤D+2*(((dP p).roots.filter (fun c=>¬ ‖c‖<10*e)).map norm).sum at loss
 simp only [not_lt] at loss
 change M≤D+2*Q at loss
 have hD:0≤D:=sumNN fun x hx=>by
   obtain ⟨y,_,rfl⟩:=mMem.mp hx; exact nNN _
 have hQ:0≤Q:=sum_norm_nonneg _
 apply (ENNReal.toReal_lt_toReal hf hmf).mp
 have h:=mlL loss (le_min hl.le (by norm_num:(0:R)≤1/4))
 nlinarith only [h,hi,hj,ho,herr,total,
   mlR (min_le_left l (1/4)) hD,
   mlR (minLeR l (1/4)) hQ]
open Metric in
open Metric in
theorem radial_transversality_and_excess {v q:Cc} {N ε:R}
 (hv:‖v‖=1) (hN:0<N) (h:‖(N:Cc)*(v+1)/q-1‖≤ε)
 (hε:ε≤1/2) (hsmall:‖v+1‖+2*ε<1):
 (v/q).im≠0∧
 |sinR (argC (v/q))|⁻¹≤1+(‖v+1‖+2*ε)^2*|sinR (argC (v/q))|⁻¹:=by
 have hv1:v+1≠0:=by
   intro hh; simp [hh] at h; linarith
 have hb:=perturbed_phase_cosine hv hv1 h hε
 rw [show v/(v+1)*((N:Cc)*(v+1)/q)=(N:Cc)*(v/q) by field_simp,Complex.arg_real_mul _ hN] at hb
 let t:=argC (v/q)
 let d:=‖v+1‖+2*ε
 have hd:0≤d:=(abs_nonneg _).trans hb
 have hc:(cosR t)^2≤d^2:=by
   simpa only [sq_abs] using powLeL (abs_nonneg _) hb 2
 have hu:|sinR t|^2+(cosR t)^2=1:=by rw [sq_abs,Real.sin_sq_add_cos_sq]
 have hsin:0 < |sinR t|:=by
   by_contra! hz
   have hh:=le_antisymm hz (abs_nonneg _)
   nlinarith only [hu,hc,hh,mul_pos (sub_pos.mpr hsmall) (show 0<1+d by linarith)]
 refine ⟨fun hz=>hsin.ne' (by simp [t,Complex.sin_arg,hz]),?_⟩
 change |sinR t|⁻¹≤1+d^2*|sinR t|⁻¹
 apply (mulLeRCancel (a:=|sinR t|) _ hsin)
 rw [add_mul,mul_assoc,inv_mul_cancel₀ hsin.ne',mul_one,OneMul]
 have h1:=abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩
 nlinarith only [hu,hc,mulNN (abs_nonneg (sinR t)) (subNN.mpr h1)]
open Metric Filter in
theorem strict_of_small_mass_annulus:
    ∃u:Rr,0<u∧u≤1/8∧∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→ (degP p)=n→
    p.coeff (n-1)=0→ (ev 0 p).im=0→ (ev 0 p).re≤0→
    (∀z,dval p z=0→ z∈levelSet p)→
    let M:=mass p
    let e:=u^2*M
    let L:=M/u
    let Q:=(((dP p).roots.filter (fun c=>10*e≤‖c‖)).map norm).sum
    0<M→ M≤u→
    lenμ.real (levelSet p∩{z | ‖z‖∈Ioc e L})+ Q/2≤2*n*(L-e)+u*M→
    levelLen p<levelLen (X^n-1):=by
 obtain ⟨l,hl,B,hB,inner⟩:=mass_scale_inner_length
 let V:=4*rExp 1
 let K:=12*rExp 1+5
 let C:=2*(B+1)+388*K*V^2
 let g:=min l (1/4)
 have hV:1≤V:=by dsimp [V]; linarith [Real.one_le_exp (by norm_num:(0:Rr)≤1)]
 have hK:1≤K:=by dsimp [K]; linarith [expPos 1]
 have hC:0<C:=by dsimp [C,K,V]; positivity
 have hg:0<g:=lt_min hl (by norm_num)
 let u:=min (1/8) (g/(2*C))
 have hu:0<u:=lt_min (by norm_num) (div_pos hg (by positivity))
 have hu1:u≤1/8:=min_le_left ..
 have huC:u*C≤g/2:=by
   have h:=(leDivI (show 0<2*C by positivity)).mp (minLeR (1/8) (g/(2*C)))
   linarith only [h]
 have hkv:K*V^2*u≤1/4:=by
   have h:K*V^2≤C:=by dsimp [C]; nlinarith [show 0≤K*V^2 by positivity]
   linarith [mlR h hu.le,minLeR l (1/4:Rr)]
 refine ⟨u,hu,hu1,?_⟩
 filter_upwards [inner hu hu1,evenGeAtT 3,
   (tendNatAtTAtT (R:=Rr)).eventually_ge_atTop (1+l/u^2)] with n hi hn hlarge
 intro p hp hd hc him hre hcrit M e L Q hM hMu hmid
 obtain ⟨k,rfl⟩:∃k,n=k+3:=⟨n-3,by omega⟩
 have hL:0<L:=div_pos hM hu
 have her:e≤1/2:=by
   have h:=mlL hMu (sqNN u)
   dsimp only [e]
   nlinarith [mlR hu1 (sqNN u),sqNN (1/8-u),mulNN hu.le (subNN.mpr hu1)]
 have hsA:=origin_size_le_mass (k:=k+2) (by omega) hp hd him hre hcrit
 have h0:((k+3:ℕ):Rr)*‖1+ev 0 p‖^(((k+3:ℕ):Rr)⁻¹)≤V*M:=by
   convert hsA using 1; push_cast; simp [one_div]; ring_nf
 have hf:2*(V*M)≤L:=by
   apply (leDivI hu).mpr
   have h:V≤K*V^2:=by nlinarith [mulNN (subNN.mpr hK) (sqNN V),sqNN (V-1)]
   nlinarith only [mlR (show V*u≤1/4 from (mlR h hu.le).trans hkv) hM.le,hM]
 have heq:K*(V*M)^2/L^2 = K*V^2*u^2:=by dsimp [L]; field_simp
 have hsM:K*(V*M)^2/L^2≤1/2:=by
   rw [heq]; nlinarith only [mlR hkv hu.le,hu1]
 let t:=(dP p).roots.filter (fun c=>‖c‖<10*e)
 have Dt:rootDispersion t≤2*M:=by
   have h:=sumDistShift t (rootMean t) 0
   simp only [sub_zero,zero_sub,norm_neg,cardMulNormMean] at h
   have hsum:=normMulSumLe t
   have hle:(t.map norm).sum≤M:=sum_norm_mono (Multiset.filter_le ..)
   change (t.map (fun c=>‖c-rootMean t‖)).sum≤_
   linarith only [h,hsum,hle]
 have hpos:0≤2*((k+3:ℕ)-1:Rr)*e-l*rootDispersion t+B*u*M:=by
   have hdeg:l≤(((k+3:ℕ):Rr)-1)*u^2:=(divLeI (sqPosPos hu)).mp (by linarith only [hlarge])
   dsimp only [e]
   nlinarith only [mlR hdeg hM.le,mlL Dt hl.le,show 0≤B*u*M by positivity]
 have H:=toRLe realFin (hi p hp hd hM her)
 change _≤(eReal (2*((k+3:ℕ)-1:Rr)*e-l*rootDispersion t+B*u*M)).toReal at H
 rw [realOf hpos] at H
 apply strict_of_mass_region_bounds hp hd (by simpa using hc)
   (show M≤V*M by nlinarith only [mlR hV hM.le]) h0 hL ((divLeOne hu).mpr hMu) hf hsM e l ((B+1)*u*M) hl
 · change _≤2*((k+3:ℕ):Rr)*e-l*rootDispersion t+_
   nlinarith only [H,show 0≤u*M by positivity,show 0≤e by dsimp [e]; positivity]
 · change _+Q/2≤_
   change (lenμ (levelSet p∩{z | ‖z‖∈Ioc e L})).toReal+ Q/2≤_ at hmid
   nlinarith only [hmid,show 0≤B*u*M by positivity,show (B+1)*u*M=B*u*M+u*M by ring]
 · change 2*((B+1)*u*M)+388*K*(V*M)^2/L<g*M
   rw [show 2*((B+1)*u*M)+388*K*(V*M)^2/L=(u*C)*M by dsimp [L,C]; field_simp]
   exact mul_lt_mul_of_pos_right (lt_of_le_of_lt huC (half_lt_self hg)) hM
/- Energy is charged once per disjoint family in the exceptional-arc cover. -/
theorem disjoint_disk_derivative_budget {ι:Type*} (J:Finset ι)
    (a:ι→ Cc) {r:Rr} (hr:0≤ r) {p:CP} {n:ℕ} (hn:1≤ n)
    (hp:p.Monic) (hd:(degP p)=n)
    (hsep:(J:Set ι).PairwiseDisjoint (fun i=> disk (a i) r)) :
    (∑ i∈J,∫ z in disk (a i) r∩sublevel p 2,‖dval p z‖) ≤
      rSqrt (piR*n*4) * rSqrt (J.card*(r^2*piR)):=by
 classical
 let S i:=disk (a i) r∩sublevel p 2
 have hm i:MeasSet (S i):=
   msCBall.inter (isOpeLt p.continuous.norm contCst).measurableSet
 have hi i:IntegrableOn (fun z=> ‖dval p z‖) (S i):=
   (p.derivative.continuous.norm.continuousOn.integrableOn_compact
     (μ:=volμ) (isCompact_closedBall (a i) r)).mono_set interL
 have hs:(J:Set ι).PairwiseDisjoint S:=
   fun i h j k hij=> (hsep h k hij).mono interL interL
 let E:=⋃ i∈J,S i
 let U:=⋃ i∈J,disk (a i) r
 have sub:E⊆ U:=Set.iUnion₂_mono fun _ _=> interL
 have hu:isCom U:=J.finite_toSet.isCompact_biUnion fun i _=> isCompact_closedBall (a i) r
 have finite:volμ E≠⊤:=((μMono sub).trans_lt hu.measure_lt_top).ne
 have area:volμ.real E≤ J.card*(r^2*piR):=by
   apply (volRMono sub hu.measure_lt_top.ne).trans
   apply (measureReal_biUnion_finset_le J (fun i=> disk (a i) r)).trans
   simp [rea,clBallVol,realOf hr]
 have h:=OMA.Erdos114Lemma4.sublevel_first_derivative_bound hn hp hd (by norm_num:(0:Rr)≤2)
   (Set.iUnion₂_subset fun _ _=> (interR:S _⊆ sublevel p 2)) finite
 rw [← integral_biUnion_finset J (fun i _=> hm i) hs (fun i _=> hi i)]
 have hh:=h.trans (mulLeMulOfNNL (sqrLeSqr area) (sqrtNN _))
 norm_num only [show (2:Rr)^2=4 by norm_num] at hh
 exact hh

/- Each point in a dyadic shell is charged to a disk of radius at most twice its distance. -/
theorem unit_disk_family_length:∃ C:Rr,0≤ C ∧
    ∀ {n:ℕ},3≤ n→ ∀ p:CP,p.Monic→ (degP p)=n →
    ∀ {r:Rr},0<r→ 4*r≤ 1→ ∀ (S:Finset Cc),(∀ a∈S,‖a‖=1) →
    (S:Set Cc).PairwiseDisjoint (fun a=> disk a r) →
    let k:=(Nat.log 2 n+1)*2
    let M:=mass p
    let T:=(n:Rr)*r^2*piR+16*piR*r+M*((piR+k*(4*piR))/(n/4))
    lenμ (levelSet p∩⋃ a∈S,disk a r) ≤
      eReal (S.card*(4*n*r^2+4*M*r+C*T)+
        C*(rSqrt (piR*n*4)*rSqrt (S.card*(r^2*piR)))):=by
 obtain ⟨C,hC,H⟩:=off_center_disk_integral_bound
 refine ⟨C,hC,?_⟩
 intro n hn p hp hd r hr hr1 S hS hdis k M T
 let D (a:Cc):=∫ z in disk a r∩sublevel p 2,‖dval p z‖
 let A:=4*(n:Rr)*r^2+4*M*r+C*T
 have hA:0≤ A:=by dsimp [A,T,M]; have:=massNonneg p; positivity
 have L a (ha:a∈S):lenμ (levelSet p∩disk a r)≤ eReal (A+C*D a):=by
   have h:=H hn p hp hd hr (hr1.trans_eq (hS a ha).symm)
   apply h.trans
   rw [hS a ha]
   apply ofLe
   dsimp only [A,T,D,k,M,mass]
   simp only [div_one]
   exact le_of_eq (by ring)
 have e:=disjoint_disk_derivative_budget S id hr.le (by omega:1≤ n) hp hd hdis
 have rsum:∑ a∈S,eReal (A+C*D a)=eReal (S.card*A+C*∑ a∈S,D a):=by
   have pos (a:Cc):0≤ A+C*D a:=addNN hA (mulNN hC (intNN fun _=> norm_nonneg _))
   rw [← ofReaSumOfNN (fun a _=> pos a),sumAddDis,
     ← mulSum,sumCst,nsmul_eq_mul]
 calc
   _=lenμ (⋃ a∈S,levelSet p∩disk a r):=by simp only [inter_iUnion]
   _≤ ∑ a∈S,lenμ (levelSet p∩disk a r):=measure_biUnion_finset_le _ _
   _≤ ∑ a∈S,eReal (A+C*D a):=sumLe L
   _≤ _:=by rw [rsum]; exact ofLe (addLeAdd le_rfl (mlL e hC))

theorem shifted_eval_small_on_inner_disk {A:Rr} (hA:1≤ A) :
    ∀ᶠ n:ℕ in atTop,∀ p:CP,p.Monic→ (degP p)=n →
    ∀ {e:Rr},0<e→ e≤ 3/4→ mass p≤ A*e →
    (n:Rr)*‖1+p.eval 0‖^((n:Rr)⁻¹)≤ A*e →
    ∀ z:Cc,‖z‖≤ 3/4→ ‖p.eval z+1‖≤ 1/n:=by
 let b:Rr:=3/4
 have hb:0<b:=by norm_num [b]
 have hb1:b<1:=by norm_num [b]
 have lim:=(tendsto_self_mul_const_pow_of_lt_one hb.le hb1).add
   ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hb.le hb1).const_mul (rExp A))
 filter_upwards [evenGeAtT 1,
   (tendNatAtTAtT (R:=Rr)).eventually_ge_atTop A,
   lim.eventually_lt_const (by simp:0+ rExp A*0<1)] with n hn hlarge hlim
 intro p hp hd e he heb hM h0 z hz
 obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
 let N:Rr:=(k+1:ℕ)
 have hN:0<N:=by dsimp [N]; positivity
 have hor:‖p.eval 0+1‖≤ b^(k+1):=by
   rw [add_comm,←rpowInvCastPow (nNN _) (by omega:k+1≠0)]
   apply powLeL (rpowNN (nNN _) _)
   exact le_of_mul_le_mul_left (h0.trans (mulLeMul hlarge heb he.le hN.le)) hN
 have hh:=shiftedEvalBound hp hd hb (hM.trans (mlL heb (by linarith))) hor z hz
 apply hh.trans
 apply (leDivI hN).mpr
 change N*b^(k+1)+rExp A*(N^2*b^(k+1))<1 at hlim
 change (1+((k:Rr)+1)*rExp A)*b^(k+1)*N≤ 1
 have eqn:(k:Rr)+1=N:=by simp [N]
 rw [eqn]
 linarith only [hlim,show (1+N*rExp A)*b^(k+1)*N=
   N*b^(k+1)+rExp A*(N^2*b^(k+1)) by ring]

theorem radial_transversality_of_shifted_value {A:Rr} (hA:1≤ A) :
    ∃ K:Rr,1≤ K∧∀ᶠ n:ℕ in atTop,∀ p:CP,p.Monic→ (degP p)=n →
    ∀ {e d:Rr},0<d→ d≤ e→ 2*K*e≤ n*d →
    0< mass p→ mass p≤ A*e →
    (n:Rr)*‖1+p.eval 0‖^((n:Rr)⁻¹)≤ A*e →
    ∀ z∈levelSet p,e≤ ‖z‖→ ‖z‖≤ A*e→ ‖p.eval z+1‖≤ 1/n →
    (∀ c∈p.derivative.roots,d≤ ‖z-c‖) →
    let v:=p.eval z/(z*dval p z)
    v.im≠0∧|sinR (argC v)|⁻¹ ≤
      1+(K*e/(n*d))^2*|sinR (argC v)|⁻¹:=by
 let D:=(8+(rExp 1)^2)*A^2
 let K:=1+2*D+4*A
 have hD:0≤ D:=by dsimp [D]; positivity
 have hK:1≤ K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 filter_upwards [evenGeAtT 2,
   (tendNatAtTAtT (R:=Rr)).eventually_ge_atTop (rExp 1*A)] with n hn hbig
 intro p hp hd e d hdpos hde hcut hmass hM h0 z hv hze haz hval hdist v
 have he:=hdpos.trans_le hde
 obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
 have hk:0<k:=by omega
 let N:Rr:=(k+1:ℕ)
 have hN:0<N:=by dsimp [N]; positivity
 have hNd:=mul_pos hN hdpos
 have hz:=he.trans_le hze
 have hzreg:dval p z≠0:=by
   intro h
   have hp':p.derivative≠0:=by
     intro hzero; have hh:=congrArg Polynomial.natDegree hzero
     rw [degDer,hd] at hh; simp at hh; omega
   have:=hdist z ((inRoots hp').mpr h)
   simp at this; linarith
 have hNk:N≤ 2*k:=by dsimp [N]; push_cast; exact_mod_cast (by omega:k+1≤2*k)
 change 2*K*e≤ N*d at hcut
 have small:2*mass p≤ k*d:=by
   have hKA:2*A≤ K:=by dsimp [K]; linarith
   nlinarith only [hM,hcut,mlR hNk hdpos.le,mlR hKA he.le]
 have heA:rExp 1*(A*e)≤ N*‖z‖:=by
   nlinarith only [mlR hbig he.le,mlL hze hN.le]
 have err:=intermediate_polynomial_formula hk hp hd z (normPosIff.mp hz) hzreg
   hdpos hdist hmass small hM (by linarith [mul_pos (lt_of_lt_of_le zLtOne hA) he]) (hde.trans hze) h0 heA
 let t:=D*e/(N*d)
 have bound:‖((k+1:ℕ):Cc)*(p.eval z+1)/(z*dval p z)-1‖≤ t:=by
   apply err.trans
   apply (divLeDivIff₀ (by positivity) hNd).mpr
   dsimp only [D]
   have HH:=mlL hze (show 0≤ D*e*(N*d) by positivity)
   dsimp only [D] at HH
   change _≤ _ 
   nlinarith only [HH]
 have ht:0≤ t:=by dsimp [t]; positivity
 have hs:‖p.eval z+1‖+2*t≤ K*e/(N*d):=by
   apply (leDivI hNd).mpr
   have hvn:=(leDivI hN).mp hval
   have ht':=(divMulCan₀ (D*e) hNd.ne')
   change t*(N*d)=D*e at ht'
   have hD':1+2*D≤ K:=by dsimp [K]; linarith
   nlinarith only [mlR hvn hdpos.le,ht',hde,mlR hD' he.le]
 have hhalf:K*e/(N*d)≤ 1/2:=(divLeI hNd).mpr (by linarith only [hcut])
 obtain ⟨reg,speed⟩:=radial_transversality_and_excess hv hN bound
   (by linarith [hs.trans hhalf,norm_nonneg (p.eval z+1)]) (lt_of_le_of_lt (hs.trans hhalf) (by norm_num))
 refine ⟨reg,speed.trans ?_⟩
 apply addLeAdd le_rfl
 apply mul_le_mul_of_nonneg_right _ (by positivity)
 exact powLeL (by positivity) hs 2

noncomputable def annulusCenters (p:CP) (e b s:Rr):Finset Cc:=
  p.derivative.roots.toFinset.filter fun c=> e/2≤ ‖c‖∧‖c‖≤ b+s

private theorem annulus_centers_card {p:CP} {A e b s:Rr} (he:0<e)
    (hM:mass p≤ A*e):((annulusCenters p e b s).card:Rr)≤ 2*A:=by
 classical
 let S:=annulusCenters p e b s
 have sub:S.val≤ p.derivative.roots:=by
   dsimp [S,annulusCenters]
   exact (Multiset.filter_le _ _).trans (Multiset.dedup_le _)
 obtain ⟨t,ht⟩:=exists_add_of_le sub
 have H:(∑ c∈S,e/2)≤ ∑ c∈S,‖c‖:=sumLe (fun c hc=> (Finset.mem_filter.mp hc).2.1)
 have W:(∑ c∈S,‖c‖)≤ mass p:=sum_norm_mono (by rw [ht]; exact Multiset.le_add_right ..)
 rw [sumCst,nsmul_eq_mul] at H
 apply mulLeRCancel (a:=e) _ he
 change (S.card:Rr)*e≤ _
 linarith only [H.trans (W.trans hM),show (S.card:Rr)*e=2*((S.card:Rr)*(e/2)) by ring,
   show 2*A*e=2*(A*e) by ring]

private theorem log_degree_cost {x:Rr} (hx:0<x) :
    ∀ᶠ n:ℕ in atTop,((Nat.log 2 n+1:ℕ):Rr)/(n:Rr)≤ x:=by
 have hl:=(Real.tendsto_pow_logb_div_mul_add_atTop (b:=2) 1 0 1 OneNeZero).comp
   (tendNatAtTAtT (R:=Rr))
 have h:Tendsto (fun n:ℕ=> Real.logb 2 n/(n:Rr)) atTop (𝓝 0):=by simpa [compDef] using hl
 have h':Tendsto (fun n:ℕ=> (n:Rr)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendNatAtTAtT
 filter_upwards [(h.add h').eventually_lt_const (show (0:Rr)+0<x by linarith),evenGeAtT 1] with n hlim hn
 have hn':0<(n:Rr):=by exact_mod_cast hn
 have hlog:=Real.natLog_le_logb n 2
 norm_num at hlog
 change Real.logb 2 n/n+(n:Rr)⁻¹<x at hlim
 push_cast
 rw [add_div,one_div]
 exact LeLt ((addLeAdd (divLeDivNNR hlog hn'.le) le_rfl).trans_lt hlim)

private theorem radial_strip_estimate {p:CP} {n:ℕ} {U V:Set R} {E:Set Cc}
 (hU:MeasSet U) (hV:MeasSet V) (hE:MeasSet E) (hp:E⊆levelSet p)
 (hr:∀z∈E,‖z‖∈U) (ht:∀z∈E,(p.eval z/(z*dval p z)).im≠0)
 (d:R→ℕ) (count:∀r∈U,∃F:Finset Cc,F.card+d r≤2*n∧E∩{z | ‖z‖=r}⊆F)
 {f g:R} (hf:0≤f) (hg:0≤g)
 (speed:∀z∈E,|sinR (argC (p.eval z/(z*dval p z)))|⁻¹ ≤
    1+f+V.indicator (fun _=>g) ‖z‖):
 lenμ E+(∫⁻ x in U,(d x:ENN))≤((2*n:ℕ):ENN)*(volμ U+eReal f*volμ U+eReal g*volμ V):=by
 classical
 let v:=V.indicator (fun _:R=>eReal g)
 let w (x:R):ENN:=1+eReal f+v x
 have meas:Measurable w:=by dsimp [w,v]; fun_prop (disch:=assumption)

 have dom (x:R) (h:x∈U):radialFiber p E x+(d x:ENN)≤((2*n:ℕ):ENN)*w x:=by
   obtain ⟨F,card,hF⟩:=count x h
   unfold radialFiber
   rw [tsum_eq_sum (s:=F) (fun z hz=>indOut (fun h=>hz (hF h)) _)]
   have sum:=sumLe (s:=F) (f:=(E∩{z:Cc | ‖z‖=x}).indicator (fun z=>eReal |sinR (argC (p.eval z/(z*dval p z)))|⁻¹)) (g:=fun _ : Cc=>w x) (fun z (_:z∈F)=>?_)
   · rw [sumCst,nsmul_eq_mul] at sum
     have cw:1≤w x:=by dsimp [w]; exact le_self_add.trans le_self_add
     have bound:(F.card:ENN)+(d x:ENN)≤((2*n:ℕ):ENN):=by exact_mod_cast card
     simpa only [add_mul,mul_one] using
       (addLeAdd sum (show (d x:ENN)≤(d x:ENN)*w x by simpa using mlL cw (zero_le:(0:ENN)≤d x))).trans (by simpa only [add_mul] using mlR bound (zero_le:_≤w x))
   by_cases he:z∈E∩{z | ‖z‖=x}
   · rw [indMem he]
     have b:=ofLe (speed z he.1)
     have eqn:‖z‖=x:=he.2
     rw [eqn] at b
     by_cases h':x∈V
     · simpa [w,v,indMem h',ENNReal.ofReal_add,hf,hg,show 0≤1+f by linarith] using b
     · simpa [w,v,indOut h',ENNReal.ofReal_add,hf] using b
   · simp [indOut he]

 obtain ⟨measE,area⟩:=transverse_radial_arclength hE hp ht
 have cut:∫⁻ x,radialFiber p E x=∫⁻ x in U,radialFiber p E x:=by
   rw [←lintInd hU]
   apply lintegral_congr
   intro x
   by_cases h:x∈U
   · rw [indMem h]
   · rw [indOut h]; exact ENNReal.tsum_eq_zero.mpr fun z=>indOut
       (fun (hh:z∈E∩{a:Cc | ‖a‖=x})=>h (hh.2 ▸ hr z hh.1)) _
 rw [area,cut,←lintegral_add_left measE]
 apply (setLIntegral_mono' hU dom).trans
 rw [lintegral_const_mul _ meas]
 apply mlL _ zero_le
 change (∫⁻ x in U,1+eReal f+V.indicator (fun _=>eReal g) x)≤_
 rw [lintegral_add_left measCst,lIntC,restAppUni,setLInd hV,lIntC,restAppUni]
 rw [add_mul,one_mul]
 gcongr
 exact interL



private theorem small_scale_disks {A ε:R} (hA:0≤A) (hε:0<ε):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→∀{q e:R},1≤q→(n:R)=q^8→
 0<e→mass p≤A*e→∀a:Cc,e/2≤‖a‖→lenμ (levelSet p∩disk a (e/q^5))≤eReal (ε*e):=by
 obtain ⟨C,hC,D⟩:=off_center_disk_integral_bound
 let B:=16+8*A+C*(24*piR+36*piR*A)
 have hB:0<B:=by dsimp [B]; positivity
 filter_upwards [evenGeAtT 3,(tendNatAtTAtT (R:=R)).eventually_gt_atTop ((max 16 (2*B/ε))^8),
   log_degree_cost (x:=ε/(2*B)) (by positivity)] with n hn hlarge hlog
 intro p hp hd q e hq heq he hm a ha
 have hqp:0<q:=by linarith
 have big:max 16 (2*B/ε)<q:=lt_of_pow_lt_pow_left₀ 8 hqp.le (heq ▸ hlarge)
 have q16:16≤q:=(le_max_left ..).trans big.le
 let r:=e/q^5
 have hr:0<r:=div_pos he (pow_pos hqp _)
 have r1:r≤e/q:=divLeDivNNL he.le hqp (by simpa using pow_le_pow_right₀ hq (by decide:1≤5))
 have hr4:4*r≤‖a‖:=by have h:=(leDivI hqp).mp r1; linarith [mlR q16 hr.le]
 let E:=disk a r∩sublevel p 2
 have vol:volμ.real E≤r^2*piR:=by
   apply (volRMono interL (isCompact_closedBall _ _).measure_lt_top.ne).trans_eq
   simp [Measure.real,clBallVol,tRMul,tRPow,realOf hr.le]
 have der:(∫ z in E,‖dval p z‖)≤2*piR*(e/q):=by
   apply (Erdos114Lemma4.sublevel_first_derivative_bound (by omega:1≤n) hp hd
     (by norm_num:(0:R)≤2) (E:=E) interR
     ((μMono (show E⊆disk a r from interL)).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne).trans
   apply (sq_le_sq₀ (by positivity) (by positivity)).mp
   rw [mul_pow,sqrtSq (by positivity),sqrtSq volRNN]
   apply (mlL vol (show 0≤piR*n*2^2 by positivity)).trans_eq
   rw [heq]; dsimp [r]; field_simp
 have nr:(n:R)*r^2≤e*(e/q):=by
   rw [show (n:R)*r^2=e^2/q^2 by rw [heq]; dsimp [r]; field_simp]
   exact (divLeDivNNL (sqNN e) hqp (by nlinarith:q≤q^2)).trans_eq (by ring)
 have ar:0<‖a‖:=by linarith
 have nra:(n:R)*r^2/‖a‖≤2*(e/q):=(divLeI ar).mpr (by nlinarith only [nr,mlR ha (divNN he.le hqp.le)])
 have ma:mass p*r/‖a‖≤2*A*(e/q):=(divLeI ar).mpr (by nlinarith only [mulLeMul hm r1 hr.le (mulNN hA he.le),mlR ha (mulNN hA (divNN he.le hqp.le))])
 let k:R:=((Nat.log 2 n+1:ℕ):R)
 have hk:1≤k:=by dsimp [k]; push_cast; linarith [show (0:R)≤Nat.log 2 n by positivity]
 have hnR:0<(n:R):=by exact_mod_cast (by omega:0<n)
 have logb:(piR+(((Nat.log 2 n+1)*2:ℕ):R)*(4*piR))/(n/4)≤36*piR*(k/n):=by
   push_cast; dsimp [k]; push_cast; field_simp; nlinarith [mlL hk piPos.le]
 have e4:=mulLeMul hm logb (by positivity) (by positivity)
 have cost:=mlL (addLeAdd (addLeAdd (addLeAdd der (mlR nra piPos.le)) (mlL r1 (show 0≤16*piR by positivity))) e4) hC
 have eqn:(n:R)/‖a‖*(r^2*piR)=n*r^2/‖a‖*piR:=by ring
 have e6:B/q<ε/2:=(div_lt_iff₀ hqp).mpr (by have:=((div_lt_iff₀ hε).mp ((le_max_right ..).trans_lt big)); linarith)
 have elog:B*(k/n)≤ε/2:=by change k/(n:R)≤ε/(2*B) at hlog; have:= (leDivI (by positivity:0<2*B)).mp hlog; linarith
 have bsmall:8+8*A+C*(20*piR)≤B:=by dsimp [B]; nlinarith only [mulNN hC piPos.le,mulNN (mulNN hC piPos.le) hA]
 have blog:C*(36*piR*A)≤B:=by dsimp [B]; nlinarith only [hA,mulNN hC piPos.le]
 apply (D hn p hp hd hr hr4).trans (ofLe ?_)
 change 4*n*r^2/‖a‖+4*mass p*r/‖a‖+C*((∫z in E,‖dval p z‖)+_+_+_)≤_
 rw [eqn]
 have el: B*(e/q)=(B/q)*e:=by ring
 nlinarith only [nra,ma,cost,mlR bsmall (divNN he.le hqp.le),mlR blog (mulNN he.le (show 0≤k/n by positivity)),mlR e6.le he.le,mlR elog he.le,el,
   show 4*(n:R)*r^2/‖a‖=4*(n*r^2/‖a‖) by ring,show 4*mass p*r/‖a‖=4*(mass p*r/‖a‖) by ring]

private theorem annulus_strip_budget {A η:R} (hA:1≤A) (hη:0<η):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→∀{e b:R},0<e→e≤b→b≤A*e→
 0< mass p→mass p≤A*e→(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A*e→
 (∀z:Cc,‖z‖≤b→‖p.eval z+1‖≤1/(n:R))→
 ∀d:R→ℕ,(∀x∈Ioc e b,∃F:Finset Cc,F.card+d x≤2*n∧levelSet p∩sphere 0 x⊆F)→
 lenμ (levelSet p∩{z:Cc | ‖z‖∈Ioc e b})+(∫⁻ x in Ioc e b,(d x:ENN))≤
 eReal (2*n*(b-e)+η*e):=by
 classical
 let δ:=η/(4*A+1)
 have hδ:0<δ:=div_pos hη (by linarith)
 obtain ⟨K,hK,reg⟩:=radial_transversality_of_shifted_value hA
 let B:=1+20*K^2*A
 have hB:0<B:=by dsimp [B]; positivity
 let T:=max 16 (max (2*K) (2*B/η))
 filter_upwards [reg,small_scale_disks (by linarith:0≤A) hδ,evenGeAtT 3,
   (tendNatAtTAtT (R:=R)).eventually_gt_atTop (T^8)] with n regular disks hn hlarge
 intro p hp hd e b he heb hb hm hM h0 small d count
 let N:R:=n
 have hnR:0<N:=by dsimp [N]; exact_mod_cast (by omega:0<n)
 let q:=N^((8:R)⁻¹)
 have hq:0<q:=Real.rpow_pos_of_pos hnR _
 have heq:N=q^8:=(Real.rpow_inv_natCast_pow hnR.le (by decide:8≠0)).symm
 have big:T<q:=lt_of_pow_lt_pow_left₀ 8 hq.le (heq ▸ hlarge)
 have q16:16≤q:=(le_max_left ..).trans big.le
 have qK:2*K≤q:=((le_max_left ..).trans (le_max_right ..)).trans big.le
 have q1:1≤q:=by linarith
 let r:=e/q^5
 let s:=e/q^3
 have hr:0<r:=div_pos he (pow_pos hq _)
 have hs:0<s:=div_pos he (pow_pos hq _)
 have hrs:r≤ s:=divLeDivNNL he.le (pow_pos hq _) (pow_le_pow_right₀ q1 (by decide:3≤5))
 have q3:q≤q^3:=by simpa using pow_le_pow_right₀ q1 (by decide:1≤3)
 have se:s≤e/2:=by dsimp [s]; rw [divLeI (pow_pos hq _)]; nlinarith only [mlL (show 2≤q^3 by linarith) he.le]
 let U:=Ioc e b
 let S:=annulusCenters p e b s
 let V:=⋃c∈S,Icc (‖c‖-s) (‖c‖+s)
 let D:=⋃c∈S,disk c r
 let F:=levelSet p∩{z:Cc | ‖z‖∈U}
 let E:=F \ D
 have card:(S.card:R)≤2*A:=annulus_centers_card he hM
 have hV:MeasSet V:=S.measurableSet_biUnion fun _ _=>msIcc
 have hF:MeasSet F:=(isClosed_eq p.continuous.norm contCst).measurableSet.inter (msIoc.preimage contNorm.measurable)
 have hE:MeasSet E:=hF.diff (S.measurableSet_biUnion fun _ _=>msCBall)
 have ct (x:R) (hx:x∈U):∃G:Finset Cc,G.card+d x≤2*n∧E∩{z | ‖z‖=x}⊆G:=by
   obtain ⟨G,h,hG⟩:=count x hx
   exact ⟨G,h,fun z hz=>hG ⟨hz.1.1.1,by simpa using hz.2⟩⟩
 let speed (z:Cc):=|sinR (argC (p.eval z/(z*dval p z)))|⁻¹
 have cut:2*K*e≤N*r:=by
   rw [show N*r=q^3*e by dsimp [r]; rw [heq]; field_simp]
   exact mlR (qK.trans q3) he.le
 have bound {z:Cc} (hz:z∈E) {u:R} (ru:r≤u) (us:u≤ s) (sep:∀c∈S,u≤‖z-c‖):
    (p.eval z/(z*dval p z)).im≠0∧speed z≤1+2*(K*e/(N*u))^2:=by
   have uc:=cut.trans (mlL ru hnR.le)
   have hu:=hr.trans_le ru
   have hzU:‖z‖∈Ioc e b:=hz.1.2
   obtain ⟨ht,h⟩:=regular p hp hd hu (us.trans (by linarith)) uc hm hM h0 z hz.1.1
     hzU.1.le (hzU.2.trans hb) (small z hzU.2) (by
       intro c hc
       by_cases mem:c∈S
       · exact sep c mem
       by_contra! bad
       apply mem
       have hh:=abs_le.mp ((abs_norm_sub_norm_le z c).trans bad.le)
       exact Finset.mem_filter.mpr ⟨memFin.mpr hc,⟨by linarith [hh.2,hzU.1],by linarith [hh.1,hzU.2]⟩⟩)
   let x:=K*e/(N*u)
   change speed z≤1+x^2*speed z at h
   have hx:0≤x:=by dsimp [x]; positivity
   have hx':x≤1/2:=(divLeI (mul_pos hnR hu)).mpr (by linarith)
   have htwo:speed z≤2:=by nlinarith only [h,mlR (show x^2≤1/2 by nlinarith only [mulNN hx (subNN.mpr hx')]) (show 0≤ speed z from invNN.mpr (abs_nonneg _))]
   exact ⟨ht,by nlinarith only [h,mlL htwo (sqNN x)]⟩
 let f:=2*(K*e/(N*s))^2
 let g:=2*(K*e/(N*r))^2
 have hf:0≤f:=by dsimp [f]; positivity
 have hg:0≤g:=by dsimp [g]; positivity
 have inner {z:Cc} (hz:z∈E): (p.eval z/(z*dval p z)).im≠0∧speed z≤1+g:=by
   apply bound hz le_rfl hrs
   intro c hc
   by_contra! bad
   exact hz.2 (mem_iUnion₂.mpr ⟨c,hc,by simpa [mem_closedBall,dist_eq_norm] using bad.le⟩)
 have length:=radial_strip_estimate (U:=U) (V:=V) (E:=E) msIoc hV hE (fun _ hz=>hz.1.1)
   (fun _ hz=>hz.1.2) (fun _ hz=>(inner hz).1) d ct hf hg (by
     intro z hz
     by_cases h:‖z‖∈V
     · rw [indMem h]; exact (inner hz).2.trans (by linarith)
     · rw [indOut h,add_zero]
       apply (bound hz hrs le_rfl ?_).2
       intro c hc
       by_contra! bad
       have H:=abs_le.mp ((abs_norm_sub_norm_le z c).trans bad.le)
       exact h (mem_iUnion₂.mpr ⟨c,hc,⟨by linarith [H.1],by linarith [H.2]⟩⟩))
 have volV:volμ V≤eReal (2*s*(2*A)):=by
   apply (measure_biUnion_finset_le _ _).trans
   simp only [Real.volume_Icc,show ∀c:Cc,‖c‖+s-(‖c‖-s)=2*s by intro c; ring,sumCst,nsmul_eq_mul]
   rw [←ENNReal.ofReal_natCast,←ofMul (castNN _)]
   exact ofLe ((mlR card (by positivity:0≤2*s)).trans_eq (mul_comm ..))
 have cover:lenμ F≤lenμ E+∑c∈S,lenμ (levelSet p∩disk c r):=by
   have sub:F⊆E∪⋃c∈S,levelSet p∩disk c r:=by
     intro z hz; by_cases h:z∈D
     · obtain ⟨c,hc,hh⟩:=mem_iUnion₂.mp h
       exact Or.inr (mem_iUnion₂.mpr ⟨c,hc,hz.1,hh⟩)
     · exact Or.inl ⟨hz,h⟩
   exact (μMono sub).trans ((measure_union_le _ _).trans (addLeAdd le_rfl (measure_biUnion_finset_le _ _)))
 have diskSum:(∑c∈S,lenμ (levelSet p∩disk c r))≤eReal (2*A*(δ*e)):=by
   apply (sumLe (g:=fun _=>eReal (δ*e)) (fun c hc=>disks p hp hd q1 heq he hM c (Finset.mem_filter.mp hc).2.1)).trans
   rw [sumCst,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ofMul (castNN _)]
   exact ofLe (mlR card (mulNN hδ.le he.le))
 apply (addLeAdd cover le_rfl).trans
 rw [add_right_comm]
 apply (addLeAdd length diskSum).trans
 rw [show volμ U=eReal (b-e) from Real.volume_Ioc,show ((2*n:ℕ):ENN)=eReal (2*N) by dsimp [N]; rw [Nat.cast_mul,ofMul (by norm_num)]; simp]
 apply (addLeAdd (mlL (addLeAdd le_rfl (mlL volV (zero_le:eReal g≥0))) (zero_le:eReal (2*N)≥0)) le_rfl).trans
 have hgap:=subNN.mpr heb
 rw [←ofMul hf,←ofMul hg,←ENNReal.ofReal_add hgap (mulNN hf hgap),
   ←ENNReal.ofReal_add (by positivity) (by positivity),←ofMul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
 apply ofLe
 have scaleF:2*N*f=4*K^2/q^2:=by dsimp [f,s]; rw [heq]; field_simp; ring
 have scaleG:2*N*g*(2*s*(2*A))=16*K^2*A*(e/q):=by dsimp [g,s,r]; rw [heq]; field_simp; ring
 have gap:b-e≤A*e:=by linarith
 have fg:2*N*f*(b-e)≤4*K^2*A*(e/q):=by
   rw [scaleF]
   apply (mlL gap (by positivity)).trans
   have h:=divLeDivNNL (sqNN K) hq (by nlinarith:q≤q^2)
   calc
     _=(K^2/q^2)*(4*(A*e)):=by ring
     _≤(K^2/q)*(4*(A*e)):=mlR h (by positivity)
     _=_:=by ring
 have lim:B/q<η/2:=(div_lt_iff₀ hq).mpr (by have:= (div_lt_iff₀ hη).mp (((le_max_right ..).trans (le_max_right ..)).trans_lt big); linarith)
 have holes:2*A*δ≤η/2:=by have t:=div_mul_cancel₀ η (by linarith:4*A+1≠0); change δ*(4*A+1)=η at t; linarith
 have budget:=mlR (show 20*K^2*A≤B by dsimp [B]; linarith) (divNN he.le hq.le)
 nlinarith only [fg,scaleG,budget,mlR holes he.le,mlR lim.le he.le,show B*(e/q)=(B/q)*e by ring]

theorem intermediate_annulus_length {A η:Rr} (hA:1≤ A) (hη:0<η) :
    ∀ᶠ n:ℕ in atTop,∀ p:CP,p.Monic→ (degP p)=n →
    ∀ {e b T:Rr},0<e→ 2*e≤ b→ b≤ A*e→ b+e/2≤ 3/4→ 1≤ T →
    (∀ c∈p.derivative.roots,‖c‖≤ T*b)→ 0< mass p→ mass p≤ A*e →
    (n:Rr)*‖1+p.eval 0‖^((n:Rr)⁻¹)≤ A*e →
    let Q:=((p.derivative.roots.filter (fun c=> 10*e≤ ‖c‖)).map norm).sum
    lenμ.real (levelSet p∩{z | ‖z‖∈Ioc e b})+ Q/(2*T)≤ 2*n*(b-e)+η*e:=by
 filter_upwards [annulus_strip_budget hA hη,scaled_circle_intersection_deficit hA,
   shifted_eval_small_on_inner_disk hA] with n strip ct small
 intro p hp hd e b T he heb hb hunit hT hroots hM hMA h0 Q
 let d (r:R):=((dP p).roots.filter (fun c=>r+e≤‖c‖)).card
 have bound:=strip p hp hd he (by linarith:e≤b) hb hM hMA h0
   (fun z hz=>small p hp hd he (by linarith) hMA h0 z (by linarith)) d
   (fun r hr=>ct p hp hd he hr.1.le (hr.2.trans hb) (by linarith [hr.2]) hM hMA h0)
 have hq:0≤Q/(2*T):=divNN (sumNN (fun x hx=>by obtain ⟨_,_,rfl⟩:=mMem.mp hx; positivity)) (by linarith)
 have h:eReal (Q/(2*T))≤∫⁻ r in Ioc e b,(d r:ENN):=by
   have hg:=integrated_exterior_count (dP p).roots he heb hT hroots
   apply (ofLe ((divLeI (by linarith:0<2*T)).mpr (hg.trans_eq (mulComm ..)))).trans
   change eReal (∫ r in Ioc e b,(d r:R))≤_
   by_cases hi:IgOn (fun r=>(d r:R)) (Ioc e b)
   · rw [oRIntEqLintOR hi (Eventually.of_forall (fun r=>castNN (d r)))]
     simp
   · simp [integral_undef hi]
 have B:=(addLeAdd le_rfl h).trans bound
 have F:=ENNReal.add_ne_top.mp ((lt_of_le_of_lt B (ENNReal.ofReal_lt_top)).ne)
 have diff:0≤b-e:=by linarith
 have pos:0≤2*(n:R)*(b-e)+η*e:=by positivity
 simpa only [Measure.real,tRAdd F.1 F.2,realOf hq,realOf pos] using toRLe realFin B
theorem strict_of_positive_small_mass :
    ∃ v:Rr,0<v∧∀ᶠ n:ℕ in atTop,∀ p:CP,p.Monic→ (degP p)=n →
    p.coeff (n-1)=0→ (p.eval 0).im=0→ (p.eval 0).re≤0 →
    (∀ z,dval p z=0→ z∈levelSet p) →
    0< mass p→ mass p≤ v→ levelLen p<levelLen (X^n-1):=by
 obtain ⟨u,hu,hu8,H⟩:=strict_of_small_mass_annulus
 let V:=4*rExp 1
 let A:=(V+1)/u^3
 have hV:1≤ V:=by dsimp [V]; linarith [Real.one_le_exp (by norm_num:(0:Rr)≤1)]
 have hu1:u≤ 1:=by linarith
 have hu2:=pow_le_one₀ hu.le hu1 (n:=2)
 have hA:1≤ A:=(one_le_div (pow_pos hu 3)).mpr (by linarith [pow_le_one₀ hu.le hu1 (n:=3)])
 refine ⟨u/2,half_pos hu,?_⟩
 filter_upwards [H,intermediate_annulus_length hA (η:=1) zLtOne,evenGeAtT 2] with n strict mid hn
 intro p hp hd hc hi hr hcrit hM hsmall
 let M:=mass p
 let e:=u^2*M
 let L:=M/u
 have hL:0<L:=div_pos hM hu
 have he:0<e:=mul_pos (sqPosPos hu) hM
 have eqn:A*e=(V+1)*L:=by dsimp [A,e,L]; field_simp
 have hML:M≤ L:=(leDivI hu).mpr (mulLeLeOneR hM.le hu1)
 have hL2:L≤ 1/2:=(divLeI hu).mpr (by linarith only [hsmall])
 have he2:e≤ M:=by simpa using mlR hu2 hM.le
 have h2e:2*e≤ L:=by
   apply (leDivI hu).mpr
   nlinarith only [mlR he2 hu.le,mlR hu8 hM.le,hM]
 have hLA:L≤ A*e:=by rw [eqn]; nlinarith only [mlR hV hL.le,hL]
 have hVMA:V*M≤ A*e:=by rw [eqn]; nlinarith only [mlL hML (by linarith:0≤V),hL]
 have hroot c (hc':c∈p.derivative.roots):‖c‖≤ 1*L:=by
   rw [OneMul]
   apply le_trans _ hML
   change ‖c‖≤ (p.derivative.roots.map norm).sum
   exact Multiset.single_le_sum (fun x hx=> by obtain ⟨_,_,rfl⟩:=mMem.mp hx; positivity)
     _ (mMem.mpr ⟨c,hc',rfl⟩)
 have h0:(n:Rr)*‖1+p.eval 0‖^((n:Rr)⁻¹)≤ A*e:=by
   apply le_trans _ hVMA
   obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
   simpa [V,M,one_div] using origin_size_le_mass (by omega:0<k) hp hd hi hr hcrit
 have out:=mid p hp hd he h2e hLA (by linarith [he2,hML]) le_rfl hroot hM (hML.trans hLA) h0
 apply strict p hp hd hc hi hr hcrit hM (by linarith)
 apply (by simpa only [mul_one,OneMul] using out:_≤ 2*(n:Rr)*(L-e)+e).trans
 apply addLeAdd le_rfl
 change u^2*M≤ u*M
 apply mlR _ hM.le
 nlinarith only [mulNN hu.le (subNN.mpr hu1)]

theorem rigidity_of_vanishing_mass
    (vanish:∀ v:Rr,0<v→ ∀ᶠ n:ℕ in atTop,∀ p:CP,
      p.Monic→ (degP p)=n→ p.coeff (n-1)=0→ (p.eval 0).im=0→ (p.eval 0).re≤0 →
      IsConnected (levelSet p)→ (∀ z,dval p z=0→ z∈levelSet p) →
      (∀ q:CP,q.Monic→ (degP q)=n→ levelLen q≤levelLen p)→ mass p≤v) :
    OMA.R_Erdos114_erdos_114_variants_large_n_R1.H2:=by
 obtain ⟨v,hv,strict⟩:=strict_of_positive_small_mass
 apply rigidity_of_strict_comparison
 filter_upwards [strict,vanish v hv] with n s m
 intro p hp hd hc hi hr hconn hcrit hmax hM
 exact s p hp hd hc hi hr hcrit hM (m p hp hd hc hi hr hconn hcrit hmax)

noncomputable def unitPoint (x:Rr):Cc:=cExp (cI*(x:Cc))

private theorem unitPoint_chord (x y:Rr) (h:|x-y|≤ piR) :
    |x-y|/2≤ dist (unitPoint x) (unitPoint y)∧dist (unitPoint x) (unitPoint y)≤ |x-y|:=by
 have unit t:‖unitPoint t‖=1:=by simp [unitPoint,normExp]
 have eqn:unitPoint x-unitPoint y=unitPoint y*(unitPoint (x-y)-1):=by
   rw [mul_sub,mul_one]; congr 1
   dsimp [unitPoint]; rw [←expAdd]; congr 1; push_cast; ring
 rw [disEqNorm,eqn,normMul,unit,OneMul]
 change _≤ ‖cExp (cI*((x-y:Rr):Cc))-1‖∧_
 constructor
 · rw [Complex.norm_exp_I_mul_ofReal_sub_one,rAbs,abs_mul,absPos (by norm_num:(0:Rr)<2)]
   have hh:|(x-y)/2|≤ piR/2:=by rw [abs_div,absPos (by norm_num:(0:Rr)<2)]; linarith
   have H:=Real.mul_abs_le_abs_sin hh
   rw [abs_div,absPos (by norm_num:(0:Rr)<2)] at H
   have c:(1/2:Rr)≤ 2/piR:=(leDivI piPos).mpr (by linarith [Real.pi_lt_four])
   nlinarith only [H,mlR c (abs_nonneg (x-y))]
 · simpa only [unitPoint,rAbs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x-y)

theorem outer_arc_disk_cover {a w r:Rr} (hr:0<r) (hw:0≤ w) (hp:w≤ piR) :
    ∃ S:Fin 10→ Finset Cc,
    (∀ j,(S j).card≤ ⌊w/r⌋₊+1∧(∀ c∈S j,‖c‖=1) ∧
       (S j:Set Cc).PairwiseDisjoint (fun c=> disk c (2*r))) ∧
    ∀ t∈Icc 0 w,∀ ρ:Rr,|ρ-1|≤r →
       ∃ j,∃ c∈S j,(ρ:Cc)*unitPoint (a+t)∈disk c (2*r):=by
 classical
 let J:=fRange (⌊w/r⌋₊+1)
 let f (i:ℕ):=unitPoint (a+i*r)
 let S (j:Fin 10):=(J.filter (fun i=> i%10=j.val)).image f
 have bounds {i:ℕ} (hi:i∈J):0≤ (i:Rr)*r∧(i:Rr)*r≤ w:=by
   have hn:i≤ ⌊w/r⌋₊:=Nat.le_of_lt_succ (memRange.mp hi)
   exact ⟨by positivity,(leDivI hr).mp ((Nat.cast_le.mpr hn).trans (floLe (divNN hw hr.le)))⟩
 refine ⟨S,?_,?_⟩
 · intro j
   refine ⟨Finset.card_image_le.trans ((Finset.card_filter_le ..).trans (by simp [J])),?_,?_⟩
   · intro c hc; obtain ⟨i,_,rfl⟩:=memImg.mp hc
     simp [f,unitPoint,normExp]
   · intro x hx y hy hxy
     obtain ⟨i,hi,rfl⟩:=memImg.mp hx
     obtain ⟨l,hl,rfl⟩:=memImg.mp hy
     obtain ⟨hi,ci⟩:=Finset.mem_filter.mp hi
     obtain ⟨hl,cl⟩:=Finset.mem_filter.mp hl
     have hil:i≠l:=fun h=> hxy (congrArg f h)
     have b:=bounds hi
     have d:=bounds hl
     have hab:|(a+i*r)-(a+l*r)|≤ piR:=abs_le.mpr ⟨by linarith,by linarith⟩
     have sep:10*r≤ |(a+i*r)-(a+l*r)|:=by
       rcases lt_or_gt_of_ne hil with h | h
       · have hg:i+10≤l:=by omega
         have gg:=mlR (show (i:Rr)+10≤ l by exact_mod_cast hg) hr.le
         exact (by linarith only [gg,neg_le_abs ((a+i*r)-(a+l*r))])
       · have hg:l+10≤ i:=by omega
         have gg:=mlR (show (l:Rr)+10≤ i by exact_mod_cast hg) hr.le
         exact (by linarith only [gg,le_abs_self ((a+i*r)-(a+l*r))])
     exact Metric.closedBall_disjoint_closedBall (by linarith [(unitPoint_chord _ _ hab).1])
 · intro t ht ρ hρ
   let i:=⌊t/r⌋₊
   have hi:i∈J:=memRange.mpr (Nat.lt_succ_of_le (Nat.floor_mono (divLeDivNNR ht.2 hr.le)))
   have lo:(i:Rr)*r≤ t:=(leDivI hr).mp (floLe (divNN ht.1 hr.le))
   have up:t<((i:Rr)+1)*r:=(div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t/r))
   refine ⟨⟨i%10,Nat.mod_lt _ (by decide)⟩,f i,memImg.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,rfl⟩,?_⟩
   have ab:|(a+t)-(a+i*r)|≤ piR:=abs_le.mpr ⟨by linarith [bounds hi,ht.1],by linarith [bounds hi,ht.2]⟩
   apply (disTri _ (unitPoint (a+t)) _).trans
   have eqn:dist ((ρ:Cc)*unitPoint (a+t)) (unitPoint (a+t))=|ρ-1|:=by
     rw [disEqNorm,←sub_one_mul,normMul,show ‖unitPoint (a+t)‖=1 by simp [unitPoint,normExp],mul_one]
     exact_mod_cast cReal (ρ-1)
   rw [eqn]
   have ch:=(unitPoint_chord _ _ ab).2
   rw [abs_of_nonneg (by linarith:0≤ (a+t)-(a+i*r))] at ch
   change _+dist (unitPoint (a+t)) (unitPoint (a+i*r))≤ _
   linarith only [hρ,ch,up]

theorem outer_arc_length:∃ C:Rr,0≤ C∧∀ {n:ℕ},3≤ n →
    ∀ p:CP,p.Monic→ (degP p)=n→ ∀ {a w r:Rr},0<r→ 8*r≤1→ 0≤w→ w≤piR →
    let m:=w/r+1
    let M:=mass p
    let k:=(Nat.log 2 n+1)*2
    let V:=(2*r)^2*piR
    let T:=n*V+32*piR*r+M*((piR+k*(4*piR))/(n/4))
    let arc:={z:Cc | ∃ t∈Icc 0 w,∃ ρ:Rr,|ρ-1|≤r∧z=(ρ:Cc)*unitPoint (a+t)}
    lenμ (levelSet p∩arc)≤ eReal (10*(m*(4*n*(2*r)^2+8*M*r+C*T)+
      C*(rSqrt (piR*n*4)*rSqrt (m*V)))):=by
 classical
 obtain ⟨C,hC,H⟩:=unit_disk_family_length
 refine ⟨C,hC,?_⟩
 intro n hn p hp hd a w r hr hr1 hw hπ m M k V T arc
 obtain ⟨S,sep,cover⟩:=outer_arc_disk_cover (a:=a) hr hw hπ
 let U j:=levelSet p∩⋃ c∈S j,disk c (2*r)
 have B j:lenμ (U j)≤ eReal (m*(4*n*(2*r)^2+8*M*r+C*T)+C*(rSqrt (piR*n*4)*rSqrt (m*V))):=by
   obtain ⟨count,hunit,hsep⟩:=sep j
   have hc:((S j).card:Rr)≤ m:=by
     apply (Nat.cast_le.mpr count).trans
     push_cast
     exact addLeAdd (floLe (divNN hw hr.le)) le_rfl
   apply (H hn p hp hd (by positivity:0<2*r) (by linarith) (S j) hunit hsep).trans
   apply ofLe
   have hm:=massNonneg p
   have hT:0≤T:=by dsimp [T,V,M,mass]; positivity
   have eqn:(n:Rr)*(2*r)^2*piR+16*piR*(2*r)+M*((piR+k*(4*piR))/(n/4))=T:=by dsimp [T,V]; ring
   rw [eqn,show 4*M*(2*r)=8*M*r by ring]
   gcongr
 have sub:levelSet p∩arc⊆ ⋃ j,U j:=by
   rintro z ⟨hz,t,ht,ρ,hρ,rfl⟩
   obtain ⟨j,c,hc,hh⟩:=cover t ht ρ hρ
   exact memIUni.mpr ⟨j,hz,mem_iUnion₂.mpr ⟨c,hc,hh⟩⟩
 apply (μMono sub).trans
 calc
   _≤ ∑ j:Fin 10,lenμ (U j):=measure_iUnion_fintype_le _ _
   _≤ ∑ _j:Fin 10,_:=sumLe (fun j _=> B j)
   _=_:=by rw [sumCst,nsmul_eq_mul,ofMul (by norm_num:(0:Rr)≤10)]; simp

theorem negative_ray_separation {v:Cc} (hv:‖v‖=1) {b:Rr} (hb:0≤ b) :
    b≤ ‖-(b:Cc)-(1+v)‖:=by
 rw [show -(b:Cc)-(1+v)=-(((b+1:Rr):Cc)+v) by push_cast; ring,norm_neg]
 have bound:=normAddLe (((b+1:Rr):Cc)+v) (-v)
 rw [add_neg_cancel_right,norm_neg,hv,cReal,rAbs,abs_of_nonneg (by linarith)] at bound
 linarith only [bound]
private theorem log_shell_width_limit (H:R):Tendsto (fun n:ℕ=>H*logR n/(n:R)) atTop (𝓝 0):=by
 simpa [compDef,mul_div_assoc] using ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 OneNeZero).comp
   (tendNatAtTAtT (R:=R))).const_mul H
theorem shifted_eval_small_inside_log_shell {A C₀:R} (hA:0≤A) (hC:4≤C₀):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→mass p≤A→
 (n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A→
 ∀z:Cc,‖z‖≤1-C₀*logR n/n→‖p.eval z+1‖≤1/(n:R):=by
 have small:=log_shell_width_limit C₀
 filter_upwards [evenGeAtT 2,(tendNatAtTAtT (R:=R)).eventually_ge_atTop (2*A),
    (tendNatAtTAtT (R:=R)).eventually_ge_atTop (1+rExp (2*A)),
    small.eventually_lt_const (by norm_num:(0:R)<1/2)] with n hn hA' hbig hs
 intro p hp hd hm h0 z hz
 let N:R:=n
 let b:=1-C₀*logR N/N
 have hN:1≤N:=by dsimp [N]; exact_mod_cast (by omega:1≤n)
 have hN₀:0<N:=by linarith
 have hb:1/2≤b:=by dsimp [b,N]; linarith only [hs]
 have hbp:0<b:=by linarith
 have hpow:b^n≤(N^4)⁻¹:=calc
   _≤(rExp (-(C₀*logR N/N)))^n:=powLeL hbp.le (by dsimp [b]; linarith [addOneExp (-(C₀*logR N/N))]) _
   _=rExp (-(C₀*logR N)):=by rw [←expNatMul]; congr 1; change N*_=_; field_simp
   _≤rExp (-(4*logR N)):=expLe.mpr (neg_le_neg (mlR hC (Real.log_nonneg hN)))
   _=(N^4)⁻¹:=by rw [Real.exp_neg,show (4:R)*logR N=(4:ℕ)*logR N by norm_num,expNatMul,Real.exp_log hN₀]
 have hor:‖p.eval 0+1‖≤b^n:=by
   rw [add_comm,←rpowInvCastPow (nNN _) (by omega:n≠0)]
   apply powLeL (rpowNN (nNN _) _)
   apply le_of_mul_le_mul_left (a:=N) _ hN₀
   exact h0.trans (by nlinarith only [hA',mlL hb hN₀.le]:A≤N*b)
 obtain ⟨k,hk⟩:=asSucc (by omega:n≠0)
 have hk':n=k+1:=hk
 have bound:=shiftedEvalBound hp (hd.trans hk') hbp (hm.trans (by nlinarith only [mlL hb hA]:A≤(2*A)*b))
   (by rwa [←hk']) z hz
 have eqN:((k:R)+1)=N:=by dsimp [N]; rw [hk]; push_cast; rfl
 rw [eqN,←hk'] at bound
 apply bound.trans
 have coeff:1+N*rExp (2*A)≤N^2:=by nlinarith only [mlL hbig hN₀.le,hN]
 calc
   _≤N^2*(N^4)⁻¹:=mulLeMul coeff hpow (powNN hbp.le _) (sqNN _)
   _≤1/N:=by rw [←div_eq_mul_inv,div_le_div_iff₀ (pow_pos hN₀ _) hN₀]; nlinarith only [mlR hN (powNN hN₀.le 3)]
theorem outer_log_arc_length {A H ε:R} (hA:0≤A) (hH:1≤H) (hε:0<ε):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→mass p≤A→∀a:R,
 let r:=H*logR n/n
 let w:=((logR n)^2)⁻¹
 lenμ (levelSet p∩{z:Cc | ∃t∈Icc 0 w,∃ρ:R,|ρ-1|≤r∧z=(ρ:Cc)*unitPoint (a+t)})≤eReal ε:=by
 obtain ⟨C,hC,bound⟩:=outer_arc_length
 let L (n:ℕ):=logR n
 let r (n:ℕ):=H*L n/n
 let w (n:ℕ):=((L n)^2)⁻¹
 let areaCost (n:ℕ):=H*(L n)⁻¹+H^2*((L n)^2/n)
 let radiusCost (n:ℕ):=w n+r n
 let D:=4*piR*(1+8*((logR 2)⁻¹+1))
 let cost (x y:R):=10*((16+C*(4*piR))*x+(8*A+C*(32*piR+A*D))*y+C*rSqrt (16*piR^2*x))
 have natlim:=tendNatAtTAtT (R:=R)
 have loglim:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp natlim
 have il:Tendsto (fun n=>(L n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp loglim
 have lp (k:ℕ):Tendsto (fun n:ℕ=>(L n)^k/(n:R)) atTop (𝓝 0):=by
   simpa [L,compDef] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k OneNeZero).comp natlim
 have rl:Tendsto r atTop (𝓝 0):=by simpa [r,mul_div_assoc] using (lp 1).const_mul H
 have wl:Tendsto w atTop (𝓝 0):=by simpa [w,inv_pow] using il.pow 2
 have xl:Tendsto areaCost atTop (𝓝 0):=by simpa [areaCost] using (il.const_mul H).add ((lp 2).const_mul (H^2))
 have yl:Tendsto radiusCost atTop (𝓝 0):=by simpa [radiusCost] using wl.add rl
 have cont:Continuous (fun t:R×R=>cost t.1 t.2):=by dsimp [cost]; fun_prop
 have lim:Tendsto (fun n=>cost (areaCost n) (radiusCost n)) atTop (𝓝 0):=by
   simpa [cost,compDef] using (cont.continuousAt (x:=(0,0))).tendsto.comp (xl.prodMk_nhds yl)
 filter_upwards [evenGeAtT 3,loglim.eventually_ge_atTop 1,rl.eventually_lt_const (by norm_num:(0:R)<1/8),
   wl.eventually_lt_const piPos,lim.eventually_lt_const hε] with n hn hL hsmall hwπ hlim
 intro p hp hd hm a
 have hN:0<(n:R):=by exact_mod_cast (by omega:0<n)
 have hLp:0<L n:=by linarith
 have hHp:0<H:=by linarith
 have hr:0<r n:=div_pos (mul_pos hHp hLp) hN
 have hw:0≤w n:=inv_nonneg.mpr (sqNN _)
 let m:=w n/r n+1
 have hm₀:0≤ m:=by dsimp [m]; positivity
 have mr:m*r n=radiusCost n:=by dsimp only [m,radiusCost]; field_simp
 have mx:m*(n:R)*(r n)^2=areaCost n:=by
   dsimp [m,areaCost,r,w]; field_simp
 have hLb:0<logR 2:=Real.log_pos (by norm_num)
 have hk:((Nat.log 2 n:R)+1)≤((logR 2)⁻¹+1)*L n:=by
   have z:=Real.natLog_le_logb n 2
   change (Nat.log 2 n:R)≤Real.logb 2 n at z
   rw [Real.logb,div_eq_mul_inv] at z
   change 1≤logR n at hL
   dsimp only [L]
   linarith only [z,hL,show logR n*(logR 2)⁻¹=(logR 2)⁻¹*logR n by ring]
 have scale:(piR+(((Nat.log 2 n+1)*2:ℕ):R)*(4*piR))/(n/4)≤D*r n:=by
   apply (divLeI (by positivity)).mpr
   rw [show D*r n*((n:R)/4)=piR*(1+8*((logR 2)⁻¹+1))*H*L n by dsimp [D,r]; field_simp]
   push_cast
   nlinarith only [mlL hk piPos.le,mlL hL piPos.le,
     mlL (mlR hH hLp.le) (show 0≤piR*(1+8*((logR 2)⁻¹+1)) by positivity)]
 have costBound:=bound hn p hp hd (a:=a) hr (by linarith) hw hwπ.le
 apply costBound.trans
 apply ofLe
 apply le_trans _ hlim.le
 change 10*(m*(4*n*(2*r n)^2+8*mass p*r n+C*(n*((2*r n)^2*piR)+32*piR*r n+
   mass p*((piR+(((Nat.log 2 n+1)*2:ℕ):R)*(4*piR))/(n/4))))+
   C*(rSqrt (piR*n*4)*rSqrt (m*((2*r n)^2*piR))))≤cost (areaCost n) (radiusCost n)
 have hrem:=mulLeMul hm scale (by positivity) hA
 have hrad:=mlR hm hr.le
 have rt:rSqrt (piR*n*4)*rSqrt (m*((2*r n)^2*piR))=rSqrt (16*piR^2*areaCost n):=by
   rw [←Real.sqrt_mul (by positivity),←mx]; congr 1; ring
 rw [rt]
 dsimp only [cost]
 have e:=mlL (mlL hrem hC) hm₀
 have f:=mlL hrad hm₀
 rw [←mx,←mr]
 nlinarith only [e,f]

theorem outer_log_arcs_length {A H ε:R} (hA:0≤A) (hH:1≤H) (hε:0<ε) (K:ℕ):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→mass p≤A→
 ∀S:Finset R,S.card≤K→let r:=H*logR n/n
 let w:=((logR n)^2)⁻¹
 lenμ (levelSet p∩⋃a∈S,{z:Cc | ∃t∈Icc 0 w,∃ρ:R,|ρ-1|≤r∧z=(ρ:Cc)*unitPoint (a+t)})≤eReal ε:=by
 let η:=ε/((K:R)+1)
 have hη:0<η:=div_pos hε (by positivity)
 filter_upwards [outer_log_arc_length hA hH hη] with n bound
 intro p hp hd hm S hS r w
 rw [inter_iUnion]
 simp_rw [inter_iUnion]
 apply (measure_biUnion_finset_le _ _).trans
 apply (sumLe (fun a (_:a∈S)=>bound p hp hd hm a)).trans
 rw [sumCst,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ofMul (castNN _)]
 apply ofLe
 have card:(S.card:R)≤K:=by exact_mod_cast hS
 exact (mlR (by linarith:(S.card:R)≤K+1) hη.le).trans_eq (by dsimp [η]; field_simp)
private theorem large_critical_count {s:Multiset Cc} {A:R}
 (hm:(s.map norm).sum≤A): (s.filter (fun c=>1/2≤‖c‖)).card≤⌈2*A⌉₊:=
 norm_tail_count s zero_lt_one (by simpa using hm)
private theorem annular_product_lower (s:Multiset Cc) {N:R} (hN:1≤N)
 {z:Cc} (hz:1≤‖z‖) (hz':‖z‖≤2) (hs:∀c∈s,1/N≤‖z-c‖):
 ‖z‖^s.card≤‖(s.map (z-·)).prod‖*rExp (2*(s.map norm).sum)*
 (2*N)^(s.filter (fun c=>1/2≤‖c‖)).card:=by
 classical
 induction s using inductionM with
 | empty=>simp
 | cons c t ih=>
   have rest:=ih (fun a ha=>hs a (inCons ha))
   have sep:=hs c (inHead ..)
   have e:1≤rExp (2*‖c‖):=Real.one_le_exp (by positivity)
   by_cases big:1/2≤‖c‖
   · have h:‖z‖≤‖z-c‖*rExp (2*‖c‖)*(2*N):=by
       have h1:1≤‖z-c‖*N:=(divLeI (by linarith:0<N)).mp sep
       have h2:=mlR e (nNN (z-c))
       nlinarith only [hz',h1,mlR h2 (show 0≤N by linarith)]
     simp only [filConOfPos (p:=fun c=>1/2≤‖c‖) _ big,mCons,pCons,normMul,sCons,mul_add,Real.exp_add,cCons,pow_succ]
     simpa only [mul_assoc,mul_left_comm,mul_comm] using
       mulLeMul rest h (nNN z) (by positivity)
   · have h:‖z‖≤‖z-c‖*rExp (2*‖c‖):=by
       have dist:=norm_sub_norm_le z c
       have hhalf:1/2≤‖z-c‖:=by linarith
       have he:=mlL (addOneExp (2*‖c‖)) (nNN (z-c))
       nlinarith only [he,mlR hhalf (nNN c),dist]
     simp only [filConOfNeg (p:=fun c=>1/2≤‖c‖) _ big,mCons,pCons,normMul,sCons,mul_add,Real.exp_add,cCons,pow_succ]
     simpa only [mul_assoc,mul_left_comm,mul_comm] using
       mulLeMul rest h (nNN z) (by positivity)

theorem log_shell_localization {A:R} (hA:0≤A):
 ∃H:R,4≤H∧∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→
 0< mass p→mass p≤A→‖1+p.eval 0‖≤1→IsConnected (levelSet p)→
 (∀z,(dP p).eval z=0→z∈levelSet p)→∀z∈levelSet p,‖z‖≤1+H*logR n/n:=by
 classical
 let K:=⌈2*A⌉₊
 let H:R:=4*(K+2:R)
 let B:R:=8*(A+1)
 have hH:4≤H:=by dsimp [H]; linarith [show (0:R)≤K by positivity]
 have hB:1≤B:=by dsimp [B]; linarith
 refine ⟨H,hH,?_⟩
 have natlim:=tendNatAtTAtT (R:=R)
 have small:=log_shell_width_limit H
 filter_upwards [evenGeAtT 3,natlim.eventually_ge_atTop (A+1),
   natlim.eventually_gt_atTop (6*rExp (2*A)*2^K),
   (Real.tendsto_log_atTop.comp natlim).eventually_ge_atTop (B*4^K),
   small.eventually_lt_const (by norm_num:(0:R)<1)] with n hn hA' hbig hlog hsmall
 intro p hp hd hm hmA h0 conn critLevel z hz
 let N:R:=n
 let σ:=H*logR N/N
 have hN:1≤N:=by dsimp [N]; exact_mod_cast (by omega:1≤n)
 have hNp:0<N:=by linarith
 have hL:0≤logR N:=Real.log_nonneg hN
 have σpos:0≤σ:=divNN (mulNN (by linarith) hL) hNp.le
 let s:=(dP p).roots
 let t:=s.filter (fun c=>1/2≤‖c‖)
 have hK:t.card≤K:=large_critical_count hmA
 obtain ⟨ρ,hR,sep⟩:=avoidRadii (t.map norm) (a:=1+σ/2) (b:=1+σ) (by linarith)
 have hR1:1≤ρ:=by linarith [hR.1]
 have hR2:ρ≤2:=by change σ<1 at hsmall; linarith [hR.2]
 have hdsep:B/N≤(1+σ-(1+σ/2))/(4:R)^(t.map norm).card:=by
   rw [cardMap,div_le_div_iff₀ hNp (pow_pos (by norm_num) _)]
   have hpow:(4:R)^t.card≤4^K:=pow_le_pow_right₀ (by norm_num) hK
   have eqn:(1+σ-(1+σ/2))*N=(H/2)*logR N:=by dsimp [σ]; field_simp; ring
   rw [eqn]
   exact (mlL hpow (by linarith)).trans (by change B*4^K≤logR N at hlog; nlinarith only [hlog,mlR hH hL,hL])
 obtain ⟨k,hk⟩:=asSucc (by omega:n≠0)
 have hkn:n=k+1:=hk
 have hk₀:0<k:=by omega
 have hkR:0<(k:R):=by exact_mod_cast hk₀
 have hNk:N=(k:R)+1:=by dsimp [N]; rw [hkn]; push_cast; rfl
 obtain ⟨c,hc,hnear⟩:=nearest_critical hk₀ (hd.trans hkn)
 have hnear':‖c‖≤1:=hnear.trans ((div_le_one hkR).mpr (by change A+1≤N at hA'; linarith))
 by_contra bad
 change ¬‖z‖≤1+σ at bad
 have hcross:ρ∈Icc ‖c‖ ‖z‖:=⟨hnear'.trans hR1,by linarith [hR.2,lt_of_not_ge bad]⟩
 obtain ⟨u,hu,hru⟩:=conn.isPreconnected.intermediate_value (critLevel c (isRootMemRoots hc)) hz
   continuous_norm.continuousOn hcross
 change ‖u‖=ρ at hru
 have hd₀:0<B/N:=div_pos (by linarith) hNp
 have avoid (a:Cc) (ha:a∈s):B/N≤‖u-a‖:=by
   by_cases big:1/2≤‖a‖
   · have h:=sep ‖a‖ (mMem.mpr ⟨a,Multiset.mem_filter.mpr ⟨ha,big⟩,rfl⟩)
     rw [←hru] at h
     exact hdsep.trans (h.trans (abs_norm_sub_norm_le _ _))
   · have hlen:(1+σ-(1+σ/2))/(4:R)^(t.map norm).card≤σ/2:=by
       rw [show 1+σ-(1+σ/2)=σ/2 by ring]
       exact divLe (by positivity) (one_le_pow₀ (by norm_num))
     have hdist:=norm_sub_norm_le u a
     change σ<1 at hsmall
     linarith [hdsep.trans hlen]
 have nz:u≠0:=normPosIff.mp (by linarith)
 have reg:(dP p).eval u≠0:=by
   intro h
   have hne:(dP p)≠0:=by intro e; have hh:=congrArg Polynomial.natDegree e; rw [degDer,hd,degZero] at hh; omega
   have:=avoid u ((inRoots hne).mpr h); simp at this; linarith
 have hstrong:4*mass p≤k*(B/N):=by
   rw [←mul_div_assoc,leDivI hNp]
   have hk1:1≤(k:R):=by exact_mod_cast hk₀
   dsimp only [B]; nlinarith only [mlR hmA hNp.le,mlR (show N≤2*k by linarith) hA,hkR]
 have rel:=separated_critical_radial_approximation hk₀ (hd.trans hkn) u nz reg hd₀ avoid hm (by linarith)
 have hrel:‖(n:Cc)*(ev u p-ev 0 p)/(u*(dP p).eval u)-1‖≤1/2:=by
   rw [hkn]
   exact rel.trans ((divLeI (mul_pos hkR hd₀)).mpr (by linarith))
 let v:=(n:Cc)*(ev u p-ev 0 p)/(u*(dP p).eval u)
 have hv:1/2≤‖v‖:=by
   have hh:=norm_sub_norm_le (1:Cc) v
   rw [norm_one,norm_sub_rev] at hh
   linarith
 have origin:‖p.eval 0‖≤2:=by
   have h:=norm_sub_le (1+p.eval 0) (1:Cc)
   rw [add_sub_cancel_left,norm_one] at h; linarith
 have hdiff:‖ev u p-ev 0 p‖≤3:=(norm_sub_le ..).trans (by change ‖ev u p‖+‖ev 0 p‖≤3; rw [show ‖ev u p‖=1 from hu]; linarith)
 have hder:‖u‖*‖(dP p).eval u‖≤6*N:=by
   dsimp only [v] at hv
   rw [normDiv,normMul,cNat,normMul] at hv
   have h:=(leDivI (mul_pos (normPosIff.mpr nz) (normPosIff.mpr reg))).mp hv
   nlinarith only [h,mlL hdiff hNp.le]
 have weak a ha:1/N≤‖u-a‖:=(divLeDivNNR hB hNp.le).trans (avoid a ha)
 have prod:=annular_product_lower (z:=u) s hN (by rwa [hru]) (by rwa [hru]) weak
 have card:s.card=k:=by dsimp [s]; rw [←(algSplit _).natDegree_eq_card_roots,degDer,hd,hkn]; simp
 have der:‖(dP p).eval u‖=N*‖(s.map (u-·)).prod‖:=by
   rw [(algSplit (dP p)).eval_eq_prod_roots,normMul,leadDer,hp.leadingCoeff,hd,OneMul,cNat]
 have base:‖u‖*‖(s.map (u-·)).prod‖≤6:=by
   rw [der] at hder
   apply le_of_mul_le_mul_right (a:=N) _ hNp
   linarith only [hder,show ‖u‖*(N*‖(s.map (u-·)).prod‖)=(‖u‖*‖(s.map (u-·)).prod‖)*N by ring]
 have upper:ρ^n≤6*rExp (2*A)*(2*N)^K:=by
   rw [hkn,pow_succ,←hru]
   rw [card] at prod
   have mexp:rExp (2*(s.map norm).sum)≤rExp (2*A):=expLe.mpr (by change mass p≤A at hmA; change 2*mass p≤_; linarith)
   have pl:(2*N)^(s.filter (fun c=>1/2≤‖c‖)).card≤(2*N)^K:=pow_le_pow_right₀ (by linarith) hK
   apply (mlR prod (nNN u)).trans
   calc
     _=(‖u‖*‖(s.map (u-·)).prod‖)*rExp (2*(s.map norm).sum)*(2*N)^t.card:=by ring
     _≤_:=by gcongr
 have loglo:(ρ-1)/2≤logR ρ:=by
   have l:=Real.one_sub_inv_le_log_of_pos (by linarith:0<ρ)
   have h:=mlR l (show 0≤ρ by linarith)
   rw [sub_mul,one_mul,inv_mul_cancel₀ (by linarith)] at h
   nlinarith only [h,mlL hR2 (Real.log_nonneg hR1)]
 have power:N^(K+2)≤ρ^n:=by
   apply (Real.log_le_log_iff (pow_pos hNp _) (pow_pos (by linarith) _)).mp
   rw [Real.log_pow,Real.log_pow]
   have hmul:=mlR (show σ/4≤logR ρ by linarith [hR.1]) hNp.le
   have eqn:σ/4*N=((K:R)+2)*logR N:=by dsimp [σ,H]; field_simp
   rw [eqn] at hmul
   push_cast; linarith only [hmul,show (n:R)=N from rfl,show (n:R)*logR ρ=logR ρ*N by dsimp [N]; ring]
 have final:=power.trans upper
 rw [pow_add,mul_pow] at final
 have pos:0<N^K:=pow_pos hNp _
 have gt:N^K*(6*rExp (2*A)*2^K)<N^K*N^2:=mul_lt_mul_of_pos_left (by nlinarith only [hbig,mlR hN hNp.le]) pos
 nlinarith only [gt,final]
private theorem unitPoint_subarc {x y w:R} (h:dist (unitPoint x) (unitPoint y)≤w/4):
 ∃t∈Icc 0 w,unitPoint x=unitPoint (y-w/2+t):=by
 let q:=unitPoint x/unitPoint y
 let θ:=argC q
 have unit a:‖unitPoint a‖=1:=by simp [unitPoint,Complex.norm_exp]
 have q1:‖q‖=1:=by simp [q,unit]
 have eqn:unitPoint θ=q:=by simpa [θ,unitPoint,mul_comm cI,q1] using Complex.norm_mul_exp_arg_mul_I q
 have prod:unitPoint (y+θ)=unitPoint x:=by
   rw [show unitPoint (y+θ)=unitPoint θ*unitPoint y by dsimp [unitPoint]; rw [←expAdd]; congr 1; push_cast; ring,eqn]
   exact div_mul_cancel₀ _ (normNeZeroIff.mp ((unit y).trans_ne OneNeZero))
 have close:= (unitPoint_chord (y+θ) y (by simpa using Complex.abs_arg_le_pi q)).1
 rw [prod,add_sub_cancel_left] at close
 have b:=abs_le.mp (show |θ|≤w/2 by linarith)
 exact ⟨w/2+θ,⟨by linarith [b.1],by linarith [b.2]⟩,by rw [show y-w/2+(w/2+θ)=y+θ by ring]; exact prod.symm⟩

theorem exceptional_log_shell_length {A H ε:R} (hA:0≤A) (hH:1≤H) (hε:0<ε):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→mass p≤A→
 let r:=H*logR n/n
 let w:=((logR n)^2)⁻¹
 lenμ (levelSet p∩{z:Cc | ∃x ρ:R,|ρ-1|≤r∧z=(ρ:Cc)*unitPoint x∧
    ∃c∈(dP p).roots,dist (unitPoint x) c≤w/8})≤eReal ε:=by
 classical
 let K:=⌈2*A⌉₊
 have loglim:=Real.tendsto_log_atTop.comp (tendNatAtTAtT (R:=R))
 filter_upwards [outer_log_arcs_length hA hH hε K,loglim.eventually_ge_atTop 1] with n arcs hlog
 intro p hp hd hm r w
 let S:=(dP p).roots.toFinset.filter (fun c=>∃x:R,dist (unitPoint x) c≤w/8)
 have chooseAngle (c:Cc) (hc:c∈S):∃x:R,dist (unitPoint x) c≤w/8:=(Finset.mem_filter.mp hc).2
 let y (c:Cc):=if h:c∈S then Classical.choose (chooseAngle c h) else 0
 have hy c (hc:c∈S):dist (unitPoint (y c)) c≤w/8:=by
   simpa only [y,dif_pos hc] using Classical.choose_spec (chooseAngle c hc)
 have hw:w≤1:=by
   change 1≤logR n at hlog
   change ((logR n)^2)⁻¹≤1
   exact inv_le_one_of_one_le₀ (one_le_pow₀ hlog)
 let T:=(dP p).roots.filter (fun c=>1/2≤‖c‖)
 have card:S.card≤K:=by
   apply le_trans (Finset.card_le_card (t:=T.toFinset) _)
     ((Multiset.toFinset_card_le _).trans (large_critical_count hm))
   intro c hc
   apply memFin.mpr (Multiset.mem_filter.mpr ⟨memFin.mp (Finset.mem_filter.mp hc).1,?_⟩)
   have v:=norm_sub_norm_le (unitPoint (y c)) c
   rw [show ‖unitPoint (y c)‖=1 by simp [unitPoint,Complex.norm_exp]] at v
   have h:=hy c hc; rw [dist_eq_norm] at h; linarith
 let F:=S.image (fun c=>y c-w/2)
 apply le_trans (μMono (inter_subset_inter_right _ ?_)) (arcs p hp hd hm F (Finset.card_image_le.trans card))
 rintro z ⟨x,ρ,hρ,rfl,c,hc,hdist⟩
 have hc':c∈S:=Finset.mem_filter.mpr ⟨memFin.mpr hc,x,hdist⟩
 have tri:=dist_triangle (unitPoint x) c (unitPoint (y c))
 rw [dist_comm c] at tri
 obtain ⟨t,ht,he⟩:=unitPoint_subarc (x:=x) (y:=y c) (w:=w) (by linarith [hy c hc'])
 exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hc',t,ht,ρ,hρ,by rw [he]⟩
theorem middle_outer_annulus_length {A H ε:R} (hA:1≤A) (hH:4≤H) (hε:0<ε):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→0< mass p→mass p≤A→
 (n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A→
 let b:=1-H*logR n/n
 lenμ (levelSet p∩{z:Cc | ‖z‖∈Ioc (1/2) b})≤eReal (2*n*(b-1/2)+ε):=by
 let P:=2*A
 have hP:1≤P:=by dsimp [P]; linarith
 have sig:=log_shell_width_limit H
 filter_upwards [annulus_strip_budget hP (show 0<2*ε by positivity),shifted_eval_small_inside_log_shell (by linarith:0≤A) hH,evenGeAtT 3,
   sig.eventually_lt_const (by norm_num:(0:R)<1/2)] with n strip small hn hσ
 intro p hp hd hm hM h0 b
 have hnR:1≤(n:R):=by exact_mod_cast (by omega:1≤n)
 have hN:0<(n:R):=by linarith
 have hb:1/2≤b:=by dsimp [b]; linarith
 have hb1:b≤1:=by dsimp [b]; exact sub_le_self _ (divNN (mulNN (by linarith) (Real.log_nonneg hnR)) hN.le)
 have Hs:=small p hp hd hM h0
 have ne:p≠X^n:=by
   intro he
   have h:=Hs 0 (by rw [norm_zero]; change _≤b; linarith)
   rw [he,eval_pow,eval_X,zero_pow (by omega:n≠0),zero_add,norm_one] at h
   have h':=(leDivI hN).mp h
   have hn':(3:R)≤n:=by exact_mod_cast hn
   linarith
 have eqn:P*(1/2)=A:=by dsimp [P]; ring
 have h:=strip p hp hd (by norm_num:0<(1/2:R)) hb (by rw [eqn]; linarith) hm
   (eqn ▸ hM) (eqn ▸ h0) Hs (fun _=>0) (by
     intro x hx
     obtain ⟨G,c,h⟩:=(circle_intersection_bound hp hd (by linarith [hx.1]:0<x)).resolve_left (fun hh=>ne hh.1)
     exact ⟨G,by simpa using c,h⟩)
 simpa only [Nat.cast_zero,lintegral_zero,add_zero,show 2*ε*(1/2)=ε by ring] using h
theorem good_neighborhood_power_approximation {p:CP} {k:ℕ} (hk:0<k) (hp:p.Monic)
 (hd:p.natDegree=k+1) {z w:Cc} (hz:z≠0) (hw:w≠0) {d A:R}
 (hd₀:0<d) (hsep:∀c∈(dP p).roots,d≤‖w-c‖) (hclose:‖z-w‖≤d/2)
 (hm:0< mass p) (hsmall:4*mass p≤k*d)
 (hvar:mass p*(‖z-w‖/(‖z‖*d))≤1/2)
 (h0:((k+1:ℕ):R)*‖1+p.eval 0‖^(((k+1:ℕ):R)⁻¹)≤A)
 (hA:rExp 1*A≤((k+1:ℕ):R)*‖z‖):
 let N:=(k+1:ℕ)
 let g:=(criticalFactor (dP p).roots).eval w⁻¹
 let a:=4*mass p/(k*d)+(rExp 1*A/((N:R)*‖z‖))^2
 let b:=2*(mass p*(‖z-w‖/(‖z‖*d)))
 g≠0∧‖dval p z/((N:Cc)*z^k*g)-1‖≤b∧
 ‖(p.eval z+1)/(z^N*g)-1‖≤a*(1+b)+b:=by
 intro N g a b
 let G:=(criticalFactor (dP p).roots).eval z⁻¹
 have sep c (hc:c∈(dP p).roots):d/2≤‖z-c‖:=by
   have e:=norm_sub_le (z-c) (z-w)
   rw [show z-c-(z-w)=w-c by ring] at e
   linarith [hsep c hc]
 have gf {t:Cc} (ht:t≠0) (h:∀c∈(dP p).roots,t-c≠0):
    (criticalFactor (dP p).roots).eval t⁻¹≠0:=by
   rw [criticalFactorEval]
   apply Multiset.prod_ne_zero
   intro he
   obtain ⟨c,hc,heq⟩:=mMem.mp he
   apply h c hc
   field_simp at heq
   linear_combination heq
 have nzg:g≠0:=gf hw (fun c hc=>normNeZeroIff.mp (hd₀.trans_le (hsep c hc)).ne')
 have nzG:G≠0:=gf hz (fun c hc=>normNeZeroIff.mp ((half_pos hd₀).trans_le (sep c hc)).ne')
 have nn:(N:Cc)≠0:=castNZ.mpr (by dsimp [N]; omega)
 have eqn:dval p z=(N:Cc)*z^k*G:=derivative_criticalFactor hp hd hz
 have reg:dval p z≠0:=by rw [eqn]; exact mul_ne_zero (mul_ne_zero nn (pow_ne_zero _ hz)) nzG
 let v:=G/g
 have vb:‖v-1‖≤b:=criticalFactor_variation _ hz hw hd₀ hsep hvar
 refine ⟨nzg,?_,?_⟩
 · rw [eqn,show (N:Cc)*z^k*G/((N:Cc)*z^k*g)=v by dsimp [v]; field_simp]
   exact vb
 let u:=(N:Cc)*(p.eval z+1)/(z*dval p z)
 have hu:=separated_polynomial_formula hk hp hd z hz reg (half_pos hd₀) sep hm
   (by linarith) h0 hA
 have ua:‖u-1‖≤a:=by
   apply hu.trans_eq
   dsimp [a,N]; congr 1; ring
 have vn:‖v‖≤1+b:=by
   have h:=norm_add_le (v-1) 1
   rw [sub_add_cancel,norm_one] at h; linarith
 have fact:(p.eval z+1)/(z^N*g)-1=(u-1)*v+(v-1):=by
   dsimp only [u,v,N]; rw [eqn,pow_succ]; dsimp only [N]; field_simp; ring
 rw [fact]
 apply (norm_add_le ..).trans
 rw [norm_mul]
 exact addLeAdd (mulLeMul ua vn (nNN _) ((nNN _).trans ua)) vb
private theorem bounded_mass_inner_gain {A v:R} (hA:1≤A) (hv:0<v):
 ∃δ:R,0<δ∧∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→p.coeff (n-1)=0→
 v≤ mass p→mass p≤A→(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A→
 lenμ.real (levelSet p∩disk 0 (1/2))≤n-δ:=by
 obtain ⟨B,hB,inner⟩:=mass_scale_inner_main
 obtain ⟨l,hl,disp⟩:=local_main_dispersion
 let T:=2*A+1
 have hT:1≤T:=by dsimp [T]; linarith
 let g:=min l (1/(4*T))
 have hg:0<g:=lt_min hl (div_pos (by norm_num) (by linarith))
 let u:=min (1/8:R) (min (1/(8*(A+1))) (g/(4*(B+1))))
 have hu:0<u:=lt_min (by norm_num) (lt_min (by positivity) (by positivity))
 have hu8:u≤1/8:=min_le_left .. 
 have huA:u*(8*(A+1))≤1:=(leDivI (by positivity)).mp ((minLeR ..).trans (min_le_left ..):u≤1/(8*(A+1)))
 have huB:u*(4*(B+1))≤g:=(leDivI (by positivity)).mp ((minLeR ..).trans (minLeR ..):u≤g/(4*(B+1)))
 let P:=(A+1)/(u^2*v)+1
 have hP:1≤P:=by dsimp [P]; linarith [divNN (by linarith:0≤A+1) (mulNN (sqNN u) hv.le)]
 refine ⟨g*v/2,by positivity,?_⟩
 filter_upwards [inner hu hu8,intermediate_annulus_length hP (η:=1) zLtOne,evenGeAtT 3,
   (tendNatAtTAtT (R:=R)).eventually_ge_atTop (1+4/u^2)] with n hin hmid hn hdeg
 intro p hp hd hc hMv hMA h0
 let M:=mass p
 let e:=u^2*M
 let t:=(dP p).roots.filter (fun c=>‖c‖<10*e)
 let D:=rootDispersion t
 let Q:=(((dP p).roots.filter (fun c=>10*e≤‖c‖)).map norm).sum
 have hM:0<M:=hv.trans_le hMv
 have he:0<e:=mul_pos (sq_pos_of_pos hu) hM
 have eu:e≤u*M:=by dsimp [e]; apply mlR _ hM.le; nlinarith [mulNN hu.le (show 0≤1-u by linarith)]
 have e8:e≤1/8:=by linarith only [eu.trans (mlL hMA hu.le),huA,hu]
 have lo:v*u^2≤e:=by dsimp [e]; linarith only [mlL hMv (sqNN u)]
 have hPA:A+1≤P*e:=by
   have hh:u^2*v≤e:=by linarith only [lo,show u^2*v=v*u^2 by ring]
   apply le_trans _ (mlL hh (show 0≤P by linarith))
   dsimp [P]; field_simp; nlinarith [mul_pos (sq_pos_of_pos hu) hv]
 have roots:∀c∈(dP p).roots,‖c‖≤T*(1/2):=by
   intro c hc
   have small:‖c‖≤M:=Multiset.single_le_sum (fun x hx=>by obtain ⟨_,_,rfl⟩:=mMem.mp hx; positivity) _ (mMem.mpr ⟨c,hc,rfl⟩)
   dsimp [T]; linarith
 have mid:=hmid p hp hd (e:=e) (b:=1/2) he (by linarith) (by linarith) (by linarith) hT roots hM (by linarith) (by linarith)
 let F:=levelSet p∩disk 0 e
 let J:=levelSet p∩{z:Cc | ‖z‖∈Ioc e (1/2)}
 let Z:=(∫z in disk (0:Cc) e,‖(dP (dP p)).eval z/dval p z‖)/piR
 have hZ:0≤Z:=divNN (integral_nonneg fun _=>nNN _) piPos.le
 have ii:=toRLe realFin (hin p hp hd hM (by linarith:e≤1/2))
 change lenμ.real F≤(eReal (Z+B*u*M)).toReal at ii
 rw [realOf (by positivity)] at ii
 have thresh:4≤((n:R)-1)*u^2:=(divLeI (sq_pos_of_pos hu)).mp (by linarith)
 have gain:=disp hn p hd he (by dsimp only [e]; simpa only [mul_assoc] using mlR thresh hM.le)
 change Z+l*D≤2*((n:R)-1)*e at gain
 change lenμ.real J+Q/(2*T)≤2*n*(1/2-e)+1*e at mid
 obtain ⟨k,hk⟩:∃k,n=k+2:=⟨n-2,by omega⟩
 have loss:=critical_mass_dispersion_split hp (hd.trans hk) (by simpa [hk] using hc) (10*e)
 simp only [not_lt] at loss
 change M≤D+2*Q at loss
 have dpos:0≤D:=sumNN fun x hx=>by obtain ⟨_,_,rfl⟩:=mMem.mp hx; positivity
 have qpos:0≤Q:=sum_norm_nonneg _
 have gQ:2*g*Q≤Q/(2*T):=by
   have h:=(leDivI (by linarith:0<4*T)).mp (minLeR l (1/(4*T)))
   apply (leDivI (by linarith)).mpr
   change 2*g*Q*(2*T)≤Q
   nlinarith only [mlR h qpos]
 have eqn:levelSet p∩disk 0 (1/2)=F∪J:=by
   ext z
   constructor
   · rintro ⟨hz,hr⟩
     rcases le_or_gt ‖z‖ e with h | h
     · exact Or.inl ⟨hz,by simpa using h⟩
     · exact Or.inr ⟨hz,h,by simpa using hr⟩
   · rintro (⟨hz,hr⟩ | ⟨hz,hr⟩)
     · exact ⟨hz,closedBall_subset_closedBall (by linarith:e≤1/2) hr⟩
     · exact ⟨hz,by simpa using hr.2⟩
 rw [eqn]
 apply (measureReal_union_le _ _).trans
 have gd:g*D≤l*D:=mlR (min_le_left ..) dpos
 have gm:g*M≤l*D+Q/(2*T):=by nlinarith only [mlL loss hg.le,gd,gQ]
 have cost:B*u*M+e≤g*M/4:=by nlinarith only [eu,mlR huB hM.le]
 have gv:g*v≤g*M:=mlL hMv hg.le
 nlinarith only [ii,gain,mid,cost,gm,gv,he.le,mlL hM.le hg.le]

noncomputable def exceptionalShell (p:CP) (n:ℕ) (H:R):Set Cc:=
 {z | ∃x ρ:R,|ρ-1|≤H*logR n/n∧z=(ρ:Cc)*unitPoint x∧
    ∃c∈(dP p).roots,dist (unitPoint x) c≤((logR n)^2)⁻¹/8}

theorem rigidity_of_good_shell_comparison
 (good:∀{A H η:R},1≤A→4≤H→0<η→∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→
 p.coeff (n-1)=0→0< mass p→mass p≤A→(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A→
 let σ:=H*logR n/n
 lenμ.real (levelSet p∩({z:Cc | |‖z‖-1|≤σ} \ exceptionalShell p n H))+2*n*(1-σ)≤
 (levelLen (X^n-1)).toReal+η):
 OMA.R_Erdos114_erdos_114_variants_large_n_R1.H2:=by
 apply rigidity_of_vanishing_mass
 intro v hv
 obtain ⟨B,hB,bootstrap⟩:=uniform_normalized_size
 let A:=B+1
 have hA:1≤A:=by dsimp [A]; linarith
 obtain ⟨δ,hδ,inner⟩:=bounded_mass_inner_gain hA hv
 obtain ⟨H,hH,loc⟩:=log_shell_localization (A:=A) (by linarith)
 let η:=δ/4
 have hη:0<η:=by dsimp [η]; positivity
 have sig:=log_shell_width_limit H
 filter_upwards [bootstrap,inner,loc,middle_outer_annulus_length hA hH hη,
   exceptional_log_shell_length (A:=A) (H:=H) (by linarith) (by linarith) hη,
   good hA hH hη,shifted_eval_small_inside_log_shell (A:=A) (by linarith) hH,
   sig.eventually_lt_const (by norm_num:(0:R)<1/2),evenGeAtT 3]
   with n boot hi hl mid bad gd small hsmall hn
 intro p hp hd hc him hre hconn hcrit hmax
 by_contra! pos
 have hm:0< mass p:=hv.trans pos
 have hn0:0<n:=by omega
 have hmon:(X^n-1:CP).Monic:=by rw [←C_1]; exact monic_X_pow_sub_C _ hn0.ne'
 have hdeg:(X^n-1:CP).natDegree=n:=by rw [←C_1,degXPowSubC]
 have maxlen:=hmax _ hmon hdeg
 have pre:=boot p hp hd hc him hre hcrit maxlen
 rw [one_div] at pre
 have hOrig:0≤(n:R)*‖1+p.eval 0‖^((n:R)⁻¹):=by positivity
 have MA:mass p≤A:=by dsimp [A]; linarith
 have h0:(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A:=by dsimp [A]; linarith
 let σ:=H*logR n/n
 let b:=1-σ
 have hb:1/2≤b:=by change σ<1/2 at hsmall; dsimp [b]; linarith
 have origin:‖1+p.eval 0‖≤1:=by
   rw [add_comm]
   apply (small p hp hd MA h0 0 (by rw [norm_zero]; change 0≤b; linarith)).trans
   exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show 1≤n by omega))
 have radial:=hl p hp hd hm MA origin hconn hcrit
 let L:=levelSet p
 let F:=L∩disk 0 (1/2)
 let J:=L∩{z:Cc | ‖z‖∈Ioc (1/2) b}
 let E:=L∩exceptionalShell p n H
 let G:=L∩({z:Cc | |‖z‖-1|≤σ} \ exceptionalShell p n H)
 have cover:L=(F∪J)∪(E∪G):=by
   apply Subset.antisymm _ ((union_subset (union_subset interL interL) (union_subset interL interL)))
   intro z hz
   by_cases h:‖z‖≤1/2
   · exact Or.inl (Or.inl ⟨hz,by simpa using h⟩)
   by_cases hj:‖z‖≤b
   · exact Or.inl (Or.inr ⟨hz,lt_of_not_ge h,hj⟩)
   by_cases he:z∈exceptionalShell p n H
   · exact Or.inr (Or.inl ⟨hz,he⟩)
   refine Or.inr (Or.inr ⟨hz,⟨?_,he⟩⟩)
   change |‖z‖-1|≤σ
   have hrad:‖z‖≤1+σ:=radial z hz
   change ¬‖z‖≤1-σ at hj
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 have total:lenμ.real L≤(lenμ.real F+lenμ.real J)+(lenμ.real E+lenμ.real G):=by
   rw [cover]
   exact (measureReal_union_le ..).trans (addLeAdd (measureReal_union_le ..) (measureReal_union_le ..))
 have i:=hi p hp hd hc pos.le MA h0
 have j:=toRLe realFin (mid p hp hd hm MA h0)
 change lenμ.real J≤(eReal (2*n*(b-1/2)+η)).toReal at j
 have hgap:=subNN.mpr hb
 rw [realOf (by positivity)] at j
 have e:=toRLe realFin (bad p hp hd MA)
 change lenμ.real E≤(eReal η).toReal at e
 rw [realOf hη.le] at e
 have g:=gd p hp hd hc hm MA h0
 change lenμ.real G+2*n*b≤(levelLen (X^n-1)).toReal+η at g
 change lenμ.real F≤n-δ at i
 have m:=toRLe (lemniscateLength_lt_top hn0 hp hd).ne maxlen
 change (levelLen (X^n-1)).toReal≤lenμ.real L at m
 dsimp only [η] at j e g
 nlinarith only [total,i,j,e,g,m,hδ]

open Complex in
private theorem log_coordinate_injective {S:Set Cc} (conv:Convex R S) {N:R} (hN:0<N)
 {Q:Cc→Cc} (H:∀z∈S,‖Q z-1‖≤1/4 ∧ DifferentiableAt Cc Q z ∧ ‖deriv Q z‖≤N/2):
 S.InjOn (fun z=>(N:Cc)*z+log (Q z)):=by
 have bound (z:Cc) (hz:z∈S):Q z∈slitPlane ∧ 3/4≤‖Q z‖:=by
   have d:=(H z hz).1
   have h:=Complex.abs_re_le_norm (Q z-1)
   rw [Complex.sub_re,Complex.one_re,abs_le] at h
   have hn:=norm_sub_norm_le (1:Cc) (Q z)
   rw [norm_one,norm_sub_rev] at hn
   exact ⟨Or.inl (by linarith [h.1]),by linarith⟩
 intro x hx y hy eqn
 have L:=conv.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun z=>log (Q z))
   (f':=fun z=>(Q z)⁻¹*deriv Q z)
   (fun z hz=>((hasDerivAt_log (bound z hz).1).comp z (H z hz).2.1.hasDerivAt).hasDerivWithinAt)
   (C:=2*N/3) (fun z hz=>by
     rw [norm_mul,norm_inv,←div_eq_inv_mul,div_le_iff₀ (by linarith [(bound z hz).2])]
     nlinarith only [(H z hz).2.2,mul_le_mul_of_nonneg_left (bound z hz).2 hN.le]) hx hy
 have eq':log (Q y)-log (Q x)=(N:Cc)*(x-y):=by linear_combination -eqn
 rw [eq',norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN,norm_sub_rev x y] at L
 by_contra ne
 have pos:=norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
 nlinarith only [L,mul_pos hN pos]

open Complex in
private theorem exponential_fiber_count {S:Set Cc} {P:Cc→Cc} (inj:S.InjOn P)
 {a b:R} (hab:a≤b) (range:∀z∈S,(P z).im∈Icc a b) (F:Finset Cc)
 (sub:↑F⊆S) {v:Cc} (eqn:∀z∈F,cExp (P z)=v):
 (F.card:R)≤(b-a)/(2*piR)+1:=by
 classical
 rcases F.eq_empty_or_nonempty with rfl | hF
 · simp only [Finset.card_empty,Nat.cast_zero]
   positivity [sub_nonneg.mpr hab]
 obtain ⟨z₀,hz₀⟩:=hF
 have ex (z:F):∃k:ℤ,P z=P z₀+k*(2*piR*cI):=
   exp_eq_exp_iff_exists_int.mp ((eqn z z.property).trans (eqn z₀ hz₀).symm)
 choose k hk using ex
 let A:=(a-(P z₀).im)/(2*piR)
 let B:=(b-(P z₀).im)/(2*piR)
 have pos:0<2*piR:=Real.two_pi_pos
 have coords (z:F):(P z).im=(P z₀).im+(k z:R)*(2*piR):=by
   simpa [mul_assoc] using congrArg Complex.im (hk z)
 have mem (z:F):k z∈Finset.Icc ⌈A⌉ ⌊B⌋:=by
   have h:=range z (sub z.property)
   apply Finset.mem_Icc.mpr
   exact ⟨Int.ceil_le.mpr ((div_le_iff₀ pos).mpr (by linarith [h.1,coords z])),
     Int.le_floor.mpr ((le_div_iff₀ pos).mpr (by linarith [h.2,coords z]))⟩
 have bound:F.card≤(Finset.Icc ⌈A⌉ ⌊B⌋).card:=by
   apply Finset.card_le_card_of_injective (f:=fun z=>⟨k z,mem z⟩)
   intro z w eq
   apply Subtype.ext
   apply inj (sub z.property) (sub w.property)
   rw [hk z,hk w,show k z=k w from congrArg Subtype.val eq]
 have span:⌈A⌉≤⌊B⌋:=by
   obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp (mem ⟨z₀,hz₀⟩)
   exact lo.trans hi
 have hcard:((Finset.Icc ⌈A⌉ ⌊B⌋).card:R)=(⌊B⌋:ℤ)+1-(⌈A⌉:ℤ):=by
   exact_mod_cast Int.card_Icc_of_le _ _ (show ⌈A⌉≤⌊B⌋+1 by omega)
 have hh:(F.card:R)≤_:=Nat.cast_le.mpr bound
 rw [hcard] at hh
 have ab:B-A=(b-a)/(2*piR):=by dsimp [A,B]; ring
 linarith only [hh,Int.floor_le B,Int.le_ceil A,ab]

open Complex in
theorem good_sector_fiber_count {n:ℕ} (hn:0<n) (p:CP) {g:Cc} (hg:g≠0)
 {S:Set Cc} (conv:Convex R S) {a b:R} (hab:a≤b) (angles:∀t∈S,t.im∈Icc a b)
 (close:∀t∈S,let z:=cExp t
   ‖(p.eval z+1)/(z^n*g)-1‖≤1/4 ∧
   ‖dval p z/((n:Cc)*z^(n-1)*g)-1‖≤1/4)
 (F:Finset Cc) {v:Cc} (roots:∀z∈F,z∈cExp '' S ∧ p.eval z=v):
 (F.card:R)≤n*(b-a)/(2*piR)+2:=by
 classical
 let N:R:=n
 have hN:0<N:=by dsimp [N]; exact_mod_cast hn
 have hnz:(n:Cc)≠0:=Nat.cast_ne_zero.mpr hn.ne'
 let B (t:Cc):=cExp t^n*g
 let Q (t:Cc):=(p.eval (cExp t)+1)/B t
 let V (t:Cc):=dval p (cExp t)/((n:Cc)*cExp t^(n-1)*g)
 have nz t:B t≠0:=mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero t)) hg
 have bounds t (ht:t∈S):‖Q t-1‖≤1/4∧‖V t-1‖≤1/4:=close t ht
 have der (t:Cc):HasDerivAt Q ((n:Cc)*(V t-Q t)) t:=by
   have e:cExp t^n=cExp t^(n-1)*cExp t:=by rw [←pow_succ,Nat.sub_add_cancel hn]
   have db:HasDerivAt B ((n:Cc)*B t) t:=by
     apply (((Complex.hasDerivAt_exp t).pow n).mul_const g).congr_deriv
     dsimp only [B]; rw [e]; ring
   apply ((((p.hasDerivAt _).comp t (Complex.hasDerivAt_exp t)).add_const 1).div db (nz t)).congr_deriv
   dsimp [Q,V,B,dval]
   field_simp [e,Complex.exp_ne_zero,hg,hnz]
   rw [e]; ring
 let P (t:Cc):=(n:Cc)*t+Complex.log (Q t)
 have inj:S.InjOn P:=log_coordinate_injective conv hN (fun t ht=>by
   refine ⟨(bounds t ht).1,(der t).differentiableAt,?_⟩
   rw [(der t).deriv,norm_mul,Complex.norm_natCast]
   have hh:=norm_sub_le (V t-1) (Q t-1)
   rw [sub_sub_sub_cancel_right] at hh
   nlinarith only [mlL (show ‖V t-Q t‖≤1/2 by linarith [(bounds t ht).1,(bounds t ht).2]) hN.le])
 let lift (z:Cc):=if h:z∈F then (roots z h).1.choose else 0
 have hl z (hz:z∈F):lift z∈S∧cExp (lift z)=z:=by
   simpa [lift,hz] using (roots z hz).1.choose_spec
 let T:=F.image lift
 have ht t (h:t∈T):t∈S∧p.eval (cExp t)=v:=by
   obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp h
   exact ⟨(hl z hz).1,by rw [(hl z hz).2]; exact (roots z hz).2⟩
 have cnt:=exponential_fiber_count (P:=P) inj
   (a:=N*a-piR) (b:=N*b+piR) (by nlinarith only [mlL hab hN.le,piPos]) (fun t h=>by
     have im:(P t).im=N*t.im+(Q t).arg:=by simp [P,N,Complex.mul_im,Complex.log_im]
     rw [im]
     exact ⟨by linarith [mlL (angles t h).1 hN.le,Complex.neg_pi_lt_arg (Q t)],
       by linarith [mlL (angles t h).2 hN.le,Complex.arg_le_pi (Q t)]⟩) T
   (fun t h=>(ht t h).1) (v:=(v+1)/g) (by
     intro t h
     have q:Q t≠0:=by intro q; have:= (bounds t (ht t h).1).1; norm_num [q] at this
     rw [show P t=_ from rfl,Complex.exp_add,Complex.exp_log q,Complex.exp_nat_mul]
     dsimp [Q,B]; rw [(ht t h).2]; field_simp [Complex.exp_ne_zero,hg])
 have card:T.card=F.card:=Finset.card_image_of_injOn (fun z hz w hw eqn=>
   (hl z hz).2.symm.trans ((congrArg cExp eqn).trans (hl w hw).2))
 rw [card] at cnt
 apply cnt.trans_eq
 dsimp [N]; field_simp; ring

theorem criticalFactor_log_upper (s:Multiset Cc) {z:Cc} (hz:‖z‖≤1):
 logR ‖(criticalFactor s).eval z‖≤(s.map norm).sum:=by
 have prod (t:Multiset Cc):‖(criticalFactor t).eval z‖≤rExp (t.map norm).sum:=by
   induction t using inductionM with
   | empty=>simp [criticalFactor]
   | cons c t ih=>
     rw [show criticalFactor (c::ₘt)=(1-C c*X)*criticalFactor t by simp [criticalFactor]]
     simp only [eval_mul,eval_sub,eval_one,eval_C,eval_X,normMul,mCons,sCons,Real.exp_add]
     apply mulLeMul _ ih (nNN _) (expPos _).le
     exact (normSubLe ..).trans (by rw [norm_one,normMul]; linarith [mlL hz (nNN c),addOneExp ‖c‖])
 by_cases nz:(criticalFactor s).eval z=0
 · rw [nz,norm_zero,Real.log_zero]
   exact sumNN fun x hx=>by obtain ⟨_,_,rfl⟩:=mMem.mp hx; exact nNN _
 exact (Real.log_le_iff_le_exp (normPosIff.mpr nz)).mpr (prod s)

theorem criticalFactor_good_integral (s:Multiset Cc) {B:Set R}
 (hB:MeasSet B) (sub:B⊆Ioc 0 (2*piR)):
 let f (t:R):=logR ‖(criticalFactor s).eval (circleMap 0 1 t)‖;
 -(volμ.real B*(s.map norm).sum)≤∫t in Ioc 0 (2*piR) \ B,f t:=by
 intro f
 have intg:IgOn f (Ioc 0 (2*piR)):=((criticalFactor s).intervalIntegrable_mahlerMeasure).1
 have all:=criticalFactor_mean s
 rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le Real.two_pi_pos.le] at all
 have total:0≤∫t in Ioc 0 (2*piR),f t:=nonneg_of_mul_nonneg_right all (inv_pos.mpr Real.two_pi_pos)
 have finite:volμ B≠⊤:=(lt_of_le_of_lt (μMono sub) (measure_Ioc_lt_top ..)).ne
 have H:=setIntegral_mono_on (intg.mono_set sub) (integrableOn_const (C:=(s.map norm).sum) finite) hB
   (fun t _=>criticalFactor_log_upper s (by simp:norm (circleMap 0 1 t)≤1))
 rw [setIntegral_const,smul_eq_mul] at H
 rw [setIntegral_sdiff hB intg sub]
 linarith

private theorem relative_norm_bounds {x y:Cc} {δ:R} (hy:y≠0) (H:‖x/y-1‖≤δ):
 (1-δ)*‖y‖≤‖x‖∧‖x‖≤(1+δ)*‖y‖:=by
 have h:=abs_norm_sub_norm_le (x/y) 1
 rw [norm_one,norm_div] at h
 obtain ⟨lo,hi⟩:=abs_le.mp (h.trans H)
 have pos:=normPosIff.mpr hy
 exact ⟨(leDivI pos).mp (by linarith),(divLeI pos).mp (by linarith)⟩

private theorem sector_inverse_speed {n:ℕ} (hn:0<n) {r h δ D v:R} (hr:0<r) (hh:0<h)
 (hδ:0≤δ) (hd:δ<1) (lower:(1-δ)*(r*h)^n≤v) (upper:v≤(1+δ)*(r*h)^n)
 (der:(1-δ)*(n:R)*h*(r*h)^(n-1)≤D):
 0<D∧D⁻¹≤(1+δ)/((n:R)*h*(1-δ))*v^(-((n-1:ℕ):R)/n):=by
 have hn':0<(n:R):=by exact_mod_cast hn
 have pos:0<1-δ:=sub_pos.mpr hd
 have hD:0<D:=(by positivity:0<(1-δ)*(n:R)*h*(r*h)^(n-1)).trans_le der
 have hv:0<v:=(by positivity:0<(1-δ)*(r*h)^n).trans_le lower
 let s:=((n-1:ℕ):R)/n
 have s0:0≤ s:=by dsimp [s]; positivity
 have s1:s≤1:=(div_le_one hn').mpr (by exact_mod_cast Nat.sub_le n 1)
 have eqn:((r*h)^n)^s=(r*h)^(n-1):=by
   rw [←Real.rpow_natCast (r*h) n,←Real.rpow_mul (by positivity),
     show (n:R)*s=((n-1:ℕ):R) by dsimp [s]; field_simp,Real.rpow_natCast]
 have hpow:=Real.rpow_le_rpow hv.le upper s0
 rw [Real.mul_rpow (by positivity) (by positivity),eqn] at hpow
 have h1:=hpow.trans (mlR (Real.rpow_le_self_of_one_le (by linarith:1≤1+δ) s1) (by positivity))
 refine ⟨hD,?_⟩
 rw [neg_div,Real.rpow_neg hv.le]
 change D⁻¹≤(1+δ)/((n:R)*h*(1-δ))*(v^s)⁻¹
 rw [←div_eq_mul_inv,div_div,←one_div,div_le_div_iff₀ hD (by positivity),one_mul]
 nlinarith only [mlL h1 (show 0≤(n:R)*h*(1-δ) by positivity),mlL der (show 0≤1+δ by positivity)]


open Classical in
private theorem sector_fiber_envelope {n:ℕ} (hn:0<n) (p:CP) (hp:p.Monic) (hd:p.natDegree=n)
 {Ω:Set Cc} (hΩ:MeasSet Ω) {c K s:R} (hc:0≤c) (hK:0≤K) (hs:0<s)
 (count:∀(v:Cc) (F:Finset Cc),(∀z∈F,z∈Ω∧p.eval z=v)→(F.card:R)≤c)
 (speed:∀(z:Cc) (v:Cc),z∈Ω→p.eval z=v→
    s^n≤‖1+v‖∧0<‖dval p z‖∧‖dval p z‖⁻¹≤K*‖1+v‖^(-((n-1:ℕ):R)/n)):
 lenμ (levelSet p∩Ω)≤eReal (c*K)*lenμ (levelSet (X^n-1)∩{z:Cc | s≤‖z‖}):=by
 let ch (θ:R):=‖1+cExp ((θ:Cc)*cI)‖
 let U:={θ | s^n≤ch θ}
 let a:=-((n-1:ℕ):R)/n
 have mU:MeasSet U:=msLe measCst (by dsimp [ch]; fun_prop)
 have model:=model_radial_length hn (A:=Ici (s^n)) measurableSet_Ici
 have same:{z:Cc | ‖z‖^n∈Ici (s^n)}={z:Cc | s≤‖z‖}:=by
   ext z; exact pow_le_pow_iff_left₀ hs.le (nNN _) hn.ne'
 rw [same] at model
 rw [regional_arclength hn hp hd hΩ,model]
 change (∫⁻ θ in Ioo 0 (2*piR),regionalFiber p Ω θ)≤eReal (c*K)*∫⁻ θ in Ioo 0 (2*piR)∩U,eReal ((ch θ)^a)
 rw [inter_comm (Ioo _ _) U,←setLInd mU,←lintegral_const_mul' _ _ realFin]
 apply lintegral_mono
 intro θ
 let v:=cExp ((θ:Cc)*cI)
 let q:=p-C v
 let m:=q.roots.filter (fun z=>z∈Ω)
 have value {z:Cc} (hz:z∈q.roots):p.eval z=v:=by
   have e:=isRootMemRoots hz
   simpa [IsRoot,q,sub_eq_zero] using e
 have rep:regionalFiber p Ω θ=(m.map (fun z=>eReal ‖dval p z‖⁻¹)).sum:=by
   dsimp only [m]
   change (q.roots.map (Ω.indicator (fun z=>eReal ‖dval p z‖⁻¹))).sum=_
   generalize q.roots=l
   induction l using inductionM with
   | empty=>simp
   | cons z l ih=>by_cases h:z∈Ω <;> simp [h,ih]
 rw [rep]
 change _≤eReal (c*K)*U.indicator (fun θ=>eReal ((ch θ)^a)) θ
 have good z (h:z∈m):=speed z v (memFil.mp h).2 (value (memFil.mp h).1)
 by_cases hθ:θ∈U
 · rw [indMem hθ]
   have simple:m.Nodup:=by
     rw [Multiset.nodup_iff_count_le_one]
     intro z
     by_cases inM:z∈m
     · have h:¬1<q.rootMultiplicity z:=by
         have ne:q≠0:=by
           intro eqn
           have d:dval p z=0:=by simpa [q,dval] using congrArg (fun f:CP=>f.derivative.eval z) eqn
           exact (normPosIff.mp (good z inM).2.1) d
         intro big
         have d:=(Polynomial.one_lt_rootMultiplicity_iff_isRoot ne).mp big
         exact (normPosIff.mp (good z inM).2.1) (by simpa [q,IsRoot,dval] using d.2)
       simpa only [m,Multiset.count_filter_of_pos (memFil.mp inM).2,Polynomial.count_roots] using le_of_not_gt h
     · simp [Multiset.count_eq_zero.mpr inM]
   have card:(m.card:R)≤c:=by
     rw [←Multiset.toFinset_card_of_nodup simple]
     exact count v _ fun z hz=>⟨(memFil.mp (memFin.mp hz)).2,value (memFil.mp (memFin.mp hz)).1⟩
   have sum:=(m.map (fun z=>eReal ‖dval p z‖⁻¹)).sum_le_card_nsmul (eReal (K*(ch θ)^a)) (by
     intro x hx; obtain ⟨z,hz,rfl⟩:=mMem.mp hx; exact ofLe (good z hz).2.2)
   rw [cardMap,nsmul_eq_mul,←ENNReal.ofReal_natCast,←ofMul (castNN _)] at sum
   rw [←ofMul (mulNN hc hK)]
   exact sum.trans (ofLe ((mlR card (mulNN hK (Real.rpow_nonneg (nNN _) _))).trans_eq (by ring)))
 · rw [indOut hθ,mul_zero]
   have em:m=0:=Multiset.eq_zero_of_forall_notMem fun z hz=>hθ (good z hz).1
   simp [em]

theorem good_sector_length_comparison {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic) (hd:p.natDegree=n)
 {g:Cc} {h k b δ:R} (hh:0<h) (hk:0<k) (hb:0<b) (hδ:0≤δ) (δsmall:δ≤1/4)
 (root:h^n=‖g‖) (cut:k^n=(1-δ)*‖g‖)
 {S:Set Cc} (conv:Convex R S) {l u:R} (hlu:l≤u) (angles:∀t∈S,t.im∈Icc l u)
 (close:∀t∈S,let z:=cExp t
    ‖(p.eval z+1)/(z^n*g)-1‖≤δ∧‖dval p z/((n:Cc)*z^(n-1)*g)-1‖≤δ)
 {Ω:Set Cc} (hΩ:MeasSet Ω) (sub:Ω⊆cExp '' S) (rad:∀z∈Ω,b≤‖z‖):
 let weight:=((u-l)/(2*piR)+2/n)*((1+δ)/(h*(1-δ)))
 lenμ (levelSet p∩Ω)≤eReal weight*lenμ (levelSet (X^n-1)∩{z:Cc | k*b≤‖z‖}):=by
 intro weight
 have hnR:0<(n:R):=by exact_mod_cast hn
 have pos:0<1-δ:=by linarith
 have hg:g≠0:=normPosIff.mp (root ▸ pow_pos hh n)
 let c:=(n:R)*(u-l)/(2*piR)+2
 let K:=(1+δ)/((n:R)*h*(1-δ))
 have hc:0≤c:=by have diff:=subNN.mpr hlu; dsimp [c]; positivity
 have hK:0≤K:=by dsimp [K]; positivity
 have eqn:weight=c*K:=by dsimp [weight,c,K]; field_simp
 rw [eqn]
 apply sector_fiber_envelope hn p hp hd hΩ hc hK (mul_pos hk hb)
 · intro v F hv
   exact good_sector_fiber_count hn p hg conv hlu angles (fun t ht=>⟨((close t ht).1.trans δsmall),((close t ht).2.trans δsmall)⟩)
     F (fun z hz=>⟨sub (hv z hz).1,(hv z hz).2⟩)
 intro z v hz hv
 obtain ⟨t,ht,rfl⟩:=sub hz
 let r:=‖cExp t‖
 have hr:0<r:=normPosIff.mpr (Complex.exp_ne_zero t)
 have h₁:=relative_norm_bounds (mul_ne_zero (pow_ne_zero n (Complex.exp_ne_zero t)) hg) (close t ht).1
 have h₂:=(relative_norm_bounds (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
   (pow_ne_zero (n-1) (Complex.exp_ne_zero t))) hg) (close t ht).2).1
 rw [hv,add_comm v,norm_mul,norm_pow,←root,←mul_pow] at h₁
 rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,←root] at h₂
 have der:(1-δ)*(n:R)*h*(r*h)^(n-1)≤‖dval p (cExp t)‖:=by
   rw [mul_pow]
   apply le_trans _ h₂
   rw [show h^n=h^(n-1)*h by rw [←pow_succ,Nat.sub_add_cancel hn]]
   dsimp [r]; ring_nf; rfl
 refine ⟨?_,sector_inverse_speed hn hr hh hδ (by linarith) h₁.1 h₁.2 der⟩
 rw [mul_pow,cut,←root]
 apply le_trans _ h₁.1
 rw [mul_pow]
 exact (mlL (powLeL hb.le (rad _ hz) n) (mulNN pos.le (powNN hh.le _))).trans_eq (by ring)

open scoped Interval in
private theorem truncated_chord_integral {n:ℕ} (hn:0<n) {r:R} (hr:0<r) (hr1:r≤1):
 let a:=-((n-1:ℕ):R)/n
 ∫⁻ t in Ioo (0:R) piR∩{t | r^n≤|2*sinR (t/2)|},eReal (|2*sinR (t/2)|^a)
 ≤eReal ((n:R)*(1-r)+piR+piR^2):=by
 intro a
 have hN:0<(n:R):=by exact_mod_cast hn
 have hk:((n-1:ℕ):R)=(n:R)-1:=by rw [Nat.cast_sub hn,Nat.cast_one]
 have expn:a+1=(n:R)⁻¹:=by dsimp [a]; rw [hk]; field_simp; ring
 have ha:a≤0:=by dsimp [a]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (castNN _)) hN.le
 have ha1:-1<a:=by linarith [inv_pos.mpr hN]
 have hp:0<r^n:=pow_pos hr _
 have hπ:1≤piR:=by linarith [piGtThr]
 have hab:r^n≤piR:=(pow_le_one₀ hr.le hr1).trans hπ
 let S:=Ioo (0:R) piR∩{t | r^n≤|2*sinR (t/2)|}
 let f (t:R):=t^a+piR
 have hi:IgOn f (Icc (r^n) piR):=(continuousOn_id.rpow_const (fun t ht=>Or.inl (hp.trans_le ht.1).ne') |>.add continuousOn_const).integrableOn_compact isCompact_Icc
 have mS:MeasSet S:=msIoo.inter (msLe measCst (by fun_prop))
 have chord {t:R} (h:t∈Ioo (0:R) piR):t/(1+t)≤|2*sinR (t/2)|∧|2*sinR (t/2)|≤t:=by
   have ht:=h.1
   have hx:0≤ sinR (t/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [h.2])
   rw [abs_of_nonneg (by positivity)]
   refine ⟨?_,by linarith [Real.sin_le (by linarith:0≤t/2)]⟩
   rw [divLeI (by linarith)]
   by_cases h1:t≤1
   · have hs:=Real.sin_ge_sub_cube (by linarith:0≤t/2)
     have h2:=powLeL ht.le h1 2
     nlinarith only [mlR hs (show 0≤1+t by linarith),mlR (mulLeMul h1 h1 ht.le zeroLeOne) (sqNN t),mlR h1 (sqNN t),sqNN t]
   · have hs:=Real.mul_le_sin (by linarith:0≤t/2) (by linarith [h.2])
     have hh:t≤piR*sinR (t/2):=by field_simp at hs; linarith
     nlinarith only [hh,mlL Real.pi_lt_four.le hx,mlL (le_of_not_ge h1) hx]
 have sub:S⊆Icc (r^n) piR:=fun t ht=>⟨ht.2.trans (chord ht.1).2,ht.1.2.le⟩
 have major: (∫⁻ t in S,eReal (|2*sinR (t/2)|^a))≤∫⁻ t in Icc (r^n) piR,eReal (f t):=by
   apply le_trans _ (lintegral_mono_set sub)
   apply setLIntegral_mono' mS
   intro t ht
   have ht0:=ht.1.1
   have h1:1≤1+t:=by linarith
   apply ofLe
   apply (Real.rpow_le_rpow_of_nonpos (div_pos ht0 (by linarith)) (chord ht.1).1 ha).trans
   rw [Real.div_rpow ht0.le (by linarith),divEqMulInv,←Real.rpow_neg (by linarith)]
   have H:=mlL (Real.rpow_le_self_of_one_le h1 (by linarith:-a≤1)) (Real.rpow_nonneg ht0.le a)
   apply H.trans
   have htp:t^(a+1)≤piR:=by
     apply (Real.rpow_le_rpow ht0.le ht.1.2.le (by linarith)).trans
     exact Real.rpow_le_self_of_one_le hπ (by linarith)
   rw [Real.rpow_add_one ht0.ne'] at htp
   dsimp [f]; linarith
 apply major.trans
 rw [←oRIntEqLintOR hi ((ae_restrict_mem msIcc).mono (fun t ht=>addNN (Real.rpow_nonneg (hp.trans_le ht.1).le _) piPos.le))]
 apply ofLe
 rw [integral_Icc_eq_integral_Ioc,←intLe hab]
 have ig:IntervalIntegrable (fun t:R=>t^a) volμ (r^n) piR:=
   (continuousOn_id.rpow_const (fun t (ht:t∈Icc (r^n) piR)=>Or.inl (hp.trans_le ht.1).ne')).intervalIntegrable_of_Icc hab
 dsimp only [f]
 rw [intervalIntegral.integral_add ig intervalIntegrable_const,intCst,smulEqMul,integral_rpow (Or.inl ha1),expn,
   div_inv_eq_mul,Real.pow_rpow_inv_natCast hr.le hn.ne']
 have bern:piR≤(1+piR/(n:R))^n:=by
   have B:=one_add_mul_le_pow (show -2≤piR/(n:R) by linarith [divNN piPos.le hN.le]) n
   have e:(n:R)*(piR/n)=piR:=by field_simp
   linarith
 have boot:piR^((n:R)⁻¹)≤1+piR/n:=by
   apply le_of_not_gt
   intro bad
   have b:=pow_lt_pow_left₀ bad (by positivity) hn.ne'
   rw [Real.rpow_inv_natCast_pow piPos.le hn.ne'] at b
   exact bern.not_gt b
 nlinarith only [mlR boot hN.le,div_mul_cancel₀ piR hN.ne',mulNN hp.le piPos.le]

theorem model_truncated_length_upper {n:ℕ} (hn:0<n) {r:R} (hr:0<r) (hr1:r≤1):
 lenμ (levelSet (X^n-1)∩{z:Cc | r≤‖z‖})≤eReal (2*n*(1-r)+2*(piR+piR^2)):=by
 have m:=model_radial_length hn (A:=Ici (r^n)) measurableSet_Ici
 rw [show {z:Cc | ‖z‖^n∈Ici (r^n)}={z:Cc | r≤‖z‖} by ext z; exact pow_le_pow_iff_left₀ hr.le (nNN _) hn.ne'] at m
 rw [m]
 apply (chordReflection (fun x=>eReal (x^(-((n-1:ℕ):R)/n))) (pow_pos hr n)).trans
 apply (mlL (truncated_chord_integral hn hr hr1) zero_le).trans_eq
 rw [show (2:ENN)=eReal (2:R) by norm_num,←ofMul (by norm_num)]
 congr 1
 ring

private theorem sector_shift_budget {N m b M C f δ L:R} (hN:0<N) (hb:0<b) (hb1:b≤1)
 (hM:0≤M) (hm3:M≤3*N) (hC:M≤2*N+C) (hδ:0≤δ) (δsmall:δ≤1/4)
 (rounding:2*m/N≤δ) (logsmall:|f/N|≤1/2):
 let x:=f/N
 let w:=logR (1-δ)/N
 let k:=rExp (x+w)
 let U:=M-2*N*(k*b)
 0≤U→m*L≤(1+2*m/N)*((1+δ)/(1-δ))*rExp (-x)*U→
 m*L+2*N*b≤M-(M/N)*f+3*f^2/N+12*δ*(C+2*N*(1-b)+2*|f|+4*δ)+4*δ:=by
 intro x w k U hU hl
 have pos:0<1-δ:=by linarith
 have lw:-2*δ≤logR (1-δ):=by
   apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
   rw [le_sub_comm,←one_div,divLeI pos]
   nlinarith only [mulNN hδ (subNN.mpr δsmall)]
 have fac:(1+2*m/N)*((1+δ)/(1-δ))≤1+6*δ:=by
   rw [←mul_div_assoc,divLeI pos]
   nlinarith only [mlR rounding (show 0≤1+δ by linarith),mulNN hδ (subNN.mpr δsmall)]
 have taylor:rExp (-x)≤1-x+x^2:=by
   have H:=Real.norm_exp_sub_one_sub_id_le (x:=-x) (by simpa only [Real.norm_eq_abs,abs_neg] using logsmall.trans (by norm_num:(1:R)/2≤1))
   rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_neg,sq_abs,abs_le] at H
   linarith [H.2]
 have two:rExp (-x)≤2:=by
   obtain ⟨lo,hi⟩:=abs_le.mp logsmall
   change -(1/2:R)≤x at lo
   change x≤1/2 at hi
   nlinarith only [lo,taylor,mulNN (subNN.mpr hi) (subNN.mpr lo)]
 have hkw:k≥1+x+w:=by simpa [k,add_assoc,add_comm,add_left_comm] using addOneExp (x+w)
 have shift:2*N*(1-k*b)≤2*N*(1-b)+2*|f|+4*δ:=by
   have eqn:N*k≥N+f+logR (1-δ):=by
     have H:=mlL hkw hN.le
     dsimp [x,w] at H
     field_simp at H ⊢
     linarith
   have lo:-(|f|+2*δ)≤f+logR (1-δ):=by linarith [neg_abs_le f]
   have scaled:=mlR (show N-(|f|+2*δ)≤N*k by linarith) hb.le
   nlinarith only [scaled,mlL hb1 (show 0≤|f|+2*δ by positivity)]
 have cap:U≤C+2*N*(1-b)+2*|f|+4*δ:=by dsimp [U]; linarith
 have cancel:rExp (-x)*k=rExp w:=by dsimp [k]; rw [←Real.exp_add]; congr 1; ring
 have unshift:2*N*b-4*δ≤2*N*b*rExp w:=by
   have wlow: -2*δ≤N*w:=by rw [show N*w=logR (1-δ) by dsimp [w]; field_simp]; exact lw
   have h:=mlR (addOneExp w) (show 0≤2*N*b by positivity)
   nlinarith only [h,mlR wlow hb.le,mlL hb1 hδ]
 have main:M*rExp (-x)≤M-(M/N)*f+3*f^2/N:=by
   calc
     _ ≤ M*(1-x+x^2):=mlL taylor hM
     _ ≤ M-M*x+(3*N)*x^2:=by nlinarith only [mlR hm3 (sqNN x)]
     _ = _:=by dsimp [x]; field_simp
 have factored:rExp (-x)*U=M*rExp (-x)-2*N*b*rExp w:=by dsimp [U]; rw [←cancel]; ring
 have total:=hl.trans (mlR (mlR fac (expPos _).le) hU)
 nlinarith only [total,factored,main,unshift,mlL (mlR two hU) (show 0≤6*δ by positivity),mlR cap (show 0≤12*δ by positivity)]

private def logSector (σ l u:R):Set Cc:=
 {t | t.re∈Icc (logR (1-σ)) (logR (1+σ)) ∧ t.im∈Icc (-u) (-l)}

private theorem logSector_convex (σ l u:R):Convex R (logSector σ l u):=
 ((convex_Icc _ _).linear_preimage Complex.reLm).inter ((convex_Icc _ _).linear_preimage Complex.imLm)

private theorem logSector_compact (σ l u:R):IsCompact (logSector σ l u):=by
 let e:=Complex.equivRealProdCLM.toHomeomorph
 change IsCompact (e ⁻¹' (Icc (logR (1-σ)) (logR (1+σ)) ×ˢ Icc (-u) (-l)))
 exact e.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

private theorem exp_polar (t:Cc):cExp t=(rExp t.re:Cc)*unitPoint t.im:=by
 rw [Complex.ofReal_exp,unitPoint,←Complex.exp_add]
 congr 1
 apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem logSector_radius {σ l u:R} (bpos:0<1-σ) (upos:0<1+σ) {t:Cc} (ht:t∈logSector σ l u):
 ‖cExp t‖∈Icc (1-σ) (1+σ):=by
 rw [Complex.norm_exp]
 exact ⟨(Real.exp_log bpos) ▸ Real.exp_le_exp.mpr ht.1.1,
   (Real.exp_le_exp.mpr ht.1.2).trans_eq (Real.exp_log upos)⟩

private theorem unitPoint_lipschitz (x y:R):‖unitPoint x-unitPoint y‖≤|x-y|:=by
 rw [←dist_eq_norm]
 by_cases h:|x-y|≤piR
 · exact (unitPoint_chord x y h).2
 · have tri:=norm_sub_le (unitPoint x) (unitPoint y)
   rw [dist_eq_norm]
   simp only [unitPoint,Complex.norm_exp,Complex.mul_re,Complex.I_re,zero_mul,
     Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero] at tri
   change ‖Complex.exp (cI*(x:Cc))-Complex.exp (cI*(y:Cc))‖≤_
   linarith [piGtThr]

private theorem good_reference_bounds {p:CP} {n:ℕ} {H σ l u d:R} (hs:σ=H*logR n/n)
 (bpos:0<1-σ) (upos:0<1+σ) (width:u-l≤((logR n)^2)⁻¹/8-d)
 {t₀:Cc} (h₀:t₀∈logSector σ l u) (good:cExp t₀∉exceptionalShell p n H)
 {θ:R} (hθ:θ∈Icc l u):
 (∀c∈(dP p).roots,d≤‖unitPoint (-θ)-c‖)∧
 (∀t∈logSector σ l u,‖cExp t-unitPoint (-θ)‖≤σ+(u-l)):=by
 have distAngle {t:Cc} (ht:t∈logSector σ l u):‖unitPoint t.im-unitPoint (-θ)‖≤u-l:=
   (unitPoint_lipschitz ..).trans (abs_le.mpr ⟨by linarith [ht.2.1,hθ.1],by linarith [ht.2.2,hθ.2]⟩)
 have shell {t:Cc} (ht:t∈logSector σ l u):|rExp t.re-1|≤σ:=by
   have h:=logSector_radius bpos upos ht
   rw [Complex.norm_exp] at h
   exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
 constructor
 · intro c hc
   by_contra! bad
   apply good
   refine ⟨t₀.im,rExp t₀.re,hs ▸ shell h₀,exp_polar t₀,c,hc,?_⟩
   rw [dist_eq_norm]
   have tri:=norm_add_le (unitPoint t₀.im-unitPoint (-θ)) (unitPoint (-θ)-c)
   rw [sub_add_sub_cancel] at tri
   linarith [distAngle h₀]
 · intro t ht
   apply (norm_sub_le_norm_sub_add_norm_sub _ (unitPoint t.im) _).trans
   apply addLeAdd _ (distAngle ht)
   rw [exp_polar,←sub_one_mul, norm_mul,show ‖unitPoint t.im‖=1 by simp [unitPoint,Complex.norm_exp],mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
   exact shell ht

private theorem criticalFactor_log_lower (s:Multiset Cc) {w:Cc} (hw:‖w‖=1)
 {d:R} (hd:0<d) (sep:∀c∈s,d≤‖w-c‖):
 -(s.map norm).sum/d≤logR ‖(criticalFactor s).eval w⁻¹‖:=by
 have wz:w≠0:=normNeZeroIff.mp (hw.trans_ne one_ne_zero)
 have bound (t:Multiset Cc) (H:∀c∈t,d≤‖w-c‖):
     rExp (-(t.map norm).sum/d)≤‖(criticalFactor t).eval w⁻¹‖:=by
   induction t using inductionM with
   | empty=>simp [criticalFactor]
   | cons c t ih=>
     have hc:=H c (inHead ..)
     have pos:=hd.trans_le hc
     have fac:‖1-c*w⁻¹‖=‖w-c‖:=by rw [show 1-c*w⁻¹=(w-c)/w by field_simp,normDiv,hw,div_one]
     have one:1≤‖w-c‖*rExp (‖c‖/d):=by
       have tri:=norm_sub_norm_le w c
       rw [hw] at tri
       have aux:=mlR hc (divNN (nNN c) hd.le)
       have eqn:d*(‖c‖/d)=‖c‖:=by field_simp
       nlinarith only [tri,aux,eqn,mlL (addOneExp (‖c‖/d)) (nNN (w-c))]
     have low:rExp (-‖c‖/d)≤‖1-c*w⁻¹‖:=by
       rw [fac,neg_div,Real.exp_neg,←one_div,divLeI (expPos _)]; exact one
     rw [show criticalFactor (c::ₘt)=(1-C c*X)*criticalFactor t by simp [criticalFactor]]
     simp only [mCons,sCons,neg_add_rev,add_div,Real.exp_add,eval_mul,eval_sub,eval_one,eval_C,eval_X,normMul]
     exact (mulLeMul (ih (fun a ha=>H a (inCons ha))) low (expPos _).le (nNN _)).trans_eq (mulComm ..)
 exact (Real.le_log_iff_exp_le ((expPos _).trans_le (bound s sep))).mpr (bound s sep)

private noncomputable def modelConstant:R:=2*(piR+piR^2)
private noncomputable def modelBudget (n:ℕ):R:=
 min (levelLen (X^n-1)).toReal (2*(n:R)+modelConstant)

private theorem model_budget_bounds {n:ℕ} (hn:0<n) {s:R} (hs:0<s) (hs1:s≤1):
 let V:=lenμ.real (levelSet (X^n-1)∩{z:Cc | s≤‖z‖})
 V+2*n*s≤ modelBudget n∧2*(n:R)≤ modelBudget n:=by
 intro V
 let p:CP:=X^n-1
 have hp:p.Monic:=by dsimp [p]; rw [←C_1]; exact monic_X_pow_sub_C _ hn.ne'
 have hd:p.natDegree=n:=by dsimp [p]; rw [←C_1,degXPowSubC]
 have finite:levelLen p≠⊤:=(lemniscateLength_lt_top hn hp hd).ne
 have reg:lenμ (levelSet p∩{z:Cc | s≤‖z‖})≠⊤:=(lt_of_le_of_lt (μMono interL) (lt_top_iff_ne_top.mpr finite)).ne
 have lo:=toRLe finite (model_exterior_length_budget hn hs1)
 rw [tRAdd realFin reg,realOf (by positivity)] at lo
 have C0:0≤ modelConstant:=by dsimp [modelConstant]; positivity
 have hi:=toRLe realFin (model_truncated_length_upper hn hs hs1)
 change V≤(eReal (2*n*(1-s)+modelConstant)).toReal at hi
 rw [realOf (by have h:=subNN.mpr hs1; positivity)] at hi
 have core:=toRLe finite ((show eReal (2*(n:R)*1)≤_ from le_self_add).trans (model_exterior_length_budget hn (r:=1) le_rfl))
 rw [mul_one,realOf (by positivity)] at core
 exact ⟨le_min (by change 2*(n:R)*s+V≤_ at lo; linarith) (by linarith),
   le_min core (by linarith)⟩

private theorem good_sector_budget {n:ℕ} (hn:0<n) {p:CP} (hp:p.Monic) (hd:p.natDegree=n)
 {m b δ:R} (hm:0< m) (hb:0<b) (hb1:b≤1) (hδ:0≤δ) (small:δ≤1/4)
 (rounding:2*m/(n:R)≤δ) (Csmall:modelConstant≤n)
 {g:Cc} (hg:g≠0) (origin:logR ‖g‖≤(n:R)*(1-b)) (logsmall:|logR ‖g‖/(n:R)|≤1/2)
 {S:Set Cc} (conv:Convex R S) {l u:R} (hlu:l≤u) (len:u-l=2*piR/m) (angles:∀t∈S,t.im∈Icc l u)
 (close:∀t∈S,let z:=cExp t
    ‖(p.eval z+1)/(z^n*g)-1‖≤δ∧‖dval p z/((n:Cc)*z^(n-1)*g)-1‖≤δ)
 {Ω:Set Cc} (hΩ:MeasSet Ω) (sub:Ω⊆cExp '' S) (rad:∀z∈Ω,b≤‖z‖):
 let f:=logR ‖g‖
 let M:=modelBudget n
 m*lenμ.real (levelSet p∩Ω)+2*n*b≤M-(M/n)*f+
   3*f^2/n+12*δ*(modelConstant+2*n*(1-b)+2*|f|+4*δ)+4*δ:=by
 intro f M
 let N:R:=n
 have hN:0<N:=by dsimp [N]; exact_mod_cast hn
 let x:=f/N
 let w:=logR (1-δ)/N
 let h:=rExp x
 let k:=rExp (x+w)
 have pp:0<1-δ:=by linarith
 have hk:0<k:=expPos _
 have hh:0<h:=expPos _
 have kb:0<k*b:=mul_pos hk hb
 have hpow:h^n=‖g‖:=by
   rw [←Real.exp_nat_mul,show (n:R)*x=f by dsimp [x,N]; field_simp]
   exact Real.exp_log (normPosIff.mpr hg)
 have kpow:k^n=(1-δ)*‖g‖:=by
   rw [←Real.exp_nat_mul,show (n:R)*(x+w)=logR (1-δ)+f by dsimp [x,w,N]; field_simp; ring,
     Real.exp_add,Real.exp_log pp,Real.exp_log (normPosIff.mpr hg)]
 have kb1:k*b≤1:=by
   have w0:w≤0:=div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos pp.le (by linarith)) hN.le
   have x0:x≤1-b:=(divLeI hN).mpr (by linarith only [origin])
   have e:b≤rExp (b-1):=by linarith [addOneExp (b-1)]
   apply (mlL e hk.le).trans
   rw [←Real.exp_add,Real.exp_le_one_iff]
   linarith
 have comp:=good_sector_length_comparison hn hp hd hh hk hb hδ small hpow kpow conv hlu angles close hΩ sub rad
 let W:=((u-l)/(2*piR)+2/n)*((1+δ)/(h*(1-δ)))
 have W0:0≤W:=by dsimp [W]; have gap:=subNN.mpr hlu; positivity
 have MB:=model_budget_bounds hn kb kb1
 let V:=lenμ.real (levelSet (X^n-1)∩{z:Cc | k*b≤‖z‖})
 change V+2*(n:R)*(k*b)≤M∧2*(n:R)≤M at MB
 have U0:0≤M-2*N*(k*b):=by linarith [show 0≤V from volRNN,MB.1]
 have MC:M≤2*N+modelConstant:=min_le_right .. 
 apply sector_shift_budget hN hb hb1 ((by positivity:0≤2*(n:R)).trans MB.2) (by dsimp [N]; linarith) MC hδ small rounding logsmall U0
 have fin:lenμ (levelSet (X^n-1)∩{z:Cc | k*b≤‖z‖})≠⊤:=by
   apply ne_top_of_le_ne_top _ (model_truncated_length_upper hn kb kb1)
   exact realFin
 have Rb:=toRLe (ENNReal.mul_ne_top realFin fin) comp
 change _≤(eReal W*_).toReal at Rb
 rw [tRMul,realOf W0] at Rb
 change lenμ.real (levelSet p∩Ω)≤W*V at Rb
 have eqn:m*W=(1+2*m/N)*((1+δ)/(1-δ))*rExp (-x):=by
   rw [Real.exp_neg]
   dsimp only [W,h,N]
   rw [len]; field_simp
 calc
   _≤ m*(W*V):=mlL Rb hm.le
   _=(m*W)*V:=by ring
   _≤(m*W)*(M-2*N*(k*b)):=mlL (by linarith only [MB.1]) (mulNN hm.le W0)
   _=_:=by rw [eqn]

private theorem average_sector_budgets {m:ℕ} (hm:0< m) (f:R→R) {c D:R}
 (hi:IntervalIntegrable f volμ 0 (2*piR)) (mean:0≤∫t in 0..2*piR,f t) (hc:0≤c)
 (L:ℕ→R) (H:∀j< m,∀t∈Icc ((j:R)*(2*piR/m)) (((j+1:ℕ):R)*(2*piR/m)),
     (m:R)*L j≤D-c*f t):
 ∑j∈fRange m,L j≤D:=by
 let w:=2*piR/m
 let a (j:ℕ):=(j:R)*w
 have hM:0<(m:R):=by exact_mod_cast hm
 have hw:0<w:=div_pos Real.two_pi_pos hM
 have am:a m=2*piR:=by dsimp [a,w]; field_simp
 have a0:a 0=0:=by simp [a]
 have mono:Monotone a:=fun i j h=>mlR (Nat.cast_le.mpr h) hw.le
 have step j:a (j+1)-a j=w:=by dsimp [a]; push_cast; ring
 have I (j:ℕ) (hj:j< m):IntervalIntegrable f volμ (a j) (a (j+1)):=by
   apply hi.mono_set
   rw [uIcc_of_le Real.two_pi_pos.le,uIcc_of_le (mono (Nat.le_succ j))]
   exact Icc_subset_Icc (a0 ▸ mono (Nat.zero_le j)) (am ▸ mono hj)
 have localB j (hj:j∈fRange m): c*(∫t in a j..a (j+1),f t)≤w*(D-(m:R)*L j):=by
   rw [←intervalIntegral.integral_const_mul]
   have B:=intervalIntegral.integral_mono_on (mono (Nat.le_succ j)) ((I j (memRange.mp hj)).const_mul c)
     (g:=fun _:R=>D-(m:R)*L j) intervalIntegrable_const (fun t ht=>by linarith [H j (memRange.mp hj) t ht])
   simpa only [intCst,smulEqMul,step] using B
 have sum:=sumLe localB
 rw [←Finset.mul_sum,intervalIntegral.sum_integral_adjacent_intervals I,a0,am,
   ←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at sum
 have nn:0≤(m:R)*D-(m:R)*∑j∈fRange m,L j:=nonneg_of_mul_nonneg_right ((mulNN hc mean).trans sum) hw
 exact le_of_mul_le_mul_left (sub_nonneg.mp nn) hM

private theorem cover_log_sectors {m:ℕ} (hm:0< m) {σ:R} (hs1:σ<1)
 {z:Cc} (hz:|‖z‖-1|≤σ):
 ∃j∈fRange m,z∈cExp '' logSector σ (j*(2*piR/m)) (((j+1:ℕ):R)*(2*piR/m)):=by
 let θ₀:=-z.arg
 have harg:=Complex.abs_arg_le_pi z
 have turn:∃θ∈Icc (0:R) (2*piR),unitPoint (-θ)=unitPoint z.arg:=by
   by_cases h:0≤θ₀
   · exact ⟨θ₀,⟨h,by dsimp [θ₀] at *; linarith [(abs_le.mp harg).1,piPos]⟩,by simp [θ₀]⟩
   · refine ⟨θ₀+2*piR,⟨by dsimp [θ₀]; linarith [(abs_le.mp harg).2,piPos],by linarith⟩,?_⟩
     rw [show -(θ₀+2*piR)=z.arg-2*piR by dsimp [θ₀]; ring]
     dsimp [unitPoint]
     push_cast
     rw [mul_sub,Complex.exp_sub,show cI*(2*(piR:Cc))=2*piR*cI by ring,Complex.exp_two_pi_mul_I,div_one]
 obtain ⟨θ,hθ,hturn⟩:=turn
 have hM:0<(m:R):=by exact_mod_cast hm
 let w:=2*piR/m
 have hw:0<w:=div_pos Real.two_pi_pos hM
 have endp:(m:R)*w=2*piR:=by dsimp [w]; field_simp
 have index:∃j< m,(j:R)*w≤θ∧θ≤((j+1:ℕ):R)*w:=by
   by_cases endpt:θ=2*piR
   · refine ⟨m-1,by omega,?_,?_⟩
     · rw [endpt,←endp]; exact mlR (Nat.cast_le.mpr (Nat.sub_le _ _)) hw.le
     · rw [Nat.sub_add_cancel hm,show (m:R)*w=2*piR from endp,endpt]
   · let j:=⌊θ/w⌋₊
     have hlt:θ/w< m:=(div_lt_iff₀ hw).mpr (by rw [endp]; exact lt_of_le_of_ne hθ.2 endpt)
     exact ⟨j,Nat.floor_lt (divNN hθ.1 hw.le) |>.mpr hlt,(leDivI hw).mp (floLe (divNN hθ.1 hw.le)),(by
       push_cast; exact ((div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)).le)⟩
 obtain ⟨j,hj,lo,up⟩:=index
 have rr:=abs_le.mp hz
 have pos:0<‖z‖:=by linarith [rr.1]
 let t:Cc:=(logR ‖z‖:R)+(-θ:R)*cI
 have re:t.re=logR ‖z‖:=by simp [t]
 have im:t.im= -θ:=by simp [t]
 refine ⟨j,memRange.mpr hj,t,⟨?_,?_⟩,?_⟩
 · rw [re]; exact ⟨Real.log_le_log (by linarith) (by linarith [rr.1]),Real.log_le_log pos (by linarith [rr.2])⟩
 · rw [im]; exact ⟨neg_le_neg up,neg_le_neg lo⟩
 rw [exp_polar,re,im,Real.exp_log pos,hturn]
 simp [unitPoint,mul_comm cI,Complex.norm_mul_exp_arg_mul_I]

private structure ShellGrid (n:ℕ) (A H η:R) where
  cells:ℕ
  d:R
  δ:R
  B:R
  cells_pos:0<cells
  d_pos:0<d
  δ_nn:0≤δ
  δ_small:δ≤1/4
  B_ge:A≤B
  mass_separation:A/d≤B
  bias_small:B/n≤1/2
  rounding:2*cells/(n:R)≤δ
  σ_small:H*logR n/n≤1/2
  gap:2*piR/cells≤((logR n)^2)⁻¹/8-d
  near:H*logR n/n+2*piR/cells≤d/2
  mass_small:4*A≤((n:R)-1)*d
  origin_small:rExp 1*A≤(n:R)/2
  variation: A*((H*logR n/n+2*piR/cells)/((1/2)*d))≤1/2
  relative:
    let v:=2*(A*((H*logR n/n+2*piR/cells)/((1/2)*d)))
    let a:=4*A/(((n:R)-1)*d)+(rExp 1*A/((n:R)/2))^2
    a*(1+v)+v≤δ
  error:3*B^2/n+12*δ*(modelConstant+2*H*logR n+2*B+4*δ)+4*δ≤η

private theorem eventually_shell_grid {A H η:R} (hA:1≤A) (hH:4≤H) (hη:0<η):
 ∀ᶠ n:ℕ in atTop,Nonempty (ShellGrid n A H η):=by
 let Z:=H+2*piR
 let V:=64*A*Z
 let E:=128*A+(2*rExp 1*A)^2
 let D:=4+2*E+V
 let K:=16*A
 have z0:0<Z:=by dsimp [Z]; linarith [piPos]
 have v0:0<V:=by dsimp [V]; positivity
 have e0:0<E:=by dsimp [E]; positivity
 have d0:0<D:=by dsimp [D]; positivity
 have k0:0<K:=by dsimp [K]; positivity
 let L (n:ℕ):=logR n
 let t (n:ℕ):=(L n)⁻¹
 have natlim:=tendNatAtTAtT (R:=R)
 have Llim:=Real.tendsto_log_atTop.comp natlim
 have tl:Tendsto t atTop (𝓝 0):=tendsto_inv_atTop_zero.comp Llim
 have small (c:R) (j:ℕ) (hj:0<j) {ε:R} (hε:0<ε):∀ᶠ n:ℕ in atTop,c*(t n)^j≤ε:=by
   apply Filter.Tendsto.eventually_le_const hε
   simpa [zero_pow hj.ne'] using (tl.pow j).const_mul c
 have lim:Tendsto (fun n:ℕ=>(L n)^16/(n:R)) atTop (𝓝 0):=by
   simpa [L,compDef] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 16 OneNeZero).comp natlim
 let err (t:R):=3*K^2*t^12+12*D*(modelConstant*t^6+2*H*t^5+2*K*t^4+4*D*t^12)+4*D*t^6
 have errlim:Tendsto (fun n=>err (t n)) atTop (𝓝 0):=by
   have ec:Continuous err:=by dsimp [err]; fun_prop
   simpa [err,compDef] using ec.continuousAt.tendsto.comp tl
 filter_upwards [evenGeAtT 3,Llim.eventually_ge_atTop 1,lim.eventually_le_const zero_lt_one,
   small H 15 (by decide) (by norm_num:(0:R)<1/2),
   small Z 6 (by decide) (by norm_num:(0:R)<1/32),small (128*A) 14 (by decide) zero_lt_one,
   small (2*rExp 1*A) 16 (by decide) zero_lt_one,small V 6 (by decide) zero_lt_one,
   small D 6 (by decide) (by norm_num:(0:R)<1/4),small K 14 (by decide) (by norm_num:(0:R)<1/2),
   errlim.eventually_le_const hη] with n hn hL hinv hs hZ hmass hor hv hδ hb herr
 let N:R:=n
 let u:=t n
 let m:=⌈(L n)^8⌉₊
 have hN:0<N:=by dsimp [N]; exact_mod_cast (by omega:0<n)
 have L1:1≤L n:=hL
 have L0:0<L n:=by linarith
 have u0:0<u:=inv_pos.mpr L0
 have u1:u≤1:=inv_le_one_of_one_le₀ L1
 have invN:N⁻¹≤u^16:=by
   change (L n)^16/N≤1 at hinv
   have h: (L n)^16≤N:=by simpa using (divLeI hN).mp hinv
   simpa [u,t,inv_pow] using inv_anti₀ (pow_pos L0 16) h
 have mlo:(L n)^8≤(m:R):=Nat.le_ceil _
 have mp:0<(m:R):=(pow_pos L0 _).trans_le mlo
 have mhi:(m:R)≤2*(L n)^8:=by
   have hi:=Nat.ceil_lt_add_one (show 0≤(L n)^8 by positivity)
   linarith [one_le_pow₀ L1 (n:=8)]
 have power (i j:ℕ) (h:i≤j):u^j≤u^i:=pow_le_pow_of_le_one u0.le u1 h
 have idL:(L n)*u=1:=mul_inv_cancel₀ L0.ne'
 have timesL (j:ℕ): L n*u^(j+1)=u^j:=by rw [pow_succ]; linear_combination u^j*idL
 have sig:H*L n/N≤H*u^15:=by rw [div_eq_mul_inv]; exact (mlL invN (by positivity)).trans_eq (by linear_combination H*(timesL 15))
 have span:2*piR/m≤2*piR*u^8:=by
   rw [div_eq_mul_inv]; apply mlL _ Real.two_pi_pos.le
   simpa [u,t,inv_pow] using inv_anti₀ (pow_pos L0 8) mlo
 let z:=H*L n/N+2*piR/m
 let d:=u^2/16
 let δ:=D*u^6
 let B:=K/u^2
 have dd:0<d:=by dsimp [d]; positivity
 have errpos:0≤δ:=mulNN d0.le (powNN u0.le _)
 have zpos:0≤z:=by dsimp [z]; positivity
 have zb:z≤Z*u^8:=by dsimp [z,Z]; linarith only [sig,mlL (power 8 15 (by decide)) (show 0≤H by linarith),span]
 have zd:z≤d/2:=by
   apply zb.trans
   dsimp [d]; change Z*u^6≤1/32 at hZ
   nlinarith only [mlR hZ (sqNN u)]
 have gn:2*piR/m≤((logR n)^2)⁻¹/8-d:=by
   have du:((logR n)^2)⁻¹=u^2:=by simp [u,t,L,inv_pow]
   rw [du]
   have non:0≤H*L n/N:=by positivity
   dsimp [d,z] at zd ⊢; linarith
 have h2:2≤N:=by dsimp [N]; exact_mod_cast (by omega:2≤n)
 have low:1≤N*u^16:=by rw [←one_div] at invN; linarith only [(divLeI hN).mp invN]
 have nd:4*A≤(N-1)*d:=by
   change 128*A*u^14≤1 at hmass
   have h:=mlR (hmass.trans low) (inv_nonneg.mpr (powNN u0.le 14))
   have id:(u^14)⁻¹*u^14=1:=inv_mul_cancel₀ (pow_ne_zero _ u0.ne')
   have big:128*A≤N*u^2:=by
     apply (le_of_mul_le_mul_left (a:=u^14) _ (pow_pos u0 14))
     nlinarith only [hmass,low]
   dsimp [d]
   nlinarith only [big,mlR (show N/2≤N-1 by linarith) (sqNN u)]
 have origin:rExp 1*A≤N/2:=by
   have h:=mlL invN (show 0≤2*rExp 1*A by positivity)
   change 2*rExp 1*A*u^16≤1 at hor
   have H':2*rExp 1*A/N≤1:=by simpa [div_eq_mul_inv] using h.trans hor
   linarith [(divLeI hN).mp H']
 have Bbig:A≤B:=by
   apply (leDivI (pow_pos u0 _)).mpr; dsimp [K]; nlinarith only [mlL (pow_le_one₀ u0.le u1 (n:=2)) (show 0≤A by linarith),hA]
 have bN:B/N≤K*u^14:=by
   rw [div_eq_mul_inv]; apply (mlL invN (by dsimp [B]; positivity)).trans_eq
   dsimp [B]; field_simp
 have Vb:2*(A*(z/((1/2)*d)))≤V*u^6:=by
   rw [←mul_assoc,←mul_div_assoc]
   apply (divLeI (by positivity)).mpr
   dsimp [V,d]
   nlinarith only [mlL zb (show 0≤2*A by linarith)]
 have term:4*A/((N-1)*d)≤128*A*u^14:=by
   apply (divLeI (mul_pos (by linarith) dd)).mpr
   dsimp [d]
   nlinarith only [mlL low (show 0≤4*A by linarith),mlR (show N/2≤N-1 by linarith) (show 0≤8*A*u^16 by positivity)]
 have t2:(rExp 1*A/(N/2))^2≤(2*rExp 1*A)^2*u^32:=by
   rw [show rExp 1*A/(N/2)=(2*rExp 1*A)*N⁻¹ by ring,mul_pow,show u^32=(u^16)^2 by ring]
   gcongr
 have ea:4*A/((N-1)*d)+(rExp 1*A/(N/2))^2≤E*u^6:=by
   dsimp [E]
   nlinarith only [term,t2,mlL (power 6 14 (by decide)) (show 0≤128*A by positivity),
     mlL (power 6 32 (by decide)) (sqNN (2*rExp 1*A))]
 have hb1:2*(A*(z/((1/2)*d)))≤1:=Vb.trans hv
 have round:2*m/N≤δ:=by
   rw [div_eq_mul_inv]
   apply (mulLeMul (mlL mhi (by norm_num:0≤(2:R))) invN (invNN.mpr hN.le) (by positivity)).trans
   change _≤D*u^6
   have id8:(L n)^8*u^16=u^8:=by dsimp [u,t]; field_simp
   nlinarith only [mlL (power 6 8 (by decide)) (by norm_num:0≤(4:R)),mlR (show 4≤D by dsimp [D]; linarith) (powNN u0.le 6),id8]
 refine ⟨⟨m,d,δ,B,Nat.cast_pos.mp mp,dd,errpos,hδ,Bbig,?_,bN.trans hb,round,sig.trans hs,gn,zd,nd,origin,by linarith only [hb1],?_,?_⟩⟩
 · dsimp [B,d,K]; apply le_of_eq; ring
 · dsimp only
   apply (addLeAdd (mulLeMul ea (by linarith only [hb1]:1+2*(A*(z/((1/2)*d)))≤2) (by dsimp [z]; positivity) (by positivity)) Vb).trans
   dsimp [δ,D]; nlinarith only [powNN u0.le 6]
 · apply le_trans _ herr
   change 3*B^2/N+12*δ*(modelConstant+2*H*L n+2*B+4*δ)+4*δ≤err u
   have sq:B^2/N≤K^2*u^12:=by
     rw [div_eq_mul_inv]; apply (mlL invN (sqNN _)).trans_eq
     dsimp [B]; field_simp
   have eqn:δ*(modelConstant+2*H*L n+2*B+4*δ)=D*(modelConstant*u^6+2*H*u^5+2*K*u^4+4*D*u^12):=by
     have j:u^6*B=K*u^4:=by dsimp [B]; field_simp
     dsimp only [δ]
     linear_combination 2*D*H*(timesL 5)+2*D*j
   dsimp only [err]
   rw [show 4*D*u^6=4*δ by dsimp [δ]; ring]
   nlinarith only [sq,eqn,show 3*B^2/N=3*(B^2/N) by ring]

private theorem grid_power_approximation {n:ℕ} (hn:3≤n) {A H η:R} (G:ShellGrid n A H η)
 {p:CP} (hp:p.Monic) (hd:p.natDegree=n) (hm:0< mass p) (hM:mass p≤A)
 (h0:(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A)
 {z w:Cc} (hw:‖w‖=1) (hr:1/2≤‖z‖) (sep:∀c∈(dP p).roots,G.d≤‖w-c‖)
 (near:‖z-w‖≤H*logR n/n+2*piR/G.cells):
 let g:=(criticalFactor (dP p).roots).eval w⁻¹
 g≠0∧‖(p.eval z+1)/(z^n*g)-1‖≤G.δ∧‖dval p z/((n:Cc)*z^(n-1)*g)-1‖≤G.δ:=by
 obtain ⟨k,rfl⟩:=asSucc (by omega:n≠0)
 intro g
 let N:R:=(k+1:ℕ)
 let Z:=H*logR (k+1:ℕ)/N+2*piR/G.cells
 let v:=A*(Z/((1/2)*G.d))
 let a:=4*A/((N-1)*G.d)+(rExp 1*A/(N/2))^2
 have hN:0<N:=by dsimp [N]; positivity
 have hA:=hm.le.trans hM
 have hZ:0≤Z:=(nNN _).trans near
 have hk:(k:R)=N-1:=by dsimp [N]; push_cast; ring
 have kval:0<(k:R):=by exact_mod_cast (by omega:0<k)
 have dp:=G.d_pos
 have rp:0<‖z‖:=by linarith
 have vr:mass p*(‖z-w‖/(‖z‖*G.d))≤v:=by
   apply mulLeMul hM _ (by positivity) hA
   apply (divLeDivNNR near (by positivity)).trans
   exact divLeDivNNL hZ (mul_pos (by norm_num) G.d_pos) (mlR hr G.d_pos.le)
 have small:4*mass p≤(k:R)*G.d:=by rw [hk]; exact (mlL hM (by norm_num:0≤(4:R))).trans G.mass_small
 have hnr:N/2≤N*‖z‖:=by linarith only [mlL hr hN.le]
 obtain ⟨gn,der,poly⟩:=good_neighborhood_power_approximation (by omega:0<k) hp hd
   (normPosIff.mp (by linarith:0<‖z‖)) (normNeZeroIff.mp (hw.trans_ne one_ne_zero)) G.d_pos sep
   (near.trans G.near) hm small (vr.trans G.variation) h0 (G.origin_small.trans hnr)
 have ea:4*mass p/((k:R)*G.d)+(rExp 1*A/(N*‖z‖))^2≤a:=by
   dsimp only [a]; rw [←hk]; apply addLeAdd
   · exact divLeDivNNR (mlL hM (by norm_num:0≤(4:R))) (mulNN kval.le G.d_pos.le)
   · apply powLeL (by positivity); exact divLeDivNNL (by positivity) (by positivity) hnr
 have cv: a*(1+2*v)+2*v≤G.δ:=G.relative
 have vv:0≤v:=mulNN hA (divNN hZ (mulNN (by norm_num) G.d_pos.le))
 have aa:0≤a:=by dsimp [a]; rw [←hk]; positivity
 have d0:=mlL vr (by norm_num:0≤(2:R))
 have da:2*v≤G.δ:=by nlinarith only [cv,mulNN aa (show 0≤1+2*v by positivity)]
 exact ⟨gn,poly.trans ((addLeAdd (mulLeMul ea (addLeAdd le_rfl d0) (by positivity) aa) d0).trans cv),
   der.trans (d0.trans da)⟩

private theorem shell_cell_estimate {n:ℕ} (hn:3≤n) {A H η:R} (hA:1≤A) (hH:4≤H)
 (grid:ShellGrid n A H η) (Csmall:modelConstant≤n) (Alog:3*A≤H*logR n)
 {p:CP} (hp:p.Monic) (hd:p.natDegree=n) (hm:0< mass p) (hM:mass p≤A)
 (h0:(n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A)
 {l u:R} (len:u-l=2*piR/grid.cells)
 (hit:∃t∈logSector (H*logR n/n) l u,cExp t∉exceptionalShell p n H) {θ:R} (hθ:θ∈Icc l u):
 let σ:=H*logR n/n
 let M:=modelBudget n
 let f:=logR ‖(criticalFactor (dP p).roots).eval (circleMap 0 1 θ)‖
 grid.cells*lenμ.real (levelSet p∩cExp '' logSector σ l u)+2*n*(1-σ)≤M-(M/n)*f+η:=by
 intro σ M f
 let S:=logSector σ l u
 let b:=1-σ
 let w:=unitPoint (-θ)
 let g:=(criticalFactor (dP p).roots).eval w⁻¹
 have hN:0<(n:R):=by exact_mod_cast (by omega:0<n)
 have mpos:0<(grid.cells:R):=Nat.cast_pos.mpr grid.cells_pos
 have σ0:0≤σ:=by dsimp [σ]; exact divNN (mulNN (by linarith) (Real.log_nonneg (by exact_mod_cast (by omega:1≤n)))) hN.le
 have bp:0<b:=by have h:σ≤1/2:=grid.σ_small; dsimp [b]; linarith
 have up:0<1+σ:=by linarith
 have wu:‖w‖=1:=by simp [w,unitPoint,Complex.norm_exp]
 have winv:w⁻¹=circleMap 0 1 θ:=by simp [w,unitPoint,circleMap_zero,←Complex.exp_neg,mul_comm cI]
 have fe:f=logR ‖g‖:=by dsimp only [f,g]; rw [winv]
 obtain ⟨t₀,h₀,good⟩:=hit
 obtain ⟨sep,near⟩:=good_reference_bounds (n:=n) (H:=H) (d:=grid.d) (σ:=σ) rfl bp up
   (len.trans_le grid.gap) h₀ good hθ
 have close t (ht:t∈S):=grid_power_approximation hn grid hp hd hm hM h0 wu
   (show 1/2≤‖cExp t‖ by linarith [(logSector_radius bp up ht).1,grid.σ_small]) sep
   ((near t ht).trans_eq (by rw [len]))
 have hg:g≠0:=(close t₀ h₀).1
 have hi:f≤A:=(fe ▸ criticalFactor_log_upper (dP p).roots (by simp [wu]:‖w⁻¹‖≤1)).trans hM
 have lo: -A/grid.d≤f:=by
   rw [fe]
   exact (divLeDivNNR (neg_le_neg hM) grid.d_pos.le).trans (criticalFactor_log_lower _ wu grid.d_pos sep)
 have Bnn:0≤grid.B:=(by linarith:0≤A).trans grid.B_ge
 have absf:|f|≤grid.B:=abs_le.mpr ⟨by rw [neg_div] at lo; exact (neg_le_neg grid.mass_separation).trans lo,hi.trans grid.B_ge⟩
 have eqN:(n:R)*(1-b)=H*logR n:=by dsimp [b,σ]; field_simp; ring
 have hlu:l≤u:=by linarith [div_pos Real.two_pi_pos mpos]
 have result:=good_sector_budget (by omega:0<n) hp hd mpos bp (by dsimp [b]; linarith) grid.δ_nn grid.δ_small grid.rounding Csmall
   hg (by rw [eqN,←fe]; linarith) (by rw [←fe,abs_div,abs_of_pos hN]; exact (divLeDivNNR absf hN.le).trans grid.bias_small)
   (S:=S) (logSector_convex ..) (l:=-u) (u:=-l) (by linarith)
   (by linarith only [len]) (fun t ht=>ht.2) (fun t ht=>(close t ht).2)
   (hΩ:=((logSector_compact σ l u).image Complex.continuous_exp).measurableSet) Subset.rfl
   (by rintro z ⟨t,ht,rfl⟩; exact (logSector_radius bp up ht).1)
 change _≤M-(M/n)*logR ‖g‖+3*(logR ‖g‖)^2/n+12*grid.δ*(modelConstant+2*n*(1-b)+2*|logR ‖g‖|+4*grid.δ)+4*grid.δ at result
 rw [←fe,show 2*(n:R)*(1-b)=2*H*logR n by linarith only [eqN]] at result
 have sq:f^2≤grid.B^2:=by simpa using powLeL (abs_nonneg f) absf 2
 have err:=grid.error
 nlinarith only [result,err,divLeDivNNR (mlL sq (by norm_num:0≤(3:R))) hN.le,mlL absf (show 0≤24*grid.δ by positivity [grid.δ_nn])]

theorem good_shell_comparison {A H η:R} (hA:1≤A) (hH:4≤H) (hη:0<η):
 ∀ᶠ n:ℕ in atTop,∀p:CP,p.Monic→p.natDegree=n→p.coeff (n-1)=0→0< mass p→mass p≤A→
 (n:R)*‖1+p.eval 0‖^((n:R)⁻¹)≤A→let σ:=H*logR n/n
 lenμ.real (levelSet p∩({z:Cc | |‖z‖-1|≤σ} \ exceptionalShell p n H))+2*n*(1-σ)≤
 (levelLen (X^n-1)).toReal+η:=by
 classical
 have natlim:=tendNatAtTAtT (R:=R)
 have loglim:=Real.tendsto_log_atTop.comp natlim
 filter_upwards [eventually_shell_grid hA hH hη,evenGeAtT 3,natlim.eventually_ge_atTop modelConstant,
   loglim.eventually_ge_atTop (3*A)] with n ⟨grid⟩ hn hC loglarge
 intro p hp hd _ hm hM h0 σ
 let M:=modelBudget n
 let N:R:=n
 have hN:0<N:=by dsimp [N]; exact_mod_cast (by omega:0<n)
 change 3*A≤logR n at loglarge
 have logpos:0≤logR n:=by linarith
 have Alog:3*A≤H*logR n:=by nlinarith only [loglarge,mlR (show 1≤H by linarith) logpos]
 have σ0:0≤σ:=divNN (mulNN (by linarith) logpos) hN.le
 have σ1:σ<1:=lt_of_le_of_lt grid.σ_small (by norm_num)
 let m:=grid.cells
 let w:=2*piR/m
 let a (j:ℕ):=(j:R)*w
 let S (j:ℕ):=logSector σ (a j) (a (j+1))
 let Hit (j:ℕ):Prop:=∃t∈S j,cExp t∉exceptionalShell p n H
 let region (j:ℕ):Set Cc:=if Hit j then levelSet p∩cExp '' S j else ∅
 let L (j:ℕ):=lenμ.real (region j)
 let f (t:R):=logR ‖(criticalFactor (dP p).roots).eval (circleMap 0 1 t)‖
 have hMlo:2*N≤M:=(model_budget_bounds (n:=n) (by omega) (s:=1) zero_lt_one le_rfl).2
 have M0:0≤M:=(by positivity:0≤2*N).trans hMlo
 have cap:M≤3*N:=by have h:M≤2*N+modelConstant:=min_le_right ..; linarith
 have c0:0≤M/N:=divNN M0 hN.le
 have c3:M/N≤3:=(divLeI hN).mpr cap
 have localB (j:ℕ) (_:j< m) (t:R) (ht:t∈Icc (a j) (a (j+1))):
    (m:R)*L j≤(M+η-2*N*(1-σ))-(M/N)*f t:=by
   by_cases h:Hit j
   · have gap:a (j+1)-a j=w:=by dsimp [a]; push_cast; ring
     have bound:=shell_cell_estimate hn hA hH grid hC Alog hp hd hm hM h0 gap h ht
     change (m:R)*lenμ.real (levelSet p∩cExp '' S j)+2*N*(1-σ)≤M-(M/N)*f t+η at bound
     simp only [L,region,if_pos h]
     linarith only [bound]
   · simp only [L,region,if_neg h,measureReal_empty,mul_zero]
     have B:f t≤A:=(criticalFactor_log_upper _ (by simp:‖circleMap 0 1 t‖≤1)).trans hM
     have sig:N*σ=H*logR n:=by dsimp [N,σ]; field_simp
     nlinarith only [mulLeMulOfNNL B c0,mlR c3 (by linarith:0≤A),hMlo,sig,Alog,hη,logpos,mlR (show 0≤H by linarith) logpos]
 have mean:0≤∫t in 0..2*piR,f t:=by
   have h:=criticalFactor_mean (dP p).roots
   rw [Real.circleAverage_def,smul_eq_mul] at h
   exact nonneg_of_mul_nonneg_right h (inv_pos.mpr Real.two_pi_pos)
 have sum:=average_sector_budgets grid.cells_pos f (criticalFactor _ |>.intervalIntegrable_mahlerMeasure) mean c0 L localB
 let Q:=levelSet p∩({z:Cc | |‖z‖-1|≤σ} \ exceptionalShell p n H)
 have cover:Q⊆⋃j∈fRange m,region j:=by
   intro z hz
   obtain ⟨j,hj,t,ht,eqn⟩:=cover_log_sectors grid.cells_pos σ1 hz.2.1
   have hit:Hit j:=⟨t,ht,by rw [eqn]; exact hz.2.2⟩
   refine mem_iUnion₂.mpr ⟨j,hj,?_⟩
   simp only [region,if_pos hit]; exact ⟨hz.1,t,ht,eqn⟩
 have sub:(⋃j∈fRange m,region j)⊆levelSet p:=by
   intro z hz
   obtain ⟨j,_,hz⟩:=mem_iUnion₂.mp hz
   by_cases h:Hit j
   · exact (show z∈levelSet p∩cExp '' S j by simpa [region,h] using hz).1
   · simp [region,h] at hz
 have finite:lenμ (⋃j∈fRange m,region j)≠⊤:=(lt_of_le_of_lt (μMono sub) (lemniscateLength_lt_top (by omega) hp hd)).ne
 have len:lenμ.real Q≤∑j∈fRange m,L j:=(volRMono cover finite).trans (measureReal_biUnion_finset_le _ _)
 have model:M≤(levelLen (X^n-1)).toReal:=min_le_left .. 
 change lenμ.real Q+2*N*(1-σ)≤_
 linarith only [len,sum,model]
end OMA.Erdos114HighDegree

theorem OMA.solution : OMA.R_Erdos114_erdos_114_variants_large_n_R1.H2 :=
  OMA.Erdos114HighDegree.rigidity_of_good_shell_comparison OMA.Erdos114HighDegree.good_shell_comparison
