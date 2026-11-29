import OMAReductions.R_Erdos88_erdos_88_variants_kwan_sah_sauermann_sawhney_R1
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib
/-! Step H2 of reduction Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney.R1.
Everything below up to `Erdos88RootCopy.root_solution` is copied unchanged from the merged proof
`proofs/Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney.lean` on main (only its final theorem
is renamed). The step follows from that theorem with `η = a / 2`, together with the edge-density
lemma `KSSS.k40` of the same proof (a Ramsey graph has at least `ε n²` edges), which absorbs the
`n^(3/2)` window into `(a / 2) e(G)` for large `n`. -/
/-! Kwan,Sah,Sauermann and Sawhney (2023),and Alon,Krivelevich and Sudakov (2003). -/
open Finset (abs_sum_le_sum_abs card_biUnion_le card_eq_sum_card_fiberwise card_eq_zero card_filter card_filter_add_card_filter_not card_filter_powersetCard_subset card_image_le card_insert_of_notMem card_le_card card_pos card_powersetCard card_range card_sdiff_of_subset card_union_le card_union_of_disjoint card_univ prod_add prod_congr prod_const prod_eq_zero prod_insert prod_inv_distrib prod_le_prod prod_mul_distrib prod_univ_sum sum_add_distrib sum_bij' sum_comm sum_congr sum_const sum_div sum_eq_zero sum_filter sum_insert sum_le_sum sum_le_sum_of_subset_of_nonneg sum_le_univ_sum_of_nonneg sum_map sum_nonneg sum_powerset_insert sum_range_succ sum_sdiff sum_sub_distrib sum_subset sum_union)
open Real (abs_exp add_one_le_exp dist_eq exp_add exp_le_exp exp_le_one_iff exp_pos exp_sum exp_zero fourier_real_eq_integral_exp_smul log_pos norm_eq_abs norm_of_nonneg one_le_rpow pi_gt_three pi_pos rpow_add rpow_def_of_pos rpow_le_rpow rpow_le_rpow_of_exponent_le rpow_mul rpow_mul_natCast rpow_natCast rpow_neg rpow_nonneg rpow_one rpow_pos_of_pos sq_sqrt sqrt_eq_rpow sqrt_nonneg sqrt_pos)
open Complex (conj_ofReal mul_im mul_re normSq_apply norm_exp_ofReal_mul_I norm_real ofReal_add ofReal_im ofReal_inv ofReal_mul ofReal_pow ofReal_re ofReal_sub ofReal_sum ofReal_zero re_le_norm re_ofReal_mul real_smul sq_norm sub_re)
open Fintype (card_fin card_piFinset mem_piFinset sum_prod_type)
open Filter SimpleGraph
open scoped Topology
open _root_ renaming mul_le_mul_of_nonneg_left → j0, mul_le_mul_of_nonneg_right → j1, sq_nonneg → j8, mul_nonneg → j12, pow_le_pow_left₀ → j14, div_le_iff₀ → j15, abs_nonneg → j16, nsmul_eq_mul → j17, abs_of_nonneg → j19, mul_assoc → j24, mul_le_mul → j25, abs_of_pos → j32, congrArg → j36, norm_nonneg → j38, div_eq_inv_mul → j39, le_trans → j41, le_div_iff₀ → j42, mul_one → j43, pow_nonneg → j45, sub_nonneg → j46, mul_pow → j50, one_mul → j56, abs_mul → j57, mul_comm → j60, add_le_add → j63, div_nonneg → j65, le_max_left → j67, mul_pos → j68, le_max_right → j69, mul_zero → j73, div_pos → j75
open Finset renaming mem_filter → j2, mul_sum → j3, mem_powersetCard → j5, sum_le_sum → j6, sum_congr → j7, mem_powerset → j9, sum_add_distrib → j11, mem_sdiff → j13, filter_subset → j18, sum_mul → j20, mem_univ → j22, sum_const → j23, sdiff_subset → j26, sum_sub_distrib → j28, card_powersetCard → j30, sum_comm → j31, mem_map → j33, mem_union → j37, card_le_card → j40, card_univ → j47, mem_product → j49, sum_nonneg → j52, mem_range → j61, sum_div → j62, mem_insert → j64, mem_biUnion → j74
open _root_.Nat renaming cast_nonneg → j4, cast_le → j29, choose_pos → j51, cast_sum → j53, cast_pos → j66, cast_add → j71, cast_ofNat → j72
open Real renaming rpow_le_rpow_of_exponent_le → j10, rpow_pos_of_pos → j21, rpow_nonneg → j27, rpow_add → j34, rpow_natCast → j35, sqrt_nonneg → j48, rpow_mul → j59, sq_sqrt → j70
open Fintype renaming card_fin → j44, mem_piFinset → j55, sum_prod_type → j58
open Complex renaming exp_add → j54
namespace KSSS
def RamseyGraph {V:Type*} (G:SimpleGraph V) (C:ℝ) (n:ℕ):Prop:=
 (G.cliqueNum:ℝ)< C*Real.logb 2 n∧(G.indepNum:ℝ)< C*Real.logb 2 n
def Realizes {V:Type*} (G:SimpleGraph V) (m:ℕ):Prop:=
 ∃ S:Finset V,(G.induce (S:Set V)).edgeSet.ncard=m
lemma iso_edges {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W} (f:G ≃g H) :
   G.edgeSet.ncard=H.edgeSet.ncard:=
 Nat.card_congr f.mapEdgeSet
lemma realizes_up {V W:Type*} [Finite W] {G:SimpleGraph V} {H:SimpleGraph W}
   (f:G ↪g H) {m:ℕ} (h:Realizes G m):Realizes H m:=by
 classical
 obtain ⟨s,hs⟩:=h
 let g:=f.comp (SimpleGraph.Embedding.induce (G:=G) (s:Set V))
 let t:=Set.range g
 refine ⟨t.toFinite.toFinset, ?_⟩
 rw [Set.Finite.coe_toFinset]
 exact (iso_edges g.isoInduceRange).symm.trans hs
lemma clique_mono {V W:Type*} [Finite W] {G:SimpleGraph V} {H:SimpleGraph W}
   (f:G ↪g H):G.cliqueNum≤H.cliqueNum:=by
 classical
 obtain ⟨s,h,hc⟩:=G.exists_isNClique_cliqueNum
 have hi:H.IsClique (s.map f.toEmbedding:Finset W):=by
   rw [Finset.coe_map]
   intro x hx y hy hxy
   obtain ⟨a,ha,rfl⟩:=hx
   obtain ⟨b,hb,rfl⟩:=hy
   exact f.map_rel_iff.mpr (h ha hb (fun e => hxy (j36 f e)))
 simpa [hc] using hi.card_le_cliqueNum
lemma indep_mono {V W:Type*} [Finite W] {G:SimpleGraph V} {H:SimpleGraph W}
   (f:G ↪g H):G.indepNum≤H.indepNum:=by
 simpa using clique_mono (SimpleGraph.Embedding.complEquiv f)
lemma k6 {V:Type*} [Fintype V] (G:SimpleGraph V) :
   G.edgeSet.ncard≤Fintype.card V ^ 2:=by
 classical
 change Nat.card G.edgeSet≤_
 rw [Nat.card_eq_fintype_card, ← G.edgeFinset_card]
 refine SimpleGraph.card_edgeFinset_le_card_choose_two.trans ?_
 rw [Nat.choose_two_right]
 have h:=Nat.sub_le (Fintype.card V) 1
 exact (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_left (Fintype.card V) h])
theorem crossing {n m:ℕ} (G:SimpleGraph (Fin n)) {q:ℝ}
   (hq:0< q) (hq' :q≤1) (hm:0< m) (hend:m≤q*G.edgeSet.ncard) :
   ∃ (k:ℕ) (H:SimpleGraph (Fin k)),Nonempty (H ↪g G)∧
     (m:ℝ)≤q*H.edgeSet.ncard∧|(m:ℝ) - q*H.edgeSet.ncard|≤k:=by
 classical
 let P (k:ℕ):=∃ H:SimpleGraph (Fin k),Nonempty (H ↪g G)∧(m:ℝ)≤q*H.edgeSet.ncard
 have hex :∃ k,P k:=⟨n,G,⟨SimpleGraph.Embedding.refl⟩,hend⟩
 let k:=Nat.find hex
 obtain ⟨H,⟨f⟩,hH⟩:=Nat.find_spec hex
 change SimpleGraph (Fin k) at H
 have hsq:=k6 H
 rw [j44] at hsq
 have hk:0< k:=by
   by_contra! he
   have hz:H.edgeSet.ncard=0:=by simpa [Nat.eq_zero_of_le_zero he] using hsq
   have ht:(m:ℝ)≤q*H.edgeSet.ncard:=hH
   rw [hz,Nat.cast_zero,j73] at ht
   exact (not_lt_of_ge ht) (by exact_mod_cast hm)
 let x:Fin k:=⟨0,hk⟩
 let s:Set (Fin k):= {x}ᶜ
 let J:=H.induce s
 let j:=Fintype.card s
 let e:=(Fintype.equivFin s).symm
 let I:=SimpleGraph.Iso.comap e J
 have hj:j< k:=by
   dsimp [j,s]
   rw [Fintype.card_compl_set]
   simp
   omega
 have hbelow:q*J.edgeSet.ncard< m:=by
   by_contra! hn
   apply Nat.find_min hex hj
   exact ⟨_,⟨f.comp ((SimpleGraph.Embedding.induce (G:=H) s).comp I.toEmbedding)⟩,
     (iso_edges I).symm ▸ hn⟩
 have hdel:J.edgeSet.ncard=H.edgeSet.ncard - H.degree x:=by
   change Nat.card J.edgeSet=Nat.card H.edgeSet - _
   simp only [Nat.card_eq_fintype_card, ← edgeFinset_card]
   exact (H.card_edgeFinset_induce_compl_singleton x).trans (H.card_edgeFinset_deleteIncidenceSet x)
 have hd:=H.degree_lt_card_verts x
 rw [j44] at hd
 have hinc:(H.edgeSet.ncard:ℝ)≤J.edgeSet.ncard+(k:ℝ):=by exact_mod_cast (show H.edgeSet.ncard≤J.edgeSet.ncard+k by omega)
 refine ⟨k,H,⟨f⟩,hH, ?_⟩
 rw [abs_of_nonpos (sub_nonpos.mpr hH)]
 nlinarith [j0 hinc hq.le,j1 hq' (j4 (α:=ℝ) k)]
def SmallCounts:Prop:=
 ∀ C:ℝ,0< C→∃ a:ℝ,0< a∧∀ᶠ n:ℕ in atTop,
   ∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∀ m:ℕ,(m:ℝ)≤(n:ℝ) ^ a→ Realizes G m
def k9:Prop:=
 ∀ C:ℝ,0< C→∀ p:ℝ,1 / 2< p→ p< 1→∀ᶠ k:ℕ in atTop,
   ∀ H:SimpleGraph (Fin k),RamseyGraph H C k→
     ∀ m:ℕ,|(m:ℝ) - p ^ 2*H.edgeSet.ncard|≤k→ Realizes H m
lemma k10 {V:Type*} {n k:ℕ} {C a:ℝ} (hC:0< C) (ha:0< a)
   {G:SimpleGraph (Fin n)} {H:SimpleGraph V} (f:H ↪g G)
   (hG:RamseyGraph G C n) (hn:0< (n:ℝ)) (hk:(n:ℝ) ^ a≤(k:ℝ) ^ 2) :
   RamseyGraph H (2*C / a) k:=by
 have hl:=Real.logb_le_logb_of_le (b:=2) (by norm_num) (j21 hn a) hk
 rw [Real.logb_rpow_eq_mul_logb_of_pos hn,Real.logb_pow] at hl
 have hc:C*Real.logb 2 n≤(2*C / a)*Real.logb 2 k:=by
   rw [div_mul_eq_mul_div,j42 ha]
   convert j0 hl hC.le using 1 <;> push_cast <;> ring
 exact ⟨lt_of_le_of_lt (by exact_mod_cast clique_mono f) (lt_of_lt_of_le hG.1 hc),
   lt_of_le_of_lt (by exact_mod_cast indep_mono f) (lt_of_lt_of_le hG.2 hc)⟩
abbrev Conclusion := ∀ C>(0:ℝ), ∀ η>(0:ℝ), ∀ᶠ n:ℕ in atTop, ∀ G:SimpleGraph (Fin n),
 (G.cliqueNum:ℝ)<C*Real.logb 2 n → (G.indepNum:ℝ)<C*Real.logb 2 n →
 ∀ m:ℕ, (m:ℝ)≤(1-η)*G.edgeSet.ncard → ∃ S:Finset (Fin n), (G.induce (S:Set (Fin n))).edgeSet.ncard=m
theorem k11 (small:SmallCounts) (sample:k9) :
   Conclusion:=by
 intro C hC η hη
 obtain ⟨a,ha,hsmall⟩:=small C hC
 let δ:=min η 1 / 4
 let p:=1 - δ
 have hδ:0< δ:=by dsimp [δ]; positivity
 have hδ' :δ≤1 / 4:=by dsimp [δ]; gcongr; exact min_le_right _ _
 have hp:1 / 2< p:=by dsimp [p]; linarith
 have hp' :p< 1:=by dsimp [p]; linarith
 have hηp:1 - η≤p ^ 2:=by
   have h:=min_le_left η 1
   dsimp [p,δ]
   nlinarith [j8 (min η 1)]
 have hq:0< p ^ 2:=sq_pos_of_pos (by linarith)
 have hq' :p ^ 2≤1:=by nlinarith [j12 (show 0≤p by linarith) (j46.mpr hp'.le)]
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 (sample (2*C/a) (by positivity) p hp hp')
 have hlim:Tendsto (fun n:ℕ => (n:ℝ) ^ a) atTop atTop:=
   (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 filter_upwards [hsmall,hlim.eventually_ge_atTop ((N:ℝ) ^ 2),
   eventually_ge_atTop (1:ℕ)] with n hs hlarge hn
 intro G hcl hind m hm
 have hG:RamseyGraph G C n:=⟨hcl,hind⟩
 by_cases h:(m:ℝ)≤(n:ℝ) ^ a
 · exact hs G hG m h
 have hn' :0< (n:ℝ):=by exact_mod_cast (show 0< n by omega)
 have hpos:0< (m:ℝ):=(j21 hn' a).trans (lt_of_not_ge h)
 obtain ⟨k,H,⟨f⟩,hH,hw⟩:=crossing G hq hq' (by exact_mod_cast hpos)
   (hm.trans (j1 hηp (j4 _)))
 have hsq:(H.edgeSet.ncard:ℝ)≤(k:ℝ) ^ 2:=by
   exact_mod_cast (by simpa using k6 H:H.edgeSet.ncard≤k ^ 2)
 have hk:(n:ℝ) ^ a≤(k:ℝ) ^ 2:=calc
   _≤(m:ℝ):=le_of_not_ge h
   _≤p ^ 2*H.edgeSet.ncard:=hH
   _≤1*H.edgeSet.ncard:=j1 hq' (j4 _)
   _≤_:=by simpa using hsq
 have hkN:N≤k:=by
   by_contra! hlt
   have hlt' :(k:ℝ)< N:=by exact_mod_cast hlt
   change (N:ℝ) ^ 2≤(n:ℝ) ^ a at hlarge
   nlinarith [sq_lt_sq' (by linarith [j4 (α:=ℝ) k] : -(N:ℝ)< k) hlt']
 exact realizes_up f (hN k hkN H (k10 hC ha f hG hn' hk) m hw)
section EdgeArithmetic
variable {V:Type*} (G:SimpleGraph V)
noncomputable def edgesOn (s:Finset V):ℕ:=(G.induce (s:Set V)).edgeSet.ncard
noncomputable def degreeInto (s:Finset V) (v:V):ℕ:=by
 classical exact (s.filter (G.Adj v)).card
lemma k14 (s:Finset V) (v:V):degreeInto G s v≤ s.card:=by
 classical exact Finset.card_filter_le _ _
lemma k15 (s:Finset V) (v:V) [DecidableRel G.Adj] :
   degreeInto G s v= ∑ w∈s,if G.Adj v w then 1 else 0:=by
 unfold degreeInto
 rw [card_filter]
 apply j7 rfl
 intro w _
 by_cases h:G.Adj v w <;> simp [h]
lemma k16 (s:Finset V) (v:V) [DecidableRel G.Adj] :
   degreeInto G s v=(s.filter (G.Adj v)).card:=
 (k15 G s v).trans (card_filter (G.Adj v) s).symm
lemma k17 (s:Finset V) :
   2*edgesOn G s= ∑ v∈s,degreeInto G s v:=by
 classical
 let H:=G.induce (s:Set V)
 change 2*Nat.card H.edgeSet=_
 rw [Nat.card_eq_fintype_card, ← H.edgeFinset_card, ← H.sum_degrees_eq_twice_card_edges,
   ← Finset.sum_attach s (degreeInto G s)]
 apply j7 rfl
 intro v _
 change (G.induce (s:Set V)).degree v=_
 rw [← card_neighborFinset_eq_degree]
 let emb:=Function.Embedding.subtype (·∈(s:Set V))
 rw [← Finset.card_map emb]
 unfold degreeInto
 apply j36 Finset.card
 ext w
 constructor
 · intro h
   obtain ⟨u,hu,rfl⟩:=j33.mp h
   exact j2.mpr ⟨u.property,(SimpleGraph.mem_neighborFinset H v u).mp hu⟩
 · intro h
   obtain ⟨hw,hadj⟩:=j2.mp h
   exact j33.mpr ⟨⟨w,hw⟩,(SimpleGraph.mem_neighborFinset H v ⟨w,hw⟩).mpr hadj,rfl⟩
lemma k18 [DecidableEq V] (s t:Finset V) (hd:Disjoint s t) :
   edgesOn G (s ∪ t)=edgesOn G s+edgesOn G t+ ∑ v∈t,degreeInto G s v:=by
 classical
 apply Nat.eq_of_mul_eq_mul_left (by decide:0< 2)
 rw [Nat.mul_add,Nat.mul_add,k17,k17,k17]
 simp only [k15,sum_union hd,j11]
 have hcross:(∑ v∈s, ∑ w∈t,if G.Adj v w then 1 else 0:ℕ) =
     ∑ w∈t, ∑ v∈s,if G.Adj w v then 1 else 0:=by
   rw [j31]
   apply j7 rfl
   intro w _
   apply j7 rfl
   intro v _
   rw [G.adj_comm v w]
 omega
@[simp] lemma edgesOn_empty:edgesOn G ∅=0:=by
 have:=k17 G ∅
 simpa using this
@[simp] lemma edgesOn_singleton (v:V):edgesOn G {v}=0:=by
 classical
 have h:=k17 G {v}
 have hz:degreeInto G {v} v=0:=by
   unfold degreeInto
   apply card_eq_zero.mpr
   apply Finset.filter_eq_empty_iff.mpr
   intro w hw
   simpa only [Finset.mem_singleton.mp hw] using G.loopless.irrefl v
 simpa [hz] using h
@[simp] lemma edgesOn_univ [Fintype V] :edgesOn G Finset.univ=G.edgeSet.ncard:=by
 classical
 unfold edgesOn
 rw [Finset.coe_univ]
 exact iso_edges (SimpleGraph.induceUnivIso G)
lemma k19 [DecidableEq V] (s:Finset V) {v:V} (hv:v ∉ s) :
   edgesOn G (insert v s)=edgesOn G s+degreeInto G s v:=by
 classical
 have hd:Disjoint s {v}:=Finset.disjoint_singleton_right.mpr hv
 simpa using k18 G s {v} hd
end EdgeArithmetic
lemma k20 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (B:Finset V) :
   G.edgeSet.ncard≤edgesOn G Bᶜ+ ∑ v∈B,degreeInto G Finset.univ v:=by
 classical
 have hd:Disjoint Bᶜ B:=disjoint_compl_left
 have h:=k18 G Bᶜ B hd
 have hunion:Bᶜ ∪ B=Finset.univ:=(Finset.union_comm _ _).trans (Finset.union_compl B)
 rw [hunion,edgesOn_univ] at h
 have hs (v:V):degreeInto G Finset.univ v=degreeInto G Bᶜ v+degreeInto G B v:=by
   simp only [k15]
   rw [← sum_union hd,hunion]
 simp_rw [hs,j11]
 have:=k17 G B
 omega
lemma k21 {n b:ℕ} (G:SimpleGraph (Fin n)) (hb:2*b≤n) :
   ∃ B:Finset (Fin n),B.card=b∧
     ∀ v∈B,n*degreeInto G Finset.univ v≤4*G.edgeSet.ncard:=by
 classical
 let d:=degreeInto G Finset.univ
 let e:=G.edgeSet.ncard
 let good:=Finset.univ.filter (fun v => n*d v≤4*e)
 have htotal : ∑ v,d v=2*e:=by
   simpa [d,e] using (k17 G Finset.univ).symm
 have hg:b≤good.card:=by
   by_contra! hlt
   have hc:goodᶜ.card=n - good.card:=by rw [Finset.card_compl,j44]
   have hnum:n< 2*goodᶜ.card:=by omega
   have heach (v:Fin n) (hv:v∈goodᶜ):4*e+1≤n*d v:=by
     simpa [good,Nat.add_one_le_iff] using hv
   have hlo:=j6 heach
   have hhi : ∑ v∈goodᶜ,n*d v≤ ∑ v,n*d v:=
     Finset.sum_le_sum_of_subset (Finset.subset_univ _)
   have hfull : ∑ v,n*d v=n*(2*e):=by rw [← j3,htotal]
   rw [hfull] at hhi
   simp only [j23,smul_eq_mul] at hlo
   nlinarith [Nat.mul_le_mul_right (2*e) hnum.le]
 obtain ⟨B,hB,hc⟩:=Finset.exists_subset_card_eq hg
 exact ⟨B,hc,fun v hv => (j2.mp (hB hv)).2⟩
lemma k22 {n b:ℕ} (G:SimpleGraph (Fin n)) (hb:2*b≤n) :
   ∃ B:Finset (Fin n),B.card=b∧
     n*(∑ v∈B,degreeInto G Finset.univ v)≤4*b*G.edgeSet.ncard:=by
 obtain ⟨B,hc,hB⟩:=k21 G hb
 refine ⟨B,hc, ?_⟩
 let d:=degreeInto G Finset.univ
 let e:=G.edgeSet.ncard
 change n*(∑ v∈B,d v)≤4*b*e
 rw [j3]
 calc
   _≤ ∑ _v∈B,4*e:=j6 hB
   _=_:=by simp [hc]; ring
noncomputable def halfMean {V:Type*} [Fintype V] (G:SimpleGraph V) (A B:Finset V):ℝ:=
 edgesOn G A+(∑ v∈B,degreeInto G A v:ℕ) / (2:ℝ)+edgesOn G B / (4:ℝ)
lemma k24 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (A B:Finset V) {v:V} (hv:v ∉ A) :
   halfMean G (insert v A) B≤halfMean G A B+2*Fintype.card V:=by
 classical
 have hd (w:V):degreeInto G (insert v A) w≤degreeInto G A w+1:=by
   rw [k15,k15,sum_insert hv]
   split <;> omega
 have h:=j6 (fun w (_:w∈B) => hd w)
 simp only [j11,j23,smul_eq_mul,j43] at h
 have hr:((∑ w∈B,degreeInto G (insert v A) w:ℕ):ℝ)≤
     (∑ w∈B,degreeInto G A w:ℕ)+(Fintype.card V:ℝ):=by
   exact_mod_cast h.trans (Nat.add_le_add_left B.card_le_univ _)
 have hv' :(degreeInto G A v:ℝ)≤Fintype.card V:=by
   exact_mod_cast (k14 G A v).trans A.card_le_univ
 simp only [halfMean,k19 G A hv,j71]
 linarith [j4 (α:=ℝ) (Fintype.card V)]
lemma k25 {V:Type*} [DecidableEq V] (f:Finset V→ℝ) {D x:ℝ}
   (hD:0≤D) (hstep :∀ s v,v ∉ s→ f (insert v s)≤f s+D)
   (T:Finset V) (hstart:f ∅≤x+D) (hend:x≤f T+D) :
   ∃ A ⊆ T,|x - f A|≤D:=by
 induction T using Finset.induction_on with
 | empty => exact ⟨∅,by simp,abs_le.mpr ⟨by linarith,by linarith⟩⟩
 | @insert v s hv ih =>
   by_cases h:x≤f s+D
   · obtain ⟨A,hs,ha⟩:=ih h
     exact ⟨A,hs.trans (Finset.subset_insert _ _),ha⟩
   · exact ⟨insert v s,le_rfl,abs_le.mpr ⟨by linarith [hstep s v hv],by linarith⟩⟩
def HalfSupport:Prop:=
 ∀ C H A:ℝ,0< C→0< H→0< A→∃ N:ℕ,
   ∀ (V:Type) [Fintype V] (G:SimpleGraph V),N≤Fintype.card V→
     RamseyGraph G C (Fintype.card V)→
     ∀ (w:V→ℕ) (z m:ℕ),(∀ v,(w v:ℝ)≤H*Fintype.card V)→
     |(m:ℝ) - (z+(∑ v,w v:ℕ) / (2:ℝ)+G.edgeSet.ncard / (4:ℝ))|≤
       A*Fintype.card V→
     ∃ U:Finset V,z+(∑ v∈U,w v)+edgesOn G U=m
lemma edgesOn_map {V W:Type*} [Fintype V] [Fintype W]
   {G:SimpleGraph V} {H:SimpleGraph W} (f:G ↪g H) (s:Finset V) :
   edgesOn H (s.map f.toEmbedding)=edgesOn G s:=by
 classical
 let g:=f.comp (SimpleGraph.Embedding.induce (G:=G) (s:Set V))
 have ht:(s.map f.toEmbedding:Set W)=Set.range g:=by
   ext w
   constructor
   · intro h
     obtain ⟨v,hv,rfl⟩:=j33.mp h
     exact ⟨⟨v,hv⟩,rfl⟩
   · rintro ⟨v,rfl⟩
     exact j33.mpr ⟨v,v.property,rfl⟩
 unfold edgesOn
 rw [ht]
 exact (iso_edges g.isoInduceRange).symm
theorem k28 (half:HalfSupport):k9:=by
 classical
 intro C hC p hp hp'
 have hp0:0< p:=by linarith
 have hq:0< 1 - p^2:=by nlinarith [j68 (sub_pos.mpr hp') (by linarith:0< 1+p)]
 obtain ⟨L,hL⟩:=exists_nat_gt (max 2 (4 / (1 - p^2)))
 have hLr:(2:ℝ)< L:=(j67 _ _).trans_lt hL
 have hL2:2< L:=by exact_mod_cast hLr
 have hL0:0< L:=by omega
 have hqL:=(div_lt_iff₀ hq).mp ((j69 _ _).trans_lt hL)
 obtain ⟨N,hN⟩:=half (2*C) (2*L) (4*L) (by positivity) (by positivity) (by positivity)
 filter_upwards [eventually_ge_atTop ((N+2*L+1)*L)] with n hn
 intro G hG m hm
 let b:=n / L
 have hb:N+2*L+1≤b:=(Nat.le_div_iff_mul_le hL0).2 hn
 have hbn:b*L≤n:=Nat.div_mul_le_self _ _
 have hbn' :n< (b+1)*L:=by simpa [b,Nat.mul_comm] using Nat.lt_mul_div_succ n hL0
 have hnb:n≤2*L*b:=by nlinarith [Nat.mul_le_mul_right L (show 1≤b by omega)]
 have hb2:2*b≤n:=by nlinarith [Nat.mul_le_mul_left b hL2.le]
 obtain ⟨B,hB,hcheap⟩:=k22 G hb2
 let J:=G.induce (B:Set (Fin n))
 have hcard:Fintype.card B=b:=(Fintype.card_coe _).trans hB
 have hnr:0< (n:ℝ):=by exact_mod_cast (show 0< n by omega)
 have hram:RamseyGraph J (2*C) (Fintype.card B):=by
   rw [hcard]
   have hsq:n≤b^2:=by nlinarith [Nat.mul_le_mul_right b (show 2*L≤b by omega)]
   have hr:(n:ℝ)≤(b:ℝ)^2:=by exact_mod_cast hsq
   simpa [J] using k10 (a:=(1:ℝ)) (k:=b) hC zero_lt_one
     (SimpleGraph.Embedding.induce (G:=G) (B:Set (Fin n))) hG hnr (by simpa using hr)
 let cost:= ∑ v∈B,degreeInto G Finset.univ v
 have hcost:(cost:ℝ)≤(1-p^2)*G.edgeSet.ncard:=by
   have h1:(n:ℝ)*cost≤4*b*(G.edgeSet.ncard:ℝ):=by exact_mod_cast hcheap
   have h2:(b:ℝ)*L≤n:=by exact_mod_cast hbn
   have h3:4*(b:ℝ)≤n*(1-p^2):=by
     nlinarith [j0 hqL.le (j4 (α:=ℝ) b),
       j1 h2 hq.le]
   apply le_of_mul_le_mul_left _ hnr
   nlinarith [j1 h3 (j4 (α:=ℝ) G.edgeSet.ncard)]
 have hloss:(G.edgeSet.ncard:ℝ)≤edgesOn G Bᶜ+(cost:ℝ):=by
   exact_mod_cast k20 G B
 have hEB:edgesOn G B≤G.edgeSet.ncard:=
   Nat.card_le_card_of_injective _ (SimpleGraph.Embedding.induce (G:=G) (B:Set (Fin n))).mapEdgeSet.injective
 have hEB' :(edgesOn G B:ℝ)≤G.edgeSet.ncard:=by exact_mod_cast hEB
 obtain ⟨hmlo,hmhi⟩:=abs_le.mp hm
 have hstart:halfMean G ∅ B≤ m+2*n:=by
   simp [halfMean,degreeInto]
   nlinarith [j12 (show 0≤p^2 - 1/4 by nlinarith [j8 (p-1/2)])
     (j4 (α:=ℝ) G.edgeSet.ncard),j4 (α:=ℝ) n]
 have hend:(m:ℝ)≤halfMean G Bᶜ B+2*n:=by
   unfold halfMean
   nlinarith [j4 (α:=ℝ) (∑ v∈B,degreeInto G Bᶜ v),
     j4 (α:=ℝ) (edgesOn G B),j4 (α:=ℝ) n]
 obtain ⟨A,hA,hw⟩:=k25 (fun A => halfMean G A B) (by positivity:0≤2*(n:ℝ))
   (fun A v hv => by simpa using k24 G A B hv) Bᶜ hstart hend
 let w (v:B):=degreeInto G A v
 have hsum : ∑ v:B,w v= ∑ v∈B,degreeInto G A v:=Finset.sum_attach B (degreeInto G A)
 have hnr' :(n:ℝ)≤2*(L:ℝ)*b:=by exact_mod_cast hnb
 obtain ⟨U,hu⟩:=hN B J (by rw [hcard]; omega) hram w (edgesOn G A) m
   (fun v => by
     rw [hcard]
     apply j41 _ hnr'
     exact_mod_cast (k14 G A v).trans (by simpa using A.card_le_univ))
   (by rw [hsum,hcard]; exact hw.trans (by linarith))
 let f:=SimpleGraph.Embedding.induce (G:=G) (B:Set (Fin n))
 let T:=U.map f.toEmbedding
 have hTB:T ⊆ B:=by
   intro v hv
   obtain ⟨v,_,rfl⟩:=j33.mp hv
   exact v.property
 have hd:Disjoint A T:=(Finset.disjoint_left.mpr fun v hv ht =>
   (Finset.mem_compl.mp (hA hv)) (hTB ht))
 refine ⟨A ∪ T, ?_⟩
 change edgesOn G (A ∪ T)=m
 rw [k18 G A T hd,edgesOn_map f U,sum_map]
 change edgesOn G A+edgesOn J U+(∑ v∈U,w v)=m
 omega
theorem k29 (small:SmallCounts) (half:HalfSupport) :
   Conclusion:=
 k11 small (k28 half)
lemma k30 {Ω:Type*} [Fintype Ω] (value:Ω→ℤ)
   (switches:Ω→ Finset Ω) (steps:Finset ℤ) (x:ℤ)
   (hpos:0< ∑ U:Ω,(if x - value U∈steps then
     ∏ d∈steps,((switches U).filter (fun T => value T=value U+d)).card else 0)) :
   ∃ T,value T=x:=by
 classical
 by_contra! h
 suffices hz:(∑ U:Ω,(if x - value U∈steps then
     ∏ d∈steps,((switches U).filter (fun T => value T=value U+d)).card else 0))=0 by
   omega
 apply sum_eq_zero
 intro U _
 split_ifs with hstep
 · apply prod_eq_zero hstep
   apply card_eq_zero.mpr
   apply Finset.filter_eq_empty_iff.mpr
   intro T _
   simpa using h T
 · rfl
theorem k31 {V:Type*} (G:SimpleGraph V) (T:Finset V) (a b:ℕ)
   (hc :∀ K ⊆ T,G.IsClique (K:Finset V)→ K.card≤a)
   (hi :∀ I ⊆ T,Gᶜ.IsClique (I:Finset V)→ I.card≤b) :
   T.card< (a+b).choose a:=by
 classical
 by_cases ht:T.Nonempty
 swap
 · have he:=Finset.not_nonempty_iff_eq_empty.mp ht
   simp [he,j51 (show a≤a+b by omega)]
 obtain ⟨v,hv⟩:=ht
 have hsub:({v} :Finset V) ⊆ T:=Finset.singleton_subset_iff.mpr hv
 have hpos₁:=hc {v} hsub (by simp)
 have hpos₂:=hi {v} hsub (by simp)
 cases a with
 | zero => simp at hpos₁
 | succ a =>
   cases b with
   | zero => simp at hpos₂
   | succ b =>
     let R:=T.erase v
     let P:=R.filter (G.Adj v)
     let Q:=R.filter (fun w => ¬ G.Adj v w)
     have hRT:R ⊆ T:=Finset.erase_subset _ _
     have hPT:P ⊆ T:=(j18 _ _).trans hRT
     have hQT:Q ⊆ T:=(j18 _ _).trans hRT
     have hp:P.card< (a+(b+1)).choose a:=by
       apply k31 G P a (b+1) _ (fun I hs => hi I (hs.trans hPT))
       intro K hs hK
       have hvK:v ∉ K:=fun h => (Finset.mem_erase.mp (j2.mp (hs h)).1).1 rfl
       have hK' :G.IsClique (insert v K:Finset V):=by
         rw [Finset.coe_insert]
         exact hK.insert (fun w hw _ => (j2.mp (hs hw)).2)
       have:=hc (insert v K) (Finset.insert_subset hv (hs.trans hPT)) hK'
       rwa [card_insert_of_notMem hvK,Nat.add_le_add_iff_right] at this
     have hq:Q.card< ((a+1)+b).choose (a+1):=by
       apply k31 G Q (a+1) b (fun K hs => hc K (hs.trans hQT))
       intro I hs hI
       have hvI:v ∉ I:=fun h => (Finset.mem_erase.mp (j2.mp (hs h)).1).1 rfl
       have hI' :Gᶜ.IsClique (insert v I:Finset V):=by
         rw [Finset.coe_insert]
         exact hI.insert (fun w hw hne => ⟨hne,(j2.mp (hs hw)).2⟩)
       have:=hi (insert v I) (Finset.insert_subset hv (hs.trans hQT)) hI'
       rwa [card_insert_of_notMem hvI,Nat.add_le_add_iff_right] at this
     have hcards:P.card+Q.card=R.card:=card_filter_add_card_filter_not _
     have hR:R.card+1=T.card:=Finset.card_erase_add_one hv
     change T.card< (a+1+b).succ.choose a.succ
     rw [Nat.choose_succ_succ,Nat.succ_eq_add_one]
     rw [show a+(b+1)=a+1+b by omega] at hp
     omega
termination_by a+b
theorem k32 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
   (A I S J:Finset V) (hI:I ⊆ A) (hJ:J ⊆ A) (hS:S ⊆ I)
   (hmax :∀ K ⊆ A,G.IsIndepSet (K:Finset V)→ K.card≤I.card)
   (hIi:G.IsIndepSet I) (hJi:G.IsIndepSet J) (hd:Disjoint I J)
   (hcross :∀ v∈J,∀ w∈I,G.Adj v w→ w∈S):J.card≤S.card:=by
 classical
 have hdis:Disjoint (I \ S) J:=hd.mono_left j26
 have hK:G.IsIndepSet (((I \ S) ∪ J:Finset V):Set V):=by
   intro v hv w hw hne
   rcases j37.mp hv with hvi | hvj <;> rcases j37.mp hw with hwi | hwj
   · exact hIi (j13.mp hvi).1 (j13.mp hwi).1 hne
   · exact fun h => (j13.mp hvi).2 (hcross w hwj v (j13.mp hvi).1 h.symm)
   · exact fun h => (j13.mp hwi).2 (hcross v hvj w (j13.mp hwi).1 h)
   · exact hJi hvj hwj hne
 have hk:=hmax _ (Finset.union_subset (j26.trans hI) hJ) hK
 rw [card_union_of_disjoint hdis,card_sdiff_of_subset hS] at hk
 have:=j40 hS
 omega
lemma k33 {V:Type*} (I:Finset V) (t:ℕ) {r:ℝ}
   (hr:0< r) (hr' :r≤1) :
   ((I.powerset.filter (fun S => S.card≤t)).card:ℝ)*r^t≤(1+r)^I.card:=by
 classical
 let F:=I.powerset.filter (fun S => S.card≤t)
 calc
   _= ∑ _S∈F,r^t:=by simp [F]
   _≤ ∑ S∈F,r^S.card:=j6 fun S hS =>
     pow_le_pow_of_le_one hr.le hr' (j2.mp hS).2
   _≤ ∑ S∈I.powerset,r^S.card:=sum_le_sum_of_subset_of_nonneg
     (j18 _ _) (fun _ _ _ => by positivity)
   _=_:=by simpa using (Finset.prod_one_add (s:=I) (f:=fun _ => r)).symm
lemma k34 {V:Type*} [Finite V] [DecidableEq V] (G:SimpleGraph V)
   (A I W:Finset V) (hI:I ⊆ A) (hW:W ⊆ A) (hd:Disjoint I W)
   (hIi:G.IsIndepSet I)
   (hmax :∀ K ⊆ A,G.IsIndepSet (K:Finset V)→ K.card≤I.card)
   (t:ℕ) (ht :∀ w∈W,degreeInto G I w≤t) :
   W.card≤(I.powerset.filter (fun S => S.card≤t)).card *
     (G.cliqueNum+t).choose t:=by
 classical
 let sig (w:V):=I.filter (G.Adj w)
 let F:=I.powerset.filter (fun S => S.card≤t)
 have hmap:(W:Set V).MapsTo sig F:=by
   intro w hw
   exact j2.mpr ⟨j9.mpr (j18 _ _),ht w hw⟩
 have hf (S:Finset V) (hs:S∈F) :
     (W.filter (fun w => sig w=S)).card≤(G.cliqueNum+t).choose t:=by
   let T:=W.filter (fun w => sig w=S)
   have h:=k31 G T G.cliqueNum t (fun K _ hK => hK.card_le_cliqueNum) (by
     intro J hJ hJi
     have hJW:J ⊆ W:=hJ.trans (j18 _ _)
     obtain ⟨hsI,hst⟩:=j2.mp hs
     apply j41 _ hst
     apply k32 G A I S J hI (hJW.trans hW) (j9.mp hsI)
       hmax hIi (G.isClique_compl.mp hJi) (hd.mono_right hJW)
     intro j hj w hw he
     rw [← (j2.mp (hJ hj)).2]
     exact j2.mpr ⟨hw,he⟩)
   exact h.le.trans_eq Nat.choose_symm_add
 rw [card_eq_sum_card_fiberwise hmap]
 exact (j6 hf).trans_eq (by simp [F])
lemma k35 (a t:ℕ) {r:ℝ} (hr:0< r) (hr' :r≤1) :
   ((a+t).choose t:ℝ)*r^t≤(1+r)^(a+t):=by
 classical
 let I:=(Finset.univ:Finset (Fin (a+t)))
 have hsub:I.powersetCard t ⊆ I.powerset.filter (fun S => S.card≤t):=by
   intro S hs
   obtain ⟨h,he⟩:=j5.mp hs
   exact j2.mpr ⟨j9.mpr h,he.le⟩
 have h:=(j1 (j29 (α:=ℝ).mpr (j40 hsub))
   (j45 hr.le t)).trans (k33 I t hr hr')
 simpa [I,j30] using h
lemma k36 {V:Type*} [Finite V] [DecidableEq V] (G:SimpleGraph V)
   (A I W:Finset V) (hI:I ⊆ A) (hW:W ⊆ A) (hd:Disjoint I W)
   (hIi:G.IsIndepSet I) (hmax :∀ K ⊆ A,G.IsIndepSet (K:Finset V)→ K.card≤I.card)
   (t:ℕ) (ht :∀ w∈W,degreeInto G I w≤t) {r:ℝ} (hr:0< r) (hr' :r≤1) :
   W.card*r^(2*t)≤(1+r)^(I.card+(G.cliqueNum+t)):=by
 have h:=k34 G A I W hI hW hd hIi hmax t ht
 have hcast:(W.card:ℝ)≤_:=j29.mpr h
 rw [Nat.cast_mul] at hcast
 have hprod:=j25 (k33 I t hr hr') (k35 G.cliqueNum t hr hr')
   (by positivity) (by positivity)
 rw [two_mul,pow_add,pow_add]
 calc
   _≤_:=j1 hcast (j12 (j45 hr.le t) (j45 hr.le t))
   _≤_:=by rw [mul_mul_mul_comm]; exact hprod
lemma k37 {V:Type*} (G:SimpleGraph V) (I J:Finset V) :
   ∑ i∈I,degreeInto G J i= ∑ j∈J,degreeInto G I j:=by
 classical
 simp only [k15]
 rw [j31]
 apply j7 rfl
 intro j _
 apply j7 rfl
 intro i _
 rw [G.adj_comm i j]
lemma k38 {n:ℕ} (G:SimpleGraph (Fin n)) (t:ℕ) {r:ℝ}
   (hr:0< r) (hr' :r≤1) :
   ∃ i w:ℕ,i≤G.indepNum∧
     (w:ℝ)*r^(2*t)≤(1+r)^(i+(G.cliqueNum+t))∧
     n*((n/2 - i - w)*t)≤ i*(4*G.edgeSet.ncard):=by
 classical
 obtain ⟨A,hA,hcheap⟩:=k21 (b:=n/2) G (by omega)
 let H:=G.induce (A:Set (Fin n))
 obtain ⟨I₀,hi₀,hic⟩:=H.exists_isNIndepSet_indepNum
 let emb:=Function.Embedding.subtype (·∈(A:Set (Fin n)))
 let I:=I₀.map emb
 have hI:I ⊆ A:=by
   intro v hv
   obtain ⟨v,_,rfl⟩:=j33.mp hv
   exact v.property
 have hind:G.IsIndepSet I:=by
   intro v hv w hw hne
   change v∈I₀.map emb at hv
   change w∈I₀.map emb at hw
   obtain ⟨v,hvI,rfl⟩:=j33.mp hv
   obtain ⟨w,hwI,rfl⟩:=j33.mp hw
   exact hi₀ hvI hwI (fun e => hne (j36 emb e))
 have hmax (K:Finset (Fin n)) (hK:K ⊆ A) (hk:G.IsIndepSet K):K.card≤I.card:=by
   let f:K ↪ A:=⟨fun x => ⟨x,hK x.property⟩,fun _ _ e => Subtype.ext (j36 (fun u:A => u.val) e)⟩
   have h:H.IsIndepSet (Finset.univ.map f:Finset A):=by
     intro v hv w hw hne
     obtain ⟨v,_,rfl⟩:=j33.mp hv
     obtain ⟨w,_,rfl⟩:=j33.mp hw
     exact hk v.property w.property (fun e => hne (j36 f (Subtype.ext e)))
   simpa [I,hic] using h.card_le_indepNum
 let T:=A \ I
 let W:=T.filter (fun w => degreeInto G I w≤t)
 let Z:=T.filter (fun w => ¬ degreeInto G I w≤t)
 have hTA:T ⊆ A:=j26
 have hW:W ⊆ T:=j18 _ _
 have hd:Disjoint I W:=Finset.disjoint_left.mpr (fun _ hi hw => (j13.mp (hW hw)).2 hi)
 have hw:=k36 G A I W hI (hW.trans hTA) hd hind hmax t
   (fun _ h => (j2.mp h).2) hr hr'
 refine ⟨I.card,W.card,hind.card_le_indepNum,hw, ?_⟩
 have hc:W.card+Z.card=T.card:=card_filter_add_card_filter_not _
 have hc' :T.card=n/2-I.card:=by simp only [T,card_sdiff_of_subset hI,hA]
 have hz:n/2-I.card-W.card=Z.card:=by omega
 rw [hz]
 have hstep:Z.card*t≤ ∑ z∈Z,degreeInto G I z:=by
   simpa using (j6 (s:=Z) (f:=fun _ => t) (g:=degreeInto G I)
     (fun _ h => (lt_of_not_ge (j2.mp h).2).le))
 apply (Nat.mul_le_mul_left n hstep).trans
 rw [k37,j3]
 calc
   _≤ ∑ _v∈I,4*G.edgeSet.ncard:=j6 fun v hv => by
     apply j41 _ (hcheap v (hI hv))
     apply Nat.mul_le_mul_left
     exact j40 (Finset.filter_subset_filter _ (Finset.subset_univ Z))
   _=_:=by simp
private lemma k39 {n i a t w:ℕ} {K r b:ℝ}
   (hn:1< (n:ℝ)) (hr:0< r)
   (hi:(i:ℝ)≤K*Real.log n) (ha:(a:ℝ)≤K*Real.log n)
   (ht:(t:ℝ)≤b*Real.log n) (hKr:(2*K+b)*r≤1/4)
   (hbr:2*b*|Real.log r|≤1/4)
   (hw:(w:ℝ)*r^(2*t)≤(1+r)^(i+(a+t))):(w:ℝ)^2≤n:=by
 rcases Nat.eq_zero_or_pos w with rfl | hwpos
 · simp
 have hw' :0< (w:ℝ):=by exact_mod_cast hwpos
 have hl:=Real.log_le_log (j68 hw' (pow_pos hr _)) hw
 rw [Real.log_mul hw'.ne' (pow_pos hr _).ne',Real.log_pow,Real.log_pow] at hl
 push_cast at hl
 have hlog:=(log_pos hn).le
 have hlg:Real.log (1+r)≤r:=by linarith [Real.log_le_sub_one_of_pos (by linarith:0< 1+r)]
 have hu:((i:ℝ)+(a+t))*Real.log (1+r)≤Real.log n/4:=by
   calc
     _≤((i:ℝ)+(a+t))*r:=j0 hlg (by positivity)
     _≤((2*K+b)*Real.log n)*r:=j1 (by linarith) hr.le
     _≤_:=by nlinarith [j1 hKr hlog]
 have hd : -(2*(t:ℝ)*Real.log r)≤Real.log n/4:=by
   nlinarith [j0 (neg_le_abs (Real.log r)) (by positivity:0≤2*(t:ℝ)),
     j1 ht (j16 (Real.log r)),j1 hbr hlog]
 apply (Real.log_le_log_iff (sq_pos_of_pos hw') (by linarith)).mp
 rw [Real.log_pow]
 norm_num
 linarith
theorem k40 (C:ℝ) (hC:0< C) :
   ∃ ε:ℝ,0< ε∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),
     RamseyGraph G C n→ε*(n:ℝ)^2≤G.edgeSet.ncard:=by
 let K:=C / Real.log 2
 have hK:0< K:=j75 hC (log_pos (by norm_num))
 let r:=1/(32*(K+1))
 have hr:0< r:=by dsimp [r]; positivity
 have hr' :r≤1:=by dsimp [r]; apply (j15 (by positivity)).2; linarith
 let b:=1/(32*(1+|Real.log r|))
 have hb:0< b:=by dsimp [b]; positivity
 have hb' :b≤1:=by dsimp [b]; apply (j15 (by positivity)).2; linarith [j16 (Real.log r)]
 have hKr:(2*K+b)*r≤1/4:=by
   dsimp [r]; rw [mul_one_div,j15 (by positivity)]; linarith
 have hbr:2*b*|Real.log r|≤1/4:=by
   dsimp [b]; field_simp; linarith [j16 (Real.log r)]
 refine ⟨b/(64*K),by positivity, ?_⟩
 have hlittle:=(Real.isLittleO_log_id_atTop.comp_tendsto
   (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show 0< 1/(8*K) by positivity)
 have hlog:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (2/b)
 filter_upwards [hlittle,hlog,eventually_ge_atTop (256:ℕ)] with n hl hln hn
 intro G hG
 have hn' :(256:ℝ)≤n:=by exact_mod_cast hn
 have hl0:=Real.log_natCast_nonneg n
 have hln' :2≤b*Real.log n:=by
   change 2/b≤Real.log n at hln
   linarith [(j15 hb).mp hln]
 change ‖Real.log (n:ℝ)‖≤1/(8*K)* ‖(n:ℝ)‖ at hl
 rw [norm_of_nonneg hl0,norm_of_nonneg (j4 _)] at hl
 have hlin:K*Real.log n≤n/8:=by
   rw [one_div_mul_eq_div,j42 (by positivity)] at hl
   linarith
 let t:= ⌊b*Real.log n⌋₊
 have ht:(t:ℝ)≤b*Real.log n:=Nat.floor_le (by positivity)
 have ht' :b*Real.log n< (t:ℝ)+1:=Nat.lt_floor_add_one _
 obtain ⟨i,w,hi,hw,he⟩:=k38 G t hr hr'
 have hscale:C*Real.logb 2 n=K*Real.log n:=by unfold K Real.logb; ring
 have hi' :(i:ℝ)≤K*Real.log n:=(j29.mpr hi).trans ((hscale ▸ hG.2).le)
 have ha' :(G.cliqueNum:ℝ)≤K*Real.log n:=(hscale ▸ hG.1).le
 have hsq:=k39 (by linarith:1< (n:ℝ)) hr hi' ha' ht hKr hbr hw
 have hw' :(w:ℝ)≤n/8:=by
   by_contra! h
   nlinarith [j68 (show 0< (w:ℝ)-n/8 by linarith) (show 0< (w:ℝ)+n/8 by positivity),
     j12 (show 0≤(n:ℝ)-64 by linarith) (j4 (α:=ℝ) n)]
 let z:=n/2-i-w
 have hz:n≤2*(z+i+w)+1:=by dsimp [z]; omega
 have hzr:(n:ℝ)≤2*((z:ℝ)+i+w)+1:=by exact_mod_cast hz
 have hz' :(n:ℝ)/8≤z:=by linarith
 have htr:b*Real.log n/2≤t:=by linarith
 have he' :(n:ℝ)*((z:ℝ)*t)≤ i*(4*(G.edgeSet.ncard:ℝ)):=by exact_mod_cast he
 have hfinal:Real.log n*(b*n^2)≤Real.log n*(64*K*G.edgeSet.ncard):=by
   nlinarith [j0 (j25 hz' htr (by positivity) (j4 _))
     (j4 (α:=ℝ) n),
     j1 hi' (show 0≤4*(G.edgeSet.ncard:ℝ) by positivity)]
 have hx:=le_of_mul_le_mul_left hfinal (log_pos (by linarith:1< (n:ℝ)))
 rw [div_mul_eq_mul_div,j15 (by positivity)]
 linarith
theorem k41 (C:ℝ) (hC:0< C) :
   ∃ ε:ℝ,0< ε∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),
     RamseyGraph G C n→
       ε*(n.choose 2:ℝ)≤G.edgeSet.ncard∧
       (G.edgeSet.ncard:ℝ)≤(1-ε)*(n.choose 2:ℝ):=by
 classical
 obtain ⟨ε,hε,h⟩:=k40 C hC
 refine ⟨ε,hε, ?_⟩
 filter_upwards [h] with n hn
 intro G hG
 have hg:=hn G hG
 have hc:=hn Gᶜ (by simpa [RamseyGraph,and_comm] using hG)
 have hsum:G.edgeSet.ncard+Gᶜ.edgeSet.ncard=n.choose 2:=by
   change Nat.card G.edgeSet+Nat.card Gᶜ.edgeSet=_
   rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card, ← G.edgeFinset_card,
     ← Gᶜ.edgeFinset_card, ← card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
     ← edgeFinset_sup,edgeFinset_card, ← Nat.card_eq_fintype_card,sup_compl_eq_top,
     Nat.card_eq_fintype_card, ← edgeFinset_card,card_edgeFinset_top_eq_card_choose_two,j44]
 have hsum' :(G.edgeSet.ncard:ℝ)+Gᶜ.edgeSet.ncard=n.choose 2:=by exact_mod_cast hsum
 have hsq:n.choose 2≤n^2:=Nat.choose_le_pow n 2
 have he:=j0 (show (n.choose 2:ℝ)≤(n:ℝ)^2 by exact_mod_cast hsq) hε.le
 exact ⟨he.trans hg,by linarith⟩
theorem k42 {C a:ℝ} (hC:0< C) (ha:0< a) :
   ∃ ε:ℝ,0< ε∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),
     RamseyGraph G C n→∀ S:Finset (Fin n),(n:ℝ)^a≤S.card→
       ε*(S.card.choose 2:ℝ)≤edgesOn G S∧
       (edgesOn G S:ℝ)≤(1-ε)*(S.card.choose 2:ℝ):=by
 classical
 obtain ⟨ε,hε,hd⟩:=k41 (2*C/a) (by positivity)
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 hd
 have hlim:Tendsto (fun n:ℕ => (n:ℝ)^a) atTop atTop:=
   (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 refine ⟨ε,hε, ?_⟩
 filter_upwards [hlim.eventually_ge_atTop (N:ℝ),eventually_ge_atTop (1:ℕ)] with n hn hn'
 intro G hG S hS
 let H:=G.induce (S:Set (Fin n))
 let e:=(S.equivFinOfCardEq rfl).symm
 let g:=SimpleGraph.Iso.comap e H
 let f:=(SimpleGraph.Embedding.induce (G:=G) (S:Set (Fin n))).comp g.toEmbedding
 have hk:N≤S.card:=by exact_mod_cast hn.trans hS
 have hsquare:(S.card:ℝ)≤(S.card:ℝ)^2:=by
   exact_mod_cast (show S.card≤S.card^2 by nlinarith only [Nat.le_mul_self S.card])
 have hram:=k10 hC ha f hG (by exact_mod_cast (show 0< n by omega)) (hS.trans hsquare)
 have h:=hN S.card hk _ hram
 rw [iso_edges g] at h
 exact h
lemma k43 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
   (S W:Finset V) {ρ:ℝ} (hρ:0< ρ) (hs:0< S.card)
   (hsize:4*S.card≤W.card)
   (hlow :∀ v∈S,(degreeInto G W v:ℝ)≤ρ*W.card) :
   ∃ U ⊆ W,Disjoint S U∧W.card≤4*U.card∧
     ∀ v∈U,(degreeInto G S v:ℝ)≤4*ρ*S.card:=by
 classical
 let D:=W.filter (fun w => 4*ρ*S.card< degreeInto G S w)
 let T:=W.filter (fun w => ¬ 4*ρ*S.card< degreeInto G S w)
 have ht:D.card+T.card=W.card:=card_filter_add_card_filter_not _
 have hsum:((∑ v∈W,degreeInto G S v:ℕ):ℝ)≤S.card*(ρ*W.card):=by
   rw [k37,j53]
   simpa using j6 hlow
 have hD:D.card*(4*ρ*S.card)≤((∑ v∈D,degreeInto G S v:ℕ):ℝ):=by
   rw [j53]
   simpa using j6 (s:=D) (fun v hv => (j2.mp hv).2.le)
 have hsub:(∑ v∈D,degreeInto G S v:ℕ)≤ ∑ v∈W,degreeInto G S v:=
   Finset.sum_le_sum_of_subset (j18 _ _)
 have hineq:=hD.trans ((j29.mpr hsub).trans hsum)
 have hd4:4*D.card≤W.card:=by
   have hsρ:0< ρ*(S.card:ℝ):=j68 hρ (j66.mpr hs)
   have:(4*(D.card:ℝ))*(ρ*S.card)≤W.card*(ρ*S.card):=by linarith
   exact_mod_cast (le_of_mul_le_mul_right this hsρ)
 refine ⟨T \ S,j26.trans (j18 _ _),
   Finset.disjoint_left.mpr (fun _ hv hw => (j13.mp hw).2 hv), ?_, ?_⟩
 · have h:=j40 (Finset.inter_subset_right (s₁:=T) (s₂:=S))
   have hk:=Finset.card_sdiff_add_card_inter T S
   omega
 · intro v hv
   exact le_of_not_gt (j2.mp (j13.mp hv).1).2
def RichOn {V:Type*} (G:SimpleGraph V) (U:Finset V) (δ ρ a:ℝ):Prop:=by
 classical exact ∀ W ⊆ U,δ*U.card≤W.card→
   ((U.filter (fun v => (degreeInto G W v:ℝ)≤ρ*W.card∨
     (degreeInto Gᶜ W v:ℝ)≤ρ*W.card)).card:ℝ)≤(U.card:ℝ)^a
lemma k45 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (U:Finset V)
   {δ ρ a:ℝ} {s:ℕ} (h : ¬ RichOn G U δ ρ a) (hρ:0< ρ)
   (hs:0< s) (hcount:2*((s:ℝ)-1)≤(U.card:ℝ)^a)
   (hsize:4*(s:ℝ)≤δ*U.card) :
   ∃ S ⊆ U,∃ T ⊆ U,S.card=s∧Disjoint S T∧δ*U.card≤4*T.card∧
     ((∀ v∈T,(degreeInto G S v:ℝ)≤4*ρ*s)∨
      (∀ v∈T,(degreeInto Gᶜ S v:ℝ)≤4*ρ*s)):=by
 classical
 unfold RichOn at h
 push Not at h
 obtain ⟨W,hW,hWsize,hbad⟩:=h
 let L (H:SimpleGraph V):=U.filter (fun v => (degreeInto H W v:ℝ)≤ρ*W.card)
 have hbad' :(U.card:ℝ)^a< (L G).card+((L Gᶜ).card:ℝ):=by
   apply hbad.trans_le
   rw [← j71]
   apply j29.mpr
   rw [Finset.filter_or]
   exact card_union_le _ _
 have hside:s≤(L G).card∨s≤(L Gᶜ).card:=by
   by_contra! hlt
   have h1:(L G).card+1≤ s:=hlt.1
   have h2:(L Gᶜ).card+1≤ s:=hlt.2
   have h1' :((L G).card:ℝ)+1≤ s:=by exact_mod_cast h1
   have h2' :((L Gᶜ).card:ℝ)+1≤ s:=by exact_mod_cast h2
   linarith
 have step (H:SimpleGraph V) (hc:s≤(L H).card) :
     ∃ S ⊆ U,∃ T ⊆ U,S.card=s∧Disjoint S T∧δ*U.card≤4*T.card∧
       ∀ v∈T,(degreeInto H S v:ℝ)≤4*ρ*s:=by
   obtain ⟨S,hSL,hcS⟩:=Finset.exists_subset_card_eq hc
   have h4:4*S.card≤W.card:=by rw [hcS]; exact_mod_cast hsize.trans hWsize
   obtain ⟨T,hTW,hd,hcT,hT⟩:=k43 H S W hρ (hcS ▸ hs) h4
     (fun _ hv => (j2.mp (hSL hv)).2)
   exact ⟨S,hSL.trans (j18 _ _),T,hTW.trans hW,hcS,hd,
     hWsize.trans (by exact_mod_cast hcT),hcS ▸ hT⟩
 rcases hside with h | h
 · obtain ⟨S,hS,T,hT,hc,hd,hsz,hh⟩:=step G h
   exact ⟨S,hS,T,hT,hc,hd,hsz,Or.inl hh⟩
 · obtain ⟨S,hS,T,hT,hc,hd,hsz,hh⟩:=step Gᶜ h
   exact ⟨S,hS,T,hT,hc,hd,hsz,Or.inr hh⟩
structure Blocks {V:Type*} (G:SimpleGraph V) (L U:Finset V) (s:ℕ) (γ:ℝ):Prop where
 disjoint:Disjoint L U
 edges:(edgesOn G L:ℝ)≤L.card*s+γ*(L.card:ℝ)^2
 degrees :∀ u∈U,(degreeInto G L u:ℝ)≤γ*L.card
lemma Blocks.empty {V:Type*} (G:SimpleGraph V) (U:Finset V) (s:ℕ) (γ:ℝ) :
   Blocks G ∅ U s γ:=by
 classical
 constructor <;> simp [degreeInto]
lemma Blocks.restrict {V:Type*} {G:SimpleGraph V} {L U T:Finset V} {s:ℕ} {γ:ℝ}
   (h:Blocks G L U s γ) (hT:T ⊆ U):Blocks G L T s γ:=
 ⟨h.disjoint.mono_right hT,h.edges,fun u hu => h.degrees u (hT hu)⟩
lemma Blocks.add {V:Type*} [DecidableEq V] {G:SimpleGraph V} {L U S T:Finset V}
   {s:ℕ} {γ:ℝ} (h:Blocks G L U s γ) (hγ:0≤γ) (hS:S ⊆ U) (hT:T ⊆ U)
   (hc:S.card=s) (hd:Disjoint S T)
   (hnew :∀ u∈T,(degreeInto G S u:ℝ)≤γ*s) :
   Blocks G (L ∪ S) T s γ:=by
 classical
 have hLS:=h.disjoint.mono_right hS
 have hsum:=j6 (fun v (hv:v∈S) => h.degrees v (hS hv))
 have hcross:((∑ v∈S,degreeInto G L v:ℕ):ℝ)≤S.card*(γ*L.card):=by
   simpa using hsum
 have he:edgesOn G S≤S.card^2:=by
   simpa [edgesOn] using k6 (G.induce (S:Set V))
 refine ⟨Finset.disjoint_union_left.mpr ⟨h.disjoint.mono_right hT,hd⟩, ?_, ?_⟩
 · rw [k18 G L S hLS,card_union_of_disjoint hLS,hc]
   push_cast
   have he' :(edgesOn G S:ℝ)≤(s:ℝ)^2:=by exact_mod_cast hc ▸ he
   rw [hc,j53] at hcross
   nlinarith [h.edges,j12 hγ (j8 (s:ℝ)),
     j12 (j12 hγ (j4 (α:=ℝ) L.card)) (j4 (α:=ℝ) s)]
 · intro u hu
   have heq:degreeInto G (L ∪ S) u=degreeInto G L u+degreeInto G S u:=by
     simp only [k15,sum_union hLS]
   rw [heq,card_union_of_disjoint hLS,hc]
   push_cast
   nlinarith [h.degrees u (hT hu),hnew u hu]
lemma k49 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (s K:ℕ) (τ γ:ℝ) (hτ:0≤τ) (hγ:0≤γ)
   (next :∀ j:ℕ,j< K→∀ U:Finset V,τ^j*Fintype.card V≤U.card→
     ∃ S ⊆ U,∃ T ⊆ U,S.card=s∧Disjoint S T∧τ*U.card≤T.card∧
       ((∀ u∈T,(degreeInto G S u:ℝ)≤γ*s)∨
        (∀ u∈T,(degreeInto Gᶜ S u:ℝ)≤γ*s))) :
   ∃ U L R:Finset V,K*s=L.card+R.card∧Blocks G L U s γ∧Blocks Gᶜ R U s γ:=by
 have aux (j:ℕ) (hj:j≤K) :∃ U L R:Finset V,j*s=L.card+R.card∧
     Blocks G L U s γ∧Blocks Gᶜ R U s γ∧τ^j*Fintype.card V≤U.card:=by
   induction j with
   | zero => exact ⟨Finset.univ,∅,∅,by simp,Blocks.empty ..,Blocks.empty ..,by simp⟩
   | succ j ih =>
     obtain ⟨U,L,R,hc,hL,hR,hU⟩:=ih (by omega)
     obtain ⟨S,hS,T,hT,hcS,hd,hsz,hh⟩:=next j (by omega) U hU
     have hT' :τ^(j+1)*Fintype.card V≤T.card:=by
       rw [pow_succ']
       exact (j24 _ _ _).le.trans ((j0 hU hτ).trans hsz)
     rcases hh with hh | hh
     · refine ⟨T,L ∪ S,R,?_,hL.add hγ hS hT hcS hd hh,hR.restrict hT,hT'⟩
       rw [card_union_of_disjoint (hL.disjoint.mono_right hS),Nat.succ_mul,hc,hcS]
       omega
     · refine ⟨T,L,R ∪ S,?_,hL.restrict hT,hR.add hγ hS hT hcS hd hh,hT'⟩
       rw [card_union_of_disjoint (hR.disjoint.mono_right hS),Nat.succ_mul,hc,hcS]
       omega
 obtain ⟨U,L,R,hc,hL,hR,_⟩:=aux K le_rfl
 exact ⟨U,L,R,hc,hL,hR⟩
private lemma k50 {N m ρ:ℝ} {K:ℕ}
   (hn:0< N) (hm:0< m) (hx:m/N≤1)
   (hK:ρ*K≤1/2) (hsmall:m/N≤1/((4:ℝ)^K)^2) :
   m≤(((m/N)^ρ)/4)^K*N:=by
 let x:=m/N
 have hx0:0< x:=j75 hm hn
 have hpow:Real.sqrt x≤(x^ρ)^K:=by
   rw [← rpow_mul_natCast hx0.le,sqrt_eq_rpow]
   exact Real.rpow_le_rpow_of_exponent_ge hx0 hx hK
 have hroot:Real.sqrt x*(4:ℝ)^K≤1:=by
   have hh:x*((4:ℝ)^K)^2≤1:=(j42 (by positivity)).mp hsmall
   have he:(Real.sqrt x*(4:ℝ)^K)^2≤1:=by rwa [j50,j70 hx0.le]
   nlinarith [j8 (Real.sqrt x*(4:ℝ)^K-1)]
 have hmul:x*(4:ℝ)^K≤Real.sqrt x:=by
   calc
     _=Real.sqrt x*(Real.sqrt x*4^K):=by rw [← j24,Real.mul_self_sqrt hx0.le]
     _≤_:=by simpa using j0 hroot (j48 x)
 apply (j15 hn).mp
 rw [div_pow,j42 (by positivity)]
 exact hmul.trans hpow
private lemma k51 {k:ℕ} (hk:2≤k):(k:ℝ)^2≤4*k.choose 2:=by
 have hs:k-1+1=k:=by omega
 have he:k.choose 2*2=k*(k-1):=by simpa [hs] using (Nat.add_one_mul_choose_eq (k-1) 1).symm
 have hr:=j36 (fun j:ℕ => (j:ℝ)) he
 push_cast [Nat.cast_sub (show 1≤k by omega)] at hr
 have hk' :(2:ℝ)≤k:=by exact_mod_cast hk
 nlinarith [j12 (j4 (α:=ℝ) k) (j46.mpr hk')]
private lemma k52 {V:Type*} {G:SimpleGraph V} {L U:Finset V}
   {s K:ℕ} {γ ε:ℝ} (h:Blocks G L U s γ) (hε:0< ε) (hγ:γ≤ε/16)
   (hK:32≤ε*K) (hbig:K*s≤2*L.card) (hL:2≤L.card)
   (hd:ε*(L.card.choose 2:ℝ)≤edgesOn G L):False:=by
 have hbig' :(K:ℝ)*s≤2*L.card:=by exact_mod_cast hbig
 have hsc:16*(s:ℝ)≤ε*L.card:=by
   nlinarith [j1 hK (j4 (α:=ℝ) s),
     j0 hbig' hε.le]
 have hl:(2:ℝ)≤L.card:=by exact_mod_cast hL
 have hchoose:=k51 hL
 nlinarith [h.edges,j0 hsc (j4 (α:=ℝ) L.card),
   j1 hγ (j8 (L.card:ℝ)),
   j0 hchoose hε.le,
   j68 hε (sq_pos_of_pos (by linarith:0< (L.card:ℝ)))]
theorem rich_subset {C a:ℝ} (hC:0< C) (ha:0< a) :
   ∃ ρ:ℝ,0< ρ∧ρ< 1∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),
     RamseyGraph G C n→∀ m:ℝ,Real.sqrt n≤ m→ m≤ρ*n→
       ∃ U:Finset (Fin n),m≤U.card∧RichOn G U ((m/n)^ρ) ρ a:=by
 classical
 let c:ℝ:=min (a/4) (1/16)
 have hc:0< c:=by dsimp [c]; positivity
 obtain ⟨ε,hε,hd⟩:=k42 hC hc
 obtain ⟨K,hK⟩:=exists_nat_gt (max 4 (32/ε))
 have hK4:(4:ℝ)< K:=(j67 _ _).trans_lt hK
 have hKpos:0< (K:ℝ):=by linarith
 have hKε:=(div_lt_iff₀ hε).mp ((j69 _ _).trans_lt hK)
 let cap:=min (min (1/8:ℝ) (ε/64)) (min (1/(2*K:ℝ)) (1/((4:ℝ)^K)^2))
 have hcap:0< cap:=by dsimp [cap]; positivity
 obtain ⟨ρ,hρ,hρcap⟩:=exists_between hcap
 have hρs:=lt_min_iff.mp hρcap
 obtain ⟨hρ8,hρε⟩:=lt_min_iff.mp hρs.1
 obtain ⟨hρK,hρpow⟩:=lt_min_iff.mp hρs.2
 have hρK':=(lt_div_iff₀ (by positivity)).mp hρK
 have hlim:Tendsto (fun n:ℕ => (n:ℝ)^c) atTop atTop:=
   (tendsto_rpow_atTop hc).comp tendsto_natCast_atTop_atTop
 refine ⟨ρ,hρ,by linarith,?_⟩
 filter_upwards [hd,hlim.eventually_ge_atTop 8,eventually_ge_atTop (2:ℕ)] with n hd hn8 hn
 intro G hG m hmlo hmhi
 have hn1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
 have hnp:0< (n:ℝ):=by linarith
 have hm1:1≤ m:=(by simpa using Real.sqrt_le_sqrt hn1:1≤Real.sqrt (n:ℝ)).trans hmlo
 have hmp:0< m:=by linarith
 let x:=m/(n:ℝ)
 have hxρ:x≤ρ:=(j15 hnp).mpr hmhi
 have hx:x≤1:=by linarith
 have hx0:0< x:=j75 hmp hnp
 let δ:=x^ρ
 have hδ:0< δ:=j21 hx0 ρ
 have hδ1:δ≤1:=Real.rpow_le_one hx0.le hx hρ.le
 have hjK:=k50 hnp hmp hx (by linarith:ρ*K≤1/2) (hxρ.trans hρpow.le)
 let s:= ⌈(n:ℝ)^c⌉₊
 have hs₁:(n:ℝ)^c≤ s:=Nat.le_ceil _
 have hs₂:(s:ℝ)< (n:ℝ)^c+1:=Nat.ceil_lt_add_one (by positivity)
 change 8≤(n:ℝ)^c at hn8
 have hs:0< s:=by exact_mod_cast (show 0< (s:ℝ) by linarith)
 have hpower:(n:ℝ)^(2*c)=((n:ℝ)^c)^2:=by simpa [j60] using rpow_mul_natCast hnp.le c 2
 have hbound:4*(s:ℝ)≤(n:ℝ)^(2*c):=by
   rw [hpower]
   nlinarith [j12 (j46.mpr hn8) (show 0≤(n:ℝ)^c by positivity)]
 have hma:(n:ℝ)^(2*c)≤ m^a:=by
   calc
     _=(Real.sqrt (n:ℝ))^(4*c):=by
       rw [sqrt_eq_rpow, ← j59 hnp.le]; congr 1; ring
     _≤ m^(4*c):=rpow_le_rpow (j48 _) hmlo (by positivity)
     _≤_:=j10 hm1 (by linarith [min_le_left (a/4) (1/16:ℝ)] :4*c≤a)
 have hsize:(n:ℝ)^(2*c)≤δ*m:=by
   have hlow:((n:ℝ)⁻¹)^ρ≤δ:=by
     apply rpow_le_rpow (by positivity) _ hρ.le
     dsimp [x]
     rw [← one_div]; gcongr
   calc
     _≤(n:ℝ)^(1/2-ρ):=j10 hn1
       (by linarith [min_le_right (a/4) (1/16:ℝ)] :2*c≤1/2-ρ)
     _=((n:ℝ)⁻¹)^ρ*Real.sqrt n:=by
       rw [Real.inv_rpow hnp.le,sqrt_eq_rpow,Real.rpow_sub hnp,j39]
     _≤_:=j25 hlow hmlo (j48 _) hδ.le
 by_contra! hfail
 have next (j:ℕ) (hj:j< K) (U:Finset (Fin n))
     (hU:(δ/4)^j*Fintype.card (Fin n)≤U.card) :
     ∃ S ⊆ U,∃ T ⊆ U,S.card=s∧Disjoint S T∧δ/4*U.card≤T.card∧
       ((∀ u∈T,(degreeInto G S u:ℝ)≤(4*ρ)*s)∨
        (∀ u∈T,(degreeInto Gᶜ S u:ℝ)≤(4*ρ)*s)):=by
   rw [j44] at hU
   have hmU:m≤U.card:=hjK.trans ((j1
     (pow_le_pow_of_le_one (by positivity:0≤δ/4) (by linarith) hj.le) hnp.le).trans hU)
   have hbad:=hfail U hmU
   have hcount:2*((s:ℝ)-1)≤(U.card:ℝ)^a:=
     (by linarith:2*((s:ℝ)-1)≤(n:ℝ)^(2*c)).trans
       (hma.trans (rpow_le_rpow hmp.le hmU ha.le))
   obtain ⟨S,hS,T,hT,hcS,hdis,hsz,hh⟩:=k45 G U hbad hρ hs hcount
     ((hbound.trans hsize).trans (j0 hmU hδ.le))
   exact show ∃ S ⊆ U,∃ T ⊆ U,S.card=s∧Disjoint S T∧δ/4*U.card≤T.card∧
       ((∀ u∈T,(degreeInto G S u:ℝ)≤(4*ρ)*s)∨
        (∀ u∈T,(degreeInto Gᶜ S u:ℝ)≤(4*ρ)*s)) from
     ⟨S,hS,T,hT,hcS,hdis,by linarith,hh⟩
 obtain ⟨U,L,R,hcard,hL,hR⟩:=k49 G s K (δ/4) (4*ρ) (by positivity) (by positivity) next
 have finish (H:SimpleGraph (Fin n)) (hH:RamseyGraph H C n) (F:Finset (Fin n))
     (hF:Blocks H F U s (4*ρ)) (hbig:K*s≤2*F.card):False:=by
   have htwo:2≤K:=by exact_mod_cast (show (2:ℝ)≤K by linarith)
   have hFs:s≤F.card:=by
     have:=Nat.mul_le_mul_right s htwo
     omega
   have hF2:2≤F.card:=by
     have hsr:(2:ℝ)≤ s:=by linarith
     have hsn:2≤ s:=by exact_mod_cast hsr
     omega
   exact k52 hF hε (by linarith) (by linarith:32≤ε*K) hbig hF2
     (hd H hH F (hs₁.trans (j29.mpr hFs))).1
 by_cases hbig:K*s≤2*L.card
 · exact finish G hG L hL hbig
 · exact finish Gᶜ (by simpa [RamseyGraph,and_comm] using hG) R hR (by omega)
structure CountPool {V:Type*} [DecidableEq V] (G:SimpleGraph V) (A P:Finset V):Prop where
 disjoint:Disjoint A P
 below :∀ m≤edgesOn G A,Realizes G m
 fill :∀ T ⊆ P,∀ d≤2*A.card,Realizes G (edgesOn G (A ∪ T)+d)
lemma CountPool.empty {V:Type*} [DecidableEq V] (G:SimpleGraph V) (P:Finset V) :
   CountPool G ∅ P:=by
 constructor
 · simp
 · intro m hm
   have hz:m=0:=by simpa using hm
   exact ⟨∅,hz ▸ edgesOn_empty G⟩
 · intro T _ d hd
   have hz:d=0:=by simpa using hd
   rw [Finset.empty_union,hz,Nat.add_zero]
   exact ⟨T,rfl⟩
lemma CountPool.below_union {V:Type*} [DecidableEq V] {G:SimpleGraph V} {A P:Finset V}
   (h:CountPool G A P) (T:Finset V) (hT:T ⊆ P) (hc:T.card≤A.card+1) :
   ∀ m≤edgesOn G (A ∪ T),Realizes G m:=by
 classical
 induction T using Finset.induction_on with
 | empty => simpa using h.below
 | @insert v S hv ih =>
   have hs:S ⊆ P:=(Finset.insert_subset_iff.mp hT).2
   have hvA:v ∉ A:=fun hvA => Finset.disjoint_left.mp h.disjoint hvA
     (hT (Finset.mem_insert_self _ _))
   have hnot:v ∉ A ∪ S:=by simp [hvA,hv]
   rw [card_insert_of_notMem hv] at hc
   intro m hm
   by_cases hlow:m≤edgesOn G (A ∪ S)
   · exact ih hs (by omega) m hlow
   have heq:A ∪ insert v S=insert v (A ∪ S):=by ext w; simp
   rw [heq,k19 G _ hnot] at hm
   have hdegree:=(k14 G (A ∪ S) v).trans (card_union_le A S)
   have hfill:=h.fill S hs (m-edgesOn G (A ∪ S)) (by omega)
   rwa [Nat.add_sub_of_le (by omega)] at hfill
lemma CountPool.extend {V:Type*} [DecidableEq V] {G:SimpleGraph V} {A P:Finset V}
   (h:CountPool G A P) {S Q:Finset V} {y z:V} (hy:y∈P) (hz:z∈P)
   (hyz:y ≠ z) (hn : ¬G.Adj y z) (hs:S ⊆ P) (hq:Q ⊆ P)
   (hc:S.card=A.card+1) (hd:Disjoint S Q)
   (hyS :∀ u∈S,G.Adj y u) (hzS :∀ u∈S,G.Adj z u)
   (hyQ :∀ u∈Q,Gᶜ.Adj y u) (hzQ :∀ u∈Q,Gᶜ.Adj z u) :
   CountPool G (A ∪ S) Q:=by
 classical
 have hAS:=h.disjoint.mono_right hs
 refine ⟨Finset.disjoint_union_left.mpr ⟨h.disjoint.mono_right hq,hd⟩,
   h.below_union S hs hc.le, ?_⟩
 intro T hT d htarget
 let F:=(A ∪ S) ∪ T
 have hST:S ∪ T ⊆ P:=Finset.union_subset hs (hT.trans hq)
 have hnot (v:V) (hv:v∈P) (hvS :∀ u∈S,G.Adj v u)
     (hvQ :∀ u∈Q,Gᶜ.Adj v u):v ∉ F:=by
   intro hvF
   rcases j37.mp hvF with hvAS | hvT
   · rcases j37.mp hvAS with hvA | hvS'
     · exact Finset.disjoint_left.mp h.disjoint hvA hv
     · exact G.loopless.irrefl v (hvS _ hvS')
   · exact (hvQ _ (hT hvT)).1 rfl
 have hyF:=hnot y hy hyS hyQ
 have hzF:=hnot z hz hzS hzQ
 have hweight (v:V) (hvS :∀ u∈S,G.Adj v u) (hvQ :∀ u∈Q,Gᶜ.Adj v u) :
     A.card+1≤degreeInto G F v∧degreeInto G F v≤2*A.card+1:=by
   have heq:F.filter (G.Adj v)=(A.filter (G.Adj v)) ∪ S:=by
     ext u
     simp only [F,j2,j37]
     constructor
     · rintro ⟨(hu|hu)|hu,he⟩
       · exact Or.inl ⟨hu,he⟩
       · exact Or.inr hu
       · exact ((hvQ u (hT hu)).2 he).elim
     · rintro (⟨hu,he⟩|hu)
       · exact ⟨Or.inl (Or.inl hu),he⟩
       · exact ⟨Or.inl (Or.inr hu),hvS _ hu⟩
   have hdis:=hAS.mono_left (j18 (G.Adj v) A)
   unfold degreeInto
   rw [heq,card_union_of_disjoint hdis,hc]
   have:=Finset.card_filter_le A (G.Adj v)
   omega
 obtain ⟨hylo,hyhi⟩:=hweight y hyS hyQ
 obtain ⟨hzlo,hzhi⟩:=hweight z hzS hzQ
 have filler (B:Finset V) (hB:B ⊆ P) (d' :ℕ) (hle:d'≤2*A.card)
     (heq:edgesOn G (A ∪ B)+d'=edgesOn G F+d):Realizes G (edgesOn G F+d):=
   heq ▸ h.fill B hB d' hle
 rw [card_union_of_disjoint hAS,hc] at htarget
 by_cases hsmall:d≤2*A.card
 · apply filler (S ∪ T) hST d hsmall
   simp [F,Finset.union_assoc]
 by_cases hmid:d≤2*A.card+degreeInto G F y
 · apply filler (insert y (S ∪ T)) (Finset.insert_subset hy hST) (d-degreeInto G F y) (by omega)
   have heq:A ∪ insert y (S ∪ T)=insert y F:=by ext u; simp [F]
   rw [heq,k19 G F hyF]
   omega
 · apply filler (insert z (insert y (S ∪ T))) (Finset.insert_subset hz (Finset.insert_subset hy hST))
     (d-degreeInto G F y-degreeInto G F z) (by omega)
   have heq:A ∪ insert z (insert y (S ∪ T))=insert z (insert y F):=by
     ext u; simp [F,or_left_comm]
   have hz' :z ∉ insert y F:=by simp [hyz.symm,hzF]
   have he:degreeInto G (insert y F) z=degreeInto G F z:=by
     rw [k15,k15,sum_insert hyF,if_neg (fun e => hn e.symm),zero_add]
   rw [heq,k19 G _ hz',k19 G F hyF,he]
   omega
lemma k57 {n:ℕ} (G:SimpleGraph (Fin n)) {U A P:Finset (Fin n)}
   {δ ρ a:ℝ} (rich:RichOn G U δ ρ a) (hc:CountPool G A P) (hP:P ⊆ U)
   (hρ:0< ρ) (hρ1:ρ< 1) (hδ:δ*U.card≤ρ*P.card)
   (hbad:2*(U.card:ℝ)^a< ρ*P.card) (hsize:(A.card:ℝ)+1≤ρ^2*P.card) :
   ∃ A' Q:Finset (Fin n),CountPool G A' Q∧Q ⊆ U∧
     A'.card+1=2*(A.card+1)∧ρ^2*P.card≤Q.card:=by
 classical
 let bad (W:Finset (Fin n)):=U.filter (fun v => (degreeInto G W v:ℝ)≤ρ*W.card∨
   (degreeInto Gᶜ W v:ℝ)≤ρ*W.card)
 have hb (W:Finset (Fin n)) (hW:W ⊆ U) (hs:δ*U.card≤W.card) :
     ((bad W).card:ℝ)≤(U.card:ℝ)^a:=rich W hW hs
 have good {v:Fin n} (hv:v∈U) {W:Finset (Fin n)} (h:v ∉ bad W) :
     ρ*W.card< degreeInto G W v∧ρ*W.card< degreeInto Gᶜ W v:=by
   simpa [bad,hv,not_or] using h
 have hfrac:ρ*(P.card:ℝ)≤P.card:=by
   simpa using j1 hρ1.le (j4 (α:=ℝ) P.card)
 have hnb : ¬ P ⊆ bad P:=by
   intro h
   have hle:=(j29.mpr (j40 h)).trans (hb P hP (hδ.trans hfrac))
   linarith [j27 (j4 (α:=ℝ) U.card) a]
 obtain ⟨y,hy,hybad⟩:=Finset.not_subset.mp hnb
 let X:=P.filter (G.Adj y)
 let Y:=P.filter (Gᶜ.Adj y)
 have ⟨hX,hY⟩:=good (hP hy) hybad
 change ρ*P.card< (X.card:ℝ) at hX
 rw [k16 Gᶜ] at hY
 change ρ*P.card< (Y.card:ℝ) at hY
 have hxP:X ⊆ P:=j18 _ _
 have hyP:Y ⊆ P:=j18 _ _
 have hnb' : ¬ Y ⊆ bad X ∪ bad Y:=by
   intro h
   have hle:=(j40 h).trans (card_union_le _ _)
   have hle' :(Y.card:ℝ)≤(bad X).card+((bad Y).card:ℝ):=by exact_mod_cast hle
   linarith [hb X (hxP.trans hP) (hδ.trans hX.le),hb Y (hyP.trans hP) (hδ.trans hY.le)]
 obtain ⟨z,hz,hzn⟩:=Finset.not_subset.mp hnb'
 have hzU:=hP (hyP hz)
 have hzx:=(good hzU (fun h => hzn (Finset.mem_union_left _ h):z ∉ bad X)).1
 have hzy:=(good hzU (fun h => hzn (Finset.mem_union_right _ h):z ∉ bad Y)).2
 let Z:=X.filter (G.Adj z)
 let Q:=Y.filter (Gᶜ.Adj z)
 change ρ*X.card< (Z.card:ℝ) at hzx
 rw [k16 Gᶜ] at hzy
 change ρ*Y.card< (Q.card:ℝ) at hzy
 have hZ:A.card+1≤Z.card:=by
   have:(A.card:ℝ)+1≤Z.card:=by nlinarith [j0 hX.le hρ.le]
   exact_mod_cast this
 obtain ⟨S,hSZ,hSc⟩:=Finset.exists_subset_card_eq hZ
 have hQY:Q ⊆ Y:=j18 _ _
 have hSX:S ⊆ X:=hSZ.trans (j18 _ _)
 have hSP:=hSX.trans hxP
 have yz:=(j2.mp hz).2
 have hdis:Disjoint S Q:=Finset.disjoint_left.mpr fun v hs hq =>
   (j2.mp (hQY hq)).2.2 (j2.mp (hSX hs)).2
 refine ⟨A ∪ S,Q,hc.extend hy (hyP hz) yz.1 yz.2 hSP (hQY.trans hyP) hSc hdis
   (fun _ h => (j2.mp (hSX h)).2) (fun _ h => (j2.mp (hSZ h)).2)
   (fun _ h => (j2.mp (hQY h)).2) (fun _ h => (j2.mp h).2),
   (hQY.trans hyP).trans hP,?_,?_⟩
 · rw [card_union_of_disjoint (hc.disjoint.mono_right hSP),hSc]
   omega
 · nlinarith [j0 hY.le hρ.le]
lemma k58 {n:ℕ} (G:SimpleGraph (Fin n)) (U:Finset (Fin n))
   {δ ρ a X Z:ℝ} {t:ℕ} (rich:RichOn G U δ ρ a) (hρ:0< ρ) (hρ1:ρ< 1)
   (hδ:0≤δ) (hZ:0< Z) (hpow:X^t≤Z)
   (ht:1≤ρ^2*2^t) (hδZ:δ*Z≤ρ)
   (hbad:(2*(U.card:ℝ)^a)*Z< ρ*U.card) (hsize:X*Z≤ρ^2*U.card) :
   ∃ A P:Finset (Fin n),CountPool G A P∧X≤(A.card:ℝ)+1:=by
 classical
 let ok (A:Finset (Fin n)):=∃ P ⊆ U,CountPool G A P∧
   (U.card:ℝ)≤P.card*((A.card:ℝ)+1)^t
 let family:=Finset.univ.filter ok
 have hin:(∅ :Finset (Fin n))∈family:=
   j2.mpr ⟨j22 _,U,Finset.Subset.rfl,CountPool.empty G U,by simp⟩
 obtain ⟨A,hA,hmax⟩:=family.exists_max_image Finset.card ⟨∅,hin⟩
 obtain ⟨P,hP,hc,hU⟩:=(j2.mp hA).2
 refine ⟨A,P,hc,?_⟩
 by_contra! hlt
 have hPU:(U.card:ℝ)≤P.card*Z:=hU.trans (j0
   ((j14 (by positivity) hlt.le t).trans hpow) (j4 _))
 have hd:δ*U.card≤ρ*P.card:=by
   nlinarith [j0 hPU hδ,
     j0 hδZ (j4 (α:=ℝ) P.card)]
 have hb:2*(U.card:ℝ)^a< ρ*P.card:=by
   apply lt_of_mul_lt_mul_right _ hZ.le
   nlinarith [j0 hPU hρ.le]
 have hs:(A.card:ℝ)+1≤ρ^2*P.card:=by
   apply le_of_mul_le_mul_right _ hZ
   nlinarith [j1 hlt.le hZ.le,j0 hPU (j8 ρ)]
 obtain ⟨B,Q,hc',hQ,hB,hQB⟩:=k57 G rich hc hP hρ hρ1 hd hb hs
 have hB' :(B.card:ℝ)+1=2*((A.card:ℝ)+1):=by exact_mod_cast hB
 have hpot:(U.card:ℝ)≤Q.card*((B.card:ℝ)+1)^t:=by
   rw [hB',j50]
   apply hU.trans
   have hQ' :(P.card:ℝ)≤Q.card*2^t:=by
     nlinarith [j1 hQB (by positivity:0≤(2:ℝ)^t),
       j1 ht (j4 (α:=ℝ) P.card)]
   rw [← j24]
   exact j1 hQ' (by positivity)
 have hle:=hmax B (j2.mpr ⟨j22 _,Q,hQ,hc',hpot⟩)
 omega
set_option maxHeartbeats 500000 in
theorem k59:SmallCounts:=by
 classical
 intro C hC
 obtain ⟨ρ,hρ,hρ1,hrich⟩:=rich_subset hC (by norm_num:0< (1/8:ℝ))
 obtain ⟨t,ht⟩:=pow_unbounded_of_one_lt (1/ρ^2) (by norm_num:(1:ℝ)< 2)
 have ht':=(div_lt_iff₀ (sq_pos_of_pos hρ)).mp ht
 let ℓ:=min (ρ/8) (1/32:ℝ)
 have hℓ:0< ℓ:=by dsimp [ℓ]; positivity
 have hℓρ:ℓ≤ρ/8:=min_le_left _ _
 have hℓ32:ℓ≤1/32:=min_le_right _ _
 let c:=ℓ / (2*((t:ℝ)+1))
 have hc:0< c:=by dsimp [c]; positivity
 have hct:2*c*((t:ℝ)+1)=ℓ:=by unfold c; field_simp
 have h2c:2*c≤ℓ:=by nlinarith only [hct,j12 hc.le (j4 (α:=ℝ) t)]
 obtain ⟨ε,hε,hd⟩:=k42 hC hc
 have lim (a:ℝ) (ha:0< a):Tendsto (fun n:ℕ => (n:ℝ)^a) atTop atTop:=
   (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 refine ⟨c,hc,?_⟩
 filter_upwards [hrich,hd,(lim ℓ hℓ).eventually_ge_atTop (8/ρ^2),
   (lim c hc).eventually_ge_atTop (max 2 (4/ε)),eventually_ge_atTop (4:ℕ)] with n hr hd hZ hcN hn
 intro G hG
 let Z:=(n:ℝ)^ℓ
 let Y:=(n:ℝ)^c
 have hn1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
 have hn0:0< (n:ℝ):=by linarith
 change 8/ρ^2≤Z at hZ
 change max 2 (4/ε)≤Y at hcN
 have hZ8:=(j15 (sq_pos_of_pos hρ)).mp hZ
 have hY2:=(j67 _ _).trans hcN
 have hYε:=(j15 hε).mp ((j69 _ _).trans hcN)
 have hZ0:0< Z:=j21 hn0 _
 have hZρ:4< ρ*Z:=by nlinarith only [hZ8,j12 (j12 hρ.le hZ0.le) (j46.mpr hρ1.le)]
 have hZ1:1≤Z:=one_le_rpow hn1 hℓ.le
 have hZsqrt:Z≤Real.sqrt n:=by
   rw [sqrt_eq_rpow]; exact j10 hn1 (by linarith)
 have hsqrt:=j70 hn0.le
 have hmhi:Real.sqrt n≤ρ*n:=by
   have h:=j0 hZsqrt hρ.le
   calc
     Real.sqrt n≤ρ*(Real.sqrt n)^2:=by
       nlinarith only [j12 (j48 (n:ℝ))
         (show 0≤ρ*Real.sqrt n-1 by linarith)]
     _=_:=by rw [hsqrt]
 obtain ⟨U,hU,rich⟩:=hr G hG (Real.sqrt n) le_rfl hmhi
 let δ:=(Real.sqrt (n:ℝ)/n)^ρ
 have hδeq:δ=(n:ℝ)^(-(ρ/2)):=by
   dsimp [δ]
   rw [sqrt_eq_rpow, ← Real.rpow_sub_one hn0.ne', ← j59 hn0.le]
   congr 1
   ring
 have hδZ:δ*Z≤ρ:=by
   have h:δ*Z*Z≤1:=by
     change δ*(n:ℝ)^ℓ*(n:ℝ)^ℓ≤1
     rw [hδeq,← j34 hn0,← j34 hn0]
     exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
   exact le_of_mul_le_mul_right (by linarith:δ*Z*Z≤ρ*Z) hZ0
 have hZb:((U.card:ℝ)^(1/8:ℝ))*Z*Z≤U.card:=by
   have hu:(U.card:ℝ)≤n:=by exact_mod_cast (show U.card≤n by simpa using U.card_le_univ)
   calc
     _≤(n:ℝ)^(1/8:ℝ)*Z*Z:=by gcongr
     _=(n:ℝ)^((1/8:ℝ)+ℓ+ℓ):=by dsimp [Z]; rw [← j34 hn0,← j34 hn0]
     _≤Real.sqrt n:=by rw [sqrt_eq_rpow]; exact j10 hn1 (by linarith)
     _≤_:=hU
 have hu0:0< (U.card:ℝ):=(sqrt_pos.mpr hn0).trans_le hU
 have hb:(2*(U.card:ℝ)^(1/8:ℝ))*Z< ρ*U.card:=by
   have hp:=j21 hu0 (1/8:ℝ)
   nlinarith only [j68 hp hZ0,mul_lt_mul_of_pos_left hZρ (j68 hp hZ0),j0 hZb hρ.le]
 have hZ3:Z^3≤U.card:=by
   calc
     _=(n:ℝ)^(ℓ*(3:ℝ)):=by simpa [Z] using (rpow_mul_natCast hn0.le ℓ 3).symm
     _≤Real.sqrt n:=by rw [sqrt_eq_rpow]; exact j10 hn1 (by linarith)
     _≤_:=hU
 have hXle:Y^2≤Z:=by
   calc
     _=(n:ℝ)^(c*(2:ℝ)):=by simpa [Y] using (rpow_mul_natCast hn0.le c 2).symm
     _≤_:=j10 hn1 (by linarith)
 have hXZ:Y^2*Z≤ρ^2*U.card:=by
   nlinarith only [j1 hXle hZ0.le,j1 hZ8 (j8 Z),
     j0 hZ3 (j8 ρ),j8 Z]
 have hXt:(Y^2)^t≤Z:=by
   rw [← pow_mul]
   change ((n:ℝ)^c)^(2*t)≤(n:ℝ)^ℓ
   rw [← rpow_mul_natCast hn0.le]
   apply j10 hn1
   push_cast
   linarith
 obtain ⟨A,P,hpool,hgrown⟩:=k58 G U rich hρ hρ1
   (by positivity) hZ0 hXt (by linarith) hδZ hb hXZ
 have hAY:Y≤A.card:=by nlinarith only [hgrown,hY2,j12 (j46.mpr hY2) (show 0≤Y by linarith)]
 have hAc:2≤A.card:=by exact_mod_cast hY2.trans hAY
 have hAε:=(hd G hG A hAY).1
 have hE:Y≤edgesOn G A:=by
   nlinarith only [hAε,j1 hYε (show 0≤Y by linarith),
     j0 (sq_le_sq' (by linarith) hAY) hε.le,
     j0 (k51 hAc) hε.le]
 intro m hm
 exact hpool.below m (by exact_mod_cast hm.trans hE)
theorem k60 (half:HalfSupport) :
   Conclusion:=
 k29 k59 half
lemma k61 (x:ℝ) :
   |Real.cos (x*Real.pi)|≤Real.exp (-((x-round x)^2)):=by
 let d:=x-(round x:ℝ)
 have hd :|d|≤1/2:=abs_sub_round x
 have hp:=pi_pos
 have ht :|d*Real.pi|≤Real.pi/2:=by
   rw [j57,j32 hp]
   linarith [j1 hd hp.le]
 have hcos:=Real.cos_nonneg_of_mem_Icc (abs_le.mp ht)
 have he :|Real.cos (d*Real.pi)|=|Real.cos (x*Real.pi)|:=by
   rw [show d*Real.pi=x*Real.pi - (round x:ℝ)*Real.pi by dsimp [d]; ring,
     Real.cos_sub_int_mul_pi,j57,abs_zpow]
   simp
 rw [← he,j19 hcos]
 have hu:=Real.cos_le_one_sub_mul_cos_sq (by linarith :|d*Real.pi|≤Real.pi)
 have hcancel:2/Real.pi^2*(d*Real.pi)^2=2*d^2:=by field_simp
 rw [hcancel] at hu
 change _≤Real.exp (-(d^2))
 linarith [add_one_le_exp (-(d^2)),j8 d]
noncomputable def k62 {V:Type*} (G:SimpleGraph V) (w:V→ℕ) (z:ℕ) (U:Finset V):ℤ:=
 ((z+(∑ v∈U,w v)+edgesOn G U:ℕ):ℤ)
noncomputable def k63 {V:Type*} [Fintype V] (U:Finset V):Finset (Finset V):=by
 classical exact (U ×ˢ Uᶜ).image fun p => insert p.2 (U.erase p.1)
noncomputable def k64 {V:Type*} [Fintype V] (G:SimpleGraph V)
   (w:V→ℕ) (z m B:ℕ):ℕ:=by
 classical
 let steps:=Finset.Icc (-(B:ℤ)) (B:ℤ)
 let X:=k62 G w z
 exact ∑ U:Finset V,if (m:ℤ)-X U∈steps then
   ∏ d∈steps,((k63 U).filter (fun T => X T=X U+d)).card else 0
def k65:Prop:=
 ∀ C:ℝ,0< C→∃ B:ℕ,∀ H A:ℝ,0< H→0< A→∃ N:ℕ,
   ∀ (V:Type) [Fintype V] (G:SimpleGraph V),N≤Fintype.card V→
     RamseyGraph G C (Fintype.card V)→
     ∀ (w:V→ℕ) (z m:ℕ),(∀ v,(w v:ℝ)≤H*Fintype.card V)→
     |(m:ℝ) - (z+(∑ v,w v:ℕ)/(2:ℝ)+G.edgeSet.ncard/(4:ℝ))|≤
       A*Fintype.card V→0< k64 G w z m B
theorem k66 (h:k65):HalfSupport:=by
 classical
 intro C H A hC hH hA
 obtain ⟨B,hB⟩:=h C hC
 obtain ⟨N,hN⟩:=hB H A hH hA
 refine ⟨N,?_⟩
 intro V _ G hn hG w z m hw hm
 obtain ⟨T,hT⟩:=k30 (k62 G w z) k63
   (Finset.Icc (-(B:ℤ)) B) m (hN V G hn hG w z m hw hm)
 unfold k62 at hT
 exact ⟨T,by exact_mod_cast hT⟩
theorem k67 (h:k65) :
   Conclusion:=
 k60 (k66 h)
lemma k68 {V:Type*} (w:V→ℕ) (T:Finset V) :
   2*(∑ U∈T.powerset, ∑ v∈U,w v)=2^T.card*(∑ v∈T,w v):=by
 classical
 induction T using Finset.induction_on with
 | empty => simp
 | @insert v T hv ih =>
   rw [sum_powerset_insert hv,card_insert_of_notMem hv,sum_insert hv,pow_succ]
   have he (U:Finset V) (hu:U∈T.powerset) :
       (∑ x∈insert v U,w x)=w v+ ∑ x∈U,w x:=
     sum_insert (fun h => hv (j9.mp hu h))
   rw [j7 rfl he,j11,j23,
     Finset.card_powerset,smul_eq_mul]
   nlinarith
lemma k69 {V:Type*} (G:SimpleGraph V) (T:Finset V) :
   4*(∑ U∈T.powerset,edgesOn G U)=2^T.card*edgesOn G T:=by
 classical
 induction T using Finset.induction_on with
 | empty => simp
 | @insert v T hv ih =>
   rw [sum_powerset_insert hv,card_insert_of_notMem hv,k19 G _ hv,pow_succ]
   have he (U:Finset V) (hu:U∈T.powerset) :
       edgesOn G (insert v U)=edgesOn G U+degreeInto G U v:=
     k19 G U (fun h => hv (j9.mp hu h))
   rw [j7 rfl he,j11]
   have hw:2*(∑ U∈T.powerset,degreeInto G U v)=2^T.card*degreeInto G T v:=by
     simp only [k15]
     exact k68 (fun x => if G.Adj v x then 1 else 0) T
   nlinarith
noncomputable def k70 {V:Type*} [DecidableEq V] (T U:Finset V) (p:ℝ):ℝ:=
 p^U.card*(1-p)^(T \ U).card
lemma k71 {V:Type*} [DecidableEq V] (T:Finset V) (p r:ℝ) :
   (∑ U∈T.powerset,k70 T U p*r^U.card)=(p*r+(1-p))^T.card:=by
 classical
 have h:=prod_add (fun _:V => p*r) (fun _ => 1-p) T
 simp only [prod_const,j50] at h
 simpa only [k70,mul_right_comm] using h.symm
end KSSS
namespace KSSS
open SimpleGraph Classical
noncomputable def switchCell {V:Type*} (G:SimpleGraph V) (U D P:Finset V):Finset V:=by
 classical exact U.filter fun x => ∀ y∈D,if y∈P then G.Adj y x else Gᶜ.Adj y x
private lemma k73 {V:Type*} (G:SimpleGraph V) (U D P:Finset V) :
   switchCell G U D P ⊆ U:=by
 unfold switchCell
 apply j18
private lemma k74 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
   (U D P:Finset V) {q:V} (hq:q ∉ D) :
   switchCell G U (insert q D) P =
     if q∈P then (switchCell G U D (P.erase q)).filter (G.Adj q)
     else (switchCell G U D (P.erase q)).filter (Gᶜ.Adj q):=by
 classical
 ext x
 have H (y:V) (hy:y∈D):y ≠ q:=fun e => hq (e ▸ hy)
 by_cases h:q∈P <;> simp [switchCell,h] <;> grind
theorem k75 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (U S:Finset V)
   {δ ρ a:ℝ} (rich:RichOn G U δ ρ a) (hSU:S ⊆ U)
   (hρ:0< ρ) (hρ' :ρ≤1) (K:ℕ) (hδ:δ≤ρ^K)
   (hsize:(K:ℝ)+2^K*(U.card:ℝ)^a< S.card) :
   ∃ D ⊆ S,D.card=K∧∀ P ⊆ D,
     ρ^K*U.card≤(switchCell G U D P).card:=by
 classical
 have aux (k:ℕ) (hk:k≤K) :∃ D ⊆ S,D.card=k∧∀ P ⊆ D,
     ρ^k*U.card≤(switchCell G U D P).card:=by
   induction k with
   | zero => exact ⟨∅,Finset.empty_subset _,rfl,fun P _ => by simp [switchCell]⟩
   | succ k ih =>
     obtain ⟨D,hDS,hD,hcells⟩:=ih (by omega)
     let bad (P:Finset V):=U.filter fun v =>
       let W:=switchCell G U D P
       (degreeInto G W v:ℝ)≤ρ*W.card∨(degreeInto Gᶜ W v:ℝ)≤ρ*W.card
     have hb (P:Finset V) (hP:P∈D.powerset):((bad P).card:ℝ)≤(U.card:ℝ)^a:=by
       apply rich
       · exact k73 G U D P
       · exact (j1 (hδ.trans (pow_le_pow_of_le_one hρ.le hρ' (by omega:k≤K)))
           (j4 _)).trans (hcells P (j9.mp hP))
     let E:=D ∪ D.powerset.biUnion bad
     have hE:(E.card:ℝ)≤k+2^k*(U.card:ℝ)^a:=by
       have h1:E.card≤D.card+ ∑ P∈D.powerset,(bad P).card:=
         (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
       have h2:=j6 hb
       simp only [j23,Finset.card_powerset,hD,j17,Nat.cast_pow,
         j72] at h2
       exact (j29.mpr h1).trans (by push_cast; rw [hD]; linarith)
     have hk' :(2:ℝ)^k≤2^K:=pow_le_pow_right₀ (by norm_num) (by omega)
     have hlt:E.card< S.card:=by
       exact_mod_cast hE.trans_lt (lt_of_le_of_lt (j63
         (j29.mpr (by omega:k≤K)) (j1 hk' (by positivity))) hsize)
     obtain ⟨q,hqS,hqE⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
     have hqD:q ∉ D:=fun h => hqE (Finset.mem_union_left _ h)
     refine ⟨insert q D,Finset.insert_subset hqS hDS,by simp [hqD,hD], ?_⟩
     intro P hP
     let P':=P.erase q
     have hP' :P' ⊆ D:=by
       intro v hv
       exact (j64.mp (hP (Finset.mem_erase.mp hv).2)).resolve_left (Finset.mem_erase.mp hv).1
     have hgood:q ∉ bad P':=fun h => hqE (Finset.mem_union_right _ (j74.mpr
       ⟨P',j9.mpr hP',h⟩))
     have hpos:=hcells P' hP'
     have hlarge:=j0 hpos hρ.le
     rw [pow_succ]
     rw [k74 G _ _ _ hqD]
     have hnot:=fun h => hgood (j2.mpr ⟨hSU hqS,h⟩)
     change ¬ ((degreeInto G (switchCell G U D P') q:ℝ)≤_∨
       (degreeInto Gᶜ (switchCell G U D P') q:ℝ)≤_) at hnot
     push Not at hnot
     by_cases H:q∈P
     · rw [if_pos H, ← k16]
       change _≤(degreeInto G (switchCell G U D P') q:ℝ)
       linarith [hnot.1]
     · rw [if_neg H, ← k16]
       change _≤(degreeInto Gᶜ (switchCell G U D P') q:ℝ)
       linarith [hnot.2]
 exact aux K le_rfl
end KSSS
namespace KSSS
open Filter SimpleGraph
private lemma k76 {V:Type*} (U:Finset V) (f:V→ℝ) {L M b:ℝ}
   (hL:0< L) (hM:0≤M) (hb:0≤b) (hf :∀ v∈U,0≤f v∧f v≤M)
   (hsize:(M/L+1)*b< U.card) :
   ∃ S ⊆ U,b< S.card∧∀ v∈S,∀ u∈S,|f v-f u|≤L:=by
 classical
 let g (v:V):= ⌊f v/L⌋₊
 let J:=Finset.range (⌊M/L⌋₊+1)
 have hg (v:V) (hv:v∈U):g v∈J:=j61.mpr (Nat.lt_succ_of_le
   (Nat.floor_mono (div_le_div_of_nonneg_right (hf v hv).2 hL.le)))
 let S (j:ℕ):=U.filter fun v => g v=j
 have htotal:U.card= ∑ j∈J,(S j).card:=card_eq_sum_card_fiberwise hg
 obtain ⟨j,hj⟩ :∃ j∈J,b< (S j).card:=by
   by_contra! h
   have hh:=j6 h
   have htot:(U.card:ℝ)= ∑ j∈J,((S j).card:ℝ):=by exact_mod_cast htotal
   rw [← htot,j23,j17] at hh
   have hc:(J.card:ℝ)≤M/L+1:=by
     simp only [J,card_range,Nat.cast_add_one]
     linarith [Nat.floor_le (j65 hM hL.le)]
   linarith [(j1 hc hb).trans_lt hsize]
 refine ⟨S j,j18 _ _,hj.2,?_⟩
 have bounds (v:V) (hv:v∈S j):(j:ℝ)*L≤f v∧f v< ((j:ℝ)+1)*L:=by
   obtain ⟨hv',he⟩:=j2.mp hv
   change ⌊f v/L⌋₊=j at he
   rw [← he]
   exact ⟨(j42 hL).mp (Nat.floor_le (j65 (hf v hv').1 hL.le)),
     (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)⟩
 intro v hv u hu
 obtain ⟨ha,ha'⟩:=bounds v hv
 obtain ⟨hb',hb''⟩:=bounds u hu
 exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem k77 {C:ℝ} (hC:0< C) (K:ℕ) :
   ∃ κ:ℝ,0< κ∧∀ H:ℝ,0< H→∀ᶠ n:ℕ in atTop,
     ∀ G:SimpleGraph (Fin n),RamseyGraph G C n→∀ (w:Fin n→ℕ),
     (∀ v,(w v:ℝ)≤H*n)→∃ U D:Finset (Fin n),D ⊆ U∧D.card=K∧
       (∀ P ⊆ D,κ*n≤(switchCell G U D P).card)∧
       (∀ v∈D,∀ u∈D,|((w v:ℝ)+degreeInto G Finset.univ v/2) -
         ((w u:ℝ)+degreeInto G Finset.univ u/2)|≤Real.sqrt n):=by
 classical
 obtain ⟨ρ,hρ,hρ1,rich⟩:=rich_subset hC (by norm_num:0< (1/4:ℝ))
 let c:=min ρ ((ρ^K:ℝ)^(1/ρ:ℝ))
 have hc:0< c:=by dsimp [c]; positivity
 have hcr:c≤ρ:=min_le_left _ _
 have hδ:c^ρ≤ρ^K:=by
   calc
     _≤((ρ^K:ℝ)^(1/ρ:ℝ))^ρ:=rpow_le_rpow hc.le (min_le_right _ _) hρ.le
     _=_:=by rw [← j59 (by positivity),one_div_mul_cancel hρ.ne',rpow_one]
 refine ⟨ρ^K*c,by positivity,?_⟩
 intro H hH
 let E:=(H+2)*((K:ℝ)+2^K)
 have hlim:Tendsto (fun n:ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop:=
   (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
 filter_upwards [rich,hlim.eventually_gt_atTop (max (1/c) (E/c)),eventually_ge_atTop (1:ℕ)]
   with n hrich hbig hn
 intro G hG w hw
 let t:=(n:ℝ)^(1/4:ℝ)
 have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
 have hn0:(0:ℝ)< n:=by linarith
 have ht:1≤t:=one_le_rpow hn1 (by norm_num)
 have ht0:0< t:=by linarith
 have h2:t^2=Real.sqrt n:=by
   dsimp [t]; rw [sqrt_eq_rpow, ← rpow_mul_natCast hn0.le]; norm_num
 have h4:t^4=(n:ℝ):=by
   dsimp [t]; rw [← rpow_mul_natCast hn0.le]; norm_num
 have hct:=(div_lt_iff₀ hc).mp ((j67 _ _).trans_lt hbig)
 have hEt:=(div_lt_iff₀ hc).mp ((j69 _ _).trans_lt hbig)
 change 1< t*c at hct
 change E< t*c at hEt
 have hsqrt:Real.sqrt n≤c*n:=by
   rw [← h2,← h4]
   nlinarith only [j12 (j8 t) (show 0≤c*t^2-1 by
     nlinarith [j12 (j12 hc.le ht0.le) (j46.mpr ht)])]
 obtain ⟨U,hu,hr⟩:=hrich G hG (c*n) hsqrt (j1 hcr hn0.le)
 rw [mul_div_cancel_right₀ _ hn0.ne'] at hr
 let f (v:Fin n):ℝ:=w v+degreeInto G Finset.univ v/2
 have hf (v:Fin n) (_:v∈U):0≤f v∧f v≤(H+1)*n:=by
   have hd:(degreeInto G Finset.univ v:ℝ)≤n:=by
     exact_mod_cast (k14 G Finset.univ v).trans_eq (by simp)
   dsimp [f]
   exact ⟨by positivity,by linarith [hw v]⟩
 have huN:(U.card:ℝ)^(1/4:ℝ)≤t:=rpow_le_rpow (by positivity)
   (by exact_mod_cast U.card_le_univ.trans_eq (j44 n)) (by norm_num)
 have hbin:(((H+1)*n)/Real.sqrt n+1)*((K:ℝ)+2^K*(U.card:ℝ)^(1/4:ℝ))< U.card:=by
   rw [← h2,← h4,show (H+1)*t^4/t^2=(H+1)*t^2 by field_simp]
   calc
     _≤((H+2)*t^2)*(((K:ℝ)+2^K)*t):=by
       apply j25 _ _ (by positivity) (by positivity)
       · nlinarith [j8 (t-1)]
       · nlinarith only [j0 huN (by positivity:0≤(2:ℝ)^K),
           j12 (j4 (α:=ℝ) K) (j46.mpr ht)]
     _=E*t^3:=by dsimp [E]; ring
     _< c*t^4:=by nlinarith only [mul_lt_mul_of_pos_right hEt (pow_pos ht0 3)]
     _≤U.card:=by rwa [h4]
 obtain ⟨S,hs,hsize,hclose⟩:=k76 U f (sqrt_pos.mpr hn0)
   (by positivity) (by positivity) hf hbin
 obtain ⟨D,hd,hcard,hp⟩:=k75 G U S hr hs hρ hρ1.le K hδ hsize
 have lower:ρ^K*c*n≤ρ^K*U.card:=by
   simpa [j24] using j0 hu (j45 hρ.le K)
 exact ⟨U,D,hd.trans hs,hcard,fun P hP => lower.trans (hp P hP),
   fun v hv u hh => hclose v (hd hv) u (hd hh)⟩
end KSSS
namespace KSSS
open SimpleGraph Classical
lemma k78 {V:Type*} (G:SimpleGraph V) (U D P:Finset V) :
   Disjoint D (switchCell G U D P):=by
 classical
 apply Finset.disjoint_left.mpr
 intro v hv h
 have hh:=(j2.mp h).2 v hv
 by_cases hP:v∈P <;> simp [hP] at hh
lemma k79 {V:Type*} (G:SimpleGraph V) (U D P:Finset V)
   {v u:V} (hv:v∈switchCell G U D P) (hu:u∈D) :
   (u∈P→ G.Adj u v)∧(u ∉ P→ ¬G.Adj u v):=by
 classical
 have hh:=(j2.mp hv).2 u hu
 constructor
 · intro h
   simpa [h] using hh
 · intro h
   have hc:Gᶜ.Adj u v:=by simpa [h] using hh
   exact hc.2
lemma k80 {V:Type*} (G:SimpleGraph V) (U D P Q:Finset V) {u:V}
   (hu:u∈D) (hp:u∈P) (hq:u ∉ Q):Disjoint (switchCell G U D P) (switchCell G U D Q):=
 Finset.disjoint_left.mpr fun _ h k => (k79 G U D Q k hu).2 hq
   ((k79 G U D P h hu).1 hp)
theorem k81 {V:Type*} [DecidableEq V] (D:Finset V) (B:ℕ)
   (hD:D.card=2*B+2) :
   ∃ y∈D,∃ d:V→ℤ,(∀ q∈D.erase y,|d q|≤B)∧
     ∀ t∈Finset.Icc (-(B:ℤ)) B,∃ q∈D.erase y,d q=t:=by
 classical
 obtain ⟨y,hy⟩:=card_pos.mp (by omega:0< D.card)
 let J:=Finset.Icc (-(B:ℤ)) B
 have hc:(D.erase y).card=J.card:=by
   rw [Finset.card_erase_of_mem hy,hD,Int.card_Icc]
   omega
 let e:=Finset.equivOfCardEq hc
 let d (q:V):=if h:q∈D.erase y then (e ⟨q,h⟩).val else 0
 refine ⟨y,hy,d,?_,?_⟩
 · intro q hq
   simp only [d,dif_pos hq]
   exact abs_le.mpr (Finset.mem_Icc.mp (e ⟨q,hq⟩).property)
 · intro t ht
   obtain ⟨q,hq⟩:=e.surjective ⟨t,ht⟩
   refine ⟨q.val,q.property,?_⟩
   simp only [d,dif_pos q.property]
   exact j36 Subtype.val hq
noncomputable def fairCenter {V:Type*} [Fintype V] (G:SimpleGraph V) (w:V→ℕ)
   (z:ℕ):ℝ:=z+(∑ v,w v:ℕ)/(2:ℝ)+G.edgeSet.ncard/(4:ℝ)
def k83 (C H A:ℝ) (B N:ℕ):Prop:=
 ∀ (V:Type) [Fintype V] (G:SimpleGraph V),N≤Fintype.card V→
   RamseyGraph G C (Fintype.card V)→∀ (w:V→ℕ) (z m:ℕ),
   (∀ v,(w v:ℝ)≤H*Fintype.card V)→
   |(m:ℝ) - fairCenter G w z|≤A*(Fintype.card V:ℝ)^(3/2:ℝ)→
   ∃ U:Finset V,|(m:ℤ) - k62 G w z U|≤B
def k84:Prop:=
 ∀ C:ℝ,0< C→∃ B:ℕ,∀ H A:ℝ,0< H→0< A→∃ N,k83 C H A B N
lemma k85 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (w:V→ℕ) (z:ℕ) (P R:Finset V) (hd:Disjoint P R) (T:Finset R) :
   let f:=SimpleGraph.Embedding.induce (G:=G) (R:Set V)
   k62 G w z (P ∪ T.map f.toEmbedding) =
     k62 (G.induce (R:Set V)) (fun v => w v+degreeInto G P v)
       (z+(∑ v∈P,w v)+edgesOn G P) T:=by
 classical
 intro f
 have hsub:T.map f.toEmbedding ⊆ R:=by
   intro v hv
   obtain ⟨u,_,rfl⟩:=j33.mp hv
   exact u.property
 have hd':=hd.mono_right hsub
 unfold k62
 rw [sum_union hd',k18 G _ _ hd',edgesOn_map f T]
 simp only [j11,sum_map]
 congr 1
 change _=z+_+edgesOn G P+((∑ v∈T,w v.val)+ ∑ v∈T,degreeInto G P v.val)+_
 dsimp [f]
 omega
lemma k86 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (w:V→ℕ)
   (z:ℕ) (S:Finset V) {x:V} (hx:x ∉ S) :
   k62 G w z (insert x S) =
     k62 G w z S+w x+degreeInto G S x:=by
 unfold k62
 rw [sum_insert hx,k19 G S hx]
 push_cast
 ring
lemma k87 {V:Type*} [Fintype V] (G:SimpleGraph V)
   (w:V→ℕ) (z:ℕ) (P T:Finset V) (hd:Disjoint P T) {y q:V}
   (hy:y∈P) (hq:q ∉ P) (hqT:q ∉ T)
   (hnull :∀ v∈T, ¬ G.Adj y v∧ ¬ G.Adj q v) :
   ∃ U∈k63 (P ∪ T),k62 G w z U - k62 G w z (P ∪ T) =
     k62 G w z (insert q (P.erase y)) - k62 G w z P:=by
 classical
 let S:=P.erase y
 have hyT:y ∉ T:=fun h => Finset.disjoint_left.mp hd hy h
 have hd' :Disjoint S T:=hd.mono_left (Finset.erase_subset _ _)
 have hyS:y ∉ S:=Finset.notMem_erase _ _
 have hqS:q ∉ S:=fun h => hq (Finset.mem_of_mem_erase h)
 have hq' :q ∉ S ∪ T:=by simp [hqS,hqT]
 have hy' :y ∉ S ∪ T:=by simp [hyS,hyT]
 have hP:insert y S=P:=Finset.insert_erase hy
 have hP' :insert y (S ∪ T)=P ∪ T:=by rw [← Finset.insert_union,hP]
 refine ⟨insert q (S ∪ T), ?_, ?_⟩
 · apply Finset.mem_image.mpr
   refine ⟨(y,q),j49.mpr ⟨Finset.mem_union_left _ hy,
     Finset.mem_compl.mpr (by simp [hq,hqT])⟩, ?_⟩
   change insert q ((P ∪ T).erase y)=_
   rw [← hP',Finset.erase_insert hy']
 · have du (x:V) (hx :∀ v∈T, ¬G.Adj x v) :
       degreeInto G (S ∪ T) x=degreeInto G S x:=by
     simp only [k15,sum_union hd']
     rw [sum_eq_zero (s:=T) (fun v hv => if_neg (hx v hv)),Nat.add_zero]
   rw [← hP',k86 G w z _ hq',k86 G w z _ hy',
     k86 G w z _ hqS, ← hP,k86 G w z _ hyS,
     du y (fun v hv => (hnull v hv).1),du q (fun v hv => (hnull v hv).2)]
   ring
theorem k88 {V:Type} [Fintype V]
   (G:SimpleGraph V) (w:V→ℕ) (z m B:ℕ) (P R:Finset V) (hd:Disjoint P R)
   {C H A:ℝ} {N:ℕ} (hshort:k83 C H A B N)
   (hn:N≤Fintype.card R) (hram:RamseyGraph (G.induce (R:Set V)) C (Fintype.card R))
   (hw :∀ v:R,((w v+degreeInto G P v:ℕ):ℝ)≤H*Fintype.card R)
   (hm :|(m:ℝ) - fairCenter (G.induce (R:Set V)) (fun v => w v+degreeInto G P v)
     (z+(∑ v∈P,w v)+edgesOn G P)|≤A*(Fintype.card R:ℝ)^(3/2:ℝ))
   (hs :∀ d∈Finset.Icc (-(B:ℤ)) B,∃ y∈P,∃ q,q ∉ P∧q ∉ R∧
     (∀ v∈R, ¬G.Adj y v∧ ¬G.Adj q v)∧
     k62 G w z (insert q (P.erase y)) - k62 G w z P=d) :
   0< k64 G w z m B:=by
 classical
 obtain ⟨T,hT⟩:=hshort R _ hn hram _ _ m hw hm
 let f:=SimpleGraph.Embedding.induce (G:=G) (R:Set V)
 let Q:=T.map f.toEmbedding
 have hQ:Q ⊆ R:=by
   intro v hv
   obtain ⟨u,_,rfl⟩:=j33.mp hv
   exact u.property
 have hval:=k85 G w z P R hd T
 have hwin:(m:ℤ) - k62 G w z (P ∪ Q)∈Finset.Icc (-(B:ℤ)) B:=by
   apply Finset.mem_Icc.mpr
   rw [show k62 G w z (P ∪ Q)=_ from hval]
   exact abs_le.mp hT
 unfold k64
 apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
 refine ⟨P ∪ Q,j22 _, ?_⟩
 rw [if_pos hwin]
 apply Finset.prod_pos
 intro d hd'
 obtain ⟨y,hy,q,hq,hqR,hnull,heq⟩:=hs d hd'
 obtain ⟨U,hU,hshift⟩:=k87 G w z P Q (hd.mono_right hQ) hy hq
   (fun h => hqR (hQ h)) (fun v hv => hnull v (hQ hv))
 exact card_pos.mpr ⟨U,j2.mpr ⟨hU,by omega⟩⟩
end KSSS
namespace KSSS
noncomputable def cubeMean {V:Type*} (S:Finset V) (F:Finset V→ℝ):ℝ:=
 (∑ T∈S.powerset,F T) / 2^S.card
private lemma k90 {V:Type*} (S:Finset V) (c:ℝ) :
   cubeMean S (fun _ => c)=c:=by simp [cubeMean,mul_div_cancel_left₀]
private lemma k91 {V:Type*} (S:Finset V) (F Q:Finset V→ℝ) :
   cubeMean S (fun T => F T+Q T)=cubeMean S F+cubeMean S Q:=by
 simp [cubeMean,j11,add_div]
private lemma cubeMean_le {V:Type*} (S:Finset V) {F Q:Finset V→ℝ}
   (h :∀ T ⊆ S,F T≤Q T):cubeMean S F≤cubeMean S Q:=
 div_le_div_of_nonneg_right (j6 fun T hT => h T (j9.mp hT)) (by positivity)
private lemma k93 {V:Type*} [DecidableEq V] (S:Finset V) (F:Finset V→ℝ)
   {v:V} (hv:v ∉ S) :
   cubeMean (insert v S) F=(cubeMean S F+cubeMean S (fun T => F (insert v T)))/2:=by
 simp only [cubeMean,card_insert_of_notMem hv,pow_succ,sum_powerset_insert hv]
 ring
private lemma k94 {V:Type*} (S:Finset V) (F:Finset V→ℝ) (m:ℝ) :
   cubeMean S (fun T => (F T - m)^2) =
     cubeMean S (fun T => (F T - cubeMean S F)^2)+(cubeMean S F - m)^2:=by
 let μ:=cubeMean S F
 have e (T:Finset V):(F T-m)^2=(F T-μ)^2+F T*(2*(μ-m))+(m^2-μ^2):=by ring
 simp_rw [e]
 rw [k91,k91,k90]
 have scale:cubeMean S (fun T => F T*(2*(μ-m)))=μ*(2*(μ-m)):=by
   dsimp [μ,cubeMean]
   rw [← j20]
   ring
 rw [scale]
 change _=_+(μ-m)^2
 ring
theorem k95 {V:Type*} [DecidableEq V] (S:Finset V) (F:Finset V→ℝ)
   (D:ℝ) (h :∀ T ⊆ S,∀ v∈S,v ∉ T→|F (insert v T)-F T|≤D) :
   cubeMean S (fun T => (F T - cubeMean S F)^2)≤S.card*D^2/4:=by
 induction S using Finset.induction_on generalizing F with
 | empty => simp [cubeMean]
 | @insert v S hv ih =>
   let Q (T:Finset V):=F (insert v T)
   have sub:=Finset.subset_insert v S
   have hF:=ih F (fun T hT i hi => h T (hT.trans sub) i (sub hi))
   have hQ:=ih Q (by
     intro T hT i hi hit
     have hne:i ≠ v:=fun e => hv (e ▸ hi)
     have h':=h (insert v T) (Finset.insert_subset_insert _ hT) i (sub hi) (by simp [hne,hit])
     simpa [Q,Finset.insert_comm] using h')
   have step (T:Finset V) (hT:T ⊆ S):=abs_le.mp (h T (hT.trans sub) v
     (Finset.mem_insert_self _ _) (fun ht => hv (hT ht)))
   have hi:cubeMean S Q≤cubeMean S F+D:=by
     rw [← k90 S D, ← k91]
     apply cubeMean_le
     intro T hT
     dsimp [Q]
     linarith [(step T hT).2,k90 S D]
   have lo:cubeMean S F≤cubeMean S Q+D:=by
     calc
       _≤cubeMean S (fun T => Q T+D):=cubeMean_le _ (fun T hT => by
         dsimp [Q]; linarith [(step T hT).1])
       _=_:=by rw [k91,k90]
   have hs:=j12 (by linarith:0≤D+(cubeMean S Q - cubeMean S F))
     (by linarith:0≤D - (cubeMean S Q - cubeMean S F))
   let m:=cubeMean (insert v S) F
   change cubeMean (insert v S) (fun T => (F T-m)^2)≤_
   rw [k93 _ _ hv,card_insert_of_notMem hv,Nat.cast_add_one]
   change (cubeMean S (fun T => (F T-m)^2)+cubeMean S (fun T => (Q T-m)^2))/2≤_
   rw [k94 S F m,k94 S Q m]
   have hm:m=(cubeMean S F+cubeMean S Q)/2:=k93 _ _ hv
   rw [hm]
   nlinarith
theorem k96 {ι V:Type*} [DecidableEq V]
   (S:Finset V) (I:Finset ι) (F:ι→ Finset V→ℝ)
   (h :∀ i∈I,∀ T ⊆ S,∀ v∈S,v ∉ T→|F i (insert v T)-F i T|≤1) :
   ∃ T ⊆ S,∀ i∈I,(F i T - cubeMean S (F i))^2≤I.card*S.card/4:=by
 classical
 let q (i:ι) (T:Finset V):=(F i T - cubeMean S (F i))^2
 let cost (T:Finset V):= ∑ i∈I,q i T
 have exactMean:cubeMean S cost= ∑ i∈I,cubeMean S (q i):=by
   simp only [cubeMean,cost, ← j62]
   rw [j31]
 have bound:cubeMean S cost≤I.card*S.card / 4:=by
   rw [exactMean]
   calc
     _≤ ∑ _i∈I,(S.card:ℝ)/4:=j6 (fun i hi => by
       simpa [q] using k95 S (F i) 1 (h i hi))
     _=_:=by simp; ring
 obtain ⟨T,hT,hmin⟩:=S.powerset.exists_min_image cost ⟨∅,by simp⟩
 have hle:cost T≤cubeMean S cost:=by
   calc
     _=cubeMean S (fun _ => cost T):=(k90 _ _).symm
     _≤_:=cubeMean_le _ (fun U hU => hmin U (j9.mpr hU))
 refine ⟨T,j9.mp hT,fun i hi => ?_⟩
 exact (Finset.single_le_sum (f:=fun j => q j T) (fun _ _ => j8 _) hi).trans (hle.trans bound)
private lemma k97 {V:Type*} [DecidableEq V] (F:Finset V→ℝ) (L:ℝ)
   (hL :∀ T v,v ∉ T→|F (insert v T) - F T|≤L) (S T:Finset V) (hs:S ⊆ T) :
   |F T-F S|≤((T.card:ℝ) - S.card)*L:=by
 let D:=T \ S
 have hd:Disjoint S D:=Finset.disjoint_sdiff
 have eqv:S ∪ D=T:=Finset.union_sdiff_of_subset hs
 have aux (D:Finset V) (hd:Disjoint S D) :
     |F (S ∪ D)-F S|≤D.card*L:=by
   induction D using Finset.induction_on with
   | empty => simp
   | @insert v D hv ih =>
     have hvs:v ∉ S:=fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self _ _)
     have hi:=ih (hd.mono_right (Finset.subset_insert _ _))
     rw [Finset.union_insert,card_insert_of_notMem hv,Nat.cast_add_one]
     calc
       _≤|F (insert v (S ∪ D))-F (S ∪ D)|+|F (S ∪ D)-F S|:=abs_sub_le _ _ _
       _≤_:=by linarith [hL (S ∪ D) v (by simp [hvs,hv])]
 have hcard:(T.card:ℝ)=S.card+D.card:=by
   exact_mod_cast (eqv ▸ card_union_of_disjoint hd:T.card=S.card+D.card)
 have hh:=aux D hd
 rw [eqv] at hh
 rwa [hcard,add_sub_cancel_left]
theorem k98 {V:Type*} [DecidableEq V] (F:Finset V→ℝ) (L:ℝ)
   (hL :∀ T v,v ∉ T→|F (insert v T)-F T|≤L)
   (S W:Finset V) (b:ℕ) (hb:b≤W.card) :
   ∃ T:Finset V,(∀ v ∉ W,v∈T↔v∈S)∧(T ∩ W).card=b∧
     |F T-F S|≤|(b:ℝ) - (S ∩ W).card| *L:=by
 classical
 let C:=S ∩ W
 let O:=S \ W
 have hOW:Disjoint O W:=Finset.sdiff_disjoint
 have hpart:O ∪ C=S:=by ext x; simp [O,C]; tauto
 have mk (K:Finset V) (hk:K ⊆ W) (hc:K.card=b) (hn:K ⊆ C∨C ⊆ K) :
     ∃ T:Finset V,(∀ v ∉ W,v∈T↔v∈S)∧(T ∩ W).card=b∧
       |F T-F S|≤|(b:ℝ) - (S ∩ W).card| *L:=by
   refine ⟨O ∪ K, ?_, ?_, ?_⟩
   · intro x hx
     have hK:x ∉ K:=fun h => hx (hk h)
     simp [O,hx,hK]
   · simpa [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp hOW,Finset.inter_eq_left.mpr hk] using hc
   · have hC:C ⊆ W:=Finset.inter_subset_right
     have c1:((O ∪ K).card:ℝ)=O.card+(b:ℝ):=by
       rw [card_union_of_disjoint (hOW.mono_right hk),hc,j71]
     have c2:(S.card:ℝ)=O.card+(C.card:ℝ):=by
       conv_lhs => rw [← hpart,card_union_of_disjoint (hOW.mono_right hC),j71]
     change _≤|(b:ℝ)-C.card| *L
     rcases hn with hn | hn
     · have hu:O ∪ K ⊆ S:=hpart ▸ Finset.union_subset_union_right hn
       have hsign:(b:ℝ)≤C.card:=by exact_mod_cast hc ▸ j40 hn
       rw [abs_sub_comm (F (O ∪ K)) (F S),abs_of_nonpos (sub_nonpos.mpr hsign)]
       have hh:=k97 F L hL _ _ hu
       rw [c1,c2] at hh
       convert hh using 1; ring
     · have hu:S ⊆ O ∪ K:=hpart ▸ Finset.union_subset_union_right hn
       have hsign:(C.card:ℝ)≤b:=by exact_mod_cast hc ▸ j40 hn
       rw [j19 (j46.mpr hsign)]
       have hh:=k97 F L hL _ _ hu
       rw [c1,c2] at hh
       convert hh using 1; ring
 by_cases h:b≤C.card
 · obtain ⟨K,hK,hc⟩:=Finset.exists_subset_card_eq h
   exact mk K (hK.trans Finset.inter_subset_right) hc (Or.inl hK)
 · have cw:C ⊆ W:=Finset.inter_subset_right
   obtain ⟨D,hD,hc⟩:=Finset.exists_subset_card_eq (show b-C.card≤(W \ C).card by
     rw [card_sdiff_of_subset cw]; omega)
   have hd:Disjoint C D:=Finset.disjoint_sdiff.mono_right hD
   exact mk (C ∪ D) (Finset.union_subset cw (hD.trans j26))
     (by rw [card_union_of_disjoint hd,hc]; omega) (Or.inr Finset.subset_union_left)
theorem k99 {ι V:Type*} [DecidableEq V] (F:Finset V→ℝ) (L:ℝ)
   (hL :∀ T v,v ∉ T→|F (insert v T)-F T|≤L)
   (S:Finset V) (I:Finset ι) (W:ι→ Finset V) (b:ι→ℕ)
   (hw :∀ i∈I,b i≤(W i).card) (hd:(I:Set ι).PairwiseDisjoint W) :
   ∃ T:Finset V,(∀ v,(∀ i∈I,v ∉ W i)→(v∈T↔v∈S))∧
     (∀ i∈I,(T ∩ W i).card=b i)∧
     |F T-F S|≤ ∑ i∈I,|(b i:ℝ) - (S ∩ W i).card| *L:=by
 classical
 induction I using Finset.induction_on with
 | empty => exact ⟨S,by simp,by simp,by simp⟩
 | @insert j I hj ih =>
   have sub:=Finset.subset_insert j I
   obtain ⟨T,ht,hq,hc⟩:=ih (fun i hi => hw i (sub hi)) (hd.subset sub)
   obtain ⟨T',ht',hq',hc'⟩:=k98 F L hL T (W j) (b j) (hw _ (Finset.mem_insert_self _ _))
   have dis (i:ι) (hi:i∈I):Disjoint (W j) (W i):=
     hd (Finset.mem_insert_self _ _) (sub hi) (fun e => hj (e ▸ hi))
   have eqj:T ∩ W j=S ∩ W j:=by
     ext v
     by_cases h:v∈W j
     · simp [h,ht v (fun i hi => fun hh => Finset.disjoint_left.mp (dis i hi) h hh)]
     · simp [h]
   rw [eqj] at hc'
   refine ⟨T', ?_, ?_, ?_⟩
   · intro v hv
     exact (ht' _ (hv _ (Finset.mem_insert_self _ _))).trans (ht _ (fun i hi => hv _ (sub hi)))
   · intro i hi
     rcases j64.mp hi with rfl | hi
     · exact hq'
     · rw [← hq i hi]
       congr 1
       ext v
       by_cases h:v∈W i
       · simp [h,ht' v (fun hh => Finset.disjoint_left.mp (dis i hi) hh h)]
       · simp [h]
   · rw [sum_insert hj]
     exact (abs_sub_le _ (F T) _).trans (j63 hc' hc)
lemma k100 {V:Type*} [DecidableEq V] (A W:Finset V) (hW:W ⊆ A) :
   cubeMean A (fun T => ((T ∩ W).card:ℝ))=W.card/2:=by
 classical
 let f (v:V):ℕ:=if v∈W then 1 else 0
 have eqv (T:Finset V):(∑ v∈T,f v)=(T ∩ W).card:=by
   rw [← card_filter]
   congr 1
 have h:=k68 f A
 simp_rw [eqv] at h
 rw [Finset.inter_eq_right.mpr hW] at h
 have hh:=j36 (fun x:ℕ => (x:ℝ)) h
 push_cast at hh
 unfold cubeMean
 apply (div_eq_iff (by positivity)).mpr
 linarith
theorem k101 {V ι:Type*} [DecidableEq V] (A:Finset V) (F:Finset V→ℝ)
   (hF :∀ T v,v ∉ T→|F (insert v T)-F T|≤1) (I:Finset ι) (W:ι→ Finset V)
   (sub :∀ i∈I,W i ⊆ A) :
   let d:=Real.sqrt ((I.card+1:ℝ)*A.card/4)
   ∃ S ⊆ A,|F S-cubeMean A F|≤d∧∀ i∈I,|((S ∩ W i).card:ℝ) - (W i).card/2|≤d:=by
 classical
 intro d
 let J:=insert (none:Option ι) (I.image some)
 let f (i:Option ι) (T:Finset V):ℝ:=match i with
   | none => F T
   | some j => (T ∩ W j).card
 have hs {i:ι} (hi:i∈I):some i∈J:=Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
 have hJ:(J.card:ℝ)=I.card+1:=by
   simp [J,Finset.card_image_of_injective _ (Option.some_injective _)]
 obtain ⟨S,hS,h⟩:=k96 A J f (by
   intro i _ T _ v _ hv
   cases i with
   | none => exact hF T v hv
   | some j =>
     change |(((insert v T) ∩ W j).card:ℝ) - ((T ∩ W j).card:ℝ)|≤1
     by_cases hw:v∈W j
     · rw [Finset.insert_inter_of_mem hw,card_insert_of_notMem (fun h => hv (Finset.mem_inter.mp h).1)]
       simp
     · simp [Finset.insert_inter_of_notMem hw])
 have close (i:Option ι) (hi:i∈J) :|f i S-cubeMean A (f i)|≤d:=by
   have hh:=h i hi
   rw [hJ] at hh
   exact (Real.le_sqrt (j16 _) (by positivity)).mpr (by rwa [sq_abs])
 have hmain:=close none (Finset.mem_insert_self _ _)
 refine ⟨S,hS,hmain,?_⟩
 intro i hi
 have hh:=close (some i) (hs hi)
 change |((S ∩ W i).card:ℝ) - cubeMean A (fun T => ((T ∩ W i).card:ℝ))|≤d at hh
 rwa [k100 A _ (sub i hi)] at hh
lemma k102 {ι V:Type*} [DecidableEq V] (G:SimpleGraph V) (S T:Finset V)
   (I:Finset ι) (W:ι→ Finset V) {u:V}
   (outside :∀ v,(∀ i∈I,v ∉ W i)→(v∈T↔v∈S))
   (j:ι) (_hj:j∈I) (yes :∀ v∈W j,G.Adj u v)
   (no :∀ i∈I,i ≠ j→∀ v∈W i, ¬G.Adj u v) :
   (degreeInto G T u:ℤ) - degreeInto G S u=((T ∩ W j).card:ℤ) - (S ∩ W j).card:=by
 classical
 have split (A:Finset V) :
     degreeInto G A u=(A ∩ W j).card+((A \ W j).filter (G.Adj u)).card:=by
   rw [k16, ← card_union_of_disjoint (s:=A ∩ W j)
     (t:=(A \ W j).filter (G.Adj u)) (Finset.disjoint_left.mpr (fun v hv ht =>
       (j13.mp (j2.mp ht).1).2 (Finset.mem_inter.mp hv).2))]
   congr 1
   ext v
   by_cases h:v∈W j
   · simp [h,yes v h]
   · simp [h]
 have eqv:((T \ W j).filter (G.Adj u))=((S \ W j).filter (G.Adj u)):=by
   ext v
   by_cases hv:G.Adj u v
   · by_cases hjv:v∈W j
     · simp [hjv]
     · have avoid (i:ι) (hi:i∈I):v ∉ W i:=by
         by_cases e:i=j
         · simpa [e] using hjv
         · exact fun h => no i hi e v h hv
       simp [hv,hjv,outside v avoid]
   · simp [hv]
 rw [split S,split T,eqv]
 omega
lemma k103 {ι V:Type*} (G:SimpleGraph V) (S T:Finset V)
   (I:Finset ι) (W:ι→ Finset V) {u:V}
   (outside :∀ v,(∀ i∈I,v ∉ W i)→(v∈T↔v∈S))
   (no :∀ i∈I,∀ v∈W i, ¬G.Adj u v) :
   degreeInto G T u=degreeInto G S u:=by
 classical
 simp only [k16]
 congr 1
 ext v
 by_cases h:G.Adj u v
 · simp [h,outside v (fun i hi hv => no i hi v hv h)]
 · simp [h]
theorem k104 {ι V:Type*} [DecidableEq V] (G:SimpleGraph V) (w:V→ℕ)
   (S:Finset V) (I:Finset ι) (y:V) (q:ι→ V) (d:ι→ℤ) (W:ι→ Finset V)
   (dis:(I:Set ι).PairwiseDisjoint W)
   (hy :∀ i∈I,∀ v∈W i, ¬G.Adj y v)
   (hq :∀ i∈I,∀ v∈W i,G.Adj (q i) v)
   (other :∀ i∈I,∀ j∈I,j ≠ i→∀ v∈W j, ¬G.Adj (q i) v)
   (F:Finset V→ℝ) (L:ℝ)
   (hF :∀ T v,v ∉ T→|F (insert v T)-F T|≤L)
   (e:ι→ℤ)
   (he :∀ i∈I,e i=d i - ((w (q i):ℤ)+degreeInto G S (q i) - w y - degreeInto G S y))
   (slack :∀ i∈I,0≤((S ∩ W i).card:ℤ)+e i∧
     ((S ∩ W i).card:ℤ)+e i≤(W i).card) :
   ∃ T:Finset V,(∀ v,(∀ i∈I,v ∉ W i)→(v∈T↔v∈S))∧
     (∀ i∈I,(w (q i):ℤ)+degreeInto G T (q i) - w y - degreeInto G T y=d i)∧
     |F T-F S|≤ ∑ i∈I,|(e i:ℝ)| *L:=by
 classical
 let b (i:ι):=(((S ∩ W i).card:ℤ)+e i).toNat
 have hb (i:ι) (hi:i∈I):(b i:ℤ)=(S ∩ W i).card+e i:=
   Int.toNat_of_nonneg (slack i hi).1
 obtain ⟨T,ht,hb',hc⟩:=k99 F L hF S I W b (fun i hi => by
   exact_mod_cast (hb i hi).le.trans (slack i hi).2) dis
 refine ⟨T,ht,?_,hc.trans_eq ?_⟩
 · intro i hi
   have htq:=k102 G S T I W ht i hi (hq i hi) (other i hi)
   have hty:=k103 G S T I W ht hy
   rw [hb' i hi,hb i hi] at htq
   rw [hty]
   linarith [he i hi]
 · apply j7 rfl
   intro i hi
   have h:=j36 (fun x:ℤ => (x:ℝ)) (hb i hi)
   push_cast at h
   rw [show (b i:ℝ)-(S ∩ W i).card=e i by linarith]
end KSSS
namespace KSSS
open SimpleGraph
noncomputable def k105 {V:Type*} (G:SimpleGraph V) (w:V→ℕ) (z:ℕ)
   (R S:Finset V):ℝ:=(k62 G w z S:ℝ) +
     (∑ v∈R,((w v:ℝ)+degreeInto G S v))/2+edgesOn G R/4
lemma k106 {V:Type*} [Fintype V] (G:SimpleGraph V) (w:V→ℕ) (z:ℕ)
   (R S:Finset V):k105 G w z R S =
     fairCenter (G.induce (R:Set V)) (fun v => w v+degreeInto G S v)
       (z+(∑ v∈S,w v)+edgesOn G S):=by
 unfold k105 fairCenter k62
 push_cast
 congr 3
 change (∑ v∈R,((w v:ℝ)+degreeInto G S v))= ∑ v:(R:Set V),((w v:ℝ)+degreeInto G S v)
 rw [← Finset.sum_attach R (fun v => (w v:ℝ)+degreeInto G S v)]
 apply j7 _ (fun _ _ => rfl)
 ext v
 simp
lemma k107 {V:Type*} (A:Finset V) (w:V→ℕ) :
   cubeMean A (fun T => (∑ v∈T,(w v:ℝ)))=(∑ v∈A,(w v:ℝ))/2:=by
 have h:=j36 (fun k:ℕ => (k:ℝ)) (k68 w A)
 push_cast at h
 unfold cubeMean
 apply (div_eq_iff (by positivity)).mpr
 linarith
lemma k108 {V:Type*} (A:Finset V) (G:SimpleGraph V) :
   cubeMean A (fun T => (edgesOn G T:ℝ))=edgesOn G A/4:=by
 have h:=j36 (fun k:ℕ => (k:ℝ)) (k69 G A)
 push_cast at h
 unfold cubeMean
 apply (div_eq_iff (by positivity)).mpr
 linarith
theorem k109 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (w:V→ℕ) (z:ℕ) (R:Finset V) :
   cubeMean Rᶜ (k105 G w z R)=fairCenter G w z:=by
 classical
 let A:=Rᶜ
 let weight (T:Finset V):= ∑ v∈T,(w v:ℝ)
 let cross (T:Finset V):= ∑ v∈T,(degreeInto G R v:ℝ)
 have e (T:Finset V):k105 G w z R T =
     (((z:ℝ)+weight R/2+edgesOn G R/4)+weight T)+edgesOn G T+cross T/2:=by
   have hc:=k37 G R T
   have hc':=j36 (fun n:ℕ => (n:ℝ)) hc
   push_cast at hc'
   dsimp [k105,k62,weight,cross]
   push_cast
   rw [j11]
   linarith
 have hd:Disjoint A R:=disjoint_compl_left
 have hu:A ∪ R=Finset.univ:=by ext x; simp [A,em']
 have hw:=sum_union (f:=fun v => (w v:ℝ)) hd
 have he:=k18 G A R hd
 rw [hu,edgesOn_univ] at he
 rw [hu] at hw
 have he':=j36 (fun n:ℕ => (n:ℝ)) (show G.edgeSet.ncard=edgesOn G A+edgesOn G R+ ∑ x∈A,degreeInto G R x by rw [he,k37 G R A])
 push_cast at he'
 have hcdiv:cubeMean A (fun T => cross T/2)=cubeMean A cross / 2:=by
   dsimp [cubeMean]
   rw [← j62]
   ring
 change cubeMean A _=_
 conv_lhs => arg 2; ext T; rw [e]
 rw [k91,k91,k91,k90,hcdiv,k108,
   k107,k107]
 dsimp [fairCenter,weight,cross]
 push_cast
 linarith
lemma k110 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (w:V→ℕ) (z:ℕ) (R:Finset V) {H:ℝ}
   (hw :∀ v,(w v:ℝ)≤H*Fintype.card V) (T:Finset V) {v:V} (hv:v ∉ T) :
   |k105 G w z R (insert v T)-k105 G w z R T|≤
     (H+2)*Fintype.card V:=by
 classical
 have e (S:Finset V):(∑ x∈R,((w x:ℝ)+degreeInto G S x)) =
     (∑ x∈R,(w x:ℝ))+ ∑ x∈S,(degreeInto G R x:ℝ):=by
   rw [j11]
   congr 1
   exact_mod_cast k37 G R S
 simp only [k105,e,k86 G w z _ hv,sum_insert hv,Int.cast_add,
   Int.cast_natCast]
 have hdeg (S:Finset V):(degreeInto G S v:ℝ)≤Fintype.card V:=by
   exact_mod_cast (k14 G S v).trans S.card_le_univ
 have h0:=j4 (α:=ℝ) (w v)
 have h1:=j4 (α:=ℝ) (degreeInto G T v)
 have h2:=j4 (α:=ℝ) (degreeInto G R v)
 exact abs_le.mpr ⟨by linarith [hw v,hdeg R],by linarith [hw v,hdeg R,hdeg T]⟩
end KSSS
namespace KSSS
theorem k111 {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) (w:V→ℕ) (z:ℕ) (R:Finset V)
   (J:Finset (Finset V)) (sub :∀ W∈J,W ⊆ Rᶜ) {H:ℝ}
   (hw :∀ v,(w v:ℝ)≤H*Fintype.card V) (hL:0< (H+2)*Fintype.card V) :
   let d:=Real.sqrt ((J.card+1:ℝ)*Rᶜ.card/4)
   ∃ S ⊆ Rᶜ,|k105 G w z R S - fairCenter G w z|≤d*((H+2)*Fintype.card V)∧
     ∀ W∈J,|((S ∩ W).card:ℝ)-W.card/2|≤d:=by
 intro d
 let L:ℝ:=(H+2)*Fintype.card V
 let F:=k105 G w z R
 have hl (T:Finset V) (v:V) (hv:v ∉ T) :|F (insert v T)/L - F T/L|≤1:=by
   rw [← sub_div,abs_div,j32 hL,j15 hL,j56]
   exact k110 G w z R hw T hv
 obtain ⟨S,hs,hc,hsizes⟩:=k101 Rᶜ (fun T => F T/L) hl J id sub
 refine ⟨S,hs,?_,hsizes⟩
 have hmean:cubeMean Rᶜ (fun T => F T/L)=fairCenter G w z /L:=by
   rw [← k109 G w z R]
   dsimp [cubeMean,F]
   rw [← j62]
   ring
 rw [hmean,← sub_div,abs_div,j32 hL] at hc
 exact (j15 hL).mp hc
lemma erase_cost {V:Type*} [DecidableEq V] (F:Finset V→ℝ) (L:ℝ) (hL:0≤L)
   (hF :∀ T v,v ∉ T→|F (insert v T)-F T|≤L) (S D:Finset V) :
   |F (S \ D)-F S|≤D.card*L:=by
 rw [abs_sub_comm]
 apply (k97 F L hF _ _ j26).trans
 apply j1 _ hL
 have hcard:=Finset.le_card_sdiff D S
 have h:(S.card:ℝ)≤D.card+((S \ D).card:ℝ):=by exact_mod_cast (show S.card≤D.card+(S \ D).card by omega)
 linarith
end KSSS
namespace KSSS
open SimpleGraph Classical
private lemma k113 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (u:V)
   (T:Finset V) (v:V) (hv:v ∉ T) :
   |(degreeInto G (insert v T) u:ℝ) - degreeInto G T u|≤1:=by
 classical
 simp only [k15,sum_insert hv]
 by_cases ha:G.Adj u v <;> simp [ha]
theorem k114 {V:Type*} [Fintype V]
   (G:SimpleGraph V) (w:V→ℕ) (z B:ℕ) (U D:Finset V)
   (hD:D.card=2*B+2) {H:ℝ} (hw :∀ v,(w v:ℝ)≤H*Fintype.card V)
   (L k r e:ℝ) (hL:L=(H+2)*Fintype.card V) (hLp:0< L)
   (hk:(D.card:ℝ)≤k)
   (hr:Real.sqrt ((2*k+1)*Fintype.card V/4)≤r)
   (hscore :∀ v∈D,∀ q∈D,|((w v:ℝ)+degreeInto G Finset.univ v/2) -
     ((w q:ℝ)+degreeInto G Finset.univ q/2)|≤Real.sqrt (Fintype.card V))
   (he:(B:ℝ)+2*(r+k)+Real.sqrt (Fintype.card V)≤e)
   (hblocks :∀ q∈D,2*(e+r)≤(switchCell G U D {q}).card) :
   let R:=switchCell G U D ∅
   ∃ P:Finset V,Disjoint P R∧
     |k105 G w z R P - fairCenter G w z|≤(1+k*e+k+r)*L∧
     ∀ d∈Finset.Icc (-(B:ℤ)) B,∃ y∈P,∃ q,q ∉ P∧q ∉ R∧
       (∀ v∈R, ¬G.Adj y v∧ ¬G.Adj q v)∧
       k62 G w z (insert q (P.erase y)) - k62 G w z P=d:=by
 classical
 intro R
 obtain ⟨y,hy,d,hdb,hdall⟩:=k81 D B hD
 let I:=D.erase y
 let W (q:V):=switchCell G U D {q}
 let N (q:V):=Finset.univ.filter (G.Adj q)
 let F:=k105 G w z R
 have nul (q:V) (hq:q∈D) (v:V) (hv:v∈R) : ¬ G.Adj q v:=
   (k79 G U D ∅ hv hq).2 (Finset.notMem_empty _)
 have sep:=k78 G U D ∅
 have hn (q:V) (hq:q∈D):N q ⊆ Rᶜ:=fun v hv => Finset.mem_compl.mpr
   (fun h => nul q hq v h (j2.mp hv).2)
 have hb (q:V) (hq:q∈D):W q ⊆ Rᶜ:=fun v hv => Finset.mem_compl.mpr
   (Finset.disjoint_left.mp (k80 G U D {q} ∅ hq (by simp) (by simp)) hv)
 let J:=D.image N ∪ D.image W
 have sub (T:Finset V) (hT:T∈J):T ⊆ Rᶜ:=by
   rcases j37.mp hT with h | h
   · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h; exact hn q hq
   · obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h; exact hb q hq
 have hJ:(J.card:ℝ)≤2*k:=by
   have h:J.card≤D.card+D.card:=(card_union_le _ _).trans
     (Nat.add_le_add card_image_le card_image_le)
   have hh:(J.card:ℝ)≤D.card+(D.card:ℝ):=by exact_mod_cast h
   linarith
 obtain ⟨A,hA,hF,hsize⟩:=k111 G w z R J sub hw (hL ▸ hLp)
 have hrad:Real.sqrt ((J.card+1:ℝ)*Rᶜ.card/4)≤r:=by
   apply j41 _ hr
   apply Real.sqrt_le_sqrt
   gcongr
   · linarith
   · exact_mod_cast Rᶜ.card_le_univ
 have hbase :|F A-fairCenter G w z|≤r*L:=by
   rw [hL]; exact hF.trans (j1 hrad (hL ▸ hLp.le))
 let S:=A \ D
 have noD (q:V) (hq:q∈D):q ∉ S:=fun h => (j13.mp h).2 hq
 have lip :∀ T v,v ∉ T→|F (insert v T)-F T|≤L:=fun T v hv =>
   hL ▸ k110 G w z R hw T hv
 have shift0:=erase_cost F L hLp.le lip A D
 have derr (q:V) (hq:q∈D) :
     |(degreeInto G S q:ℝ) - (degreeInto G Finset.univ q:ℝ)/2|≤r+k:=by
   have h:=(hsize (N q) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))).trans hrad
   have eqv (T:Finset V):T ∩ N q=T.filter (G.Adj q):=by ext; simp [N]
   rw [eqv, ← k16] at h
   have h':=erase_cost (fun T => (degreeInto G T q:ℝ)) 1 (by norm_num)
     (k113 G q) A D
   simp only [j43] at h'
   change |(degreeInto G A q:ℝ) - (degreeInto G Finset.univ q:ℝ)/2|≤r at h
   exact (abs_sub_le _ (degreeInto G A q:ℝ) _).trans (by linarith)
 let err (q:V):=d q - ((w q:ℤ)+degreeInto G S q - w y - degreeInto G S y)
 have herr (q:V) (hq:q∈I) :|(err q:ℝ)|≤e:=by
   have hqD:=Finset.mem_of_mem_erase hq
   have hdb' :|(d q:ℝ)|≤B:=by exact_mod_cast hdb q hq
   have ha:=abs_le.mp (derr q hqD)
   have ha':=abs_le.mp (derr y hy)
   have hb':=abs_le.mp (hscore q hqD y hy)
   have hc:=abs_le.mp hdb'
   dsimp [err]; push_cast
   exact abs_le.mpr ⟨by linarith,by linarith⟩
 have dis:(I:Set V).PairwiseDisjoint W:=by
   intro i hi j _ hij
   exact k80 G U D {i} {j} (Finset.mem_of_mem_erase hi) (by simp) (by simpa using hij)
 have slack (q:V) (hq:q∈I):0≤((S ∩ W q).card:ℤ)+err q∧
     ((S ∩ W q).card:ℤ)+err q≤(W q).card:=by
   have hqD:=Finset.mem_of_mem_erase hq
   have h:=abs_le.mp ((hsize (W q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqD))).trans hrad)
   have hn' :S ∩ W q=A ∩ W q:=by
     ext v
     by_cases h:v∈W q
     · simp [S,h,show v ∉ D from fun hD => Finset.disjoint_left.mp (k78 G U D {q}) hD h]
     · simp [h]
   rw [hn']
   have hh:=abs_le.mp (herr q hq)
   have hs:2*(e+r)≤((W q).card:ℝ):=hblocks q hqD
   constructor
   · exact_mod_cast (show (0:ℝ)≤(A ∩ W q).card+(err q:ℝ) by linarith)
   · exact_mod_cast (show (A ∩ W q).card+(err q:ℝ)≤(W q).card by linarith)
 obtain ⟨T,ht,hd',hcost⟩:=k104 G w S I y id d W dis
   (fun i hi v hv => (k79 G U D {i} hv hy).2 (by simpa using (Finset.mem_erase.mp hi).1.symm))
   (fun i hi v hv => (k79 G U D {i} hv (Finset.mem_of_mem_erase hi)).1 (by simp))
   (fun i hi j _ hji v hv => (k79 G U D {j} hv (Finset.mem_of_mem_erase hi)).2
     (by simpa using hji.symm)) F L lip err (fun _ _ => rfl) slack
 have hTD (q:V) (hq:q∈D):q ∉ T:=fun h => noD q hq ((ht q
   (fun i _ => Finset.disjoint_left.mp (k78 G U D {i}) hq)).mp h)
 have hTR:Disjoint T R:=Finset.disjoint_left.mpr (fun v hv hr' =>
   Finset.mem_compl.mp (hA (j13.mp ((ht v (fun i hi h =>
     Finset.mem_compl.mp (hb i (Finset.mem_of_mem_erase hi) h) hr')).mp hv)).1) hr')
 refine ⟨insert y T,Finset.disjoint_insert_left.mpr ⟨Finset.disjoint_left.mp sep hy,hTR⟩,?_,?_⟩
 · have hh:(∑ i∈I,|(err i:ℝ)| *L)≤k*e*L:=by
     calc
       _≤ ∑ _i∈I,e*L:=j6 (fun i hi => j1 (herr i hi) hLp.le)
       _≤_:=by
         simp only [j23,j17]
         have hcard:(I.card:ℝ)≤k:=(j29.mpr (Finset.card_erase_le)).trans hk
         have he0:0≤e:=by
           have hr0:=(j48 _).trans hr
           have hk0:=(j4 (α:=ℝ) D.card).trans hk
           linarith [j48 (Fintype.card V:ℝ),j4 (α:=ℝ) B]
         nlinarith only [j1 hcard (j12 he0 hLp.le)]
   have h1:=lip T y (hTD y hy)
   have h2:=hcost.trans hh
   have h3 :|F S-F A|≤k*L:=shift0.trans (j1 hk hLp.le)
   change |F (insert y T)-fairCenter G w z|≤_
   linarith only [abs_sub_le (F (insert y T)) (F T) (fairCenter G w z),
     abs_sub_le (F T) (F S) (fairCenter G w z),abs_sub_le (F S) (F A) (fairCenter G w z),
     h1,h2,h3,hbase]
 · intro l hl
   obtain ⟨q,hq,rfl⟩:=hdall l hl
   have hqD:=Finset.mem_of_mem_erase hq
   refine ⟨y,Finset.mem_insert_self _ _,q,by simp [(Finset.mem_erase.mp hq).1,hTD q hqD],
     Finset.disjoint_left.mp sep hqD,fun v hv => ⟨nul y hy v hv,nul q hqD v hv⟩,?_⟩
   rw [Finset.erase_insert (hTD y hy),k86 G w z _ (hTD q hqD),
     k86 G w z _ (hTD y hy)]
   have hh:=hd' q hq
   dsimp only [id_eq] at hh
   omega
private theorem k115 {V:Type*} [Fintype V] (G:SimpleGraph V)
   (w:V→ℕ) (z m B:ℕ):0< k64 G w z m B↔
   ∃ U:Finset V,(m:ℤ)-k62 G w z U∈Finset.Icc (-(B:ℤ)) B∧
     ∀ d∈Finset.Icc (-(B:ℤ)) B,∃ T∈k63 U,
       k62 G w z T=k62 G w z U+d:=by
 classical
 unfold k64
 constructor
 · intro h
   obtain ⟨U,_,hU⟩:=Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _) |>.mp h
   split_ifs at hU with hm
   · refine ⟨U,hm,fun d hd => ?_⟩
     have hne:=Finset.prod_ne_zero_iff.mp hU.ne' d hd
     obtain ⟨T,ht⟩:=card_pos.mp (Nat.pos_of_ne_zero hne)
     exact ⟨T,(j2.mp ht).1,(j2.mp ht).2⟩
   · omega
 · rintro ⟨U,hu,h⟩
   apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
   refine ⟨U,j22 _,?_⟩
   rw [if_pos hu]
   apply Finset.prod_pos
   intro d hd
   obtain ⟨T,ht,he⟩:=h d hd
   exact card_pos.mpr ⟨T,j2.mpr ⟨ht,he⟩⟩
theorem k116 {V W:Type*} [Fintype V] [Fintype W]
   {G:SimpleGraph V} {H:SimpleGraph W} (f:G ↪g H) (w:W→ℕ) (z m B:ℕ)
   (h:0< k64 G (fun v => w (f v)) z m B):0< k64 H w z m B:=by
 classical
 have eqv (U:Finset V):k62 H w z (U.map f.toEmbedding) =
     k62 G (fun v => w (f v)) z U:=by
   unfold k62
   rw [edgesOn_map f,sum_map]
   rfl
 obtain ⟨U,hu,h⟩:=(k115 ..).mp h
 apply (k115 ..).mpr
 refine ⟨U.map f.toEmbedding,by rwa [eqv],?_⟩
 intro d hd
 obtain ⟨T,ht,he⟩:=h d hd
 refine ⟨T.map f.toEmbedding,?_,by simpa only [eqv] using he⟩
 obtain ⟨⟨y,q⟩,hp,rfl⟩:=Finset.mem_image.mp ht
 obtain ⟨hy,hq⟩:=j49.mp hp
 have hy' :f y∈U.map f.toEmbedding:=Finset.mem_map_of_mem f.toEmbedding hy
 have hq' :f q ∉ U.map f.toEmbedding:=by
   intro h
   obtain ⟨v,hv,e⟩:=j33.mp h
   exact Finset.mem_compl.mp hq (f.injective e ▸ hv)
 exact Finset.mem_image.mpr ⟨(f y,f q),j49.mpr ⟨hy',Finset.mem_compl.mpr hq'⟩,
   by simp [Finset.map_erase]⟩
end KSSS
namespace KSSS
open Filter SimpleGraph Classical
theorem k117 (short:k84):k65:=by
 classical
 intro C hC
 obtain ⟨B,hshort⟩:=short (2*C) (by positivity)
 refine ⟨B,?_⟩
 intro H A hH hA
 let K:=2*B+2
 let k:ℝ:=K
 obtain ⟨κ,hκ,pattern⟩:=k77 hC K
 let u:ℝ:=B+4*k+5
 let E:=(1+k*u+k+(k+2))*(H+2)
 have hk0:0≤k:=j4 _
 have hu0:0< u:=by dsimp [u]; positivity
 have hE:0< E:=by dsimp [E]; positivity
 obtain ⟨M,hM⟩:=hshort ((H+1)/κ) ((A+E)/κ^(3/2:ℝ)) (by positivity) (by positivity)
 have lim:Tendsto (fun n:ℕ => Real.sqrt n) atTop atTop:=
   Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
 have eventual :∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∀ (w:Fin n→ℕ) (z m:ℕ),(∀ v,(w v:ℝ)≤H*n)→
     |(m:ℝ)-fairCenter G w z|≤A*n→0< k64 G w z m B:=by
   filter_upwards [pattern H hH,eventually_ge_atTop (1:ℕ),
     lim.eventually_ge_atTop (max (max (1/κ) (M/κ)) (2*(u+(k+2))/κ))] with n pat hn hb
   intro G hG w z m hw hm
   let v:=Real.sqrt n
   have hn1:(1:ℝ)≤n:=by exact_mod_cast hn
   have hn0:(0:ℝ)< n:=by linarith
   have hv1:1≤v:=by simpa [v] using Real.sqrt_le_sqrt hn1
   have hv:0< v:=by linarith
   have hv2:v^2=(n:ℝ):=j70 hn0.le
   have hlarge:2*(u+(k+2))≤v*κ:=(j15 hκ).mp ((j69 _ _).trans hb)
   have hrec:1≤v*κ:=(j15 hκ).mp ((j67 _ _).trans ((j67 _ _).trans hb))
   have hM' :(M:ℝ)≤v*κ:=(j15 hκ).mp ((j69 _ _).trans ((j67 _ _).trans hb))
   obtain ⟨U,D,_,hc,hcells,hclose⟩:=pat G hG w hw
   let R:=switchCell G U D ∅
   let L:=(H+2)*(n:ℝ)
   have hLp:0< L:=by dsimp [L]; positivity
   have hs:Real.sqrt ((2*k+1)*n/4)≤(k+2)*v:=by
     apply (Real.sqrt_le_iff).mpr
     refine ⟨by positivity,?_⟩
     rw [← hv2,j50]
     nlinarith only [j12 (j8 v) (show 0≤(k+2)^2-(2*k+1)/4 by nlinarith [j8 k])]
   have he:(B:ℝ)+2*((k+2)*v+k)+v≤u*v:=by
     dsimp [u]
     nlinarith only [j12 (show 0≤(B:ℝ)+2*k by positivity) (j46.mpr hv1)]
   have hblock (q:Fin n) (hq:q∈D):2*(u*v+(k+2)*v)≤(switchCell G U D {q}).card:=by
     apply j41 _ (hcells {q} (Finset.singleton_subset_iff.mpr hq))
     rw [← hv2]
     nlinarith only [j1 hlarge hv.le]
   obtain ⟨P,hdis,hmean,hshift⟩:=k114 G w z B U D hc
     (by simpa using hw) L k ((k+2)*v) (u*v) (by simp [L]) hLp (by simp [hc,k])
     (by simpa using hs) (by simpa using hclose) (by simpa [v] using he) hblock
   change Disjoint P R at hdis
   have hR:κ*(n:ℝ)≤Fintype.card R:=by simpa [R] using hcells ∅ (Finset.empty_subset _)
   have hvn:v≤n:=by nlinarith only [hv2,j12 hv.le (j46.mpr hv1)]
   have hMR:M≤Fintype.card R:=by
     have hh:v*κ≤κ*n:=by simpa [j60] using j0 hvn hκ.le
     exact_mod_cast hM'.trans (hh.trans hR)
   have hsR:v≤Fintype.card R:=by
     apply j41 _ hR
     rw [← hv2]
     nlinarith only [j1 hrec hv.le]
   have hr:RamseyGraph (G.induce (R:Set (Fin n))) (2*C) (Fintype.card R):=by
     have hh:(n:ℝ)^(1:ℝ)≤(Fintype.card R:ℝ)^2:=by
       rw [rpow_one,← hv2]
       exact j14 hv.le hsR 2
     simpa using k10 (a:=(1:ℝ)) hC zero_lt_one
       (SimpleGraph.Embedding.induce (G:=G) (R:Set (Fin n))) hG hn0 hh
   apply k88 G w z m B P R hdis hM hMR hr _ _ hshift
   · intro q
     have hdeg:(degreeInto G P q:ℝ)≤n:=by
       exact_mod_cast (k14 G P q).trans (P.card_le_univ.trans_eq (j44 n))
     push_cast
     calc
       _≤(H+1)*n:=by linarith [hw q]
       _=((H+1)/κ)*(κ*n):=by field_simp
       _≤_:=j0 hR (by positivity)
   · rw [← k106]
     rw [abs_sub_comm] at hmean
     have err:=(abs_sub_le (m:ℝ) (fairCenter G w z) (k105 G w z R P)).trans
       (j63 hm hmean)
     have hscale:(n:ℝ)^(3/2:ℝ)=v*n:=by
       rw [show (3/2:ℝ)=1/2+1 by norm_num,j34 hn0, ← sqrt_eq_rpow,rpow_one]
     have h1:1+k*(u*v)+k+(k+2)*v≤(1+k*u+k+(k+2))*v:=by
       nlinarith only [j12 (show 0≤1+k by positivity) (j46.mpr hv1)]
     calc
       _≤A*n+(1+k*(u*v)+k+(k+2)*v)*L:=err
       _≤(A+E)*(n:ℝ)^(3/2:ℝ):=by
         rw [hscale]; dsimp [E,L]
         nlinarith only [j1 h1 hLp.le,
           j12 (j12 hA.le hn0.le) (j46.mpr hv1)]
       _=((A+E)/κ^(3/2:ℝ))*(κ*n)^(3/2:ℝ):=by
         rw [Real.mul_rpow hκ.le hn0.le]; field_simp
       _≤_:=j0 (rpow_le_rpow (by positivity) hR (by norm_num)) (by positivity)
 obtain ⟨N,hN⟩:=Filter.eventually_atTop.1 eventual
 refine ⟨N,?_⟩
 intro V _ G hn hG w z m hw hm
 let e:=Fintype.equivFin V
 let J:=G.map e.toEmbedding
 let f:J ≃g G:=(SimpleGraph.Iso.map e G).symm
 have hj:RamseyGraph J C (Fintype.card V):=
   ⟨lt_of_le_of_lt (by exact_mod_cast clique_mono f.toEmbedding) hG.1,
    lt_of_le_of_lt (by exact_mod_cast indep_mono f.toEmbedding) hG.2⟩
 apply k116 f.toEmbedding
 apply hN _ hn J hj _ _ _ (fun v => hw (f v))
 have hsum:(∑ v,w (f v))= ∑ v,w v:=f.toEquiv.sum_comp w
 simpa only [fairCenter,hsum,iso_edges f] using hm
theorem solution_of_short_interval (short:k84) :
   Conclusion:=
 k67 (k117 short)
end KSSS
namespace KSSS
open scoped ComplexConjugate
theorem k119 {V:Type*} [DecidableEq V] (S:Finset V) (x:V→ℝ) :
   (∑ T∈S.powerset,
     (∏ v∈T,Complex.exp ((x v:ℂ)*Complex.I)) *
     ∏ v∈S \ T,Complex.exp (-(x v:ℂ)*Complex.I)) =
     (2:ℂ)^S.card* ∏ v∈S,(Real.cos (x v):ℂ):=by
 rw [← prod_add, ← prod_const (b:=(2:ℂ)) (s:=S), ← prod_mul_distrib]
 apply prod_congr rfl
 intro v _
 rw [Complex.ofReal_cos,Complex.two_cos]
end KSSS
namespace KSSS
open MeasureTheory Set
private lemma k120 (x t:ℝ) (ht:0≤t) :
   -x^4+3*t^2*x^2 - 2*t^3*x≤
     if x∈Icc (-2*t) 0 then 9*t^4 else 0:=by
 rw [show -x^4+3*t^2*x^2 - 2*t^3*x=(-x*(x+2*t))*(x-t)^2 by ring]
 split_ifs with h
 · obtain ⟨hl,hu⟩:=h
   have h1 : -x*(x+2*t)≤t^2:=by nlinarith [j8 (x+t)]
   have h2:(x-t)^2≤9*t^2:=by
     nlinarith [j12 (show 0≤x+2*t by linarith) (show 0≤4*t-x by linarith)]
   calc
     _≤t^2*(9*t^2):=j25 h1 h2 (j8 _) (j8 _)
     _=_:=by ring
 · have h1 : -x*(x+2*t)≤0:=by
     by_cases hx:x≤0
     · have hl:x< -2*t:=lt_of_not_ge (fun hh => h ⟨hh,hx⟩)
       exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
     · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
   exact mul_nonpos_of_nonpos_of_nonneg h1 (j8 _)
theorem k121 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
   (X:Ω→ℝ) (hm:Measurable X) {σ B:ℝ} (hσ:0< σ) (hB:1≤B)
   (h1:Integrable X μ) (h2:Integrable (fun ω => (X ω)^2) μ)
   (h4:Integrable (fun ω => (X ω)^4) μ)
   (mean : ∫ ω,X ω ∂μ=0) (var : ∫ ω,(X ω)^2 ∂μ=σ^2)
   (fourth : ∫ ω,(X ω)^4 ∂μ≤B*σ^4) :
   1/(5*B)≤μ.real (X ⁻¹' Icc (-2*(Real.sqrt B*σ)) 0):=by
 classical
 let t:=Real.sqrt B*σ
 let E:=X ⁻¹' Icc (-2*t) 0
 have ht:0≤t:=j12 (j48 _) hσ.le
 have ht2:t^2=B*σ^2:=by rw [show t=_ from rfl,j50,j70 (by linarith:0≤B)]
 have hE:MeasurableSet E:=hm measurableSet_Icc
 let P (ω:Ω):= -(X ω)^4+(3*t^2)*(X ω)^2 - (2*t^3)*X ω
 have hP:Integrable P μ:=(h4.neg.add (h2.const_mul _)).sub (h1.const_mul _)
 have hh:=integral_mono hP ((integrable_const (9*t^4)).indicator hE)
   (show ∀ ω,P ω≤E.indicator (fun _ => 9*t^4) ω from fun ω => by
     simpa only [P,Set.indicator,E,Set.mem_preimage] using k120 (X ω) t ht)
 dsimp only [P] at hh
 rw [integral_sub (f:=fun x => -(X x)^4+(3*t^2)*(X x)^2)
   (g:=fun x => (2*t^3)*X x) (h4.neg.add (h2.const_mul _)) (h1.const_mul _),
   integral_add (f:=fun x => -(X x)^4) (g:=fun x => (3*t^2)*(X x)^2) h4.neg (h2.const_mul _),integral_neg,integral_const_mul,
   integral_const_mul,mean,var,integral_indicator hE,setIntegral_const,smul_eq_mul] at hh
 have ht4:t^4=B^2*σ^4:=by calc
   t^4=(t^2)^2:=by ring
   _=_:=by rw [ht2]; ring
 rw [ht2,ht4] at hh
 change 1/(5*B)≤μ.real E
 apply (j15 (by linarith:0< 5*B)).mpr
 have hp:0< B*σ^4:=j68 (by linarith) (pow_pos hσ _)
 apply le_of_mul_le_mul_left (a:=2*(B*σ^4)) _ (by positivity)
 nlinarith only [hh,fourth,j12 (measureReal_nonneg (μ:=μ) (s:=E))
   (j12 (j8 B) (j45 hσ.le 4))]
end KSSS
namespace KSSS
theorem k122 (r:ℕ) :
   ∃ ε:ℝ,0< ε∧∀ A:Fin r→ Fin r→ Bool,∀ B:Matrix (Fin r) (Fin r) ℝ,
     (∀ i j,|B i j - (if A i j then 1 else 0)|< ε)→
     (Matrix.det (fun i j => if A i j then (1:ℝ) else 0) ≠ 0)→ B.rank=r:=by
 classical
 let M (A:Fin r→ Fin r→ Bool):Fin r→ Fin r→ℝ:=fun i j => if A i j then 1 else 0
 have one (A:Fin r→ Fin r→ Bool) :∃ ε:ℝ,0< ε∧
     ∀ B:Fin r→ Fin r→ℝ,(∀ i j,|B i j-M A i j|< ε)→
     Matrix.det (M A) ≠ 0→ Matrix.det B ≠ 0:=by
   by_cases h:Matrix.det (M A)=0
   · exact ⟨1,one_pos,fun _ _ hn => (hn h).elim⟩
   have cont:Continuous (fun B:Fin r→ Fin r→ℝ => Matrix.det B):=
     continuous_id.matrix_det
   obtain ⟨ε,hε,hh⟩:=Metric.continuousAt_iff.mp (cont.continuousAt (x:=M A)) _
     (abs_pos.mpr h)
   refine ⟨ε,hε,?_⟩
   intro B hB _ hz
   have hd:dist B (M A)< ε:=(dist_pi_lt_iff hε).mpr (fun i =>
     (dist_pi_lt_iff hε).mpr (fun j => hB i j))
   have hv:=hh hd
   simp [dist_eq,hz] at hv
 have aux (S:Finset (Fin r→ Fin r→ Bool)) :
     ∃ ε:ℝ,0< ε∧∀ A∈S,∀ B:Fin r→ Fin r→ℝ,
       (∀ i j,|B i j-M A i j|< ε)→ Matrix.det (M A) ≠ 0→ Matrix.det B ≠ 0:=by
   induction S using Finset.induction_on with
   | empty => exact ⟨1,one_pos,by simp⟩
   | @insert A S _ ih =>
     obtain ⟨ε,hε,hh⟩:=ih
     obtain ⟨δ,hδ,hd⟩:=one A
     refine ⟨min ε δ,lt_min hε hδ,?_⟩
     intro A' hA B hb
     rcases j64.mp hA with rfl | hs
     · exact hd B (fun i j => (hb i j).trans_le (min_le_right _ _))
     · exact hh A' hs B (fun i j => (hb i j).trans_le (min_le_left _ _))
 obtain ⟨ε,hε,hh⟩:=aux Finset.univ
 refine ⟨ε,hε,?_⟩
 intro A B hb ha
 simpa using Matrix.rank_of_det_ne_zero (hh A (j22 _) B hb ha)
theorem k123 (r:ℕ) :∃ ε:ℝ,0< ε∧
   ∀ {V W:Type} [Fintype W] (B:Matrix V W ℝ),B.rank≤r→
   ∀ (rows:Fin (r+1)→ V) (cols:Fin (r+1)→ W) (A:Fin (r+1)→ Fin (r+1)→ Bool),
     (∀ i j,|B (rows i) (cols j) - (if A i j then 1 else 0)|< ε)→
     Matrix.det (fun i j => if A i j then (1:ℝ) else 0)=0:=by
 obtain ⟨ε,hε,hh⟩:=k122 (r+1)
 refine ⟨ε,hε,?_⟩
 intro V W _ B hr rows cols A hc
 by_contra ha
 have hfull:=hh A (B.submatrix rows cols) hc ha
 have hle:=(Matrix.rank_submatrix_le B rows cols).trans hr
 omega
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
theorem k124 (a b:ℝ) :
   ‖∫ x:ℝ,Complex.exp (((a*x+b*x^2:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1‖ =
     Real.exp (-a^2/(2+8*b^2)) / Real.sqrt (Real.sqrt (1+4*b^2)):=by
 let q:ℂ:=⟨-1/2,b⟩
 let c:ℂ:=⟨0,a⟩
 have hq:q.re< 0:=by norm_num [q]
 have hi:(∫ x:ℝ,Complex.exp (((a*x+b*x^2:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) =
     ((Real.sqrt (2*Real.pi))⁻¹:ℝ) *
     ((Real.pi / -q:ℂ) ^ (1/2:ℂ)*Complex.exp (0 - c^2 / (4*q))):=by
   rw [← integral_cexp_quadratic hq c 0, ← integral_const_mul,
     integral_gaussianReal_eq_integral_smul one_ne_zero]
   apply integral_congr_ae
   filter_upwards with x
   simp only [real_smul,gaussianPDFReal,NNReal.coe_one,j43,sub_zero,
     ofReal_mul,Complex.ofReal_exp,j24, ← j54]
   congr 2
   have hq' :q= -(1/2:ℂ)+(b:ℂ)*Complex.I:=by apply Complex.ext <;> norm_num [q]
   have hc' :c=(a:ℂ)*Complex.I:=by apply Complex.ext <;> simp [c]
   rw [hq',hc']
   push_cast
   ring
 have hs : ‖q‖^2=1/4+b^2:=by
   rw [sq_norm,normSq_apply]
   dsimp [q]
   ring
 have hnorm:0< ‖q‖:=by nlinarith [j38 q,j8 b]
 have hre:(0 - c^2 / (4*q)).re= -a^2/(2+8*b^2):=by
   rw [zero_sub,Complex.neg_re,Complex.div_re]
   simp [c,q,pow_two,normSq_apply,mul_re,mul_im]
   field_simp
   ring
 rw [hi,norm_mul,norm_mul,Complex.norm_exp,hre]
 rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,
   ← sqrt_eq_rpow,norm_div,norm_neg]
 simp only [norm_real,norm_eq_abs,j32 pi_pos,abs_inv,
   j19 (j48 _)]
 have hroot:Real.sqrt (1+4*b^2)=2*‖q‖:=by
   apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
   nlinarith
 rw [hroot,Real.sqrt_div pi_pos.le,Real.sqrt_mul (by norm_num:(0:ℝ)≤2),
   Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
 have hp:=sqrt_pos.mpr pi_pos
 field_simp
end KSSS
namespace KSSS
theorem k125 {ι:Type*} [Fintype ι] [DecidableEq ι] (x:ι→ℝ) (hx :∀ i,0≤x i)
   (r:ℕ) {b:ℝ} (hb:0≤b)
   (ht :∀ S:Finset ι,S.card≤r→(r:ℝ)*b≤ ∑ i∈Sᶜ,x i) :
   (1+b)^r≤ ∏ i,(1+x i):=by
 classical
 rcases eq_or_lt_of_le hb with rfl | hb
 · simpa using Finset.one_le_prod (s:=Finset.univ) (f:=fun i => 1+x i)
     (fun i _ => by linarith [hx i])
 let u (i:ι):=min 1 (x i / b)
 have hu i:0≤u i:=le_min zero_le_one (j65 (hx i) hb.le)
 let S:=Finset.univ.filter (fun i => b≤x i)
 have hc:(r:ℝ)≤ ∑ i,u i:=by
   by_cases h:r≤S.card
   · have he : ∑ i∈S,u i=(S.card:ℝ):=by
       calc
         _= ∑ _i∈S,(1:ℝ):=j7 rfl (fun i hi =>
           min_eq_left ((one_le_div hb).mpr (j2.mp hi).2))
         _=_:=by simp
     exact (j29.mpr h).trans (he ▸ sum_le_univ_sum_of_nonneg hu)
   · have he : ∑ i∈Sᶜ,u i=(∑ i∈Sᶜ,x i) / b:=by
       rw [j62]
       apply j7 rfl
       intro i hi
       apply min_eq_right
       apply (div_le_one hb).mpr
       exact le_of_not_ge (fun h => Finset.mem_compl.mp hi (j2.mpr ⟨by simp,h⟩))
     exact ((j42 hb).mpr (ht S (by omega))).trans
       (he ▸ sum_le_univ_sum_of_nonneg hu)
 calc
   (1+b)^r=(1+b)^(r:ℝ):=(j35 _ _).symm
   _≤(1+b)^(∑ i,u i):=j10 (by linarith) hc
   _=_:=Real.rpow_sum_of_pos (by linarith:0< 1+b) u Finset.univ
   _≤_:=by
     apply prod_le_prod (fun i _ => j27 (by linarith) _)
     intro i _
     exact (rpow_one_add_le_one_add_mul_self (by linarith : -1≤b) (hu i)
       (min_le_left _ _)).trans (by
         have:=(j42 hb).mp (min_le_right 1 (x i / b))
         dsimp [u]
         linarith)
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
theorem k126 {ι:Type*} [Fintype ι] [DecidableEq ι] (a b:ι→ℝ)
   {r:ℕ} (hr:0< r) {s:ℝ} (hs:0≤ s)
   (tail :∀ S:Finset ι,S.card≤r→ s≤ ∑ i∈Sᶜ,(b i)^2) (t:ℝ) :
   ‖∫ x:ι→ℝ,Complex.exp (((t* ∑ i,(a i*x i+b i*(x i)^2):ℝ):ℂ)*Complex.I)
       ∂Measure.pi (fun _ => gaussianReal 0 1)‖≤
     (1+4*t^2*s/r)^(-(r:ℝ)/4):=by
 classical
 let k (i:ι) (y:ℝ):=Complex.exp (((t*a i*y+t*b i*y^2:ℝ):ℂ)*Complex.I)
 have hi (x:ι→ℝ):Complex.exp (((t* ∑ i,(a i*x i+b i*(x i)^2):ℝ):ℂ)*Complex.I)
     = ∏ i,k i (x i):=by
   unfold k
   rw [← Complex.exp_sum, ← j20, ← ofReal_sum,j3]
   congr 3
   apply j7 rfl
   intro i _
   ring
 simp_rw [hi]
 rw [integral_fintype_prod_eq_prod,norm_prod]
 let y (i:ι):=4*t^2*(b i)^2
 have hy (i:ι):0≤y i:=by dsimp [y]; positivity
 have hfac (i:ι) : ‖∫ z,k i z ∂gaussianReal 0 1‖≤(1+y i)^(-(1/4):ℝ):=by
   dsimp only [k]
   rw [k124 (t*a i) (t*b i)]
   have e:1+4*(t*b i)^2=1+y i:=by dsimp [y]; ring
   rw [e,sqrt_eq_rpow,sqrt_eq_rpow, ← j59 (by linarith [hy i])]
   rw [show (1/2:ℝ)*(1/2)=1/4 by norm_num,rpow_neg (by linarith [hy i])]
   apply (j15 (j21 (by linarith [hy i]) _)).mpr
   rw [inv_mul_cancel₀ (by positivity)]
   exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (j8 _))
     (by positivity))
 have hprod:=k125 y hy r (b:=4*t^2*s/r) (by positivity) (by
   intro S hS
   have hr' :(r:ℝ) ≠ 0:=by exact_mod_cast hr.ne'
   rw [show (r:ℝ)*(4*t^2*s/r)=4*t^2*s by field_simp]
   simpa only [y,j3] using
     j0 (tail S hS) (show 0≤4*t^2 by positivity))
 calc
   _≤ ∏ i,(1+y i)^(-(1/4):ℝ):=prod_le_prod (fun _ _ => j38 _) (fun i _ => hfac i)
   _=_:=Real.finsetProd_rpow _ _ (fun i _ => by linarith [hy i]) _
   _≤((1+4*t^2*s/r)^r)^(-(1/4):ℝ):=Real.rpow_le_rpow_of_nonpos
     (by positivity) hprod (by norm_num)
   _=_:=by
     rw [← j35, ← j59 (by positivity)]
     congr 1
     ring
end KSSS
namespace KSSS
open Matrix Unitary
theorem k127 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (F:Matrix ι ι ℝ) (hF:F.IsHermitian) {r:ℕ} {s:ℝ}
   (hr :∀ B:Matrix ι ι ℝ,B.rank≤r→ s≤ ∑ i, ∑ j,(F i j - B i j)^2)
   (S:Finset ι) (hS:S.card≤r):s≤ ∑ i∈Sᶜ,(hF.eigenvalues i)^2:=by
 classical
 let d:=hF.eigenvalues
 let k i:=if i∈S then d i else 0
 let U:=conjStarAlgAut ℝ _ hF.eigenvectorUnitary
 let B:=U (diagonal k)
 have hdiag:F=U (diagonal d):=hF.spectral_theorem
 have hk:(diagonal k).rank≤r:=by
   rw [rank_diagonal,Fintype.card_subtype]
   exact (j40 (show Finset.univ.filter (fun i => k i ≠ 0) ⊆ S from
     fun i hi => by by_contra h; exact (j2.mp hi).2 (if_neg h))).trans hS
 have hB:B.rank≤r:=by
   dsimp only [B,U,conjStarAlgAut_apply]
   exact ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans hk
 let D:=diagonal (d - k)
 have hdif:F-B=U D:=by rw [hdiag]; exact (map_sub U _ _).symm.trans (by rw [diagonal_sub]; rfl)
 have htrace (A:Matrix ι ι ℝ) :
     (star A*A).trace= ∑ i, ∑ j,(A i j)^2:=by
   rw [j31]
   simp [trace,Matrix.mul_apply,sq,Matrix.star_eq_conjTranspose]
 have hUt (A:Matrix ι ι ℝ):(U A).trace=A.trace:=by
   dsimp only [U,conjStarAlgAut_apply]
   rw [trace_mul_cycle,coe_star_mul_self,j56]
 have ht:(star D*D).trace= ∑ i∈Sᶜ,(d i)^2:=by
   have hstar:star D=D:=isHermitian_diagonal (d-k)
   rw [hstar]
   simp only [D,diagonal_mul_diagonal,trace_diagonal,Pi.sub_apply]
   rw [← Finset.sum_add_sum_compl S (fun i => (d i-k i)*(d i-k i))]
   simp only [k,j7 rfl (fun i (hi:i∈S) =>
     show (d i-(if i∈S then d i else 0))*(d i-(if i∈S then d i else 0))=0 by simp [hi]),
     Finset.sum_const_zero,zero_add]
   exact j7 rfl (fun i hi => by simp [Finset.mem_compl.mp hi,sq])
 calc
   s≤ ∑ i, ∑ j,(F i j - B i j)^2:=hr B hB
   _=(star (F-B)*(F-B)).trace:=(htrace _).symm
   _=(U (star D*D)).trace:=by rw [hdif,map_mul,map_star]
   _=_:=(hUt _).trans ht
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace
end KSSS
namespace KSSS
private lemma k128 {x:ℝ} (hx :|x|≤1) :
   |Real.exp (x^2/4)*Real.cos x|≤1∧
   |Real.exp (x^2/4)*Real.cos x - Real.exp (-(x^2/4))|≤x^4:=by
 have hx2:x^2≤1:=by nlinarith [sq_abs x,mul_self_le_mul_self (j16 x) hx]
 have hx4:x^4≤x^2:=by nlinarith [j12 (j8 x) (j46.mpr hx2)]
 have hc:=Real.cos_bound hx
 rw [pow_abs,j19 (by positivity:0≤x^4)] at hc
 have hc0:0≤Real.cos x:=by linarith [Real.one_sub_sq_div_two_le_cos (x:=x)]
 have he:=Real.norm_exp_sub_one_sub_id_le (x:= -(x^2/2)) (by
   rw [norm_eq_abs,abs_neg,j19 (by positivity)]
   linarith)
 rw [norm_eq_abs,norm_eq_abs,abs_neg,j19 (by positivity:0≤x^2/2)] at he
 have herr :|Real.cos x - Real.exp (-(x^2/2))|≤x^4/2:=by
   obtain ⟨h1,h2⟩:=abs_le.mp hc
   obtain ⟨h3,h4⟩:=abs_le.mp he
   apply abs_le.mpr
   constructor <;> nlinarith [j8 (x^2)]
 have epos:=exp_pos (x^2/4)
 constructor
 · rw [j19 (j12 epos.le hc0)]
   have hcos:Real.cos x≤Real.exp (-(x^2/4)):=by
     nlinarith [(abs_le.mp hc).2,add_one_le_exp (-(x^2/4))]
   simpa [← exp_add] using j0 hcos epos.le
 · rw [show Real.exp (-(x^2/4))=Real.exp (x^2/4)*Real.exp (-(x^2/2)) by
         rw [← exp_add]; congr 1; ring, ← mul_sub,j57,j32 epos]
   have he2:Real.exp (x^2/4)≤2:=by
     calc
       _≤Real.exp (1/2):=exp_le_exp.mpr (by linarith)
       _≤2:=by
         have ht:=Real.exp_one_lt_d9
         have hsq:Real.exp (1/2)^2=Real.exp 1:=by
           rw [sq,← exp_add]; norm_num
         nlinarith [exp_pos (1/2)]
   nlinarith [j25 he2 herr (j16 _) (by norm_num:(0:ℝ)≤2)]
private lemma k129 {ι:Type*} (S:Finset ι) (f g:ι→ℝ)
   (hf :∀ i∈S,|f i|≤1) (hg :∀ i∈S,|g i|≤1) :
   |(∏ i∈S,f i) - ∏ i∈S,g i|≤ ∑ i∈S,|f i-g i|:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   have hgS :|∏ j∈S,g j|≤1:=by
     rw [Finset.abs_prod]
     exact Finset.prod_le_one (fun _ _ => j16 _) (fun j hj => hg _ (Finset.mem_insert_of_mem hj))
   have hrec:=ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj))
     (fun j hj => hg _ (Finset.mem_insert_of_mem hj))
   rw [prod_insert hi,prod_insert hi,sum_insert hi]
   rw [show f i*(∏ j∈S,f j) - g i* ∏ j∈S,g j =
     (f i-g i)*(∏ j∈S,g j)+f i*((∏ j∈S,f j) - ∏ j∈S,g j) by ring]
   apply (abs_add_le ..).trans
   simp only [j57]
   exact j63 (mul_le_of_le_one_right (j16 _) hgS)
     ((mul_le_of_le_one_left (j16 _) (hf i (Finset.mem_insert_self ..))).trans hrec)
theorem k130 {ι:Type*} (S:Finset ι) (x:ι→ℝ) {δ:ℝ}
   (hδ:0≤δ) (hx :∀ i∈S,|x i|≤δ) :
   |(∏ i∈S,Real.cos (x i)) - Real.exp (-(∑ i∈S,(x i)^2)/2)|≤4*δ:=by
 let v:= ∑ i∈S,(x i)^2
 have hv:0≤v:=j52 (fun _ _ => j8 _)
 change |(∏ i∈S,Real.cos (x i)) - Real.exp (-v/2)|≤_
 by_cases hd:1≤δ
 · have h1 :|∏ i∈S,Real.cos (x i)|≤1:=by
     rw [Finset.abs_prod]
     exact Finset.prod_le_one (fun _ _ => j16 _) (fun i _ => Real.abs_cos_le_one _)
   have h2:Real.exp (-v/2)≤1:=exp_le_one_iff.mpr (by linarith)
   linarith [abs_sub (∏ i∈S,Real.cos (x i)) (Real.exp (-v/2)),abs_exp (-v/2)]
 have hpoint i (hi:i∈S):=k128 ((hx i hi).trans (le_of_not_ge hd))
 have hφ:=k129 S (fun i => Real.exp ((x i)^2/4)*Real.cos (x i))
   (fun i => Real.exp (-((x i)^2/4))) (fun i hi => (hpoint i hi).1)
   (fun i _ => by rw [abs_exp]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
 rw [prod_mul_distrib, ← exp_sum, ← exp_sum, ← j62,
   Finset.sum_neg_distrib, ← j62] at hφ
 change |Real.exp (v/4)*(∏ i∈S,Real.cos (x i)) - Real.exp (-(v/4))|≤_ at hφ
 rw [show Real.exp (-(v/4))=Real.exp (v/4)*Real.exp (-v/2) by
   rw [← exp_add]; congr 1; ring, ← mul_sub,j57,abs_exp] at hφ
 have herr:Real.exp (v/4)*|(∏ i∈S,Real.cos (x i))-Real.exp (-v/2)|≤δ^2*v:=by
   apply hφ.trans
   rw [show δ^2*v= ∑ i∈S,δ^2*(x i)^2 by simp [v,j3]]
   apply j6
   intro i hi
   apply (hpoint i hi).2.trans
   have h2:=mul_self_le_mul_self (j16 _) (hx i hi)
   rw [← sq,sq_abs] at h2
   nlinarith [j1 h2 (j8 (x i))]
 have hv' :v≤4*Real.exp (v/4):=by linarith [add_one_le_exp (v/4)]
 have hd2:δ^2≤δ:=by nlinarith [j12 hδ (j46.mpr (le_of_not_ge hd))]
 apply le_of_mul_le_mul_left (a:=Real.exp (v/4)) _ (exp_pos _)
 nlinarith [j25 hd2 hv' hv hδ]
def lcdScales {ι:Type*} (S:Finset ι) (v:ι→ℝ) (L:ℝ):Set ℝ:=
 {t | 0< t∧ ∑ i∈S,(t*v i - round (t*v i))^2< L^2*max 0 (Real.log (t/L))}
noncomputable def k132 {ι:Type*} (S:Finset ι) (v:ι→ℝ) (L:ℝ):ℝ:=
 sInf (lcdScales S v L)
theorem k133 {ι:Type*} (S:Finset ι) (v:ι→ℝ) {L:ℝ} (hL:1≤L) :
   (lcdScales S v L).Nonempty:=by
 let t:=L*Real.exp (S.card+1)
 have hL' :0< L:=by linarith
 refine ⟨t,j68 hL' (exp_pos _), ?_⟩
 have ht:t/L=Real.exp (S.card+1):=by dsimp [t]; field_simp
 rw [ht,Real.log_exp,max_eq_right (by positivity)]
 calc
   _≤ ∑ _i∈S,(1/4:ℝ):=j6 (fun i _ => by
     have h:=abs_sub_round (t*v i)
     nlinarith [sq_abs (t*v i-round (t*v i)),mul_self_le_mul_self (j16 _) h])
   _< _:=by
     simp only [j23,j17]
     have hh:1≤L^2:=by nlinarith [j8 (L-1)]
     nlinarith [j1 hh (show 0≤(S.card:ℝ)+1 by positivity),
       j4 (α:=ℝ) S.card]
theorem k134 {ι:Type*} (S:Finset ι) (v:ι→ℝ) {L A:ℝ}
   (hL:1≤L) (hA:0< A) (hv :∀ i∈S,|v i|≤A) (hunit : ∑ i∈S,(v i)^2=1) :
   1/(2*A)≤k132 S v L:=by
 apply le_csInf (k133 S v hL)
 intro t ht
 obtain ⟨ht,herr⟩:=ht
 by_contra! h
 have hsmall:t*A< 1/2:=by
   have:=(lt_div_iff₀ (j68 two_pos hA)).mp h
   linarith
 have he : ∑ i∈S,(t*v i - round (t*v i))^2=t^2:=by
   calc
     _= ∑ i∈S,t^2*(v i)^2:=j7 rfl (fun i hi => by
       have hvi :|t*v i|< 1/2:=by
         rw [j57,j32 ht]
         exact (j0 (hv i hi) ht.le).trans_lt hsmall
       rw [round_eq_zero_iff.mpr ⟨(abs_lt.mp hvi).1.le,(abs_lt.mp hvi).2⟩]
       simp [j50])
     _=_:=by rw [← j3,hunit,j43]
 rw [he] at herr
 have hL' :0< L:=by linarith
 have hq:0< t/L:=j75 ht hL'
 have hlog:max 0 (Real.log (t/L))≤(t/L)^2:=by
   apply max_le (j8 _)
   nlinarith [Real.log_le_sub_one_of_pos hq,j8 (t/L-1)]
 have hh:=j0 hlog (j8 L)
 rw [div_pow,mul_div_cancel₀ _ (pow_ne_zero 2 hL'.ne')] at hh
 linarith
noncomputable def k135 {ι:Type*} (S:Finset ι) (d:ι→ℝ) (k:ℕ) (L:ℝ):ℝ:=
 sSup ((fun I:Finset ι => k132 I (fun i => d i / Real.sqrt (∑ j∈I,(d j)^2)) L) ''
   (S.powersetCard k:Set (Finset ι)))
theorem k136 {ι:Type*} (S I:Finset ι)
   (d:ι→ℝ) {k:ℕ} {L T:ℝ} (hL:1≤L) (hI:I∈S.powersetCard k)
   (hT:k135 S d k L< T) :
   ∃ t∈lcdScales I (fun i => d i / Real.sqrt (∑ j∈I,(d j)^2)) L,t< T:=by
 let f (J:Finset ι):=k132 J (fun i => d i / Real.sqrt (∑ j∈J,(d j)^2)) L
 have hle:f I≤k135 S d k L:=
   le_csSup (((S.powersetCard k).finite_toSet.image f).bddAbove) ⟨I,hI,rfl⟩
 by_contra! hn
 exact (not_le_of_gt (hle.trans_lt hT)) (le_csInf (k133 I _ hL) hn)
theorem k137 {ι:Type*} (S:Finset ι) (v:ι→ℝ)
   (w:ι→ℕ) {α δ:ℝ} (hα:0< α) (hδ:0< δ) {K k:ℕ} (hK:0< K)
   (hsize:(K*k:ℕ)+(∑ i∈S,(α*v i - w i)^2)/δ^2 +
       (∑ i∈S,(w i:ℝ)^2)/(K:ℝ)^2≤S.card) :
   ∃ I ⊆ S,I.card=k∧∃ κ:ℝ,0≤κ∧∀ i∈I,|v i-κ|≤δ/α:=by
 classical
 let G:=S.filter (fun i => |α*v i-w i|≤δ∧w i< K)
 have hbad:((S \ G).card:ℝ)≤(∑ i∈S,(α*v i-w i)^2)/δ^2 +
     (∑ i∈S,(w i:ℝ)^2)/(K:ℝ)^2:=by
   let f i:=(α*v i-w i)^2/δ^2+(w i:ℝ)^2/(K:ℝ)^2
   have hp i:0≤f i:=by dsimp [f]; positivity
   calc
     _= ∑ _i∈S \ G,(1:ℝ):=by simp
     _≤ ∑ i∈S \ G,f i:=by
       apply j6
       intro i hi
       obtain ⟨hi,hn⟩:=j13.mp hi
       dsimp only [f]
       by_cases h :|α*v i-w i|≤δ
       · have hz:K≤w i:=le_of_not_gt (fun l => hn (j2.mpr ⟨hi,h,l⟩))
         have hz' :(K:ℝ)^2≤(w i:ℝ)^2:=by exact_mod_cast Nat.pow_le_pow_left hz 2
         linarith [(one_le_div (pow_pos (j66.mpr hK) 2)).mpr hz',
           j65 (j8 (α*v i-w i)) (j8 δ)]
       · have hz:=mul_self_le_mul_self hδ.le (le_of_not_ge h)
         rw [← sq,← sq,sq_abs] at hz
         linarith [(one_le_div (pow_pos hδ 2)).mpr hz,
           j65 (j8 (w i:ℝ)) (j8 (K:ℝ))]
     _≤ ∑ i∈S,f i:=sum_le_sum_of_subset_of_nonneg j26 (fun i _ _ => hp i)
     _=_:=by simp only [f,j11,j62]
 have hGS:G ⊆ S:=j18 _ _
 have hcount:K*k≤G.card:=by
   have hc:((S \ G).card:ℝ)+G.card=S.card:=by
     exact_mod_cast Finset.card_sdiff_add_card_eq_card hGS
   exact_mod_cast (show ((K*k:ℕ):ℝ)≤G.card by linarith)
 obtain ⟨j,_,hj⟩:=Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
   (s:=G) (t:=Finset.range K) (f:=w)
   (fun i hi => j61.mpr (j2.mp hi).2.2)
   (Finset.nonempty_range_iff.mpr hK.ne') (by simpa using hcount)
 obtain ⟨I,hI,hIc⟩:=Finset.exists_subset_card_eq hj
 refine ⟨I,hI.trans ((j18 _ _).trans hGS),hIc,(j:ℝ)/α,by positivity,?_⟩
 intro i hi
 obtain ⟨hi',hij⟩:=j2.mp (hI hi)
 have herr:=(j2.mp hi').2.1
 rw [hij] at herr
 rw [show v i - (j:ℝ)/α=(α*v i - j)/α by field_simp,abs_div,j32 hα]
 exact div_le_div_of_nonneg_right herr hα.le
theorem k138 {ι:Type*} [DecidableEq ι] (S:Finset ι) {k m:ℕ} (hk:0< k)
   (P:Finset ι→ Prop)
   (extract :∀ T ⊆ S,T.card=m→∃ I ⊆ T,I.card=k∧P I) :
   ∃ (R:Finset ι) (B:Finset (Finset ι)),R.card< m∧
     (∀ I∈B,I.card=k∧P I∧Disjoint I R)∧
     (B:Set (Finset ι)).PairwiseDisjoint id∧R ∪ B.biUnion id=S:=by
 classical
 induction S using Finset.strongInductionOn
 case _ S ih =>
   by_cases h:S.card< m
   · exact ⟨S,∅,h,by simp,by simp,by simp⟩
   obtain ⟨T,hT,hTm⟩:=Finset.exists_subset_card_eq (le_of_not_gt h)
   obtain ⟨I,hIT,hIk,hP⟩:=extract T hT hTm
   have hIS:=hIT.trans hT
   have hIn:I.Nonempty:=card_pos.mp (hIk ▸ hk)
   have hlt:S \ I ⊂ S:=Finset.sdiff_ssubset hIS hIn
   obtain ⟨R,B,hR,hB,hd,hU⟩:=ih _ hlt (fun T hT => extract T (hT.trans j26))
   have hRS:R ⊆ S \ I:=hU ▸ Finset.subset_union_left
   have hJ (J) (hj:J∈B):J ⊆ S \ I:=by
     rw [← hU]
     exact (Finset.subset_biUnion_of_mem id hj).trans Finset.subset_union_right
   have hdis (J) (hj:J∈B):Disjoint I J:=
     Finset.disjoint_left.mpr (fun _ hi hj' => (j13.mp (hJ J hj hj')).2 hi)
   refine ⟨R,insert I B,hR,?_,?_,?_⟩
   · intro J hj
     rcases j64.mp hj with rfl | h
     · exact ⟨hIk,hP,Finset.disjoint_left.mpr (fun _ hi hr => (j13.mp (hRS hr)).2 hi)⟩
     · exact hB J h
   · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]
     exact ⟨hd,fun J hj _ => hdis J hj⟩
   · rw [Finset.biUnion_insert,id_eq,Finset.union_left_comm,hU,Finset.union_sdiff_of_subset hIS]
theorem k139 {ι:Type*} [DecidableEq ι] (S:Finset ι) (d:ι→ℝ)
   {L A T δ:ℝ} (hL:1≤L) (hA:0< A) (hδ:0< δ)
   (hd :∀ i∈S,0≤d i∧d i≤A) {m k K:ℕ} (hk:0< k) (hK:0< K)
   (hpos :∀ I∈S.powersetCard m,0< ∑ i∈I,(d i)^2)
   (hLCD:k135 S d m L< T)
   (hsize:(K*k:ℕ)+L^2*max 0 (Real.log (T/L))/δ^2+4*T^2/(K:ℝ)^2≤ m) :
   ∃ (R:Finset ι) (B:Finset (Finset ι)),R.card< m∧
     (∀ I∈B,I.card=k∧(∃ κ:ℝ,0≤κ∧∀ i∈I,|d i-κ|≤2*A*δ)∧Disjoint I R)∧
     (B:Set (Finset ι)).PairwiseDisjoint id∧R ∪ B.biUnion id=S:=by
 classical
 apply k138 S hk
 intro I hIS hm
 have hI:=j5.mpr ⟨hIS,hm⟩
 let D:=Real.sqrt (∑ i∈I,(d i)^2)
 have hD:0< D:=sqrt_pos.mpr (hpos I hI)
 have hD2:D^2= ∑ i∈I,(d i)^2:=j70 (hpos I hI).le
 let v i:=d i / D
 have hu : ∑ i∈I,(v i)^2=1:=by
   simp only [v,div_pow, ← j62, ← hD2,div_self (pow_ne_zero 2 hD.ne')]
 obtain ⟨t,ht,htT⟩:=k136 S I d hL hI hLCD
 change t∈lcdScales I v L at ht
 have ht₀:=ht.1
 let α:=t/D
 have hα:0< α:=j75 ht₀ hD
 let w i:=(round (α*d i)).toNat
 have hw (i) (hi:i∈I):(w i:ℝ)=round (α*d i):=by
   have hz:0≤round (α*d i):=by
     rw [round_eq]
     exact Int.floor_nonneg.mpr (by linarith [j12 hα.le (hd i (hIS hi)).1])
   exact_mod_cast Int.toNat_of_nonneg hz
 have heq i:t*v i=α*d i:=by dsimp [v,α]; ring
 have he : ∑ i∈I,(α*d i-w i)^2≤L^2*max 0 (Real.log (T/L)):=by
   calc
     _= ∑ i∈I,(t*v i-round (t*v i))^2:=j7 rfl (fun i hi => by rw [heq,hw i hi])
     _≤_:=ht.2.le.trans (by
       gcongr)
 have hW : ∑ i∈I,(w i:ℝ)^2≤4*T^2:=by
   calc
     _≤ ∑ i∈I,4*t^2*(v i)^2:=by
       apply j6
       intro i hi
       have hz:=round_le (α*d i) 0
       rw [Int.cast_zero,sub_zero,j19 (j12 hα.le (hd i (hIS hi)).1),
         ← hw i hi] at hz
       have hh:(w i:ℝ)≤2*(t*v i):=by rw [heq]; linarith [(abs_le.mp hz).1]
       nlinarith [mul_self_le_mul_self (j4 (w i)) hh]
     _=4*t^2:=by rw [← j3,hu,j43]
     _≤_:=by gcongr
 obtain ⟨J,hJI,hJ,κ,hκ,happ⟩:=k137 I d w hα hδ (k:=k) hK (by
   apply j41 _ (hm ▸ hsize)
   gcongr)
 refine ⟨J,hJI,hJ,κ,hκ,fun i hi => (happ i hi).trans ?_⟩
 have hinit:=k134 I v hL (j75 hA hD) (fun i hi => by
   rw [show v i=d i/D from rfl,abs_div,j32 hD,j19 (hd i (hIS hi)).1]
   exact div_le_div_of_nonneg_right (hd i (hIS hi)).2 hD.le) hu
 have hlow:=hinit.trans (csInf_le (show BddBelow (lcdScales I v L) from
   ⟨0,fun _ hx => hx.1.le⟩) ht)
 have htmin:D≤2*A*t:=by
   rw [show 1/(2*(A/D))=D/(2*A) by field_simp] at hlow
   linarith [(j15 (j68 two_pos hA)).mp hlow]
 apply (j15 hα).mpr
 dsimp only [α]
 rw [← mul_div_assoc]
 apply (j42 hD).mpr
 nlinarith [j0 htmin hδ.le]
end KSSS
namespace KSSS
open Filter
private lemma k140 {a b:ℝ} (hab:a< b) (C:ℝ) :
   ∀ᶠ n:ℕ in atTop,C*(n:ℝ)^a≤(n:ℝ)^b:=by
 have ht:Tendsto (fun n:ℕ => (n:ℝ)^(b-a)) atTop atTop:=
   (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
 filter_upwards [ht.eventually_ge_atTop C,eventually_ge_atTop 1] with n hn hn1
 have hp:0< (n:ℝ):=by exact_mod_cast (show 0< n by omega)
 calc
   _≤(n:ℝ)^(b-a)*(n:ℝ)^a:=j1 hn (j27 hp.le _)
   _=_:=by rw [← j34 hp]; ring_nf
theorem k141 {γ H L:ℝ} (hγ:0< γ) (hγ' :γ< 1/4)
   (hH:0< H) (hL:1≤L) :
   ∀ᶠ n:ℕ in atTop,∀ {ι:Type} [DecidableEq ι] (S:Finset ι) (d:ι→ℝ),
     (∀ i∈S,0≤d i∧d i≤H*n)→
     (∀ I∈S.powersetCard ⌈(n:ℝ)^(1-γ)⌉₊,0< ∑ i∈I,(d i)^2)→
     k135 S d ⌈(n:ℝ)^(1-γ)⌉₊ L≤Real.sqrt n→
     ∃ (R:Finset ι) (B:Finset (Finset ι)),(R.card:ℝ)≤(n:ℝ)^(1-γ)∧
       (∀ I∈B,I.card= ⌈(n:ℝ)^(1-2*γ)⌉₊∧
         (∃ κ:ℝ,0≤κ∧∀ i∈I,|d i-κ|≤(n:ℝ)^(1/2+4*γ))∧Disjoint I R)∧
       (B:Set (Finset ι)).PairwiseDisjoint id∧R ∪ B.biUnion id=S:=by
 have e₁:=k140 (a:=1-5*γ/4) (b:=1-γ) (by linarith) 12
 have e₂:=k140 (a:=1-3*γ) (b:=1-γ) (by linarith) (3*(L^2/γ))
 have e₃:=k140 (a:=1-3*γ/2) (b:=1-γ) (by linarith) 48
 have e₄:=k140 (a:=1/2+2*γ) (b:=1/2+4*γ) (by linarith) (2*H)
 filter_upwards [e₁,e₂,e₃,e₄,eventually_ge_atTop 4] with n h₁ h₂ h₃ h₄ hn
 intro ι _ S d hd hp hlcd
 let N:ℝ:=n
 have hN:4≤N:=by dsimp [N]; exact_mod_cast hn
 have hN' :0< N:=by linarith
 have hN1:1≤N:=by linarith
 let K:= ⌈N^(3*γ/4)⌉₊
 let k:= ⌈N^(1-2*γ)⌉₊
 let δ:=N^(-(1/2)+2*γ)
 have hceil (u:ℝ) (hu:0≤u):(⌈N^u⌉₊ :ℝ)≤2*N^u:=by
   have hc:=Nat.ceil_lt_add_one (j27 hN'.le u)
   linarith [one_le_rpow hN1 hu]
 have hK:0< K:=Nat.ceil_pos.mpr (j21 hN' _)
 have hk:0< k:=Nat.ceil_pos.mpr (j21 hN' _)
 have hδ:0< δ:=j21 hN' _
 have hδ2:δ^2=N^(-1+4*γ):=by
   rw [show δ^2=(N^(-(1/2)+2*γ))^(2:ℝ) by simp [δ], ← j59 hN'.le]
   congr 1; ring
 have hK2:N^(3*γ/2)≤(K:ℝ)^2:=by
   calc
     _=(N^(3*γ/4))^2:=by rw [← j35, ← j59 hN'.le]; congr 1; ring
     _≤_:=by gcongr; exact Nat.le_ceil _
 have hprod:((K*k:ℕ):ℝ)≤4*N^(1-5*γ/4):=by
   rw [Nat.cast_mul]
   calc
     _≤(2*N^(3*γ/4))*(2*N^(1-2*γ)):=j25 (hceil _ (by linarith))
       (hceil _ (by linarith)) (j4 _) (by positivity)
     _=_:=by rw [show (2*N^(3*γ/4))*(2*N^(1-2*γ)) =
         4*(N^(3*γ/4)*N^(1-2*γ)) by ring, ← j34 hN']; congr 2; ring
 have hT:0< 2*Real.sqrt N:=by positivity
 have hlog:max 0 (Real.log (2*Real.sqrt N/L))≤N^γ/γ:=by
   apply max_le (by positivity)
   apply (Real.log_le_log (j75 hT (by linarith)) _).trans (Real.log_le_rpow_div hN'.le hγ)
   apply (j15 (by linarith:0< L)).mpr
   have hroot:=j70 hN'.le
   have h2:2≤Real.sqrt N:=by nlinarith [j48 N]
   nlinarith [j0 hL hN'.le,j12 (j46.mpr h2) (j48 N)]
 have herr:L^2*max 0 (Real.log (2*Real.sqrt N/L))/δ^2≤(L^2/γ)*N^(1-3*γ):=by
   calc
     _≤L^2*(N^γ/γ)/δ^2:=by gcongr
     _=_:=by
       rw [hδ2,show 1-3*γ=γ-(-1+4*γ) by ring,Real.rpow_sub hN']
       ring
 have htail:4*(2*Real.sqrt N)^2/(K:ℝ)^2≤16*N^(1-3*γ/2):=by
   calc
     _≤4*(2*Real.sqrt N)^2/N^(3*γ/2):=by gcongr
     _=_:=by rw [j50,j70 hN'.le,Real.rpow_sub hN',rpow_one]; ring
 have hsize:((K*k:ℕ):ℝ)+L^2*max 0 (Real.log (2*Real.sqrt N/L))/δ^2 +
     4*(2*Real.sqrt N)^2/(K:ℝ)^2≤(⌈N^(1-γ)⌉₊ :ℝ):=by
   apply j41 _ (Nat.le_ceil _)
   change 12*N^(1-5*γ/4)≤N^(1-γ) at h₁
   change 3*(L^2/γ)*N^(1-3*γ)≤N^(1-γ) at h₂
   change 48*N^(1-3*γ/2)≤N^(1-γ) at h₃
   linarith
 obtain ⟨R,B,hR,hB,hdis,hcov⟩:=k139 S d hL (j68 hH hN') hδ hd hk hK hp
   (hlcd.trans_lt (by change Real.sqrt N< 2*Real.sqrt N; linarith [sqrt_pos.mpr hN'])) hsize
 refine ⟨R,B,(Nat.lt_ceil.mp hR).le,?_,hdis,hcov⟩
 intro I hi
 obtain ⟨hc,⟨κ,hκ,hclose⟩,hdisj⟩:=hB I hi
 refine ⟨hc,⟨κ,hκ,fun i h => (hclose i h).trans ?_⟩,hdisj⟩
 apply j41 _ h₄
 change 2*(H*N)*δ≤2*H*N^(1/2+2*γ)
 rw [show 1/2+2*γ=1+(-(1/2)+2*γ) by ring,j34 hN',rpow_one]
 dsimp [δ]
 linarith
end KSSS
namespace KSSS
private lemma k142 (m k:ℕ) :
   (2*m).choose (2*k)≤ m.choose k*(2*m-1)^k:=by
 induction k with
 | zero => simp
 | succ k ih =>
   by_cases hk:k< m
   · have h₂:=Nat.choose_succ_right_eq (2*m) (2*k+1)
     have h₁:=Nat.choose_succ_right_eq (2*m) (2*k)
     have h₀:=Nat.choose_succ_right_eq m k
     have hle:2*m-(2*k+1)≤2*m-1:=by omega
     have he:2*m-2*k=2*(m-k):=by omega
     have hc:(2*m).choose (2*(k+1))*(k+1)*(2*k+1) =
         (2*m).choose (2*k)*(m-k)*(2*m-(2*k+1)):=by
       rw [show 2*(k+1)=(2*k+1)+1 by omega]
       apply Nat.eq_of_mul_eq_mul_left (by decide:0< 2)
       calc
         _=((2*m).choose ((2*k+1)+1)*((2*k+1)+1))*(2*k+1):=by ring
         _=((2*m).choose (2*k+1)*(2*k+1))*(2*m-(2*k+1)):=by rw [h₂]; ring
         _=_:=by rw [h₁,he]; ring
     have hb:(2*m).choose (2*(k+1))*(k+1)≤
         (2*m).choose (2*k)*(m-k)*(2*m-(2*k+1)):=by
       rw [← hc]
       exact Nat.le_mul_of_pos_right _ (by omega)
     apply Nat.le_of_mul_le_mul_right (c:=k+1) _ (by omega)
     calc
       _≤_:=hb
       _≤(m.choose k*(2*m-1)^k)*(m-k)*(2*m-1):=
         Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) hle
       _=_:=by rw [pow_succ]; nlinarith [j36 (fun j => j*(2*m-1)^k*(2*m-1)) h₀]
   · rw [Nat.choose_eq_zero_of_lt (by omega:2*m< 2*(k+1))]
     exact Nat.zero_le _
private lemma k143 (f:ℕ→ℝ) (m:ℕ) :
   ∑ j∈Finset.range (2*m+1),f j =
     (∑ k∈Finset.range (m+1),f (2*k))+ ∑ k∈Finset.range m,f (2*k+1):=by
 induction m with
 | zero => simp
 | succ m ih =>
   rw [show 2*(m+1)+1=(2*m+1)+1+1 by omega,sum_range_succ,sum_range_succ,
     ih,sum_range_succ (n:=m+1),sum_range_succ (f:=fun k => f (2*k+1)) (n:=m)]
   rw [show 2*m+1+1=2*(m+1) by omega]
   ring
theorem k144 (m:ℕ) (a b:ℝ) :
   ((a+b)^(2*m)+(a-b)^(2*m))/2≤(a^2+(↑(2*m-1):ℝ)*b^2)^m:=by
 let p (j:ℕ):=b^j*a^(2*m-j)*((2*m).choose j:ℝ)
 let q (j:ℕ):=(-b)^j*a^(2*m-j)*((2*m).choose j:ℝ)
 have hplus:(a+b)^(2*m)= ∑ j∈Finset.range (2*m+1),p j:=by
   rw [add_comm a]; exact add_pow ..
 have hminus:(a-b)^(2*m)= ∑ j∈Finset.range (2*m+1),q j:=by
   rw [sub_eq_add_neg,add_comm a]; exact add_pow ..
 rw [hplus,hminus, ← j11,k143]
 have he (j:ℕ):p (2*j)+q (2*j)=2*p (2*j):=by simp [p,q,two_mul]
 have ho (j:ℕ):p (2*j+1)+q (2*j+1)=0:=by
   simp only [p,q,pow_succ,pow_mul]; ring
 simp_rw [he,ho]
 simp only [Finset.sum_const_zero,add_zero, ← j3,mul_div_cancel_left₀ _ (by norm_num:(2:ℝ) ≠ 0)]
 rw [add_comm (a^2),add_pow]
 apply j6
 intro j hj
 have he' :2*m-2*j=2*(m-j):=by omega
 have hcoef:((2*m).choose (2*j):ℝ)≤(m.choose j:ℝ)*(↑(2*m-1):ℝ)^j:=by
   exact_mod_cast k142 m j
 dsimp only [p]
 rw [he',pow_mul,pow_mul,j50]
 have hnn:0≤(b^2)^j*(a^2)^(m-j):=by positivity
 nlinarith only [j0 hcoef hnn]
noncomputable def k145 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (f:Finset ι→ℝ) (U:Finset ι):ℝ:=
 ∑ J∈S.powerset,f J* ∏ i∈J,(if i∈U then 1 else -1:ℝ)
private lemma k146 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (f:Finset ι→ℝ) {i:ι} (hi:i ∉ S) {U:Finset ι} (hu:U ⊆ S) :
   let F:=k145 S f U
   let G:=k145 S (fun J => f (insert i J)) U
   k145 (insert i S) f U=F-G∧
     k145 (insert i S) f (insert i U)=F+G:=by
 let χ (J U:Finset ι):= ∏ j∈J,(if j∈U then 1 else -1:ℝ)
 have split (T:Finset ι):k145 (insert i S) f T =
     (∑ J∈S.powerset,f J*χ J T) +
     (if i∈T then 1 else -1:ℝ)*(∑ J∈S.powerset,f (insert i J)*χ J T):=by
   rw [k145,sum_powerset_insert hi,j3]
   congr 1
   apply j7 rfl
   intro J hJ
   rw [prod_insert (fun h => hi (j9.mp hJ h))]
   dsimp [χ]; ring
 have he (J:Finset ι) (hJ:J∈S.powerset):χ J (insert i U)=χ J U:=by
   apply prod_congr rfl
   intro j hj
   have hne:j ≠ i:=fun h => hi (h ▸ j9.mp hJ hj)
   simp [hne]
 have hf (g:Finset ι→ℝ) : ∑ J∈S.powerset,g J*χ J (insert i U)=k145 S g U:=
   j7 rfl (fun J hJ => by rw [he J hJ])
 rw [split U,split (insert i U),hf,hf,if_neg (fun h => hi (hu h)),if_pos (Finset.mem_insert_self ..)]
 simp [k145,χ,sub_eq_add_neg]
private lemma k147 {ι:Type*} (S:Finset ι) (F G:ι→ℝ)
   {m:ℕ} (hm:0< m) (hF :∀ i∈S,0≤F i) (hG :∀ i∈S,0≤G i)
   {A B N:ℝ} (hA:0≤A) (hB:0≤B) (hN:0≤N)
   (hf : ∑ i∈S,(F i)^m≤N*A^m) (hg : ∑ i∈S,(G i)^m≤N*B^m) :
   ∑ i∈S,(F i+G i)^m≤N*(A+B)^m:=by
 have hm' :(1:ℝ)≤ m:=by exact_mod_cast hm
 have h:=Real.Lp_add_le_of_nonneg S hm' hF hG
 simp only [j35,one_div] at h
 have aux (X a:ℝ) (hx:0≤X) (ha:0≤a) (hb:X≤N*a^m) :
     X^((m:ℝ)⁻¹)≤N^((m:ℝ)⁻¹)*a:=by
   calc
     _≤(N*a^m)^((m:ℝ)⁻¹):=rpow_le_rpow hx hb (by positivity)
     _=_:=by rw [Real.mul_rpow hN (j45 ha _),Real.pow_rpow_inv_natCast ha hm.ne']
 have h₁:=aux _ A (j52 (fun i hi => j45 (hF i hi) _)) hA hf
 have h₂:=aux _ B (j52 (fun i hi => j45 (hG i hi) _)) hB hg
 have h₃:=h.trans (j63 h₁ h₂)
 rw [← mul_add] at h₃
 have hn:0≤ ∑ i∈S,(F i+G i)^m:=
   j52 (fun i hi => j45 (add_nonneg (hF i hi) (hG i hi)) _)
 simpa only [Real.rpow_inv_natCast_pow hn hm.ne',j50,Real.rpow_inv_natCast_pow hN hm.ne'] using
   j14 (j27 hn _) h₃ m
theorem k148 {ι:Type*} [DecidableEq ι] (S:Finset ι) (f:Finset ι→ℝ)
   {m:ℕ} (hm:0< m) :
   let C:ℝ:=(2*m-1:ℕ)
   (∑ U∈S.powerset,(k145 S f U)^(2*m))≤
     2^S.card*(∑ J∈S.powerset,C^J.card*(f J)^2)^m:=by
 let C:ℝ:=(2*m-1:ℕ)
 let E (A:Finset ι) (g:Finset ι→ℝ):= ∑ J∈A.powerset,C^J.card*(g J)^2
 have hC:0≤C:=j4 _
 change _≤2^S.card*(E S f)^m
 induction S using Finset.induction_on generalizing f with
 | empty => simp [E,k145,pow_mul]
 | @insert i S hi ih =>
   let g J:=f (insert i J)
   let F:=k145 S f
   let G:=k145 S g
   have hg:=ih g
   have hgg : ∑ U∈S.powerset,(C*(G U)^2)^m≤2^S.card*(C*E S g)^m:=by
     simp only [j50, ← pow_mul, ← j3]
     simpa only [mul_left_comm] using j0 hg (j45 hC m)
   have epos (g:Finset ι→ℝ):0≤E S g:=
     j52 (fun J _ => j12 (j45 hC _) (j8 _))
   have hM:=k147 S.powerset (fun U => (F U)^2) (fun U => C*(G U)^2)
     hm (fun _ _ => j8 _) (fun _ _ => j12 hC (j8 _))
     (epos f) (j12 hC (epos g)) (by positivity:0≤(2:ℝ)^S.card)
     (by simpa only [← pow_mul] using ih f) hgg
   have he:E (insert i S) f=E S f+C*E S g:=by
     dsimp only [E]
     rw [sum_powerset_insert hi,j3]
     congr 1
     apply j7 rfl
     intro J hJ
     rw [card_insert_of_notMem (fun h => hi (j9.mp hJ h)),pow_succ]
     dsimp [g]; ring
   rw [sum_powerset_insert hi, ← j11,he,card_insert_of_notMem hi,pow_succ]
   apply j41 _ (show 2*(∑ U∈S.powerset,((F U)^2+C*(G U)^2)^m)≤_ by linarith)
   rw [j3]
   apply j6
   intro U hU
   obtain ⟨h₁,h₂⟩:=k146 S f hi (j9.mp hU)
   rw [h₁,h₂]
   have h:=k144 m (F U) (G U)
   change (F U-G U)^(2*m)+(F U+G U)^(2*m)≤_
   linarith
theorem k149 {ι:Type*} [DecidableEq ι] (S:Finset ι) (f:Finset ι→ℝ) :
   ∑ U∈S.powerset,(k145 S f U)^2 =
     2^S.card* ∑ J∈S.powerset,(f J)^2:=by
 induction S using Finset.induction_on generalizing f with
 | empty => simp [k145]
 | @insert i S hi ih =>
   let g J:=f (insert i J)
   calc
     _= ∑ U∈S.powerset,(2*(k145 S f U)^2+2*(k145 S g U)^2):=by
       rw [sum_powerset_insert hi, ← j11]
       apply j7 rfl
       intro U hU
       obtain ⟨h₁,h₂⟩:=k146 S f hi (j9.mp hU)
       rw [h₁,h₂]
       dsimp only [g]; ring
     _=_:=by
       rw [j11, ← j3, ← j3,ih f,ih g,
         sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ]
       dsimp only [g]; ring
theorem k150 {ι:Type*} [DecidableEq ι] (S:Finset ι) (f:Finset ι→ℝ)
   (hdeg :∀ J ⊆ S,2< J.card→ f J=0) {m:ℕ} (hm:0< m) :
   (∑ U∈S.powerset,(k145 S f U)^(2*m)) / 2^S.card≤
     (↑(2*m-1):ℝ)^(2*m)*((∑ U∈S.powerset,(k145 S f U)^2)/2^S.card)^m:=by
 let C:ℝ:=(2*m-1:ℕ)
 have hC:1≤C:=by dsimp [C]; exact_mod_cast (show 1≤2*m-1 by omega)
 have h:=k148 S f hm
 change _≤2^S.card*(∑ J∈S.powerset,C^J.card*(f J)^2)^m at h
 have hsum : ∑ J∈S.powerset,C^J.card*(f J)^2≤C^2* ∑ J∈S.powerset,(f J)^2:=by
   rw [j3]
   apply j6
   intro J hJ
   by_cases hj:J.card≤2
   · exact j1 (pow_le_pow_right₀ hC hj) (j8 _)
   · simp [hdeg J (j9.mp hJ) (by omega)]
 change _≤C^(2*m)*_
 rw [k149,mul_div_cancel_left₀ _ (by positivity:(2:ℝ)^S.card ≠ 0),
   pow_mul, ← j50]
 apply (j15 (by positivity)).mpr
 rw [j60 _ ((2:ℝ)^S.card)]
 exact h.trans (j0 (j14
   (j52 (fun J _ => j12 (j45 (by linarith:0≤C) _) (j8 _)))
   hsum m) (by positivity))
end KSSS
namespace KSSS
open SimpleGraph
theorem k151 {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (w:V→ℝ) (z:ℝ) (U:Finset V) :
   let x (i:V):ℝ:=if i∈U then 1 else -1
   z+(∑ i∈U,w i)+((G.induce (U:Set V)).edgeFinset.card:ℝ) =
     z+(∑ i,w i)/2+(G.edgeFinset.card:ℝ)/4 +
       (∑ i,(w i/2+(G.degree i:ℝ)/4)*x i) +
       (∑ e∈G.edgeFinset, ∏ i∈e.toFinset,x i)/4:=by
 classical
 let x (i:V):ℝ:=if i∈U then 1 else -1
 have hwt:2*(∑ i∈U,w i)=(∑ i,w i)+ ∑ i,w i*x i:=by
   rw [← j11,j3]
   calc
     _= ∑ i:V,if i∈U then 2*w i else 0:=by simp
     _=_:=j7 rfl (fun i _ => by by_cases h:i∈U <;> simp [x,h,two_mul])
 have hedge (e:Sym2 V) (he:e∈G.edgeFinset) :
     (if e.toFinset ⊆ U then (4:ℝ) else 0) =
       1+(∑ i∈e.toFinset,x i)+ ∏ i∈e.toFinset,x i:=by
   obtain ⟨i,j,hij,he'⟩:=Finset.card_eq_two.mp (G.card_toFinset_mem_edgeFinset ⟨e,he⟩)
   rw [he']
   by_cases hi:i∈U <;> by_cases hj:j∈U <;> norm_num [Finset.insert_subset_iff,hij,x,hi,hj]
 have hdeg : ∑ e∈G.edgeFinset, ∑ i∈e.toFinset,x i= ∑ i,(G.degree i:ℝ)*x i:=by
   calc
     _= ∑ e∈G.edgeFinset, ∑ i:V,if i∈e then x i else 0:=by
       apply j7 rfl
       intro e _
       simp only [← Sym2.mem_toFinset,Finset.sum_ite_mem,Finset.univ_inter]
     _=_:=by
       rw [j31]
       apply j7 rfl
       intro i _
       rw [← sum_filter]
       simp [← G.incidenceFinset_eq_filter i]
 have hnum:(∑ e∈G.edgeFinset,if e.toFinset ⊆ U then (4:ℝ) else 0) =
     4*((G.induce (U:Set V)).edgeFinset.card:ℝ):=by
   rw [← sum_filter]
   simp [G.card_filter_edgeFinset_toFinset_subset U,j60]
 have he:=j7 rfl hedge
 rw [hnum,j11,j11,hdeg] at he
 simp only [j23,j17,j43] at he
 have hlin:(∑ i,(w i/2+(G.degree i:ℝ)/4)*x i) =
     (∑ i,w i*x i)/2+(∑ i,(G.degree i:ℝ)*x i)/4:=by
   rw [j62,j62, ← j11]
   exact j7 rfl (fun i _ => by ring)
 change z+_+_=z+_+_+(∑ i,(w i/2+(G.degree i:ℝ)/4)*x i)+_
 rw [hlin]
 linarith
theorem k152 {ι β:Type*} [DecidableEq ι] (S:Finset ι)
   (K:Finset β) (J:β→ Finset ι) (a:β→ℝ) (hJ :∀ b∈K,J b ⊆ S)
   (hinj:Set.InjOn J (K:Set β)) :
   (∑ U∈S.powerset,(∑ b∈K,a b* ∏ i∈J b,(if i∈U then 1 else -1:ℝ))^2) =
     2^S.card* ∑ b∈K,(a b)^2:=by
 classical
 let A:=K.image J
 let c (T:Finset ι):=if h :∃ b∈K,J b=T then a h.choose else 0
 have hc (b) (hb:b∈K):c (J b)=a b:=by
   let h :∃ b'∈K,J b'=J b:=⟨b,hb,rfl⟩
   dsimp only [c]
   rw [dif_pos h,hinj h.choose_spec.1 hb h.choose_spec.2]
 have hzero (T) (h:T ∉ A):c T=0:=
   dif_neg (fun e => h (Finset.mem_image.mpr e))
 have hsub:A ⊆ S.powerset:=by
   intro T hT
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hT
   exact j9.mpr (hJ b hb)
 have heval (U):k145 S c U =
     ∑ b∈K,a b* ∏ i∈J b,(if i∈U then 1 else -1:ℝ):=by
   unfold k145
   rw [← sum_subset hsub (fun T _ h => by rw [hzero _ h,zero_mul])]
   dsimp only [A]
   rw [Finset.sum_image hinj]
   exact j7 rfl (fun b hb => by rw [hc b hb])
 simp_rw [← heval,k149]
 congr 1
 rw [← sum_subset hsub (fun T _ h => by rw [hzero _ h]; norm_num)]
 dsimp only [A]
 rw [Finset.sum_image hinj]
 exact j7 rfl (fun b hb => by rw [hc b hb])
private noncomputable def phase (y:ℝ):ℂ:=Complex.exp ((y:ℂ)*Complex.I)
private lemma k153 (u v:ℝ) : ‖phase u-phase v‖≤2*|u-v|:=by
 apply (Complex.norm_le_abs_re_add_abs_im _).trans
 simpa [phase,sub_re,Complex.sub_im,two_mul] using
   j63 (Real.abs_cos_sub_cos_le u v) (Real.abs_sin_sub_sin_le u v)
theorem k154 {ι:Type*} (S:Finset ι) (F Q:ι→ℝ)
   {σ:ℝ} (hσ:0≤σ) (hQ : ∑ i∈S,(Q i)^2≤S.card*σ^2) :
   ‖(∑ i∈S,phase (F i+Q i)) - ∑ i∈S,phase (F i)‖≤2*S.card*σ:=by
 have h:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=fun i => |Q i|)
 simp only [sq_abs] at h
 have hsq:=h.trans (j0 hQ (j4 _))
 have h1 : ∑ i∈S,|Q i|≤S.card*σ:=by
   apply le_of_sq_le_sq _ (j12 (j4 _) hσ)
   nlinarith only [hsq]
 rw [← j28]
 calc
   _≤_:=norm_sum_le _ _
   _≤ ∑ i∈S,2*|Q i|:=j6 (fun i _ => by simpa using k153 (F i+Q i) (F i))
   _≤_:=by rw [← j3]; linarith
private lemma k155 {ι:Type*} [DecidableEq ι] (S:Finset ι) (a:ι→ℝ) :
   (∑ U∈S.powerset,phase (∑ i∈S,a i*(if i∈U then 1 else -1))) =
     (2:ℂ)^S.card* ∏ i∈S,(Real.cos (a i):ℂ):=by
 have hphase (U) (hU:U∈S.powerset):phase (∑ i∈S,a i*(if i∈U then 1 else -1)) =
     (∏ i∈U,Complex.exp ((a i:ℂ)*Complex.I))* ∏ i∈S \ U,Complex.exp (-(a i:ℂ)*Complex.I):=by
   rw [← Complex.exp_sum,← Complex.exp_sum,← j54]
   unfold phase
   rw [ofReal_sum,j20, ← sum_sdiff (j9.mp hU)]
   congr 1
   rw [add_comm]
   apply congrArg₂ (·+·)
   · exact j7 rfl (fun i hi => by simp [hi])
   · exact j7 rfl (fun i hi => by simp [(j13.mp hi).2])
 exact (j7 rfl hphase).trans (k119 S a)
theorem k156 {V:Type*} [Fintype V] [DecidableEq V]
   (G:SimpleGraph V) [DecidableRel G.Adj] (w:V→ℝ) (z t:ℝ) {D:ℝ}
   (hD:0≤D) (hw :∀ i,|w i/2+(G.degree i:ℝ)/4|≤D) :
   let X (U:Finset V):=z+(∑ i∈U,w i)+((G.induce (U:Set V)).edgeFinset.card:ℝ)
   let μ:=z+(∑ i,w i)/2+(G.edgeFinset.card:ℝ)/4
   let V₁:= ∑ i,(w i/2+(G.degree i:ℝ)/4)^2
   ‖(∑ U:Finset V,Complex.exp (((t*(X U-μ):ℝ):ℂ)*Complex.I)) /
       (2:ℂ)^(Fintype.card V) - Real.exp (-(t^2*V₁)/2)‖≤
     |t| *(Real.sqrt G.edgeFinset.card/2+4*D):=by
 classical
 intro X μ V₁
 let a i:=w i/2+(G.degree i:ℝ)/4
 let x (U:Finset V) (i:V):ℝ:=if i∈U then 1 else -1
 let F (U:Finset V):= ∑ i,(t*a i)*x U i
 let Q (U:Finset V):= ∑ e∈G.edgeFinset,(t/4)*∏ i∈e.toFinset,x U i
 have hval U:t*(X U-μ)=F U+Q U:=by
   dsimp only [X,μ]
   rw [k151]
   dsimp only [F,Q,a,x]
   simp only [j24, ← j3]
   ring
 have hinj:Function.Injective (Sym2.toFinset:Sym2 V→ Finset V):=fun e f h => Sym2.ext
   (fun i => by simp only [← Sym2.mem_toFinset,h])
 have hQ:=k152 (Finset.univ:Finset V) G.edgeFinset Sym2.toFinset
   (fun _ => t/4) (fun _ _ => Finset.subset_univ _) hinj.injOn
 let N:ℝ:=2^(Fintype.card V)
 let σ:ℝ:=|t| *Real.sqrt G.edgeFinset.card/4
 have hσ:0≤σ:=by dsimp [σ]; positivity
 have hQ' :(∑ U:Finset V,(Q U)^2)≤(Finset.univ:Finset (Finset V)).card*σ^2:=by
   simp only [Finset.powerset_univ,j47,j23,j17] at hQ
   change (∑ U:Finset V,(Q U)^2)=_ at hQ
   rw [hQ,j47,Fintype.card_finset,Nat.cast_pow,j72]
   dsimp [σ]
   simp only [div_pow,j50,sq_abs,j70 (j4 _)]
   exact le_of_eq (by ring)
 have hlin:=k154 Finset.univ F Q hσ hQ'
 have hfactor:(∑ U:Finset V,phase (F U))=(N:ℂ)*(∏ i,Real.cos (t*a i):ℝ):=by
   simpa only [N,F,x,Finset.powerset_univ,j47,ofReal_pow,
     Complex.ofReal_ofNat,Complex.ofReal_prod] using k155 Finset.univ (fun i => t*a i)
 have hN:0< N:=by dsimp [N]; positivity
 have hlin' : ‖(∑ U:Finset V,phase (F U+Q U))/(N:ℂ) - (∏ i,Real.cos (t*a i):ℝ)‖≤2*σ:=by
   rw [← mul_div_cancel_left₀ (↑(∏ i,Real.cos (t*a i):ℝ):ℂ) (Complex.ofReal_ne_zero.mpr hN.ne')]
   rw [← hfactor, ← sub_div,norm_div,norm_real,
     norm_eq_abs,j32 hN]
   apply (j15 hN).mpr
   simpa only [j47,Fintype.card_finset,Nat.cast_pow,j72,N,mul_right_comm] using hlin
 have hnorm:=k130 (Finset.univ:Finset V) (fun i => t*a i)
   (j12 (j16 t) hD) (fun i _ => by rw [j57]; exact j0 (hw i) (j16 _))
 have hvar:(∑ i,(t*a i)^2)=t^2*V₁:=by simp only [j50,j3,V₁,a]
 rw [hvar] at hnorm
 simp_rw [hval]
 rw [show (2:ℂ)^(Fintype.card V)=(N:ℂ) by simp [N]]
 change ‖(∑ U:Finset V,phase (F U+Q U))/(N:ℂ) - _‖≤_
 calc
   _≤_:=norm_sub_le_norm_sub_add_norm_sub _ (↑(∏ i,Real.cos (t*a i):ℝ):ℂ) _
   _≤2*σ+4*(|t| *D):=j63 hlin' (by simpa only [← ofReal_sub,norm_real,
     norm_eq_abs] using hnorm)
   _=_:=by dsimp [σ]; ring
end KSSS
namespace KSSS
theorem k157 {C a:ℝ} (hC:0< C) (ha:0< a) :
   ∃ c:ℝ,0< c∧∀ᶠ n:ℕ in Filter.atTop,∀ (G:SimpleGraph (Fin n)),
     RamseyGraph G C n→∀ (w:Fin n→ℝ),(∀ i,0≤w i)→
     ∀ S:Finset (Fin n),(n:ℝ)^a≤S.card→
       c*(S.card:ℝ)^3≤ ∑ i∈S,(w i+(degreeInto G Finset.univ i:ℝ)/2)^2:=by
 classical
 obtain ⟨ε,hε,hd⟩:=k42 hC ha
 refine ⟨(ε/4)^2,by positivity,?_⟩
 have ht:Filter.Tendsto (fun n:ℕ => (n:ℝ)^a) Filter.atTop Filter.atTop:=
   (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 filter_upwards [hd,ht.eventually_ge_atTop 2] with n hn hn'
 intro G hG w hw S hS
 let d i:=w i+(degreeInto G Finset.univ i:ℝ)/2
 have h2:2≤S.card:=by exact_mod_cast hn'.trans hS
 have hs:0< (S.card:ℝ):=by exact_mod_cast (show 0< S.card by omega)
 have hbound (i):degreeInto G S i≤degreeInto G Finset.univ i:=by
   simp only [k16]
   exact j40 (Finset.filter_subset_filter _ (Finset.subset_univ _))
 have hedge:2*(edgesOn G S:ℝ)= ∑ i∈S,(degreeInto G S i:ℝ):=by exact_mod_cast k17 G S
 have hsum:(ε/4)*S.card^2≤ ∑ i∈S,d i:=by
   have hh:=j6 (s:=S) (fun i _ => show (degreeInto G S i:ℝ)≤2*d i by
     dsimp [d]; linarith [hw i,(j29 (α:=ℝ)).mpr (hbound i)])
   rw [← j3] at hh
   nlinarith only [hedge,hh,(hn G hG S hS).1,j0 (k51 h2) hε.le]
 have hsquare:=sq_le_sq' (by linarith [show 0≤(ε/4)*(S.card:ℝ)^2 by positivity]) hsum
 have hCS:=sq_sum_le_card_mul_sum_sq (s:=S) (f:=d)
 apply le_of_mul_le_mul_left (a:=(S.card:ℝ)) _ hs
 change _≤(S.card:ℝ)* ∑ i∈S,(d i)^2
 nlinarith only [hsquare,hCS]
theorem k158 {ι:Type*} [DecidableEq ι] (S M:Finset ι)
   (v:ι→ℝ) {t L:ℝ} (ht:0< t) (hLCD:t< k132 S v L) :
   L^2*max 0 (Real.log (t/L)) - M.card/4≤
     ∑ i∈S \ M,(t*v i - round (t*v i))^2:=by
 let d i:=(t*v i - round (t*v i))^2
 have hfull:L^2*max 0 (Real.log (t/L))≤ ∑ i∈S,d i:=by
   by_contra! h
   exact (not_le_of_gt hLCD) (csInf_le (show BddBelow (lcdScales S v L) from ⟨0,fun _ hx => hx.1.le⟩)
     (show t∈lcdScales S v L from ⟨ht,h⟩))
 have hbad : ∑ i∈S ∩ M,d i≤(M.card:ℝ)/4:=by
   calc
     _≤ ∑ _i∈S ∩ M,(1/4:ℝ):=j6 (fun i _ => by
       have hh:=mul_self_le_mul_self (j16 _) (abs_sub_round (t*v i))
       dsimp [d]; nlinarith [sq_abs (t*v i-round (t*v i))])
     _=((S ∩ M).card:ℝ)/4:=by simp; ring
     _≤_:=by gcongr; exact Finset.inter_subset_right
 have hparts:=sum_sdiff (s₁:=S ∩ M) (s₂:=S) (Finset.inter_subset_left) (f:=d)
 have heq:S \ (S ∩ M)=S \ M:=by ext i; simp
 rw [heq] at hparts
 change _≤ ∑ i∈S \ M,d i
 linarith
end KSSS
namespace KSSS
open SimpleGraph
private lemma k159 {W:Type*} [Fintype W] (H:SimpleGraph W) [DecidableRel H.Adj] :
     H.edgeFinset.card=H.edgeSet.ncard:=by
 rw [H.edgeFinset_card,← Nat.card_eq_fintype_card]; rfl
end KSSS
namespace KSSS
theorem k160 (z:ℂ) (k:ℕ) :
   ‖Complex.exp z - ∑ j∈Finset.range (k+1),z^j / (j.factorial:ℂ)‖≤
     Real.exp (max 0 z.re)*‖z‖^(k+1)/(k.factorial:ℝ):=by
 let f (t:ℝ):=Complex.exp (z*(t:ℂ))
 have hdiff (n:ℕ):ContDiff ℝ n f:=(contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
 have hiter (n:ℕ):iteratedDeriv n f=fun t => z^n*f t:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [iteratedDeriv_succ,ih]
     ext t:1
     have h:=((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul z).cexp.const_mul (z^n)
     dsimp only [f]
     simpa [pow_succ,j24,j60,mul_left_comm] using h.deriv
 have within (n:ℕ) (t:ℝ) (ht:t∈Set.Icc 0 1) :
     iteratedDerivWithin n f (Set.Icc 0 1) t=z^n*f t:=by
   rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) (hdiff n).contDiffAt ht,hiter]
 have h:=taylor_mean_remainder_bound (a:=(0:ℝ)) (b:=1) (x:=1) (n:=k)
   (by norm_num) (hdiff (k+1)).contDiffOn (by simp)
   (C:=Real.exp (max 0 z.re)*‖z‖^(k+1)) (fun t ht => by
     rw [within _ _ ht,norm_mul,norm_pow,j60 (Real.exp _)]
     apply j0 _ (by positivity)
     rw [show f t=_ from rfl,Complex.norm_exp,mul_re]
     simp only [ofReal_re,ofReal_im,j73,sub_zero,exp_le_exp]
     exact j41 (j1 (j69 _ _) ht.1)
       (mul_le_of_le_one_right (j67 _ _) ht.2))
 rw [taylor_within_apply] at h
 simp only [within _ 0 (by simp),f,ofReal_zero,j73,Complex.exp_zero,j43,
   Complex.ofReal_one,sub_zero,one_pow,real_smul,ofReal_inv,
   Complex.ofReal_natCast] at h
 simpa only [j39] using h
end KSSS
namespace KSSS
open SimpleGraph Filter
private theorem k161 {V:Type*} [DecidableEq V] {q:ℕ} (hq:0< q)
   {b:ℝ} (P:Finset V→ Prop) (U:Finset V)
   (choose :∀ S ⊆ U,b< S.card→∃ D ⊆ S,D.card=q∧P D)
   (m:ℕ) (S:Finset V) (hS:S ⊆ U) (hroom:m*q+b< S.card) :
   ∃ F:Finset (Finset V),F.card=m∧(F:Set (Finset V)).PairwiseDisjoint id∧
     ∀ D∈F,D ⊆ S∧D.card=q∧P D:=by
 classical
 induction m generalizing S with
 | zero => exact ⟨∅,by simp,by simp,by simp⟩
 | succ m ih =>
   push_cast at hroom
   have hcost:0≤((m:ℝ)+1)*q:=by positivity
   obtain ⟨D,hDS,hD,hP⟩:=choose S hS (by linarith)
   have hdiff:((S \ D).card:ℝ)+D.card=S.card:=by
     exact_mod_cast Finset.card_sdiff_add_card_eq_card hDS
   obtain ⟨F,hF,hd,h⟩:=ih (S \ D) (j26.trans hS) (by rw [hD] at hdiff; linarith)
   have hdis (T) (hT:T∈F):Disjoint D T:=
     disjoint_sdiff_self_right.mono_right (h T hT).1
   have hn:D ∉ F:=by
     intro h'
     have:=disjoint_self.mp (hdis D h')
     simp_all
   refine ⟨insert D F,by simp [hn,hF],?_,?_⟩
   · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert_of_notMem hn]
     exact ⟨hd,hdis⟩
   · intro T hT
     rcases j64.mp hT with rfl|hT
     · exact ⟨hDS,hD,hP⟩
     · exact ⟨(h T hT).1.trans j26,(h T hT).2⟩
theorem k162 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (U:Finset V)
   {δ ρ a:ℝ} (rich:RichOn G U δ ρ a) (hρ:0< ρ) (hρ' :ρ≤1)
   (q m:ℕ) (hq:0< q) (hδ:δ≤ρ^q)
   (hsize:(m:ℝ)*q+((q:ℝ)+2^q*(U.card:ℝ)^a)< U.card) :
   ∃ F:Finset (Finset V),F.card=m∧(F:Set (Finset V)).PairwiseDisjoint id∧
     ∀ D∈F,D ⊆ U∧D.card=q∧∀ P ⊆ D,
       ρ^q*U.card - m*q≤(switchCell G U D P \ F.biUnion id).card:=by
 classical
 obtain ⟨F,hF,hd,h⟩:=k161 hq
   (fun D => ∀ P ⊆ D,ρ^q*U.card≤(switchCell G U D P).card) U
   (fun S hS hs => k75 G U S rich hS hρ hρ' q hδ hs) m U le_rfl hsize
 have hcount:(F.biUnion id).card≤ m*q:=by
   calc
     _≤ ∑ D∈F,D.card:=card_biUnion_le
     _= ∑ _D∈F,q:=j7 rfl (fun D hD => (h D hD).2.1)
     _=_:=by simp [hF]
 refine ⟨F,hF,hd,?_⟩
 intro D hD
 obtain ⟨hDU,hcard,hp⟩:=h D hD
 refine ⟨hDU,hcard,?_⟩
 intro P hP
 have hdiff:(switchCell G U D P).card≤(switchCell G U D P \ F.biUnion id).card+m*q:=by
   have:=Finset.le_card_sdiff (F.biUnion id) (switchCell G U D P)
   omega
 have hr:=j29 (α:=ℝ).mpr hdiff
 push_cast at hr
 linarith [hp P hP]
end KSSS
namespace KSSS
open Filter SimpleGraph
private lemma k163 {V:Type*} (G:SimpleGraph V) {U W D P:Finset V}
   (h:U ⊆ W):switchCell G U D P ⊆ switchCell G W D P:=by
 classical
 unfold switchCell
 exact Finset.filter_subset_filter _ h
theorem k164 {C β:ℝ} (hC:0< C) (hβ:0< β) :
   ∃ ζ:ℝ,0< ζ∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∃ F:Finset (Finset (Fin n)),(n:ℝ)^(1-β)≤F.card∧
       (F:Set (Finset (Fin n))).PairwiseDisjoint id∧∀ D∈F,
         D.card= ⌊ζ*Real.log n⌋₊∧∀ P ⊆ D,(n:ℝ)^(1-β)≤
           (switchCell G Finset.univ D P \ F.biUnion id).card:=by
 classical
 obtain ⟨ρ,hρ,hρ',hrich⟩:=rich_subset hC (by norm_num:0< (1/4:ℝ))
 let b:=min (β/4) (1/16)
 have hb:0< b:=lt_min (by positivity) (by norm_num)
 have hb' :b≤1/16:=min_le_right _ _
 have hbβ:b≤β/4:=min_le_left _ _
 let ζ:=min b (min ((1/8)/Real.log 2) ((b*ρ)/(-Real.log ρ)))
 have hlog:=Real.log_neg hρ hρ'
 have hlog2:0< Real.log 2:=log_pos (by norm_num)
 have hζ:0< ζ:=lt_min hb (lt_min (by positivity) (j75 (j68 hb hρ) (neg_pos.mpr hlog)))
 have hz₁:ζ≤b:=min_le_left _ _
 have hz₂:ζ*Real.log 2≤1/8:=(j42 hlog2).mp
   ((min_le_right _ _).trans (min_le_left _ _))
 have hz₃:ζ*(-Real.log ρ)≤b*ρ:=(j42 (neg_pos.mpr hlog)).mp
   ((min_le_right _ _).trans (min_le_right _ _))
 refine ⟨ζ,hζ,?_⟩
 have e₁:=k140 (a:=1-b) (b:=1) (by linarith) (1/ρ)
 have e₂:=k140 (a:=1-3*b) (b:=1-2*b) (by linarith) 8
 have e₃:=k140 (a:=b) (b:=1-2*b) (by linarith) 8
 have e₄:=k140 (a:=3/8) (b:=1-2*b) (by linarith) 8
 have e₅:=(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1/ζ)
 filter_upwards [hrich,e₁,e₂,e₃,e₄,e₅,eventually_ge_atTop 1] with n hr he₁ he₂ he₃ he₄ he₅ hn
 intro G hG
 let N:ℝ:=n
 have hN:1≤N:=by dsimp [N]; exact_mod_cast hn
 have hN' :0< N:=by linarith
 have hl:0≤Real.log N:=Real.log_nonneg hN
 let q:= ⌊ζ*Real.log N⌋₊
 let m:= ⌈N^(1-4*b)⌉₊
 have hq:0< q:=Nat.floor_pos.mpr (by
   change 1/ζ≤Real.log N at he₅
   linarith [(j15 hζ).mp he₅])
 have hq' :(q:ℝ)≤ζ*Real.log N:=Nat.floor_le (j12 hζ.le hl)
 have hqsmall:(q:ℝ)≤N^b:=by
   have h:=(j42 hb).mp (Real.log_le_rpow_div hN'.le hb)
   linarith [j1 hz₁ hl]
 have hm:(m:ℝ)≤2*N^(1-4*b):=by
   have h:=Nat.ceil_lt_add_one (j27 hN'.le (1-4*b))
   dsimp [m]; linarith [one_le_rpow hN (show 0≤1-4*b by linarith)]
 have hpow₂:(2:ℝ)^q≤N^(1/8:ℝ):=by
   rw [← j35,rpow_def_of_pos hN',rpow_def_of_pos (by norm_num:(0:ℝ)<2)]
   apply exp_le_exp.mpr
   nlinarith only [j0 hq' hlog2.le,j1 hz₂ hl]
 have hpowρ:N^(-b*ρ)≤ρ^q:=by
   rw [← j35,rpow_def_of_pos hN',rpow_def_of_pos hρ]
   apply exp_le_exp.mpr
   nlinarith only [mul_le_mul_of_nonpos_left hq' hlog.le,j1 hz₃ hl]
 have hprod:(m:ℝ)*q≤2*N^(1-3*b):=by
   calc
     _≤2*N^(1-4*b)*N^b:=j25 hm hqsmall (j4 _) (by positivity)
     _=_:=by rw [j24,← j34 hN']; congr 2; ring
 have hrlo:Real.sqrt N≤N^(1-b):=by
   rw [sqrt_eq_rpow]; exact j10 hN (by linarith)
 have hrhi:N^(1-b)≤ρ*N:=by
   change 1/ρ*N^(1-b)≤N^(1:ℝ) at he₁
   rw [rpow_one,one_div_mul_eq_div] at he₁
   linarith [(j15 hρ).mp he₁]
 obtain ⟨U,hU,hu⟩:=hr G hG (N^(1-b)) hrlo hrhi
 have hδ:(N^(1-b)/N)^ρ≤ρ^q:=by
   rw [show N^(1-b)/N=N^(-b) by rw [← Real.rpow_sub_one hN'.ne']; congr 1; ring,
     ← j59 hN'.le]
   exact hpowρ
 have hU' :(U.card:ℝ)≤N:=by dsimp [N]; exact_mod_cast (show U.card≤n by simpa using U.card_le_univ)
 have hpat:(2:ℝ)^q*(U.card:ℝ)^(1/4:ℝ)≤N^(3/8:ℝ):=by
   calc
     _≤N^(1/8:ℝ)*N^(1/4:ℝ):=j25 hpow₂ (rpow_le_rpow (j4 _) hU' (by norm_num)) (by positivity) (by positivity)
     _=_:=by rw [← j34 hN']; norm_num
 have hres:N^(1-2*b)≤ρ^q*U.card:=by
   calc
     _≤N^(-b*ρ+(1-b)):=j10 hN (by nlinarith [j0 hρ'.le hb.le])
     _=_:=j34 hN' _ _
     _≤_:=j25 hpowρ hU (by positivity) (by positivity)
 have hmain:=j10 hN (show 1-2*b≤1-b by linarith)
 change 8*N^(1-3*b)≤N^(1-2*b) at he₂
 change 8*N^b≤N^(1-2*b) at he₃
 change 8*N^(3/8:ℝ)≤N^(1-2*b) at he₄
 obtain ⟨F,hF,hd,h⟩:=k162 G U hu hρ hρ'.le q m hq hδ (by
   linarith [j21 hN' (1-2*b)])
 have hsmall:=j10 hN (show 1-β≤1-4*b by linarith)
 refine ⟨F,hF ▸ hsmall.trans (Nat.le_ceil _),hd,?_⟩
 intro D hD
 refine ⟨(h D hD).2.1,?_⟩
 intro P hP
 have hw:=(h D hD).2.2 P hP
 have hcmp:=j10 hN (show 1-4*b≤1-3*b by linarith)
 apply (show N^(1-β)≤((switchCell G U D P \ F.biUnion id).card:ℝ) by linarith).trans
 apply j29.mpr (j40 _)
 apply Finset.sdiff_subset_sdiff_left
 exact k163 G (Finset.subset_univ _)
end KSSS
namespace KSSS
private theorem k165 {V W:Type*} [Fintype V] [Fintype W]
   (Q:Matrix V W ℝ) (r:ℕ) (hr:Q.rank≤r) (hb :∀ i j,Q i j=0∨Q i j=1) :
   ∃ f:V→ Fin (2^r),∀ i i',f i=f i'→∀ j,Q i j=Q i' j:=by
 classical
 obtain ⟨T,hT,hcard,hspan,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range Q.col)
 let code (i:V) (c:T):Bool:=decide (c.val i=1)
 have hsize:Fintype.card (T→ Bool)≤2^r:=by
   simpa [hcard, ← Q.rank_eq_finrank_span_cols] using
     (Nat.pow_le_pow_right (by decide:0< 2) hr)
 let f (i:V):=Fin.castLE hsize ((Fintype.equivFin (T→ Bool)) (code i))
 refine ⟨f, ?_⟩
 intro i i' he j
 have hc:code i=code i':=(Fintype.equivFin _).injective (Fin.ext (j36 (fun x:Fin (2^r) => x.val) he))
 have hj:Q.col j∈Submodule.span ℝ (T:Set (V→ℝ)):=by
   rw [hspan]
   exact Submodule.subset_span ⟨j,rfl⟩
 change Q.col j i=Q.col j i'
 refine Submodule.span_induction (p:=fun x _ => x i=x i') ?_ rfl ?_ ?_ hj
 · intro c h
   obtain ⟨k,rfl⟩:=hT h
   have heq:=congrFun hc ⟨Q.col k,h⟩
   change decide (Q i k=1)=decide (Q i' k=1) at heq
   rcases hb i k with h₁|h₁ <;> rcases hb i' k with h₂|h₂ <;> simp_all [Matrix.col]
 · intro x y _ _ hx hy
   exact congrArg₂ (·+ ·) hx hy
 · intro a x _ hx
   exact j36 (a* ·) hx
theorem k166 {V W:Type*} [Fintype V] [Fintype W] (Q:Matrix V W ℝ)
   {r:ℕ} (hr:Q.rank≤r) (hb :∀ i j,Q i j=0∨Q i j=1) :
   ∃ (p:V→ Fin (2^r)) (q:W→ Fin (2^r)),∀ i i' j j',
     p i=p i'→ q j=q j'→ Q i j=Q i' j':=by
 obtain ⟨p,hp⟩:=k165 Q r hr hb
 obtain ⟨q,hq⟩:=k165 Q.transpose r (by simpa using hr) (fun j i => hb i j)
 exact ⟨p,q,fun i i' j j' hi hj => (hp i i' hi j).trans (hq j j' hj i')⟩
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
private lemma k167 {a b σ A u:ℝ} (hA:1≤A)
   (hσ:0< σ) (hv:σ^2=a^2+2*b^2) (hu:0≤u) (hu' :u≤A*σ)
   (hb:0≤b∨10*A*|b|≤σ) :
   ∃ t:ℝ,|t|≤3*A∧a*t+b*(t^2-1)=u:=by
 let g:=fun t:ℝ => |a| *t+b*(t^2-1)
 have hbig:2*A≤(3*A)^2-1:=by nlinarith [j8 (A-1)]
 have hab:σ≤|a|+2*|b|:=by
   nlinarith [sq_abs a,sq_abs b,j16 a,j16 b,j12 (j16 a) (j16 b),
     j8 b]
 have hex :∃ z∈Set.Icc (-(3*A)) (3*A),g z=u:=by
   rcases hb with hb|hb
   · have hhi:u≤g (3*A):=by
       dsimp [g]
       rw [j19 hb] at hab
       nlinarith [j0 hab (by linarith:0≤A),
         j0 hbig hb,j12 (by linarith:0≤A) (j16 a)]
     obtain ⟨z,hz,hz'⟩:=intermediate_value_Icc (show 0≤3*A by linarith)
       (f:=g) (by dsimp [g]; fun_prop) (show u∈Set.Icc (g 0) (g (3*A)) from
         ⟨by dsimp [g]; linarith,hhi⟩)
     exact ⟨z,⟨by linarith [hz.1],hz.2⟩,hz'⟩
   · have hsmall :|b|≤σ/10:=by nlinarith [j1 hA (j16 b)]
     have hlinear:σ*9/10≤|a|:=by
       nlinarith [sq_abs a,sq_abs b,mul_self_le_mul_self (j16 b) hsmall,j16 a]
     have herr :|b*((3*A)^2-1)|≤A*σ:=by
       rw [j57,j19 (by linarith:0≤(3*A)^2-1)]
       nlinarith [j0 hb (show 0≤A by linarith),
         j12 (j8 A) (j16 b),j16 b]
     have hlin:=j0 hlinear (show 0≤A by linarith)
     apply intermediate_value_Icc (show -(3*A)≤3*A by linarith) (f:=g) (by dsimp [g]; fun_prop)
     constructor <;> dsimp [g] <;> nlinarith [(abs_le.mp herr).1,(abs_le.mp herr).2,
       j12 (show 0≤A by linarith) hσ.le]
 obtain ⟨z,hz,he⟩:=hex
 have hz':=abs_le.mpr hz
 by_cases ha:0≤a
 · exact ⟨z,hz',by simpa [g,j19 ha] using he⟩
 · exact ⟨-z,by simpa using hz',by dsimp [g] at he; rw [abs_of_neg (lt_of_not_ge ha)] at he; linarith only [he]⟩
theorem k168 {A:ℝ} (hA:1≤A) :
   ∃ c:ℝ,0< c∧∀ a b σ u ε:ℝ,0< σ→σ^2=a^2+2*b^2→
     (0≤b∨10*A*|b|≤σ)→0≤u→ u≤A*σ→0< ε→ε≤σ→
     c*(ε/σ)≤(gaussianReal 0 1).real {z:ℝ | |a*z+b*(z^2-1)-u|≤ε}:=by
 let D:=6*A+2
 let R:=3*A+1
 have hD:1≤D:=by dsimp [D]; linarith
 have hR:0≤R:=by dsimp [R]; linarith
 let p:=gaussianPDFReal 0 1 R
 have hp:0< p:=gaussianPDFReal_pos _ _ _ one_ne_zero
 refine ⟨p/D,j75 hp (by linarith),?_⟩
 intro a b σ u ε hσ hv hb hu hu' hε hε'
 obtain ⟨t,ht,he⟩:=k167 hA hσ hv hu hu' hb
 have ha :|a|≤σ:=by nlinarith [sq_abs a,j8 b,j16 a]
 have hb' :|b|≤σ:=by nlinarith [sq_abs b,j8 a,j8 b,j16 b]
 let d:=ε/(D*σ)
 have hpos:0< D*σ:=j68 (by linarith) hσ
 have hd:0< d:=j75 hε hpos
 have hd' :d≤1:=(j15 hpos).mpr (by nlinarith [j1 hD hσ.le])
 have hdz:d*(D*σ)=ε:=div_mul_cancel₀ _ hpos.ne'
 have hzt (z:ℝ) (hz:z∈Set.Icc t (t+d)) :|z-t|≤d:=
   abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
 have hzR (z:ℝ) (hz:z∈Set.Icc t (t+d)) :|z|≤R:=by
   have hl:=abs_add_le (z-t) t
   rw [sub_add_cancel] at hl
   dsimp [R]; linarith [hzt z hz]
 have hsub:Set.Icc t (t+d) ⊆ {z:ℝ | |a*z+b*(z^2-1)-u|≤ε}:=by
   intro z hz
   change |a*z+b*(z^2-1)-u|≤ε
   rw [← he,show a*z+b*(z^2-1)-(a*t+b*(t^2-1))=(z-t)*(a+b*(z+t)) by ring,j57]
   have hzsum :|z+t|≤6*A+1:=by linarith [abs_add_le z t,hzR z hz,show R=3*A+1 by rfl]
   have hfac :|a+b*(z+t)|≤D*σ:=by
     have h:=abs_add_le a (b*(z+t))
     rw [j57] at h
     dsimp [D]
     nlinarith [j25 hb' hzsum (j16 _) hσ.le]
   exact (j25 (hzt z hz) hfac (j16 _) hd.le).trans_eq hdz
 have hlower :∀ z∈Set.Icc t (t+d),p≤gaussianPDFReal 0 1 z:=by
   intro z hz
   simp only [p,gaussianPDFReal,NNReal.coe_one,j43,sub_zero]
   apply j0 _ (by positivity)
   apply exp_le_exp.mpr
   nlinarith [mul_self_le_mul_self (j16 z) (hzR z hz),sq_abs z]
 calc
   p/D*(ε/σ)=d*p:=by dsimp [d]; field_simp
   _= ∫ _:ℝ in Set.Icc t (t+d),p:=by
     simp [Real.volume_real_Icc_of_le (show t≤t+d by linarith)]
   _≤ ∫ z in Set.Icc t (t+d),gaussianPDFReal 0 1 z:=by
     apply setIntegral_mono_on _ (integrable_gaussianPDFReal _ _).integrableOn measurableSet_Icc hlower
     exact integrableOn_const (hs:=measure_Icc_lt_top.ne)
   _=(gaussianReal 0 1).real (Set.Icc t (t+d)):=by
     rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal]
     exact integral_nonneg (gaussianPDFReal_nonneg _ _)
   _≤_:=measureReal_mono hsub
end KSSS
namespace KSSS
open MeasureTheory
noncomputable def k169 (B:ℕ) (t:ℝ):ℝ:=
 (∑ a∈Finset.range B,Real.cos (a*t))^2+(∑ a∈Finset.range B,Real.sin (a*t))^2
theorem k170 (B:ℕ) (t:ℝ):0≤k169 B t:=
 add_nonneg (j8 _) (j8 _)
private lemma k171 (B:ℕ) (t d:ℝ) :
   k169 B t*Real.cos d =
     ∑ a∈Finset.range B, ∑ b∈Finset.range B,Real.cos (d+a*t-b*t):=by
 simp only [Real.cos_sub,Real.cos_add,Real.sin_add,add_mul,sub_mul]
 simp only [j11,j28,← j3]
 simp only [j24,← j3,← j20]
 unfold k169
 ring
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
private theorem k172 (a b:ℝ) :
   ‖∫ x:ℝ,Complex.exp (((a*x+b*x^2:ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1‖^4 *
     (1+2*(a^2+2*b^2))≤1:=by
 rw [k124]
 let D:=1+4*b^2
 have hD:0< D:=by dsimp [D]; positivity
 have hs:(Real.sqrt (Real.sqrt D))^4=D:=by
   rw [show (4:ℕ)=2*2 by decide,pow_mul,j70 (j48 _),j70 hD.le]
 rw [div_pow,hs,← Real.exp_nat_mul]
 push_cast
 rw [show (4:ℝ)*(-a^2/(2+8*b^2))= -(2*a^2/D) by
   dsimp [D]; field_simp; ring,Real.exp_neg]
 have hh:=add_one_le_exp (2*a^2/D)
 have hE:=exp_pos (2*a^2/D)
 rw [inv_div_left,inv_mul_eq_div,j15 (j68 hD hE)]
 have h':=j1 hh hD.le
 rw [add_mul,div_mul_cancel₀ _ hD.ne'] at h'
 dsimp [D] at *
 linarith
theorem k173 {ι:Type*} [Fintype ι] (a b:ι→ℝ)
   (hv : ∑ i,((a i)^2+2*(b i)^2)=1)
   (hmax :∀ i,(a i)^2+2*(b i)^2≤1/4) (t:ℝ) :
   ‖∫ x:ι→ℝ,Complex.exp (((t* ∑ i,(a i*x i+b i*(x i)^2):ℝ):ℂ)*Complex.I)
       ∂Measure.pi (fun _ => gaussianReal 0 1)‖≤(1+t^2/2)⁻¹:=by
 classical
 let k (i:ι) (x:ℝ):=Complex.exp (((t*a i*x+t*b i*x^2:ℝ):ℂ)*Complex.I)
 have he (x:ι→ℝ):Complex.exp (((t* ∑ i,(a i*x i+b i*(x i)^2):ℝ):ℂ)*Complex.I) =
     ∏ i,k i (x i):=by
   unfold k
   rw [← Complex.exp_sum, ← j20, ← ofReal_sum,j3]
   congr 3
   apply j7 rfl
   intro i _
   ring
 simp_rw [he]
 rw [integral_fintype_prod_eq_prod,norm_prod]
 let v i:=(a i)^2+2*(b i)^2
 let D:=1+t^2/2
 have hD:0< D:=by dsimp [D]; positivity
 have hfac (i) : ‖∫ x,k i x ∂gaussianReal 0 1‖≤(D^(v i))⁻¹:=by
   have hh:=k172 (t*a i) (t*b i)
   have hber:=rpow_one_add_le_one_add_mul_self (s:=t^2/2) (by nlinarith [j8 t])
     (show 0≤4*v i by dsimp [v]; positivity) (show 4*v i≤1 by dsimp [v]; linarith [hmax i])
   have hpow:(D^(v i))^4≤1+2*((t*a i)^2+2*(t*b i)^2):=by
     rw [← j35, ← j59 hD.le]
     dsimp only [D,v]
     push_cast
     dsimp only [v] at hber
     rw [j60 ((a i)^2+2*(b i)^2) 4]
     convert hber using 1; ring
   rw [← one_div,j42 (j21 hD _)]
   apply le_of_pow_le_pow_left₀ (n:=4) (by norm_num) (by norm_num)
   rw [one_pow,j50]
   exact (j0 hpow (by positivity)).trans hh
 calc
   _≤ ∏ i,(D^(v i))⁻¹:=prod_le_prod (fun _ _ => j38 _) (fun i _ => hfac i)
   _=_:=by rw [prod_inv_distrib, ← Real.rpow_sum_of_pos hD,show ∑ i,v i=1 from hv,rpow_one]
theorem k174 {A:ℝ} (hA:1≤A) :
   ∃ c:ℝ,0< c∧∀ {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
     [IsProbabilityMeasure μ] (Y:Ω→ℝ) (_:Measurable Y) (a b σ u ε R:ℝ),
     0< σ→σ^2=a^2+2*b^2→(0≤b∨10*A*|b|≤σ)→
     0≤u→ u+R≤A*σ→0< ε→ε≤σ→
     c*(ε/σ)*μ.real (Y ⁻¹' Set.Icc (-R) 0)≤(μ.prod (gaussianReal 0 1)).real
       {p:Ω × ℝ | |Y p.1+(a*p.2+b*(p.2^2-1))-u|≤ε}:=by
 obtain ⟨c,hc,hl⟩:=k168 hA
 refine ⟨c,hc,?_⟩
 intro Ω _ μ _ Y hY a b σ u ε R hσ hv hb hu hR hε hε'
 let E:=Y ⁻¹' Set.Icc (-R) 0
 let T:= {p:Ω × ℝ | |Y p.1+(a*p.2+b*(p.2^2-1))-u|≤ε}
 let ν:=gaussianReal 0 1
 have hE:MeasurableSet E:=hY measurableSet_Icc
 have hT:MeasurableSet T:=by dsimp [T]; measurability
 have hsec (y:Ω) (hy:y∈E) :
     ENNReal.ofReal (c*(ε/σ))≤ν (Prod.mk y ⁻¹' T):=by
   have h:=hl a b σ (u-Y y) ε hσ hv hb (by linarith [hy.2]) (by linarith [hy.1]) hε hε'
   apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
   have heq:(Prod.mk y ⁻¹' T)= {z:ℝ | |a*z+b*(z^2-1)-(u-Y y)|≤ε}:=by
     ext z
     change (|Y y+(a*z+b*(z^2-1))-u|≤ε)↔(|a*z+b*(z^2-1)-(u-Y y)|≤ε)
     ring_nf
   rw [heq]; exact h
 apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
 rw [ENNReal.ofReal_mul (by positivity),ofReal_measureReal]
 change ENNReal.ofReal (c*(ε/σ))*μ E≤μ.prod ν T
 rw [Measure.prod_apply hT,← setLIntegral_const]
 exact (setLIntegral_mono' hE hsec).trans (setLIntegral_le_lintegral _ _)
end KSSS
namespace KSSS
private lemma rank_pivot {n r:ℕ} (A:Matrix (Fin n) (Fin n) ℝ)
   (rowOK colOK:Finset (Fin n)) (red:Finset (Fin n × Fin n))
   (hsing :∀ f g:Fin (r+1)→ Fin n,(∀ i j,(f i,g j) ∉ red)→
     (A.submatrix f g).det=0) :
   ∃ k≤r,∃ f g:Fin k→ Fin n,
     (∀ i,f i∈rowOK)∧(∀ j,g j∈colOK)∧
     ∀ u∈rowOK,∀ v∈colOK,(∀ i,(f i,v) ∉ red)→(∀ j,(u,g j) ∉ red)→
       (u,v) ∉ red→ A u v =
       ((A.submatrix id g*(A.submatrix f g)⁻¹)*A.submatrix f id) u v:=by
 classical
 let P (k:ℕ):=∃ f g:Fin k→ Fin n,(∀ i,f i∈rowOK)∧(∀ j,g j∈colOK)∧
   (∀ i j,(f i,g j) ∉ red)∧(A.submatrix f g).det ≠ 0
 let S:=(Finset.range (r+1)).filter P
 have h0:0∈S:=j2.mpr ⟨by simp,Fin.elim0,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),
   (fun i => Fin.elim0 i),by simp⟩
 let k:=S.max' ⟨0,h0⟩
 obtain ⟨hk,hp⟩:=j2.mp (S.max'_mem ⟨0,h0⟩)
 change k∈Finset.range (r+1) at hk
 have hkr:k≤r:=by simpa [Nat.lt_succ_iff] using hk
 obtain ⟨f,g,hf,hg,hgreen,hdet⟩:=hp
 refine ⟨k,hkr,f,g,hf,hg,?_⟩
 intro u hu v hv hc hr huv
 let F:=Sum.elim f (fun _:Unit => u)
 let G:=Sum.elim g (fun _:Unit => v)
 let e:Fin (k+1) ≃ (Fin k ⊕ Unit):=(Fintype.equivFinOfCardEq (by simp)).symm
 have hall :∀ i j,(F i,G j) ∉ red:=by
   intro i j; cases i <;> cases j <;> first | apply hgreen | apply hc | apply hr | exact huv
 have hs:(A.submatrix (F ∘ e) (G ∘ e)).det=0:=by
   by_cases he:k=r
   · have hs' (s:ℕ) (he' :s=r) :∀ f g:Fin (s+1)→ Fin n,
         (∀ i j,(f i,g j) ∉ red)→(A.submatrix f g).det=0:=by subst s; exact hsing
     exact hs' k he _ _ (fun i j => hall _ _)
   · by_contra h
     have hP:P (k+1):=⟨_,_,fun i => by
       cases e i <;> first | apply hf | exact hu,
       fun i => by cases e i <;> first | apply hg | exact hv,
       fun i j => hall (e i) (e j),h⟩
     have hm:=S.le_max' (k+1) (j2.mpr ⟨j61.mpr (by omega),hP⟩)
     change k+1≤k at hm; omega
 let M:=A.submatrix f g
 let L:Matrix Unit (Fin k) ℝ:=fun _ j => A u (g j)
 let H:Matrix (Fin k) Unit ℝ:=fun i _ => A (f i) v
 let D:Matrix Unit Unit ℝ:=fun _ _ => A u v
 have heq:A.submatrix F G=Matrix.fromBlocks M H L D:=by
   ext i j; cases i <;> cases j <;> rfl
 have hd:(Matrix.fromBlocks M H L D).det=0:=by
   rw [← heq,← Matrix.det_submatrix_equiv_self e]
   exact hs
 let:=Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hdet)
 rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv,Matrix.det_unique (D-L*M⁻¹*H)] at hd
 have hzero:=(mul_eq_zero.mp hd).resolve_left hdet
 change A u v - ((L*M⁻¹)*H) () ()=0 at hzero
 exact sub_eq_zero.mp hzero
private lemma k176 {ι κ:Type*} [Fintype κ] [DecidableEq κ]
   (S:Finset ι) (f:ι→κ) {h:ℝ} (hh:0≤h) :
   let fiber k:=S.filter (fun i => f i=k)
   ((S.filter (fun i => ((fiber (f i)).card:ℝ)≤h)).card:ℝ)≤Fintype.card κ*h:=by
 classical
 intro fiber
 let small:=S.filter (fun i => ((fiber (f i)).card:ℝ)≤h)
 have hcount:=card_eq_sum_card_fiberwise (s:=small) (t:=Finset.univ)
   (fun i _ => j22 (f i))
 change (small.card:ℝ)≤_
 rw [hcount,j53]
 calc
   _≤ ∑ _k:κ,h:=by
     apply j6
     intro k _
     by_cases hk:((fiber k).card:ℝ)≤h
     · exact (j29.mpr (j40 (Finset.filter_subset_filter _ (j18 _ _)))).trans hk
     · have he:small.filter (fun i => f i=k)= ∅:=by
         apply Finset.eq_empty_iff_forall_notMem.mpr
         intro i hi
         obtain ⟨his,he⟩:=j2.mp hi
         exact hk (he ▸ (j2.mp his).2)
       rw [he]; simpa using hh
   _=_:=by simp
private lemma k177 {ι κ:Type*} [Fintype ι] [DecidableEq ι] (π:κ→ι) (R:Finset κ) {h:ℝ}
   (hh:0< h) (hR:(R.card:ℝ)≤h^2) :
   ((Finset.univ.filter (fun i => h< ((R.filter (fun p => π p=i)).card:ℝ))).card:ℝ)≤h:=by
 classical
 let w i:ℝ:=(R.filter fun p => π p=i).card
 let B:=Finset.univ.filter (fun i => h< w i)
 have hsum:=card_eq_sum_card_fiberwise (s:=R) (t:=Finset.univ)
   (fun p _ => j22 (π p))
 have he : ∑ i,w i=(R.card:ℝ):=by dsimp [w]; exact_mod_cast hsum.symm
 have hle:(B.card:ℝ)*h≤R.card:=by
   calc
     _= ∑ _i∈B,h:=by simp
     _≤ ∑ i∈B,w i:=j6 (fun i hi => (j2.mp hi).2.le)
     _≤_:=(sum_le_univ_sum_of_nonneg (fun i => j4 _)).trans_eq he
 change (B.card:ℝ)≤h
 exact le_of_mul_le_mul_right (hle.trans (by simpa [pow_two] using hR)) hh
private lemma rank_trim {ι κ:Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
   {k:ℕ} (H:Finset ι) (E:Fin k→ Finset ι) (f:ι→κ) {h:ℝ} (hh:0≤h)
   (hH:(H.card:ℝ)≤h) (hE :∀ j,((E j).card:ℝ)≤h) :
   ∃ S:Finset ι,(Sᶜ.card:ℝ)≤(1+k+(Fintype.card κ:ℝ))*h∧
     (∀ i∈S,i ∉ H∧∀ j,i ∉ E j)∧
     ∀ i∈S,h< ((S.filter (fun i' => f i'=f i)).card:ℝ):=by
 classical
 let B:=H ∪ Finset.univ.biUnion E
 let T:=Bᶜ
 let w a:ℝ:=(T.filter (fun i => f i=a)).card
 let small:=T.filter (fun i => w (f i)≤h)
 let S:=T \ small
 have hsmall:(small.card:ℝ)≤Fintype.card κ*h:=k176 T f hh
 have hbig:(B.card:ℝ)≤h+k*h:=by
   have h₁:=(card_union_le H (Finset.univ.biUnion E)).trans
     (Nat.add_le_add_left card_biUnion_le _)
   have h₂:=j6 (s:=Finset.univ) (fun (j:Fin k) _ => hE j)
   simp only [j23,j47,j44,j17] at h₂
   exact (j29 (α:=ℝ).mpr h₁).trans (by push_cast; linarith)
 have hcomp:Sᶜ ⊆ B ∪ small:=by
   intro i hi
   by_contra! hn
   have hn':=Finset.notMem_union.mp hn
   exact (Finset.mem_compl.mp hi) (j13.mpr ⟨Finset.mem_compl.mpr hn'.1,hn'.2⟩)
 refine ⟨S,?_,?_,?_⟩
 · have h₁:=j29 (α:=ℝ).mpr ((j40 hcomp).trans (card_union_le _ _))
   push_cast at h₁
   linarith
 · intro i hi
   have hn:=Finset.mem_compl.mp (j13.mp hi).1
   refine ⟨fun hx => hn (Finset.mem_union_left _ hx),fun j hx => ?_⟩
   exact hn (Finset.mem_union_right _ (j74.mpr ⟨j,j22 _,hx⟩))
 · intro i hi
   obtain ⟨ht,hs⟩:=j13.mp hi
   have hgood:h< w (f i):=lt_of_not_ge (fun he => hs (j2.mpr ⟨ht,he⟩))
   have hsub:T.filter (fun i' => f i'=f i) ⊆ S.filter (fun i' => f i'=f i):=by
     intro j hj
     obtain ⟨hj,hf⟩:=j2.mp hj
     exact j2.mpr ⟨j13.mpr ⟨hj,fun hm =>
       (not_le_of_gt hgood) (hf ▸ (j2.mp hm).2)⟩,hf⟩
   exact hgood.trans_le (j29.mpr (j40 hsub))
theorem rank_init (n r:ℕ) (A:Fin n→ Fin n→ Bool) (red:Finset (Fin n × Fin n))
   (h:ℝ) (hh:0< h) (hb:(red.card:ℝ)≤h^2)
   (hsing :∀ f g:Fin (r+1)→ Fin n,(∀ i j,(f i,g j) ∉ red)→
     Matrix.det (fun i j => if A (f i) (g j) then (1:ℝ) else 0)=0) :
   ∃ Q:Matrix (Fin n) (Fin n) ℝ,Q.rank≤r∧(∀ u v,Q u v=0∨Q u v=1)∧
     ((Finset.univ.filter (fun p:Fin n × Fin n => Q p.1 p.2 ≠ if A p.1 p.2 then 1 else 0)).card:ℝ)
       ≤2*(1+r+(2:ℝ)^r)*h*n+red.card:=by
 classical
 let M:Matrix (Fin n) (Fin n) ℝ:=fun i j => if A i j then 1 else 0
 let fiber (π:Fin n × Fin n→ Fin n) i:=red.filter (fun p => π p=i)
 let heavy (π:Fin n × Fin n→ Fin n):=Finset.univ.filter (fun i => h< ((fiber π i).card:ℝ))
 have hheavy π:((heavy π).card:ℝ)≤h:=k177 π red hh hb
 have hlight π i (hi:i∈(heavy π)ᶜ):((fiber π i).card:ℝ)≤h:=le_of_not_gt
   (fun hl => Finset.mem_compl.mp hi (j2.mpr ⟨j22 _,hl⟩))
 obtain ⟨k,hk,f,g,hf,hg,he⟩:=rank_pivot M (heavy Prod.fst)ᶜ (heavy Prod.snd)ᶜ red hsing
 let fr u (j:Fin k):=A u (g j)
 let fc v (i:Fin k):=A (f i) v
 obtain ⟨I,hI,hi,hfi⟩:=rank_trim (heavy Prod.fst) (fun j => (fiber Prod.snd (g j)).image Prod.fst)
   fr hh.le (hheavy _) (fun j => (j29.mpr card_image_le).trans (hlight _ _ (hg j)))
 obtain ⟨J,hJ,hj,hfj⟩:=rank_trim (heavy Prod.snd) (fun i => (fiber Prod.fst (f i)).image Prod.snd)
   fc hh.le (hheavy _) (fun i => (j29.mpr card_image_le).trans (hlight _ _ (hf i)))
 let L:Matrix (Fin n) (Fin k) ℝ:=fun u j => if u∈I then M u (g j) else 0
 let H:Matrix (Fin k) (Fin n) ℝ:=fun i v => if v∈J then M (f i) v else 0
 let B:=(M.submatrix f g)⁻¹
 let Q:=(L*B)*H
 have hr:Q.rank≤r:=(Matrix.rank_mul_le_left _ _).trans
   ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width L).trans (by simpa using hk)))
 have evalQ u v:Q u v= ∑ j,(∑ i,L u i*B i j)*H j v:=rfl
 have rz u v (hu:u ∉ I):Q u v=0:=by simp [evalQ,L,hu]
 have cz u v (hv:v ∉ J):Q u v=0:=by simp [evalQ,H,hv]
 have green u (hu:u∈I) v (hv:v∈J) (huv:(u,v) ∉ red):M u v=Q u v:=by
   have eqn:=he u (Finset.mem_compl.mpr (hi u hu).1) v (Finset.mem_compl.mpr (hj v hv).1)
     (fun i hmem => (hj v hv).2 i (Finset.mem_image.mpr ⟨(f i,v),j2.mpr ⟨hmem,rfl⟩,rfl⟩))
     (fun j hmem => (hi u hu).2 j (Finset.mem_image.mpr ⟨(u,g j),j2.mpr ⟨hmem,rfl⟩,rfl⟩)) huv
   simpa only [evalQ,Matrix.mul_apply,Matrix.submatrix_apply,id_eq,L,H,if_pos hu,if_pos hv,B] using eqn
 refine ⟨Q,hr,?_,?_⟩
 · intro u v
   by_cases hu:u∈I
   case neg => exact Or.inl (rz _ _ hu)
   by_cases hv:v∈J
   case neg => exact Or.inl (cz _ _ hv)
   let U:=I.filter (fun i => fr i=fr u)
   let V:=J.filter (fun j => fc j=fc v)
   have hgt:red.card< (U ×ˢ V).card:=by
     rw [Finset.card_product]
     have hlt:(red.card:ℝ)< (U.card:ℝ)*V.card:=hb.trans_lt (by
       rw [pow_two]
       exact (mul_lt_mul_of_pos_left (hfj v hv) hh).trans
         (mul_lt_mul_of_pos_right (hfi u hu) (hh.trans (hfj v hv))))
     exact_mod_cast hlt
   obtain ⟨⟨w,z⟩,hwz,hgreen⟩:=Finset.exists_mem_notMem_of_card_lt_card hgt
   obtain ⟨hw,hz⟩:=j49.mp hwz
   obtain ⟨hw',hrow⟩:=j2.mp hw
   obtain ⟨hz',hcol⟩:=j2.mp hz
   have hL i:L w i=L u i:=by simp [L,hw',hu,M,show A w (g i)=A u (g i) from congrFun hrow i]
   have hH i:H i z=H i v:=by simp [H,hz',hv,M,show A (f i) z=A (f i) v from congrFun hcol i]
   have heq:Q w z=Q u v:=by simp only [evalQ,hL,hH]
   rw [← heq, ← green _ hw' _ hz' hgreen]
   dsimp [M]; split <;> simp
 · let allV:Finset (Fin n):=Finset.univ
   have hsub:Finset.univ.filter (fun p:Fin n × Fin n => Q p.1 p.2 ≠ M p.1 p.2) ⊆
       (Iᶜ ×ˢ allV) ∪ (allV ×ˢ Jᶜ) ∪ red:=by
     rintro ⟨u,v⟩ hx
     by_cases hu:u∈I
     · by_cases hv:v∈J
       · apply Finset.mem_union_right
         by_contra hn
         exact (j2.mp hx).2 (green u hu v hv hn).symm
       · exact Finset.mem_union_left _ (Finset.mem_union_right _ (j49.mpr ⟨j22 _,Finset.mem_compl.mpr hv⟩))
     · exact Finset.mem_union_left _ (Finset.mem_union_left _ (j49.mpr ⟨Finset.mem_compl.mpr hu,j22 _⟩))
   have hsum:=(j40 hsub).trans ((card_union_le _ _).trans
     (Nat.add_le_add_right (card_union_le _ _) _))
   simp only [Finset.card_product,allV,j47,j44] at hsum
   simp only [Fintype.card_fun,Fintype.card_bool,j44,Nat.cast_pow,j72] at hI hJ
   have hcoef:(1+(k:ℝ)+2^k)*h≤(1+(r:ℝ)+2^r)*h:=by
     apply j1 _ hh.le
     gcongr; norm_num
   have hsum':=j29 (α:=ℝ).mpr hsum
   push_cast at hsum'
   nlinarith only [hsum',j1 (hI.trans hcoef) (j4 (α:=ℝ) n),
     j1 (hJ.trans hcoef) (j4 (α:=ℝ) n)]
theorem rank_close (r:ℕ) :∃ C:ℝ,0< C∧∀ n:ℕ,
   ∀ (A:Fin n→ Fin n→ Bool) (B:Matrix (Fin n) (Fin n) ℝ) (ε:ℝ),
   0< ε→ B.rank≤r→
   (∑ p:Fin n × Fin n,(B p.1 p.2 - (if A p.1 p.2 then 1 else 0))^2)≤ε*n^2→
   ∃ Q:Matrix (Fin n) (Fin n) ℝ,Q.rank≤r∧(∀ u v,Q u v=0∨Q u v=1)∧
     (∑ p:Fin n × Fin n,(Q p.1 p.2 - (if A p.1 p.2 then 1 else 0))^2)≤C*Real.sqrt ε*n^2:=by
 classical
 obtain ⟨τ,hτ,hgreen⟩:=k123 r
 let c:=2*(1+(r:ℝ)+(2:ℝ)^r)
 have hc:0< c:=by dsimp [c]; positivity
 refine ⟨(c+1)/τ,j75 (by linarith) hτ,?_⟩
 intro n A B ε hε hr herr
 by_cases hn:n=0
 · subst n; exact ⟨0,by simp,by simp,by simp⟩
 let M:Matrix (Fin n) (Fin n) ℝ:=fun u v => if A u v then 1 else 0
 let d (p:Fin n × Fin n):=B p.1 p.2-M p.1 p.2
 let red:=Finset.univ.filter (fun p => τ≤|d p|)
 let h:=Real.sqrt ε*n/τ
 have hh:0< h:=j75 (j68 (sqrt_pos.mpr hε) (by exact_mod_cast Nat.pos_of_ne_zero hn)) hτ
 have he:(red.card:ℝ)*τ^2≤ε*n^2:=by
   calc
     _= ∑ _p∈red,τ^2:=by simp
     _≤ ∑ p∈red,(d p)^2:=j6 (fun p hp => by
       have h:=mul_self_le_mul_self hτ.le (j2.mp hp).2
       nlinarith only [h,sq_abs (d p)])
     _≤_:=(sum_le_univ_sum_of_nonneg (fun p => j8 (d p))).trans herr
 have hsq:h^2*τ^2=ε*n^2:=by
   rw [← j50,show h*τ=Real.sqrt ε*n from div_mul_cancel₀ _ hτ.ne',j50,j70 hε.le]
 obtain ⟨Q,hQ,hbin,hedit⟩:=rank_init n r A red h hh (le_of_mul_le_mul_right (he.trans_eq hsq.symm) (sq_pos_of_pos hτ)) (by
   intro f g hclean
   exact hgreen B hr f g (fun i j => A (f i) (g j)) (fun i j => lt_of_not_ge
     (fun hbad => hclean i j (j2.mpr ⟨j22 _,hbad⟩))))
 have hred:(red.card:ℝ)≤h*n:=by
   by_cases hn' :h≤n
   · have h₁:=le_of_mul_le_mul_right (he.trans_eq hsq.symm) (sq_pos_of_pos hτ)
     exact h₁.trans (by rw [pow_two]; gcongr)
   · have hc:(red.card:ℝ)≤n*n:=by exact_mod_cast (show red.card≤n*n by simpa using red.card_le_univ)
     exact hc.trans (j1 (le_of_not_ge hn') (j4 _))
 refine ⟨Q,hQ,hbin,?_⟩
 have hdiff (p:Fin n × Fin n) :
     (Q p.1 p.2-M p.1 p.2)^2=if Q p.1 p.2 ≠ M p.1 p.2 then 1 else 0:=by
   rcases hbin p.1 p.2 with he|he <;> cases hA:A p.1 p.2 <;> norm_num [M,he,hA]
 change (∑ p:Fin n × Fin n,(Q p.1 p.2-M p.1 p.2)^2)≤_
 simp_rw [hdiff, ← sum_filter]
 simp only [j23,j17,j43]
 calc
   _≤c*h*n+red.card:=hedit
   _≤(c+1)*h*n:=by linarith
   _=_:=by dsimp [h]; ring
private theorem k181 (m D:ℕ) (bad:Finset (Fin m × Fin m)) (h:ℝ)
   (hh:0< h) (hs:(bad.card:ℝ)≤h^2) (hm:D*(1+2*h)+2*h< m) :
   ∃ S:Finset (Fin m),S.card=D∧∀ i∈S,∀ j∈S,i ≠ j→(i,j) ∉ bad:=by
 classical
 let F (π:Fin m × Fin m→ Fin m) i:=bad.filter (fun p => π p=i)
 let H (π:Fin m × Fin m→ Fin m):=Finset.univ.filter (fun i => h< ((F π i).card:ℝ))
 let B:=H Prod.fst ∪ H Prod.snd
 have hH π:((H π).card:ℝ)≤h:=k177 π bad hh hs
 have hB:(B.card:ℝ)≤2*h:=by
   have hu:=j29 (α:=ℝ).mpr (card_union_le (H Prod.fst) (H Prod.snd))
   dsimp [B]; push_cast at hu; linarith [hH Prod.fst,hH Prod.snd]
 let N i:=(F Prod.fst i).image Prod.snd ∪ (F Prod.snd i).image Prod.fst
 have hN i (hi:i ∉ B):((N i).card:ℝ)≤2*h:=by
   have hl π (hp:i ∉ H π):((F π i).card:ℝ)≤h:=
     le_of_not_gt (fun he => hp (j2.mpr ⟨j22 _,he⟩))
   have hh:=(card_union_le _ _).trans (Nat.add_le_add
     (card_image_le (f:=Prod.snd) (s:=F Prod.fst i)) (card_image_le (f:=Prod.fst) (s:=F Prod.snd i)))
   change ((N i).card:ℝ)≤_
   have hh':=j29 (α:=ℝ).mpr hh
   push_cast at hh'
   dsimp only [N]; linarith [hl _ (Finset.notMem_union.mp hi).1,hl _ (Finset.notMem_union.mp hi).2]
 have aux (k:ℕ) (hk:k≤D) :∃ S:Finset (Fin m),S.card=k∧(∀ i∈S,i ∉ B)∧
     ∀ i∈S,∀ j∈S,i ≠ j→(i,j) ∉ bad:=by
   induction k with
   | zero => exact ⟨∅,by simp,by simp,by simp⟩
   | succ k ih =>
     obtain ⟨S,hS,hdis,hpairs⟩:=ih (by omega)
     let E:=S ∪ B ∪ S.biUnion N
     have hc:(E.card:ℝ)≤k+2*h+k*(2*h):=by
       have h₁:=(card_union_le (S ∪ B) (S.biUnion N)).trans
         (Nat.add_le_add (card_union_le _ _) card_biUnion_le)
       have h₂:=j6 (s:=S) (fun i hi => hN i (hdis i hi))
       simp only [j23,j17,hS] at h₂
       exact (j29 (α:=ℝ).mpr h₁).trans (by push_cast; rw [hS]; linarith)
     have hm' :E.card< (Finset.univ:Finset (Fin m)).card:=by
       simp only [j47,j44]
       have hkd:(k:ℝ)≤D:=by exact_mod_cast (show k≤D by omega)
       exact_mod_cast (show (E.card:ℝ)< m by nlinarith [j1 hkd hh.le])
     obtain ⟨v,_,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card hm'
     obtain ⟨hv₁,hvN⟩:=Finset.notMem_union.mp hv
     obtain ⟨hvS,hvB⟩:=Finset.notMem_union.mp hv₁
     have hsep (i) (hi:i∈S):(i,v) ∉ bad∧(v,i) ∉ bad:=by
       have hnot:v ∉ N i:=fun hv => hvN (j74.mpr ⟨i,hi,hv⟩)
       exact ⟨fun he => hnot (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i,v),j2.mpr ⟨he,rfl⟩,rfl⟩)),
         fun he => hnot (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v,i),j2.mpr ⟨he,rfl⟩,rfl⟩))⟩
     refine ⟨insert v S,by simp [hvS,hS],?_,?_⟩
     · intro i hi
       exact (j64.mp hi).elim (fun he => he ▸ hvB) (hdis i)
     · intro i hi j hj hne
       rcases j64.mp hi with e|hi'
       · subst i
         exact (hsep j ((j64.mp hj).resolve_left (Ne.symm hne))).2
       · rcases j64.mp hj with e|hj'
         · subst j; exact (hsep i hi').1
         · exact hpairs i hi' j hj' hne
 obtain ⟨S,hS,_,hgood⟩:=aux D le_rfl
 exact ⟨S,hS,hgood⟩
theorem k182 {D k r t:ℕ} (Q:Fin D→ Fin D→ Matrix (Fin k) (Fin k) ℝ)
   (hr :∀ i j,(Q i j).rank≤r)
   (hb :∀ i j u v,Q i j u v=0∨Q i j u v=1)
   (ht:((2^r)*(2^r))^D*t≤k) :
   ∃ W:Fin D→ Finset (Fin k),(∀ i,(W i).card=t)∧
     ∀ i j,∀ u∈W i,∀ u'∈W i,∀ v∈W j,∀ v'∈W j,Q i j u v=Q i j u' v':=by
 classical
 choose p q hp using fun i j => k166 (Q i j) (hr i j) (hb i j)
 let label (i:Fin D) (u:Fin k) (j:Fin D):=(p i j u,q j i u)
 have hpick (i:Fin D) :∃ W:Finset (Fin k),W.card=t∧∀ u∈W,∀ v∈W,label i u=label i v:=by
   obtain ⟨y,hy⟩:=Fintype.exists_le_card_fiber_of_mul_le_card (label i) (n:=t) (by simpa using ht)
   obtain ⟨W,hW,hsize⟩:=Finset.exists_subset_card_eq hy
   exact ⟨W,hsize,fun u hu v hv => (j2.mp (hW hu)).2.trans (j2.mp (hW hv)).2.symm⟩
 choose W hsize hw using hpick
 refine ⟨W,hsize,?_⟩
 intro i j u hu u' hu' v hv v' hv'
 exact hp i j u u' v v' (j36 Prod.fst (congrFun (hw i u hu u' hu') j))
   (j36 Prod.snd (congrFun (hw j v hv v' hv') i))
private theorem k183 (r:ℕ) :∃ C:ℝ,0< C∧∀ n:ℕ,
   ∀ (A:Fin n→ Fin n→ Bool) (B:Matrix (Fin n) (Fin n) ℝ) {ε:ℝ},
     0< ε→ B.rank≤r→
     (∑ p:Fin n × Fin n,(B p.1 p.2 - (if A p.1 p.2 then 1 else 0))^2)≤ε*n^2→
     ∃ Q:Matrix (Fin n) (Fin n) ℝ,Q.rank≤r∧(∀ u v,Q u v=0∨Q u v=1)∧
       ((Finset.univ.filter (fun p:Fin n × Fin n => Q p.1 p.2 ≠ if A p.1 p.2 then 1 else 0)).card:ℝ)
         ≤C*Real.sqrt ε*n^2:=by
 classical
 obtain ⟨C,hC,h⟩:=rank_close r
 refine ⟨C,hC,?_⟩
 intro n A B ε hε hr he
 obtain ⟨Q,hQ,hbin,herr⟩:=h n A B ε hε hr he
 refine ⟨Q,hQ,hbin,?_⟩
 rw [card_filter,j53]
 apply j41 _ herr
 apply j6
 intro p _
 rcases hbin p.1 p.2 with e|e <;> cases h:A p.1 p.2 <;> norm_num [e,h]
theorem k184 (r:ℕ) :∃ C:ℝ,0< C∧
   ∀ (m k D t:ℕ) (A:Fin m→ Fin m→ Fin k→ Fin k→ Bool)
     (B:Fin m→ Fin m→ Matrix (Fin k) (Fin k) ℝ) {η h:ℝ},
     (∀ i j,(B i j).rank≤r)→0< k→0< t→0< η→0< h→
     D*(1+2*h)+2*h< m→((2^r)*(2^r))^D*t≤k→
     (∑ p:Fin m × Fin m, ∑ z:Fin k × Fin k,
       (B p.1 p.2 z.1 z.2 - (if A p.1 p.2 z.1 z.2 then 1 else 0))^2)≤h^2*(η*k^2)→
     ∃ (f:Fin D ↪ Fin m) (W:Fin D→ Finset (Fin k)) (bit:Fin D→ Fin D→ Bool),
       (∀ i,(W i).card=t)∧∀ i j,i ≠ j→
         ((((W i ×ˢ W j).filter (fun z => A (f i) (f j) z.1 z.2 ≠ bit i j)).card:ℕ):ℝ)≤
           C*Real.sqrt η*k^2:=by
 classical
 obtain ⟨C,hC,hclose⟩:=k183 r
 refine ⟨C,hC,?_⟩
 intro m k D t A B η h hr hk ht hη hh hm hsize herr
 let E (p:Fin m × Fin m):= ∑ z:Fin k × Fin k,
   (B p.1 p.2 z.1 z.2 - (if A p.1 p.2 z.1 z.2 then 1 else 0))^2
 let bad:=Finset.univ.filter (fun p => η*k^2≤E p)
 have hbudget:(bad.card:ℝ)≤h^2:=by
   apply le_of_mul_le_mul_right (a:=η*(k:ℝ)^2) _ (by positivity)
   calc
     _= ∑ _p∈bad,η*(k:ℝ)^2:=by simp
     _≤ ∑ p∈bad,E p:=j6 (fun p hp => (j2.mp hp).2)
     _≤_:=(sum_le_univ_sum_of_nonneg (fun p => j52 (fun _ _ => j8 _))).trans herr
 obtain ⟨S,hS,hpairs⟩:=k181 m D bad h hh hbudget hm
 let e:=(S.equivFinOfCardEq hS).symm
 let f:Fin D ↪ Fin m:=e.toEmbedding.trans (Function.Embedding.subtype _)
 have hgood (i j:Fin D) (hne:i ≠ j):E (f i,f j)≤η*k^2:=
   le_of_not_ge (fun he => hpairs _ (e i).property _ (e j).property (f.injective.ne hne)
     (j2.mpr ⟨j22 _,he⟩))
 have hQ (i j:Fin D) :∃ Q:Matrix (Fin k) (Fin k) ℝ,Q.rank≤r∧
     (∀ u v,Q u v=0∨Q u v=1)∧(i ≠ j→
     ((Finset.univ.filter (fun p:Fin k × Fin k => Q p.1 p.2 ≠ if A (f i) (f j) p.1 p.2 then 1 else 0)).card:ℝ)
         ≤C*Real.sqrt η*k^2):=by
   by_cases he:i=j
   · exact ⟨0,by simp,by simp,fun hn => (hn he).elim⟩
   obtain ⟨Q,hr',hb,he'⟩:=hclose k (A (f i) (f j)) (B (f i) (f j)) hη (hr _ _) (hgood _ _ he)
   exact ⟨Q,hr',hb,fun _ => he'⟩
 choose Q hQr hQb hQerr using hQ
 obtain ⟨W,hW,hrect⟩:=k182 Q hQr hQb hsize
 have hne (i:Fin D):(W i).Nonempty:=card_pos.mp (hW i ▸ ht)
 let w i:=(hne i).choose
 let bit i j:=decide (Q i j (w i) (w j)=1)
 have hb (i j):(if bit i j then (1:ℝ) else 0)=Q i j (w i) (w j):=by
   rcases hQb i j (w i) (w j) with he|he <;> simp [bit,he]
 refine ⟨f,W,bit,hW,?_⟩
 intro i j hij
 apply j41 _ (hQerr i j hij)
 apply j29.mpr (j40 _)
 intro p hp
 obtain ⟨hp,hp'⟩:=j2.mp hp
 obtain ⟨hu,hv⟩:=j49.mp hp
 apply j2.mpr ⟨j22 _,?_⟩
 rw [hrect i j p.1 hu (w i) (hne i).choose_spec p.2 hv (w j) (hne j).choose_spec,← hb]
 cases he:A (f i) (f j) p.1 p.2 <;> cases hbit:bit i j <;> simp_all
end KSSS
namespace KSSS
open SimpleGraph
private lemma k185 {d D:ℕ} (hD:(d+d).choose d≤D)
   (bit:Fin D→ Fin D→ Bool) :
   ∃ T:Finset (Fin D),d< T.card∧∃ c:Bool,
     ∀ i∈T,∀ j∈T,i< j→ bit i j=c:=by
 classical
 let H:=SimpleGraph.fromRel (fun i j:Fin D => i< j∧bit i j=true)
 have hedge (i j) (hij:i< j):H.Adj i j↔bit i j=true:=by
   simp [H,hij,hij.ne,not_lt_of_gt hij]
 by_contra! hn
 have small (T:Finset (Fin D)) (h:H.IsClique T∨Hᶜ.IsClique T):T.card≤d:=by
   by_contra! hT
   rcases h with ha|ha
   · obtain ⟨i,hi,j,hj,hij,hb⟩:=hn T hT true
     exact hb ((hedge _ _ hij).mp (ha hi hj hij.ne))
   · obtain ⟨i,hi,j,hj,hij,hb⟩:=hn T hT false
     exact (ha hi hj hij.ne).2 ((hedge _ _ hij).mpr (by simpa using hb))
 have hcard:=k31 H Finset.univ d d (fun T _ h => small T (Or.inl h))
   (fun T _ h => small T (Or.inr h))
 simpa using (not_lt_of_ge hD) (by simpa using hcard)
private lemma k186 {V ι:Type*} [DecidableEq V] (G:SimpleGraph V)
   (T:Finset ι) (W:ι→ Finset V) (hd:(T:Set ι).PairwiseDisjoint W)
   {t:ℕ} (hw :∀ i∈T,(W i).card=t) {e:ℝ} (he:0≤e)
   (hcross :∀ i∈T,∀ j∈T,i ≠ j→(∑ u∈W i,(degreeInto G (W j) u:ℝ))≤e) :
   2*(edgesOn G (T.biUnion W):ℝ)≤T.card*(t:ℝ)^2+(T.card:ℝ)^2*e:=by
 classical
 let X i j:ℝ:= ∑ u∈W i,(degreeInto G (W j) u:ℝ)
 have hcount:2*(edgesOn G (T.biUnion W):ℝ)= ∑ i∈T, ∑ j∈T,X i j:=by
   have H:=j36 (fun k:ℕ => (k:ℝ)) (k17 G (T.biUnion W))
   push_cast at H
   rw [H,Finset.sum_biUnion hd]
   apply j7 rfl
   intro i _
   unfold X
   rw [j31]
   apply j7 rfl
   intro u _
   simp only [k15,Finset.sum_biUnion hd,j53]
 have hdiag i (hi:i∈T):X i i≤(t:ℝ)^2:=by
   calc
     _≤ ∑ _u∈W i,(t:ℝ):=j6 (fun u _ => j29.mpr ((k14 G _ _).trans_eq (hw i hi)))
     _=_:=by simp [hw i hi,pow_two]
 have hrow i (hi:i∈T):(∑ j∈T,X i j)≤(t:ℝ)^2+T.card*e:=by
   calc
     _≤ ∑ j∈T,((if j=i then (t:ℝ)^2 else 0)+e):=by
       apply j6
       intro j hj
       split_ifs with h
       · subst j; linarith [hdiag i hi]
       · simpa using hcross i hi j hj (Ne.symm h)
     _=_:=by simp [j11,hi]
 rw [hcount]
 apply j41 (j6 hrow)
 simp only [j23,j17]
 linarith
private lemma k187 {n m k D d t:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
   (v:Fin m × Fin k ↪ Fin n) (f:Fin D ↪ Fin m) (W:Fin D→ Finset (Fin k))
   (hW :∀ i,(W i).card=t) (bit:Fin D→ Fin D→ Bool)
   {α:ℝ} (hα:0< α) (ht:2≤t) (hd:8≤α*d) (hD:(d+d).choose d≤D)
   (hdens :∀ H:SimpleGraph (Fin n),(H=G∨H=Gᶜ)→∀ U:Finset (Fin n),t≤U.card→
     α*(U.card.choose 2:ℝ)≤edgesOn H U)
   (herr :∀ i j,i ≠ j→
     ((((W i ×ˢ W j).filter (fun z => decide (G.Adj (v (f i,z.1)) (v (f j,z.2))) ≠ bit i j)).card:ℕ):ℝ)
       ≤α/8*(t:ℝ)^2):False:=by
 classical
 obtain ⟨T,hT,c,hbit⟩:=k185 hD bit
 let H:=if c then Gᶜ else G
 let e (i:Fin D):Fin k ↪ Fin n:=⟨fun x => v (f i,x),fun x y h => j36 Prod.snd (v.injective h)⟩
 let Z i:=(W i).map (e i)
 have hZ i:(Z i).card=t:=(Finset.card_map _).trans (hW i)
 have hdis:(T:Set (Fin D)).PairwiseDisjoint Z:=by
   intro i _ j _ hij
   apply Finset.disjoint_left.mpr
   intro u hui huj
   obtain ⟨x,_,hx⟩:=j33.mp hui
   obtain ⟨y,_,hy⟩:=j33.mp huj
   exact hij (f.injective (j36 Prod.fst (v.injective (hx.trans hy.symm))))
 have ordered (i) (hi:i∈T) (j) (hj:j∈T) (hij:i< j) :
     (∑ u∈Z i,(degreeInto H (Z j) u:ℝ))≤α/8*(t:ℝ)^2:=by
   apply j41 _ (herr i j hij.ne)
   simp only [Z,sum_map,k15,j53,card_filter,Finset.sum_product]
   apply j6
   intro x _
   apply j6
   intro y _
   rw [hbit i hi j hj hij]
   change ((if H.Adj (v (f i,x)) (v (f j,y)) then 1 else 0:ℕ):ℝ)≤_
   cases hc:c <;> by_cases ha:G.Adj (v (f i,x)) (v (f j,y)) <;> simp [H,hc,ha,hij.ne]
 have hcross (i) (hi:i∈T) (j) (hj:j∈T) (hne:i ≠ j) :
     (∑ u∈Z i,(degreeInto H (Z j) u:ℝ))≤α/8*(t:ℝ)^2:=by
   rcases lt_or_gt_of_ne hne with h|h
   · exact ordered i hi j hj h
   rw [← j53,k37,j53]
   exact ordered j hj i hi h
 let U:=T.biUnion Z
 have hU:U.card=T.card*t:=by simp [U,Finset.card_biUnion hdis,hZ]
 have hU' :t≤U.card:=hU ▸ Nat.le_mul_of_pos_left t (by omega)
 have hupper:=k186 H T Z hdis (fun i _ => hZ i)
   (show 0≤α/8*(t:ℝ)^2 by positivity) hcross
 change 2*(edgesOn H U:ℝ)≤_ at hupper
 have hlow:=hdens H (by cases hc:c <;> simp [H,hc]) U hU'
 have hl:=j0 (k51 (ht.trans hU')) hα.le
 rw [hU] at hlow
 rw [hU,Nat.cast_mul,j50] at hl
 have hTc:(d:ℝ)≤T.card:=j29.mpr hT.le
 have h8:8≤α*T.card:=hd.trans (j0 hTc hα.le)
 have hprod:0< (T.card:ℝ)*(t:ℝ)^2:=by
   have hTp:0< (T.card:ℝ):=j66.mpr (by omega)
   have htp:0< (t:ℝ):=j66.mpr (by omega)
   exact j68 hTp (sq_pos_of_pos htp)
 nlinarith only [hupper,hlow,hl,hprod,j1 h8 hprod.le]
end KSSS
namespace KSSS
open Filter SimpleGraph
theorem k188 {C a:ℝ} (hC:0< C) (ha:0< a) (r:ℕ) :
   ∃ c:ℝ,0< c∧∃ m₀:ℕ,∀ᶠ n:ℕ in atTop,∀ (G:SimpleGraph (Fin n))
     [DecidableRel G.Adj],RamseyGraph G C n→∀ m k:ℕ,m₀≤ m→(n:ℝ)^a≤k→
     ∀ (v:Fin m × Fin k ↪ Fin n) (B:Fin m→ Fin m→ Matrix (Fin k) (Fin k) ℝ),
     (∀ i j,(B i j).rank≤r)→ c*(m:ℝ)^2*(k:ℝ)^2≤
     ∑ p:Fin m × Fin m, ∑ z:Fin k × Fin k,
       (B p.1 p.2 z.1 z.2 - (if G.Adj (v (p.1,z.1)) (v (p.2,z.2)) then 1 else 0))^2:=by
 classical
 obtain ⟨α,hα,hdens⟩:=k42 hC (half_pos ha)
 obtain ⟨K,hK,hblock⟩:=k184 r
 obtain ⟨d,hd⟩:=exists_nat_gt (8/α)
 have hd' :8≤α*d:=by linarith [(div_lt_iff₀ hα).mp hd]
 let D:=(d+d).choose d
 let L:ℕ:=((2^r)*(2^r))^D
 have hL:0< L:=by dsimp [L]; positivity
 have hL' :0< (L:ℝ):=by exact_mod_cast hL
 let x:=α/(8*K*(2*L)^2)
 have hx:0< x:=by dsimp [x]; positivity
 let M:ℝ:=8*((D:ℝ)+1)
 have hM:0< M:=by dsimp [M]; positivity
 have hgrowth:=k140 (a:=a/2) (b:=a) (by linarith) (2*L)
 have hlarge:=((tendsto_rpow_atTop (half_pos ha)).comp
   (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
 refine ⟨x^2/M^2,by positivity,8*(D+1),?_⟩
 filter_upwards [hdens,hgrowth,hlarge] with n hdens hg hl
 intro G _ hG m k hm hk v B hr
 have hm' :M≤ m:=by dsimp [M]; exact_mod_cast hm
 have hmp:0< (m:ℝ):=hM.trans_le hm'
 let t:=k/L
 have hklt:k< (t+1)*L:=by simpa [t,Nat.mul_comm] using Nat.lt_mul_div_succ k hL
 have hklt' :(k:ℝ)< ((t:ℝ)+1)*L:=by exact_mod_cast hklt
 change 2≤(n:ℝ)^(a/2) at hl
 have hscale:(n:ℝ)^(a/2)≤t:=by
   have h':=hg.trans hk
   by_contra! hn
   nlinarith only [mul_lt_mul_of_pos_right hn hL',j1 hl hL'.le,h',hklt']
 have ht:2≤t:=by exact_mod_cast hl.trans hscale
 have ht' :1≤(t:ℝ):=by exact_mod_cast (show 1≤t by omega)
 have hkpos:0< k:=Nat.pos_of_ne_zero (fun he => by simp [t,he] at ht)
 have hkt:(k:ℝ)≤(2*L)*t:=by nlinarith [j1 ht' hL'.le]
 let h:=(m:ℝ)/M
 have hh:=j75 hmp hM
 have hroom:D*(1+2*h)+2*h< m:=by
   have hid:h*M=m:=div_mul_cancel₀ _ hM.ne'
   dsimp [M] at hid hm'
   nlinarith
 let A (i j:Fin m) (u w:Fin k):=decide (G.Adj (v (i,u)) (v (j,w)))
 by_contra! hsmall
 have he:(∑ p:Fin m × Fin m, ∑ z:Fin k × Fin k,
     (B p.1 p.2 z.1 z.2-(if A p.1 p.2 z.1 z.2 then 1 else 0))^2)≤h^2*(x^2*k^2):=by
   have hval:h^2*(x^2*k^2)=x^2/M^2*m^2*k^2:=by dsimp [h]; rw [div_pow]; ring
   simpa only [hval,A,decide_eq_true_eq] using hsmall.le
 obtain ⟨f,W,bit,hW,herr⟩:=hblock m k D t A B hr hkpos (by omega) (sq_pos_of_pos hx) hh
   hroom (Nat.mul_div_le k L) he
 apply k187 G v f W hW bit hα ht hd' (show (d+d).choose d≤D from le_rfl)
 · intro H hH U htU
   apply (hdens H _ U (hscale.trans (j29.mpr htU))).1
   rcases hH with rfl|rfl
   · exact hG
   · simpa [RamseyGraph,and_comm] using hG
 · intro i j hij
   have hb:=herr i j hij
   rw [Real.sqrt_sq hx.le] at hb
   apply hb.trans
   have hcoef:K*x*(2*L)^2=α/8:=by dsimp [x]; field_simp
   calc
     _≤K*x*((2*L)*t)^2:=j0
       (j14 (j4 _) hkt _) (j12 hK.le hx.le)
     _=_:=by rw [j50,← j24,hcoef]
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
private lemma k189 (n:ℕ) :
   (∫ x:ℝ,x^(n+2) ∂gaussianReal 0 1)=(n+1)* ∫ x:ℝ,x^n ∂gaussianReal 0 1:=by
 let g (t:ℝ):=Real.exp (t^2/2)
 have hm (k:ℕ):(∫ x:ℝ,x^k ∂gaussianReal 0 1)=iteratedDeriv k g 0:=by
   have h:=iteratedDeriv_mgf_zero (X:=fun t:ℝ => t) (μ:=gaussianReal 0 1) (by simp) k
   simpa [mgf_fun_id_gaussianReal,g] using h.symm
 have dg:deriv g=fun t => t*g t:=by
   ext t
   have hd:=(((hasDerivAt_id t).pow 2).div_const 2).exp
   simpa [g,j60] using hd.deriv
 rw [hm,hm,iteratedDeriv_succ',dg,iteratedDeriv_fun_mul (f:=fun t:ℝ => t)
   (g:=g) (by fun_prop) (by dsimp [g]; fun_prop)]
 simp_rw [iteratedDeriv_fun_id_zero]
 rw [Finset.sum_eq_single 1]
 · simp
 · intro i _ hi; simp [hi]
 · simp
private lemma k190 (n:ℕ) :
   Integrable (fun x:ℝ => x^n) (gaussianReal 0 1):=
 integrable_pow_of_mem_interior_integrableExpSet (X:=fun x:ℝ => x) (by simp) n
theorem k191 (a b:ℝ) :
   let X:=fun x:ℝ => a*x+b*(x^2-1)
   (∫ x,X x ∂gaussianReal 0 1)=0∧
   (∫ x,(X x)^2 ∂gaussianReal 0 1)=a^2+2*b^2∧
   (∫ x,(X x)^4 ∂gaussianReal 0 1)=3*a^4+60*a^2*b^2+60*b^4:=by
 intro X
 let m (n:ℕ):= ∫ x:ℝ,x^n ∂gaussianReal 0 1
 have h0:m 0=1:=by simp [m]
 have h1:m 1=0:=by simp [m]
 have hs (n:ℕ):m (n+2)=(n+1)*m n:=k189 n
 have calcPoly (c:Fin 9→ℝ) :
     (∫ x:ℝ, ∑ i,c i*x^i.val ∂gaussianReal 0 1)= ∑ i,c i*m i:=by
   rw [integral_finsetSum _ (fun i _ => (k190 i.val).const_mul _)]
   simp [m,integral_const_mul]
 have evaluate (P:ℝ→ℝ) (c:Fin 9→ℝ) (he :∀ x,P x= ∑ i,c i*x^i.val) :
     (∫ x,P x ∂gaussianReal 0 1)= ∑ i,c i*m i:=by simp_rw [he]; exact calcPoly c
 have e0:=evaluate X ![-b,a,b,0,0,0,0,0,0] (by intro x; simp [X,Fin.sum_univ_succ]; ring)
 have e2:=evaluate (fun x => (X x)^2)
   ![b^2,-2*a*b,a^2-2*b^2,2*a*b,b^2,0,0,0,0] (by intro x; simp [X,Fin.sum_univ_succ]; ring)
 have e4:=evaluate (fun x => (X x)^4)
   ![b^4,-4*a*b^3,6*a^2*b^2-4*b^4,12*a*b^3-4*a^3*b,a^4-12*a^2*b^2+6*b^4,
     4*a^3*b-12*a*b^3,6*a^2*b^2-4*b^4,4*a*b^3,b^4] (by intro x; simp [X,Fin.sum_univ_succ]; ring)
 rw [e0,e2,e4]
 simp [Fin.sum_univ_succ,h0,h1,show m 2=1 by simpa [h0] using hs 0,
   show m 3=0 by simpa [h1] using hs 1,
   show m 4=3 by norm_num [hs,h0],
   show m 5=0 by norm_num [hs,h1],
   show m 6=15 by norm_num [hs,h0],
   show m 7=0 by norm_num [hs,h1],
   show m 8=105 by norm_num [hs,h0]]; constructor <;> ring
theorem k192 {Ω:Type*} [MeasurableSpace Ω]
   (μ:Measure Ω) [IsProbabilityMeasure μ] (X:Ω→ℝ) (hm:Measurable X)
   (h₁:Integrable X μ) (h₂:Integrable (fun x => (X x)^2) μ)
   (h₃:Integrable (fun x => |X x|^3) μ) (hmean : ∫ x,X x ∂μ=0) (t:ℝ) :
   ‖(∫ x,Complex.exp (((t*X x:ℝ):ℂ)*Complex.I) ∂μ) -
     (1-((t:ℂ)^2/2)*(↑(∫ x,(X x)^2 ∂μ):ℂ))‖≤|t|^3/2* ∫ x,|X x|^3 ∂μ:=by
 let E x:=Complex.exp (((t*X x:ℝ):ℂ)*Complex.I)
 let P x:=1+((t:ℂ)*Complex.I)*(X x:ℂ) - ((t:ℂ)^2/2)*((X x)^2:ℝ)
 have hi:Integrable E μ:=(integrable_const (1:ℝ)).mono' (by dsimp [E]; fun_prop)
   (ae_of_all _ (fun x => by simp [E,Complex.norm_exp,mul_re]))
 have hp:Integrable P μ:=((integrable_const _).add (h₁.ofReal.const_mul _)).sub (h₂.ofReal.const_mul _)
 have hP : ∫ x,P x ∂μ=1-((t:ℂ)^2/2)*(↑(∫ x,(X x)^2 ∂μ):ℂ):=by
   dsimp only [P]
   rw [integral_sub ((integrable_const _).add (h₁.ofReal.const_mul _)) (h₂.ofReal.const_mul _),
     integral_add (integrable_const _) (h₁.ofReal.const_mul _),integral_const,integral_const_mul,
     integral_const_mul,integral_complex_ofReal,integral_complex_ofReal,hmean]
   simp
 have herr x : ‖E x - P x‖≤|t|^3/2*|X x|^3:=by
   let z:ℂ:=((t*X x:ℝ):ℂ)*Complex.I
   have h:=k160 z 2
   have he:(∑ j∈Finset.range (2+1),z^j / (j.factorial:ℂ))=P x:=by
     simp only [sum_range_succ,Finset.sum_range_zero,Nat.factorial_succ,Nat.factorial_zero,
       j71,Nat.cast_one,zero_add,j43,pow_zero,pow_one,div_one,
       P,z,ofReal_mul,ofReal_pow,j50,Complex.I_sq]
     ring
   rw [he] at h
   rw [show |t|^3/2*|X x|^3=(|t|^3*|X x|^3)/2 by ring]
   simpa [E,z,mul_re,j57,j50] using h
 change ‖(∫ x,E x ∂μ)-_‖≤_
 rw [← hP,← integral_sub hi hp,← integral_const_mul]
 exact norm_integral_le_of_norm_le (h₃.const_mul _) (ae_of_all _ herr)
private lemma k193 (a b:ℝ) (n:ℕ) :
   MemLp (fun x:ℝ => a*x+b*(x^2-1)) n (gaussianReal 0 1):=by
 by_cases hn:n=0
 · subst n; simp [memLp_zero_iff_aestronglyMeasurable]; fun_prop
 have hsq:MemLp (fun x:ℝ => x^2) n (gaussianReal 0 1):=by
   apply (integrable_norm_rpow_iff (by fun_prop) (by exact_mod_cast hn) (by simp)).mp
   simpa [norm_eq_abs,j19 (j8 (_:ℝ)),← pow_mul] using k190 (2*n)
 exact ((memLp_id_gaussianReal' (μ:=0) (v:=1) n (by simp)).const_mul a).add
   ((hsq.sub (memLp_const 1)).const_mul b)
private lemma k194 (a b σ:ℝ) (hσ:0≤σ) (hv:σ^2=a^2+2*b^2) :
   (∫ x:ℝ,|a*x+b*(x^2-1)|^3 ∂gaussianReal 0 1)≤8*σ^3:=by
 rcases eq_or_lt_of_le hσ with hσ|hσ
 · have ha:a=0:=by nlinarith [j8 b]
   have hb:b=0:=by nlinarith [j8 a]
   simp [ha,hb,← hσ]
 let X x:=a*x+b*(x^2-1)
 have hp (n:ℕ):Integrable (fun x => |X x|^n) (gaussianReal 0 1):=
   (k193 a b n).integrable_norm_pow'
 have h2:Integrable (fun x => (X x)^2) (gaussianReal 0 1):=by simpa using hp 2
 have h4:Integrable (fun x => (X x)^4) (gaussianReal 0 1):=by simpa only [show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using hp 4
 have he₂:=(k191 a b).2.1
 have he₄:=(k191 a b).2.2
 change (∫ x,(X x)^2 ∂_)=_ at he₂
 change (∫ x,(X x)^4 ∂_)=_ at he₄
 have hbound:=integral_mono ((hp 3).const_mul (2*σ))
   ((h2.const_mul (σ^2)).add h4) (fun x => show 2*σ*|X x|^3≤σ^2*(X x)^2+(X x)^4 by
     calc
       _≤σ^2*|X x|^2+|X x|^4:=by nlinarith only [j8 (σ*|X x|-|X x|^2)]
       _=_:=by rw [show |X x|^4=(|X x|^2)^2 by ring,sq_abs]; ring)
 change (∫ x,2*σ*|X x|^3 ∂gaussianReal 0 1)≤ ∫ x,σ^2*(X x)^2+(X x)^4 ∂gaussianReal 0 1 at hbound
 rw [integral_const_mul,integral_add (h2.const_mul _) h4,integral_const_mul,he₂,he₄] at hbound
 apply le_of_mul_le_mul_left (a:=2*σ) _ (by positivity)
 change (2*σ)*(∫ x,|X x|^3 ∂gaussianReal 0 1)≤_
 have hc:σ^4=(a^2+2*b^2)^2:=by rw [← hv]; ring
 nlinarith only [hbound,hc,show σ^2*(a^2+2*b^2)=σ^4 by rw [← hv]; ring,j45 (j8 a) 2]
private lemma k195 (a b σ t:ℝ) (hσ:0≤σ) (hv:σ^2=a^2+2*b^2) :
   ‖(∫ x:ℝ,Complex.exp (((t*(a*x+b*(x^2-1)):ℝ):ℂ)*Complex.I) ∂gaussianReal 0 1) -
     (Real.exp (-(t*σ)^2/2):ℂ)‖≤8*|t|^3*σ^3:=by
 let ν:=gaussianReal 0 1
 let I (a b:ℝ):= ∫ x:ℝ,Complex.exp (((t*(a*x+b*(x^2-1)):ℝ):ℂ)*Complex.I) ∂ν
 let P:ℂ:=1-((t:ℂ)^2/2)*(σ:ℂ)^2
 have htay (c d:ℝ) (hcd:σ^2=c^2+2*d^2) : ‖I c d-P‖≤|t|^3/2*(8*σ^3):=by
   let X x:=c*x+d*(x^2-1)
   have hm:=k191 c d
   have h2:Integrable (fun x => (X x)^2) ν:=by
     simpa only [norm_eq_abs,sq_abs] using (k193 c d 2).integrable_norm_pow'
   have hh:=k192 ν X (by dsimp [X]; fun_prop)
     (memLp_one_iff_integrable.mp (by simpa using k193 c d 1))
     h2 (k193 c d 3).integrable_norm_pow' hm.1 t
   have he₂:(∫ x,(X x)^2 ∂ν)=c^2+2*d^2:=hm.2.1
   rw [he₂,← hcd,ofReal_pow] at hh
   exact hh.trans (j0 (k194 c d σ hσ hcd) (by positivity))
 have hgauss:I σ 0=(Real.exp (-(t*σ)^2/2):ℂ):=by
   have hh:=charFun_gaussianReal (μ:=0) (v:=1) (t*σ)
   unfold I ν
   simp only [zero_mul,add_zero]
   rw [show (fun x:ℝ => Complex.exp (((t*(σ*x):ℝ):ℂ)*Complex.I)) =
     fun x:ℝ => Complex.exp (((t*σ:ℝ):ℂ)*x*Complex.I) by ext x; push_cast; ring_nf]
   rw [← charFun_apply_real,hh]
   push_cast
   simp [neg_div]
 change ‖I a b-_‖≤_
 rw [← hgauss]
 calc
   _≤ ‖I a b-P‖+‖I σ 0-P‖:=by simpa only [dist_eq_norm] using dist_triangle_right (I a b) (I σ 0) P
   _≤_:=(j63 (htay a b hv) (htay σ 0 (by ring))).trans_eq (by ring)
private lemma k196 {ι:Type*} (S:Finset ι) (f g:ι→ℂ)
   (hf :∀ i∈S, ‖f i‖≤1) (hg :∀ i∈S, ‖g i‖≤1) :
   ‖(∏ i∈S,f i) - ∏ i∈S,g i‖≤ ∑ i∈S, ‖f i-g i‖:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   have hgS : ‖∏ j∈S,g j‖≤1:=by
     rw [norm_prod]
     exact Finset.prod_le_one (fun _ _ => j38 _) (fun j hj => hg _ (Finset.mem_insert_of_mem hj))
   have hrec:=ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj))
     (fun j hj => hg _ (Finset.mem_insert_of_mem hj))
   rw [prod_insert hi,prod_insert hi,sum_insert hi]
   rw [show f i*(∏ j∈S,f j) - g i* ∏ j∈S,g j =
     (f i-g i)*(∏ j∈S,g j)+f i*((∏ j∈S,f j) - ∏ j∈S,g j) by ring]
   apply (norm_add_le ..).trans
   simp only [norm_mul]
   exact j63 (mul_le_of_le_one_right (j38 _) hgS)
     ((mul_le_of_le_one_left (j38 _) (hf i (Finset.mem_insert_self ..))).trans hrec)
theorem k197 {ι:Type*} [Fintype ι] (a b σ:ι→ℝ)
   {η:ℝ} (hσ :∀ i,0≤σ i∧σ i≤η) (hv :∀ i,(σ i)^2=(a i)^2+2*(b i)^2)
   (hvar : ∑ i,(σ i)^2=1) (t:ℝ) :
   ‖(∫ x:ι→ℝ,Complex.exp (((t* ∑ i,(a i*x i+b i*((x i)^2-1)):ℝ):ℂ)*Complex.I)
       ∂Measure.pi (fun _ => gaussianReal 0 1)) - (Real.exp (-t^2/2):ℂ)‖≤8*|t|^3*η:=by
 classical
 let k i (x:ℝ):=Complex.exp (((t*(a i*x+b i*(x^2-1)):ℝ):ℂ)*Complex.I)
 let f i:= ∫ x,k i x ∂gaussianReal 0 1
 let g i:ℂ:=Real.exp (-(t*σ i)^2/2)
 have hprod (x:ι→ℝ):Complex.exp (((t* ∑ i,(a i*x i+b i*((x i)^2-1)):ℝ):ℂ)*Complex.I) =
     ∏ i,k i (x i):=by
   unfold k
   rw [← Complex.exp_sum,← j20,← ofReal_sum,← j3]
 simp_rw [hprod]
 rw [integral_fintype_prod_eq_prod]
 have hgauss : ∏ i,g i=(Real.exp (-t^2/2):ℂ):=by
   dsimp [g]
   rw [← Complex.ofReal_prod,← exp_sum]
   congr 2
   calc
     _= ∑ i,(-t^2/2)*(σ i)^2:=j7 rfl (fun _ _ => by ring)
     _=_:=by rw [← j3,hvar,j43]
 rw [← hgauss]
 change ‖(∏ i,f i)-∏ i,g i‖≤_
 apply (k196 Finset.univ f g (fun i _ => ?_) (fun i _ => ?_)).trans
 · calc
     _≤ ∑ i,8*|t|^3*(σ i)^3:=j6 (fun i _ => k195 _ _ _ _ (hσ i).1 (hv i))
     _≤ ∑ i,(8*|t|^3*η)*(σ i)^2:=j6 (fun i _ => by
       have h:=j1 (hσ i).2 (j8 (σ i))
       nlinarith only [j0 h (show 0≤8*|t|^3 by positivity)])
     _=_:=by rw [← j3,hvar,j43]
 · apply (norm_integral_le_integral_norm _).trans
   simp only [k,norm_exp_ofReal_mul_I,integral_const,probReal_univ,one_smul,le_refl]
 · simp only [g,norm_real,norm_eq_abs,abs_exp,exp_le_one_iff]
   exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (j8 _)) (by norm_num)
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
open scoped FourierTransform SchwartzMap
private theorem k198 (μ:Measure ℝ) [IsProbabilityMeasure μ] (f:𝓢(ℝ,ℂ)) :
   (∫ x,f x ∂μ)= ∫ t,𝓕 f t*charFun μ (2*Real.pi*t):=by
 let K (x t:ℝ):=𝓕 f t*Complex.exp (((2*Real.pi*t*x:ℝ):ℂ)*Complex.I)
 have hk (x:ℝ) : ∫ t,K x t=f x:=by
   have he:=congrFun (j36 (fun g:𝓢(ℝ,ℂ) => (g:ℝ→ℂ)) (FourierTransform.fourierInv_fourier_eq (F:=𝓢(ℝ,ℂ)) f)) x
   simpa only [SchwartzMap.fourierInv_coe,Real.fourierInv_eq',RCLike.inner_apply,conj_trivial,
     smul_eq_mul,K,j60,mul_left_comm,j24] using he
 have hnorm x t : ‖K x t‖= ‖𝓕 f t‖:=by simp only [K,norm_mul,norm_exp_ofReal_mul_I,j43]
 have hi:Integrable (Function.uncurry K) (μ.prod volume):=by
   have hme:AEStronglyMeasurable (Function.uncurry K) (μ.prod volume):=by
     unfold Function.uncurry K
     fun_prop
   exact (((𝓕 f).integrable (μ:=volume)).norm.comp_snd μ).mono' hme
     (ae_of_all _ (fun p => (hnorm p.1 p.2).le))
 calc
   _= ∫ x, ∫ t,K x t ∂volume ∂μ:=by simp_rw [hk]
   _= ∫ t, ∫ x,K x t ∂μ:=integral_integral_swap hi
   _=_:=by
     apply integral_congr_ae
     filter_upwards with t
     simp only [K,integral_const_mul,charFun_apply_real,ofReal_mul,j24]
theorem k199 (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
   (f:𝓢(ℝ,ℂ)) (hΔ:Integrable (fun t:ℝ => ‖charFun μ (2*Real.pi*t)-charFun ν (2*Real.pi*t)‖)) :
   ‖(∫ x,f x ∂μ)-(∫ x,f x ∂ν)‖≤
     (∫ x, ‖f x‖)* ∫ t, ‖charFun μ (2*Real.pi*t)-charFun ν (2*Real.pi*t)‖:=by
 have hi (ξ:Measure ℝ) [IsProbabilityMeasure ξ] :
     Integrable (fun t:ℝ => 𝓕 f t*charFun ξ (2*Real.pi*t)):=by
   refine ((𝓕 f).integrable (μ:=volume)).norm.mono' (by fun_prop) ?_
   exact ae_of_all _ (fun t => by rw [norm_mul]; exact mul_le_of_le_one_right (j38 _) (norm_charFun_le_one _))
 rw [k198 μ,k198 ν,← integral_sub (hi μ) (hi ν),← integral_const_mul]
 apply norm_integral_le_of_norm_le (hΔ.const_mul _)
 filter_upwards with t
 rw [← mul_sub,norm_mul]
 apply j1 _ (j38 _)
 change ‖𝓕 (f:ℝ→ℂ) t‖≤_
 rw [fourier_real_eq_integral_exp_smul]
 apply (norm_integral_le_integral_norm _).trans
 simp only [norm_smul,norm_exp_ofReal_mul_I,j56,le_refl]
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
open scoped SchwartzMap
private theorem k200 {u:ℝ} (F:ContDiffBump u) (μ:Measure ℝ)
   [IsLocallyFiniteMeasure μ] :
   ∫ x,F x ∂μ≤μ.real (Metric.closedBall u F.rOut):=by
 let E:=Metric.closedBall u F.rOut
 have hE:MeasurableSet E:=Metric.isClosed_closedBall.measurableSet
 have hi:Integrable (E.indicator (fun _:ℝ => (1:ℝ))) μ:=
   (integrableOn_const (isCompact_closedBall _ _).measure_ne_top).integrable_indicator hE
 have hle:(⇑F:ℝ→ℝ)≤E.indicator (fun _ => (1:ℝ)):=by
   intro x
   by_cases h:x∈E
   · rw [Set.indicator_of_mem h]; exact F.le_one
   · rw [Set.indicator_of_notMem h,F.zero_of_le_dist (le_of_not_ge (fun hh => h hh))]
 have hh:=integral_mono (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) hi hle
 simpa [E,integral_indicator hE,setIntegral_const] using hh
theorem k201 {A:ℝ} (hA:1≤A) :
   ∃ c:ℝ,0< c∧∃ δ:ℝ,0< δ∧∀ (μ:Measure ℝ) [IsProbabilityMeasure μ],
   let ν:=gaussianReal 0 1
   let Δ t:= ‖charFun μ (2*Real.pi*t)-charFun ν (2*Real.pi*t)‖
   Integrable Δ→(∫ t,Δ t)≤δ→∀ u ε:ℝ,0≤u→ u≤A→0< ε→ε≤1→
     c*ε≤μ.real (Metric.closedBall u ε):=by
 obtain ⟨p,hp,hp'⟩:=k168 hA
 refine ⟨p/4,by positivity,p/8,by positivity,?_⟩
 intro μ _ ν Δ hΔ hsmall u ε hu hu' hε hε'
 let F:ContDiffBump u:=⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
 let f:𝓢(ℝ,ℂ):=(F.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap
   (Complex.ofRealCLM.contDiff.comp F.contDiff)
 have hf (x:ℝ):f x=(F x:ℂ):=rfl
 have hmass : ∫ x, ‖f x‖≤2*ε:=by
   simp_rw [hf,norm_real,norm_eq_abs,j19 (F.nonneg' _)]
   apply (k200 F volume).trans
   rw [Real.closedBall_eq_Icc,Real.volume_real_Icc_of_le (by change u-ε≤u+ε; linarith)]
   change u+ε-(u-ε)≤_; linarith
 have hnorm:=k199 μ ν f hΔ
 simp_rw [hf,integral_complex_ofReal,← ofReal_sub,norm_real,norm_eq_abs] at hnorm
 have herr:=j25 hmass hsmall (integral_nonneg (fun t => j38 _)) (by positivity:0≤2*ε)
 have hd :|(∫ x,F x ∂μ)-(∫ x,F x ∂ν)|≤2*ε*(p/8):=by
   apply hnorm.trans
   simpa only [hf,norm_real,norm_eq_abs] using herr
 let E:=Metric.closedBall u (ε/2)
 have hE:MeasurableSet E:=Metric.isClosed_closedBall.measurableSet
 have hν:p*(ε/2)≤ν.real E:=by
   have h:=hp' 1 0 1 u (ε/2) (by norm_num) (by norm_num) (Or.inl le_rfl) hu
     (by simpa using hu') (half_pos hε) (by linarith)
   simpa [ν,E,Metric.closedBall,dist_eq] using h
 have he:E.indicator (fun _:ℝ => (1:ℝ))≤F:=by
   intro x
   by_cases hx:x∈E
   · rw [Set.indicator_of_mem hx,F.one_of_mem_closedBall hx]
   · rw [Set.indicator_of_notMem hx]; exact F.nonneg
 have hl:=integral_mono ((integrable_const (μ:=ν) (1:ℝ)).indicator hE)
   (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) he
 rw [integral_indicator hE,setIntegral_const,smul_eq_mul,j43] at hl
 have hupp:=k200 F μ
 change (∫ x,F x ∂μ)≤μ.real (Metric.closedBall u ε) at hupp
 linarith [(abs_le.mp hd).1]
end KSSS
namespace KSSS
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
private lemma k202 {δ:ℝ} (hδ:0< δ) :
   ∃ η:ℝ,0< η∧η≤1/2∧
     ∫ t:ℝ,min (8*|2*Real.pi*t|^3*η) (2*(1+t^2)⁻¹)≤δ:=by
 let E (t:ℝ):=2*(1+t^2)⁻¹
 let η (n:ℕ):=1/((n:ℝ)+2)
 let F (n:ℕ) (t:ℝ):=min (8*|2*Real.pi*t|^3*η n) (E t)
 have hE:Integrable E:=integrable_inv_one_add_sq.const_mul 2
 have hpos (n):0< η n:=by dsimp [η]; positivity
 have hlim:Tendsto η atTop (𝓝 0):=by
   simpa [η] using (tendsto_add_atTop_iff_nat 2).2 (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ))
 have h:=tendsto_integral_of_dominated_convergence (F:=F) (f:=fun _ => 0) E
   (fun n => by dsimp [F,E]; fun_prop) hE (fun n => ae_of_all _ (fun t => by
     rw [norm_eq_abs,j19 (by dsimp [F,E]; exact le_min (by positivity) (by positivity))]
     exact min_le_right _ _)) (ae_of_all _ (fun t => by
       have hl:=((tendsto_const_nhds (x:=8*|2*Real.pi*t|^3)).mul hlim).min
         (tendsto_const_nhds (x:=E t))
       simpa [F,E,min_eq_left (show 0≤2*(1+t^2)⁻¹ by positivity)] using hl))
 simp only [integral_zero] at h
 obtain ⟨n,hn⟩:=(h.eventually_lt_const hδ).exists
 exact ⟨η n,hpos n,(div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [j4 (α:=ℝ) n] :(2:ℝ)≤n+2)),hn.le⟩
theorem k203 {A:ℝ} (hA:1≤A) :
   ∃ η:ℝ,0< η∧∃ c:ℝ,0< c∧
     ∀ {ι:Type*} [Fintype ι] (a b σ:ι→ℝ),
     (∀ i,0≤σ i∧σ i≤η)→(∀ i,(σ i)^2=(a i)^2+2*(b i)^2)→
     (∑ i,(σ i)^2=1)→∀ u ε:ℝ,0≤u→ u≤A→0< ε→ε≤1→
     c*ε≤(Measure.pi (fun _:ι => gaussianReal 0 1)).real
       {x | |(∑ i,(a i*x i+b i*((x i)^2-1)))-u|≤ε}:=by
 classical
 obtain ⟨c,hc,δ,hδ,htrans⟩:=k201 hA
 obtain ⟨η,hη,hhalf,hsmall⟩:=k202 hδ
 refine ⟨η,hη,c,hc,?_⟩
 intro ι _ a b σ hs hv hvar u ε hu hu' hε hε'
 let X (x:ι→ℝ):= ∑ i,(a i*x i+b i*((x i)^2-1))
 let P:=Measure.pi (fun _:ι => gaussianReal 0 1)
 let μ:=P.map X
 let ν:=gaussianReal 0 1
 have hm:Measurable X:=by dsimp [X]; fun_prop
 let:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map hm.aemeasurable
 have hφ (t:ℝ):charFun μ t= ∫ x,Complex.exp (((t*X x:ℝ):ℂ)*Complex.I) ∂P:=by
   rw [charFun_apply_real,show μ=_ from rfl,integral_map hm.aemeasurable (by fun_prop)]
   simp [ofReal_mul,j60]
 have hν (t:ℝ):charFun ν t=(Real.exp (-t^2/2):ℂ):=by simp [ν,charFun_gaussianReal,neg_div]
 have hvar' : ∑ i,((a i)^2+2*(b i)^2)=1:=by simpa only [← hv] using hvar
 have hmax (i):(a i)^2+2*(b i)^2≤1/4:=by
   rw [← hv]
   nlinarith [mul_self_le_mul_self (hs i).1 ((hs i).2.trans hhalf)]
 have habs (t:ℝ) : ‖charFun μ t‖≤(1+t^2/2)⁻¹:=by
   have he (x:ι→ℝ):Complex.exp (((t*X x:ℝ):ℂ)*Complex.I) =
       Complex.exp (((-t*∑ i,b i:ℝ):ℂ)*Complex.I) *
       Complex.exp (((t*∑ i,(a i*x i+b i*(x i)^2):ℝ):ℂ)*Complex.I):=by
     rw [← j54,← add_mul,← ofReal_add]
     congr 3
     dsimp [X]
     simp_rw [mul_sub_one,← add_sub_assoc,j28]; ring
   rw [hφ]; simp_rw [he,integral_const_mul,norm_mul,norm_exp_ofReal_mul_I,j56]
   exact k173 a b hvar' hmax t
 let Δ t:= ‖charFun μ (2*Real.pi*t)-charFun ν (2*Real.pi*t)‖
 let E (t:ℝ):=2*(1+t^2)⁻¹
 have hden (t:ℝ):(1+(2*Real.pi*t)^2/2)⁻¹≤(1+t^2)⁻¹:=by
   apply inv_anti₀ (by positivity)
   nlinarith only [j12 (show 0≤2*Real.pi^2-1 by nlinarith [pi_gt_three]) (j8 t)]
 have henv (t:ℝ):Δ t≤E t:=by
   have hng (s:ℝ) : ‖charFun ν s‖≤(1+s^2/2)⁻¹:=by
     rw [hν,norm_real,norm_eq_abs,abs_exp,neg_div,Real.exp_neg]
     exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (s^2/2)])
   have hn:=norm_sub_le (charFun μ (2*Real.pi*t)) (charFun ν (2*Real.pi*t))
   dsimp [Δ,E]
   linarith [(habs _).trans (hden t),(hng _).trans (hden t)]
 have hE:Integrable E:=integrable_inv_one_add_sq.const_mul 2
 have hd:Integrable Δ:=hE.mono' (by dsimp [Δ]; fun_prop) (ae_of_all _ (fun t => by simpa [Δ] using henv t))
 have hcomp (t:ℝ):Δ t≤8*|2*Real.pi*t|^3*η:=by
   dsimp [Δ]; rw [hφ,hν]; exact k197 a b σ hs hv hvar _
 have hi:Integrable (fun t => min (8*|2*Real.pi*t|^3*η) (E t)):=by
   apply hE.mono' (by dsimp [E]; fun_prop)
   exact ae_of_all _ (fun t => by rw [norm_eq_abs,j19 (le_min (by positivity) (by dsimp [E]; positivity))]; exact min_le_right _ _)
 have hl:=htrans μ hd ((integral_mono hd hi (fun t => le_min (hcomp t) (henv t))).trans hsmall)
   u ε hu hu' hε hε'
 rwa [measureReal_def,show μ=_ from rfl,Measure.map_apply hm Metric.isClosed_closedBall.measurableSet] at hl
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
private lemma k204 {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
   (X Y:Ω→ℝ) (hx:Measurable X) (hy:Measurable Y) (hind:IndepFun X Y μ)
   (hX :∀ n:ℕ,Integrable (fun x => (X x)^n) μ)
   (hY :∀ n:ℕ,Integrable (fun x => (Y x)^n) μ) (n:ℕ) :
   (∫ z,(X z+Y z)^n ∂μ)= ∑ i∈Finset.range (n+1),
     (∫ z,(X z)^i ∂μ)*(∫ z,(Y z)^(n-i) ∂μ)*n.choose i:=by
 have hpow (i j:ℕ):IndepFun (fun z => (X z)^i) (fun z => (Y z)^j) μ:=
   hind.comp (show Measurable (fun x:ℝ => x^i) by fun_prop) (show Measurable (fun x:ℝ => x^j) by fun_prop)
 simp_rw [add_pow]
 have hi (i:ℕ):Integrable (fun z => (X z)^i*(Y z)^(n-i)*(n.choose i:ℝ)) μ:=
   ((hpow i (n-i)).integrable_mul (hX _) (hY _)).mul_const _
 rw [integral_finsetSum _ (fun i _ => hi i)]
 apply j7 rfl
 intro i _
 rw [integral_mul_const]
 congr 1
 exact (hpow _ _).integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
private theorem k205 {Ω ι:Type*} [MeasurableSpace Ω]
   (μ:Measure Ω) [IsProbabilityMeasure μ] (X:ι→Ω→ℝ) (v:ι→ℝ)
   (hm :∀ i,Measurable (X i)) (hind:iIndepFun X μ)
   (hlp :∀ i (n:ℕ),MemLp (X i) n μ)
   (hv :∀ i,0≤v i) (h1 :∀ i, ∫ x,X i x ∂μ=0)
   (h2 :∀ i, ∫ x,(X i x)^2 ∂μ=v i)
   (h4 :∀ i, ∫ x,(X i x)^4 ∂μ≤15*(v i)^2) (S:Finset ι) :
   let Y x:= ∑ i∈S,X i x
   (∫ x,Y x ∂μ)=0∧(∫ x,(Y x)^2 ∂μ)= ∑ i∈S,v i∧
     (∫ x,(Y x)^4 ∂μ)≤15*(∑ i∈S,v i)^2:=by
 classical
 induction S using Finset.induction_on with
 | empty => simp
 | @insert i S hi ih =>
   let Y x:= ∑ j∈S,X j x
   have hY:Measurable Y:=by dsimp [Y]; fun_prop
   have hind' :IndepFun Y (X i) μ:=by
     rw [show Y= ∑ j∈S,X j by ext x; simp [Y,Finset.sum_apply]]
     exact hind.indepFun_finsetSum_of_notMem hm hi
   have hYlp (n:ℕ):MemLp Y n μ:=memLp_finsetSum S (fun j _ => hlp j n)
   have hpow (F:Ω→ℝ) (hF:Measurable F) (hl :∀ n:ℕ,MemLp F n μ) (n:ℕ) :
       Integrable (fun x => (F x)^n) μ:=by
     exact ((hl n).integrable_norm_pow').mono' (by fun_prop) (ae_of_all _ (fun x => by simp [norm_pow]))
   have he (n:ℕ):=k204 μ Y (X i) hY (hm i) hind' (hpow _ hY hYlp) (hpow _ (hm i) (hlp i)) n
   have hsum (x) : ∑ j∈insert i S,X j x=Y x+X i x:=by simp [Y,hi,add_comm]
   simp only [hsum,sum_insert hi]
   change (∫ x,Y x ∂μ)=0∧(∫ x,(Y x)^2 ∂μ)=_∧(∫ x,(Y x)^4 ∂μ)≤_ at ih
   have he1:=he 1
   have he2:=he 2
   have he4:=he 4
   norm_num [sum_range_succ,ih.1,ih.2.1,h1,h2,Nat.choose] at he1 he2 he4
   refine ⟨he1,by linarith only [he2],?_⟩
   nlinarith only [he4,h4 i,ih.2.2,
     j12 (hv i) (j52 (fun j _ => hv j):0≤ ∑ j∈S,v j)]
private lemma k206 {Ω:Type*} [MeasurableSpace Ω]
   (μ:Measure Ω) [IsProbabilityMeasure μ] (Y:Ω→ℝ) (hm:Measurable Y)
   (h1:Integrable Y μ) (h2:Integrable (fun x => (Y x)^2) μ) (h4:Integrable (fun x => (Y x)^4) μ)
   {v:ℝ} (hv:0≤v) (hv' :v≤1) (hy : ∫ x,Y x ∂μ=0)
   (hy2 : ∫ x,(Y x)^2 ∂μ=v) (hy4 : ∫ x,(Y x)^4 ∂μ≤15*v^2) :
   1/80≤μ.real (Y ⁻¹' Set.Icc (-8) 0):=by
 rcases eq_or_lt_of_le hv with hv|hv
 · have hae:=(integral_eq_zero_iff_of_nonneg (fun x => j8 (Y x)) h2).mp (hy2.trans hv.symm)
   have hall:Y ⁻¹' Set.Icc (-8) 0 =ᵐ[μ] Set.univ:=by
     filter_upwards [hae] with x hx
     change (Y x∈Set.Icc (-8) 0)=(x∈Set.univ)
     have hz:Y x=0:=by simpa using hx
     simp [hz]
   rw [measureReal_congr hall]; norm_num
 · have hs:=j70 hv.le
   have hs' :Real.sqrt v≤1:=by nlinarith [j48 v]
   have ht:=k121 μ Y hm (σ:=Real.sqrt v) (B:=16)
     (sqrt_pos.mpr hv) (by norm_num) h1 h2 h4 hy (hy2.trans hs.symm) (by
       rw [show (Real.sqrt v)^4=v^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs]]
       nlinarith [j8 v])
   norm_num at ht
   apply ht.trans
   apply measureReal_mono (Set.preimage_mono _)
   exact Set.Icc_subset_Icc (by linarith) le_rfl
private theorem k207 {A:ℝ} (hA:1≤A) :
   ∃ c:ℝ,0< c∧∀ {ι:Type*} [Fintype ι] (a b σ:ι→ℝ) (j:ι),
     (∀ i,(σ i)^2=(a i)^2+2*(b i)^2)→(∑ i,(σ i)^2=1)→
     0< σ j→(0≤b j∨10*A*|b j|≤σ j)→
     ∀ u ε:ℝ,0≤u→ u+8≤A*σ j→0< ε→ε≤σ j→
     c*(ε/σ j)≤(Measure.pi (fun _:ι => gaussianReal 0 1)).real
       {x | |(∑ i,(a i*x i+b i*((x i)^2-1)))-u|≤ε}:=by
 classical
 obtain ⟨c,hc,hconv⟩:=k174 hA
 refine ⟨c/80,by positivity,?_⟩
 intro ι _ a b σ j hv hvar hj hb u ε hu hu' hε hε'
 let ν:=gaussianReal 0 1
 let P:=Measure.pi (fun _:ι => ν)
 let g i (z:ℝ):=a i*z+b i*(z^2-1)
 let X i (x:ι→ℝ):=g i (x i)
 let S:=Finset.univ.erase j
 let Y (x:ι→ℝ):= ∑ i∈S,X i x
 have hm i:Measurable (X i):=by dsimp [X,g]; fun_prop
 have hY:Measurable Y:=by dsimp [Y]; fun_prop
 have hind:iIndepFun X P:=iIndepFun_pi (X:=g) (fun i => by dsimp [g]; fun_prop)
 have hlp i (k:ℕ):MemLp (X i) k P:=(k193 (a i) (b i) k).comp_measurePreserving
   (measurePreserving_eval (fun _:ι => ν) i)
 have hmom i (k:ℕ):(∫ x,(X i x)^k ∂P)= ∫ z,(g i z)^k ∂ν:=by
   rw [← (measurePreserving_eval (fun _:ι => ν) i).map_eq,integral_map (measurable_pi_apply i).aemeasurable (by dsimp [g]; fun_prop)]
 have hsum:=k205 P X (fun i => (σ i)^2) hm hind hlp (fun i => j8 _)
   (fun i => by simpa using (hmom i 1).trans (by simpa using (k191 (a i) (b i)).1))
   (fun i => (hmom i 2).trans ((k191 (a i) (b i)).2.1.trans (hv i).symm))
   (fun i => (hmom i 4).le.trans (by
     rw [(k191 (a i) (b i)).2.2,hv i]
     nlinarith only [j45 (j8 (a i)) 2])) S
 have hYlp (k:ℕ):MemLp Y k P:=memLp_finsetSum S (fun i _ => hlp i k)
 have hY2:Integrable (fun x => (Y x)^2) P:=by simpa [norm_eq_abs] using (hYlp 2).integrable_norm_pow'
 have hY4:Integrable (fun x => (Y x)^4) P:=by
   simpa only [norm_eq_abs,show (4:ℕ)=2*2 by decide,pow_mul,sq_abs] using (hYlp 4).integrable_norm_pow'
 have hneg:=k206 P Y hY (memLp_one_iff_integrable.mp (by simpa using hYlp 1)) hY2 hY4
   (j52 (fun i (_:i∈S) => j8 (σ i)))
   ((sum_le_univ_sum_of_nonneg (fun i => j8 (σ i))).trans_eq hvar) hsum.1 hsum.2.1 hsum.2.2
 let L i (x:ℝ):=if i=j then x else g i x
 let Z i (x:ι→ℝ):=L i (x i)
 have hZ i:Measurable (Z i):=by by_cases e:i=j <;> simp only [Z,L,e,if_true,if_false,g] <;> fun_prop
 have hZind:iIndepFun Z P:=iIndepFun_pi (X:=L) (fun i => by by_cases e:i=j <;> simp only [L,e,if_true,if_false,g] <;> fun_prop)
 have hS:j ∉ S:=Finset.notMem_erase _ _
 have hsplit:IndepFun Y (fun x:ι→ℝ => x j) P:=by
   have h:=hZind.indepFun_finsetSum_of_notMem hZ hS
   have he₁ : ∑ i∈S,Z i=Y:=by
     ext x; rw [Finset.sum_apply]; exact j7 rfl (fun i hi => by simp [Z,L,X,(Finset.mem_erase.mp hi).1])
   have he₂:Z j=fun x => x j:=by ext x; simp [Z,L]
   rwa [he₁,he₂] at h
 let restLaw:=P.map Y
 let:IsProbabilityMeasure restLaw:=Measure.isProbabilityMeasure_map hY.aemeasurable
 have hmap:P.map (fun x:ι→ℝ => (Y x,x j))=restLaw.prod ν:=by
   rw [hsplit.map_prod_eq_prod_map_map hY.aemeasurable (measurable_pi_apply j).aemeasurable,(measurePreserving_eval (fun _:ι => ν) j).map_eq]
 have hn' :1/80≤restLaw.real (id ⁻¹' Set.Icc (-8) 0):=by
   simpa [restLaw,measureReal_def,Measure.map_apply hY measurableSet_Icc] using hneg
 have hh:=hconv restLaw id measurable_id (a j) (b j) (σ j) u ε 8 hj (hv j) hb hu hu' hε hε'
 let T:= {p:ℝ × ℝ | |p.1+g j p.2-u|≤ε}
 have hT:MeasurableSet T:=by dsimp [T,g]; measurability
 have heq:(fun x:ι→ℝ => (Y x,x j)) ⁻¹' T =
     {x | |(∑ i,(a i*x i+b i*((x i)^2-1)))-u|≤ε}:=by
   ext x
   change (|Y x+g j (x j)-u|≤ε)↔(|(∑ i,X i x)-u|≤ε)
   rw [← Finset.sum_erase_add Finset.univ (fun i => X i x) (j22 j)]
 change _≤(restLaw.prod ν).real T at hh
 rw [← hmap,measureReal_def (μ:=P.map (fun x:ι→ℝ => (Y x,x j))),Measure.map_apply (hY.prodMk (measurable_pi_apply j)) hT,heq] at hh
 apply j41 _ hh
 have hpos:0≤c*(ε/σ j):=by positivity
 linarith only [j0 hn' hpos]
theorem k208 {A:ℝ} (hA:1≤A) :
   ∃ c:ℝ,0< c∧∀ {ι:Type*} [Fintype ι] (a b σ:ι→ℝ),
     (∀ i,0≤σ i)→(∀ i,(σ i)^2=(a i)^2+2*(b i)^2)→(∑ i,(σ i)^2=1)→
     (∃ p,∀ i,|b i|≤b p)→∀ u ε:ℝ,0≤u→ u≤A→0< ε→ε≤1→
     c*ε≤(Measure.pi (fun _:ι => gaussianReal 0 1)).real
       {x | (∑ i,(a i*x i+b i*((x i)^2-1)))∈Set.Icc u (u+ε)}:=by
 classical
 obtain ⟨η,hη,c₀,hc₀,hsmall⟩:=k203 (A:=A+1) (by linarith)
 let η':=min η 1
 have hp:0< η':=lt_min hη zero_lt_one
 have hp₁:η'≤1:=min_le_right _ _
 let M:=(A+9)/η'
 have hM:1≤M:=(j42 hp).mpr (by linarith)
 have hM' :0< M:=by linarith
 let l:=η'/(10*M)
 have hl:0< l:=j75 hp (by positivity)
 have hl' :l≤η':=(j15 (by positivity)).mpr (by nlinarith [j0 hM hp.le])
 let N:=(A+9)/l
 have hN:1≤N:=(j42 hl).mpr (by linarith)
 obtain ⟨c₁,hc₁,hlin⟩:=k207 hM
 obtain ⟨c₂,hc₂,hquad⟩:=k207 hN
 let c:=min c₀ (min c₁ c₂)*l/2
 have hc' :0< min c₀ (min c₁ c₂):=lt_min hc₀ (lt_min hc₁ hc₂)
 refine ⟨c,by dsimp [c]; positivity,?_⟩
 intro ι _ a b σ hσ hv hvar hside u ε hu hu' hε hε'
 let P:=Measure.pi (fun _:ι => gaussianReal 0 1)
 let X (x:ι→ℝ):= ∑ i,(a i*x i+b i*((x i)^2-1))
 let z:=u+ε/2
 let e:=l*ε/2
 have hz:0≤z:=by dsimp [z]; positivity
 have hz' :z≤A+1:=by dsimp [z]; linarith
 have he:0< e:=by dsimp [e]; positivity
 have he₁:e≤ε/2:=by dsimp [e]; nlinarith [j1 (hl'.trans hp₁) hε.le]
 have he₂:e≤l:=by dsimp [e]; nlinarith [j0 hε' hl.le]
 apply j41 (b:=P.real {x | |X x-z|≤e}) _ (measureReal_mono (fun x hx => by
   change X x∈Set.Icc u (u+ε)
   change |X x-z|≤e at hx
   dsimp [z] at hx
   constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2]))
 have hce:c*ε=min c₀ (min c₁ c₂)*e:=by dsimp [c,e]; ring
 rw [hce]
 by_cases hall :∀ i,σ i≤η'
 · apply (j1 (min_le_left _ _) he.le).trans
   exact hsmall a b σ (fun i => ⟨hσ i,(hall i).trans (min_le_left _ _)⟩) hv hvar z e hz hz' he (by linarith)
 push Not at hall
 obtain ⟨i,hi⟩:=hall
 have hσmax (j):σ j≤1:=by
   have hj:=(Finset.single_le_sum (s:=Finset.univ) (f:=fun i => (σ i)^2)
     (fun i _ => j8 _) (j22 j)).trans_eq hvar
   nlinarith [hσ j]
 have hscale (j) (hs:0< σ j):e≤e/σ j:=(j42 hs).mpr
   (mul_le_of_le_one_right he.le (hσmax j))
 have htarget (T s:ℝ) (hs:A+9≤T*s):z+8≤T*s:=by linarith
 by_cases hdom:10*M*|b i|≤σ i
 · have hsi:=hp.trans hi
   have hnom:A+9=M*η':=(div_mul_cancel₀ _ hp.ne').symm
   apply (j25 ((min_le_right _ _).trans (min_le_left _ _)) (hscale i hsi) he.le hc₁.le).trans
   exact hlin a b σ i hv hvar hsi (Or.inr hdom) z e hz
     (htarget _ _ (hnom ▸ j0 hi.le hM'.le)) he (he₂.trans (hl'.trans hi.le))
 · obtain ⟨j,hj⟩:=hside
   have hb:l≤|b i|:=(j15 (by positivity)).mpr (by linarith [lt_of_not_ge hdom])
   have hbpos:=(j16 (b i)).trans (hj i)
   have hsj:b j≤σ j:=by nlinarith [hv j,hσ j,j8 (a j),j8 (b j)]
   have hlσ:l≤σ j:=hb.trans ((hj i).trans hsj)
   have hnom:A+9=N*l:=(div_mul_cancel₀ _ hl.ne').symm
   apply (j25 ((min_le_right _ _).trans (min_le_right _ _)) (hscale j (hl.trans_le hlσ)) he.le hc₂.le).trans
   exact hquad a b σ j hv hvar (hl.trans_le hlσ) (Or.inl hbpos) z e hz
     (htarget _ _ (hnom ▸ j0 hlσ (by linarith:0≤N))) he (he₂.trans hlσ)
end KSSS
namespace KSSS
private lemma k209 (x y:ℝ) :
   (x-round x)^2/2 - (y-x)^2≤(y-round y)^2:=by
 have h:=mul_self_le_mul_self (j16 _) (round_le x (round y))
 nlinarith only [h,sq_abs (x-round x),sq_abs (x-round y),
   j8 ((x-y)-(y-round y))]
private theorem k210 {ι:Type*} [DecidableEq ι] (S M:Finset ι)
   (v y:ι→ℝ) (A B:ι→ℂ) {t L:ℝ}
   (hA :∀ i∈S, ‖A i‖≤1) (hB :∀ i∈S, ‖B i‖≤1)
   (ha :∀ i∈S \ M,A i=phase (y i*Real.pi))
   (hb :∀ i∈S \ M,B i=phase (-(y i*Real.pi)))
   (ht:0< t) (hLCD:t< k132 S v L) :
   ‖∑ U∈S.powerset,(∏ i∈U,A i)*∏ i∈S \ U,B i‖≤
     (2:ℝ)^S.card*Real.exp (M.card/8+(∑ i∈S,(y i-t*v i)^2) -
       L^2*max 0 (Real.log (t/L))/2):=by
 let d i:=if i∈M then 0 else (y i-round (y i))^2
 have hterm i (hi:i∈S) : ‖A i+B i‖≤2*Real.exp (-d i):=by
   by_cases hm:i∈M
   · simp only [d,if_pos hm,neg_zero,exp_zero,j43]
     exact (norm_add_le _ _).trans (by linarith [hA i hi,hB i hi])
   · rw [ha i (j13.mpr ⟨hi,hm⟩),hb i (j13.mpr ⟨hi,hm⟩)]
     simp only [phase,Complex.ofReal_neg,← Complex.two_cos,← Complex.ofReal_cos,norm_mul,
       Complex.norm_ofNat,norm_real,norm_eq_abs,d,if_neg hm]
     exact j0 (k61 (y i)) (by norm_num)
 have hn:=j6 (s:=S \ M) (fun i _ => k209 (t*v i) (y i))
 simp only [j28,← j62] at hn
 have her:=sum_le_sum_of_subset_of_nonneg (s:=S \ M) (t:=S) j26
   (fun i _ _ => j8 (y i-t*v i))
 rw [← prod_add,norm_prod]
 calc
   _≤ ∏ i∈S,2*Real.exp (-d i):=prod_le_prod (fun _ _ => j38 _) hterm
   _=2^S.card*Real.exp (-(∑ i∈S \ M,(y i-round (y i))^2)):=by
     simp only [prod_mul_distrib,prod_const,← exp_sum,Finset.sum_neg_distrib]
     congr 2
     rw [← Finset.filter_notMem_eq_sdiff,sum_filter]
     simp [d]
   _≤_:=by
     apply j0 _ (by positivity)
     apply exp_le_exp.mpr
     linarith [k158 S M v ht hLCD]
private theorem k211 {ι κ:Type*} [DecidableEq ι]
   (S:Finset ι) (E:Finset κ) (marks:κ→ Finset ι) (coeff:κ→ℝ)
   (w:κ→ι→ℝ) (hw :∀ e∈E,∀ i∈S,|w e i|≤1)
   (hsupp :∀ e∈E,∀ i ∉ marks e,w e i=1) (hcard :∀ e∈E,(marks e).card≤2)
   (v y:ι→ℝ) {t L:ℝ} (ht:0< t) (hLCD:t< k132 S v L) (k:ℕ)
   (M:Finset ι) (A B:ι→ℂ) (hA :∀ i∈S, ‖A i‖≤1) (hB :∀ i∈S, ‖B i‖≤1)
   (ha :∀ i∈S \ M,A i=phase (y i*Real.pi))
   (hb :∀ i∈S \ M,B i=phase (-(y i*Real.pi))) :
   let Q U:ℝ:= ∑ e∈E,coeff e* ∏ i∈S \ U,w e i
   ‖∑ U∈S.powerset,((∏ i∈U,A i)*∏ i∈S \ U,B i)*(Q U:ℂ)^k‖≤
     (∑ e∈E,|coeff e|)^k*((2:ℝ)^S.card*Real.exp
       ((M.card+2*(k:ℝ))/8+(∑ i∈S,(y i-t*v i)^2) - L^2*max 0 (Real.log (t/L))/2)):=by
 classical
 induction k generalizing M A B with
 | zero => simpa using k210 S M v y A B hA hB ha hb ht hLCD
 | succ k ih =>
   intro Q
   let K U:=(∏ i∈U,A i)*∏ i∈S \ U,B i
   let F e U:=((∏ i∈U,A i)*∏ i∈S \ U,B i*(w e i:ℂ))*(Q U:ℂ)^k
   have hterm U:K U*(Q U:ℂ)^(k+1)= ∑ e∈E,(coeff e:ℂ)*F e U:=by
     rw [pow_succ,show (Q U:ℂ)= ∑ e∈E,(coeff e:ℂ)*∏ i∈S \ U,(w e i:ℂ) by
       simp [Q],j3,j3]
     apply j7 rfl
     intro e _
     simp only [F,K,prod_mul_distrib]
     dsimp [Q]; push_cast; ring
   let R:=(∑ e∈E,|coeff e|)^k*((2:ℝ)^S.card*Real.exp
     ((M.card+2*((k:ℝ)+1))/8+(∑ i∈S,(y i-t*v i)^2) - L^2*max 0 (Real.log (t/L))/2))
   have hrec e (he:e∈E) : ‖∑ U∈S.powerset,F e U‖≤R:=by
     apply (ih (M ∪ marks e) A (fun i => B i*(w e i:ℂ)) hA (fun i hi => by
       rw [norm_mul,norm_real,norm_eq_abs]
       exact mul_le_one₀ (hB i hi) (j16 _) (hw e he i hi))
       (fun i hi => ha i (j13.mpr ⟨(j13.mp hi).1,
         (Finset.notMem_union.mp (j13.mp hi).2).1⟩)) (fun i hi => by
           obtain ⟨his,hn⟩:=j13.mp hi
           obtain ⟨hn₁,hn₂⟩:=Finset.notMem_union.mp hn
           simp [hsupp e he i hn₂,hb i (j13.mpr ⟨his,hn₁⟩)])).trans
     have hc:((M ∪ marks e).card:ℝ)≤M.card+2:=by
       exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_left (hcard e he) _)
     unfold R
     apply j0 _ (j45 (j52 (fun _ _ => j16 _)) _)
     apply j0 _ (by positivity)
     apply exp_le_exp.mpr
     linarith only [hc]
   change ‖∑ U∈S.powerset,K U*(Q U:ℂ)^(k+1)‖≤_
   simp_rw [hterm]
   rw [j31]
   simp_rw [← j3]
   calc
     _≤_:=norm_sum_le _ _
     _≤ ∑ e∈E,|coeff e| *R:=j6 (fun e he => by
       rw [norm_mul,norm_real,norm_eq_abs]
       exact j0 (hrec e he) (j16 _))
     _=_:=by rw [← j20]; dsimp [R]; push_cast; rw [pow_succ]; ring
theorem k212 {ι κ:Type*} [DecidableEq ι]
   (S:Finset ι) (E:Finset κ) (marks:κ→ Finset ι) (coeff:κ→ℝ)
   (w:κ→ι→ℝ) (hw :∀ e∈E,∀ i∈S,|w e i|≤1)
   (hsupp :∀ e∈E,∀ i ∉ marks e,w e i=1) (hcard :∀ e∈E,(marks e).card≤2)
   (v y:ι→ℝ) {t L:ℝ} (ht:0< t) (hLCD:t< k132 S v L) (k:ℕ) :
   let Q U:ℝ:= ∑ e∈E,coeff e* ∏ i∈S \ U,w e i
   let K U:=(∏ i∈U,phase (y i*Real.pi))*∏ i∈S \ U,phase (-(y i*Real.pi))
   ‖∑ U∈S.powerset,K U*phase (Q U)‖≤
     (∑ U∈S.powerset,|Q U|^(k+1)/(k.factorial:ℝ)) +
     ∑ j∈Finset.range (k+1),(j.factorial:ℝ)⁻¹*(∑ e∈E,|coeff e|)^j *
       (2^S.card*Real.exp ((j:ℝ)/4+(∑ i∈S,(y i-t*v i)^2) -
         L^2*max 0 (Real.log (t/L))/2)):=by
 classical
 intro Q K
 let c (j:ℕ):=Complex.I^j/(j.factorial:ℂ)
 let P U:= ∑ j∈Finset.range (k+1),c j*(Q U:ℂ)^j
 have hK U : ‖K U‖=1:=by simp only [K,phase,norm_mul,norm_prod,norm_exp_ofReal_mul_I,Finset.prod_const_one,j43]
 have hrem U : ‖K U*(phase (Q U)-P U)‖≤|Q U|^(k+1)/(k.factorial:ℝ):=by
   rw [norm_mul,hK,j56]
   have h:=k160 ((Q U:ℂ)*Complex.I) k
   have he:(∑ j∈Finset.range (k+1),((Q U:ℂ)*Complex.I)^j/(j.factorial:ℂ))=P U:=by
     apply j7 rfl
     intro j _; dsimp [c]; rw [j50]; ring
   rw [he] at h
   simpa [phase,mul_re] using h
 have hpol : ‖∑ U∈S.powerset,K U*P U‖≤_:=calc
   _= ‖∑ j∈Finset.range (k+1),c j*∑ U∈S.powerset,K U*(Q U:ℂ)^j‖:=by
     congr 1
     unfold P
     simp_rw [j3]
     rw [j31]
     exact j7 rfl (fun _ _ => j7 rfl (fun _ _ => by ring))
   _≤_:=norm_sum_le _ _
   _≤ ∑ j∈Finset.range (k+1),(j.factorial:ℝ)⁻¹*(∑ e∈E,|coeff e|)^j *
       (2^S.card*Real.exp ((j:ℝ)/4+(∑ i∈S,(y i-t*v i)^2) -
         L^2*max 0 (Real.log (t/L))/2)):=by
     apply j6
     intro j _
     have hp:=k211 S E marks coeff w hw hsupp hcard v y ht hLCD j ∅
       (fun i => phase (y i*Real.pi)) (fun i => phase (-(y i*Real.pi)))
       (fun _ _ => by rw [phase,norm_exp_ofReal_mul_I]) (fun _ _ => by rw [phase,norm_exp_ofReal_mul_I])
       (fun _ _ => rfl) (fun _ _ => rfl)
     have hc : ‖c j‖=(j.factorial:ℝ)⁻¹:=by simp [c]
     rw [norm_mul,hc,j24]
     apply j0 _ (by positivity)
     simpa [K,Q,show ∀ x:ℝ,2*x/8=x/4 by intro x; ring] using hp
 have herr:=(norm_sum_le S.powerset (fun U => K U*(phase (Q U)-P U))).trans (j6 (fun U _ => hrem U))
 have heq:(∑ U∈S.powerset,K U*phase (Q U)) =
     (∑ U∈S.powerset,K U*(phase (Q U)-P U))+ ∑ U∈S.powerset,K U*P U:=by
   rw [← j11]; exact j7 rfl (fun _ _ => by ring)
 rw [heq]
 exact (norm_add_le _ _).trans (j63 herr hpol)
theorem k213 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (E:Finset (Finset ι)) (hE :∀ J∈E,J ⊆ S∧J.card≤2) (coeff:Finset ι→ℝ)
   (v y:ι→ℝ) {t L:ℝ} (ht:0< t) (hLCD:t< k132 S v L) {m:ℕ} (hm:0< m) :
   let k:=2*m-1
   let sign (U:Finset ι) (i:ι):ℝ:=if i∈U then 1 else -1
   let Q U:= ∑ J∈E,coeff J* ∏ i∈J,sign U i
   ‖∑ U∈S.powerset,phase ((∑ i∈S,(y i*Real.pi)*sign U i)+Q U)‖ / 2^S.card≤
     (k:ℝ)^(2*m)*(∑ J∈E,(coeff J)^2)^m/(k.factorial:ℝ) +
     ∑ j∈Finset.range (k+1),(j.factorial:ℝ)⁻¹*(∑ J∈E,|coeff J|)^j *
       Real.exp ((j:ℝ)/4+(∑ i∈S,(y i-t*v i)^2) - L^2*max 0 (Real.log (t/L))/2):=by
 classical
 intro k sign Q
 let w (J:Finset ι) (i:ι):ℝ:=if i∈J then -1 else 1
 have hsign J (hJ:J∈E) (U:Finset ι) : ∏ i∈S \ U,w J i= ∏ i∈J,sign U i:=by
   have he:(S \ U) ∩ J=J \ U:=by ext i; simp; grind [hE J hJ]
   have hprod:(∏ i∈J,sign U i)= ∏ i∈J \ U,(-1:ℝ):=by
     rw [← Finset.filter_notMem_eq_sdiff,Finset.prod_filter]
     exact prod_congr rfl (fun i _ => by by_cases h:i∈U <;> simp [sign,h])
   simp [w,Finset.prod_ite_mem,he,hprod]
 let f J:=if J∈E then coeff J else 0
 have heval U:k145 S f U=Q U:=by
   have hs:E ⊆ S.powerset:=fun J hJ => j9.mpr (hE J hJ).1
   unfold k145 Q
   rw [← sum_subset hs (fun i _ hn => by simp [f,hn])]
   exact j7 rfl (fun J hJ => by simp [f,hJ,sign])
 have hdeg :∀ J ⊆ S,2< J.card→ f J=0:=fun J _ h => if_neg (fun he => (not_lt_of_ge (hE J he).2) h)
 have hmoment:=k150 S f hdeg hm
 simp_rw [heval] at hmoment
 have he₂:=k152 S E id coeff (fun J hJ => (hE J hJ).1) Function.injective_id.injOn
 change (∑ U∈S.powerset,(Q U)^2)=_ at he₂
 rw [he₂,mul_div_cancel_left₀ _ (by positivity:(2:ℝ)^S.card ≠ 0)] at hmoment
 change _≤(k:ℝ)^(2*m)*(∑ J∈E,(coeff J)^2)^m at hmoment
 have hk:k+1=2*m:=by dsimp [k]; omega
 have hrem:(∑ U∈S.powerset,|Q U|^(k+1)/(k.factorial:ℝ)) / 2^S.card≤
     (k:ℝ)^(2*m)*(∑ J∈E,(coeff J)^2)^m/(k.factorial:ℝ):=by
   rw [← j62,div_right_comm,hk]
   simp_rw [Even.pow_abs (even_two_mul m)]
   exact div_le_div_of_nonneg_right hmoment (by positivity)
 let K U:=(∏ i∈U,phase (y i*Real.pi))*∏ i∈S \ U,phase (-(y i*Real.pi))
 have hlin U (hU:U∈S.powerset):phase (∑ i∈S,y i*Real.pi*sign U i)=K U:=by
   unfold K phase
   rw [← Complex.exp_sum,← Complex.exp_sum,← j54]
   congr 1
   rw [ofReal_sum,j20,← sum_sdiff (j9.mp hU),add_comm]
   apply congrArg₂ (·+·)
   · exact j7 rfl (fun i hi => by simp [sign,hi])
   · exact j7 rfl (fun i hi => by simp [sign,(j13.mp hi).2])
 have htay:=k212 S E id coeff w (fun J _ i _ => by dsimp [w]; split <;> norm_num)
   (fun J _ i hi => if_neg hi) (fun J hJ => (hE J hJ).2) v y ht hLCD k
 have hq U:(∑ J∈E,coeff J*∏ i∈S \ U,w J i)=Q U:=
   j7 rfl (fun J hJ => by rw [hsign J hJ U])
 simp_rw [hq] at htay
 have hval U (hU:U∈S.powerset) :
     phase ((∑ i∈S,y i*Real.pi*sign U i)+Q U)=K U*phase (Q U):=by
   rw [← hlin U hU]; simp only [phase,ofReal_add,add_mul,j54]
 rw [j7 rfl hval]
 apply (div_le_div_of_nonneg_right htay (by positivity:0≤(2:ℝ)^S.card)).trans
 rw [add_div]
 apply j63 hrem
 rw [j62]
 apply j6
 intro j _
 field_simp; rfl
theorem k214 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (E:Finset (Finset ι)) (hE :∀ J∈E,J ⊆ S∧J.card≤2) (coeff:Finset ι→ℝ)
   (v y:ι→ℝ) {N γ t L:ℝ} (hN:1≤N)
   (ht:0< t) (hLCD:t< k132 S v L) (hscale:N^(γ/4)≤t/L)
   (hpert : ∑ i∈S,(y i-t*v i)^2≤1)
   (hvar : ∑ J∈E,(coeff J)^2≤N^(-γ)) (hcoeff : ∑ J∈E,|coeff J|≤N^2)
   {m:ℕ} (hm:0< m) (horder:5≤γ*m)
   (hbudget:2*((2*m-1:ℕ):ℝ)+5≤L^2*γ/8) :
   let k:=2*m-1
   let Z U:=(∑ i∈S,(y i*Real.pi)*(if i∈U then (1:ℝ) else -1)) +
     ∑ J∈E,coeff J* ∏ i∈J,(if i∈U then (1:ℝ) else -1)
   ‖∑ U∈S.powerset,phase (Z U)‖ / 2^S.card≤
     ((k:ℝ)^(2*m)/(k.factorial:ℝ)+(k+1)*Real.exp ((k:ℝ)/4+1))*N^(-(5:ℝ)):=by
 classical
 intro k Z
 have hp:0< N:=by linarith
 have hl:=Real.log_nonneg hN
 have hmain:=k213 S E hE coeff v y ht hLCD hm
 apply hmain.trans
 have hrem:(∑ J∈E,(coeff J)^2)^m≤N^(-(5:ℝ)):=by
   calc
     _≤(N^(-γ))^m:=j14 (j52 (fun _ _ => j8 _)) hvar _
     _=N^((-γ)*m):=by rw [← j35,← j59 hp.le]
     _≤_:=j10 hN (by linarith only [horder])
 have hlog:γ/4*Real.log N≤ max 0 (Real.log (t/L)):=by
   have h:=Real.log_le_log (j21 hp _) hscale
   rw [Real.log_rpow hp] at h
   exact h.trans (j69 _ _)
 have hmass:(2*(k:ℝ)+5)*Real.log N≤L^2*max 0 (Real.log (t/L))/2:=by
   nlinarith only [j0 hlog (j8 L),j1 hbudget hl]
 have hterm j (hj:j∈Finset.range (k+1)) :
     (j.factorial:ℝ)⁻¹*(∑ J∈E,|coeff J|)^j *
       Real.exp ((j:ℝ)/4+(∑ i∈S,(y i-t*v i)^2)-L^2*max 0 (Real.log (t/L))/2)≤
     Real.exp ((k:ℝ)/4+1)*N^(-(5:ℝ)):=by
   have hjk:(j:ℝ)≤k:=by exact_mod_cast (show j≤k by have:=j61.mp hj; omega)
   have hfac:(j.factorial:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ (by exact_mod_cast j.factorial_pos)
   have hsum:(∑ J∈E,|coeff J|)^j≤N^(2*(j:ℝ)):=by
     calc
       _≤(N^2)^j:=j14 (j52 (fun _ _ => j16 _)) hcoeff _
       _=_:=by rw [← j35 N 2,← j35,← j59 hp.le]; norm_num
   apply j41 (j1 ((mul_le_of_le_one_left
     (j45 (j52 (fun _ _ => j16 _)) _) hfac).trans hsum) (exp_pos _).le)
   rw [rpow_def_of_pos hp,rpow_def_of_pos hp,← exp_add,← exp_add]
   apply exp_le_exp.mpr
   nlinarith only [hmass,hpert,j1 hjk hl,hjk]
 rw [add_mul]
 apply j63
 · rw [div_mul_eq_mul_div]
   exact div_le_div_of_nonneg_right (j0 hrem (by positivity)) (by positivity)
 · have h:=j6 hterm
   simpa [j23,j17,j24] using h
end KSSS
namespace KSSS
open MeasureTheory
private lemma k215 (k:ℤ) :
   (∫ t in -Real.pi..Real.pi,phase ((k:ℝ)*t))=if k=0 then (2*Real.pi:ℂ) else 0:=by
 by_cases hk:k=0
 · simp [hk,phase,two_mul]
 · rw [if_neg hk,intervalIntegral.integral_comp_mul_left phase (Int.cast_ne_zero.mpr hk),mul_neg]
   simp [phase,integral_exp_mul_I_eq_sin,Real.sin_int_mul_pi]
theorem k216 {Ω:Type*} (S:Finset Ω) (k:Ω→ℕ) (f:Ω→ℂ)
   (j:ℕ) {M:ℝ} (h :∀ t:ℝ, ‖∑ x∈S,f x*phase (k x*t)‖≤M) :
   ‖∑ x∈S.filter (fun x => k x=j),f x‖≤M:=by
 let F (t:ℝ):= ∑ x∈S,f x*phase (((k x:ℤ)-j:ℤ)*t)
 have he t:F t=(∑ x∈S,f x*phase (k x*t))*phase (-((j:ℝ)*t)):=by
   rw [j20]; apply j7 rfl
   intro x _
   rw [j24,phase,phase,phase,← j54,← add_mul,← ofReal_add]
   push_cast; ring_nf
 have hnorm t : ‖F t‖≤M:=by rw [he,norm_mul,phase,norm_exp_ofReal_mul_I,j43]; exact h t
 have hinv:(∫ t in -Real.pi..Real.pi,F t) =
     (∑ x∈S.filter (fun x => k x=j),f x)*(2*Real.pi:ℂ):=by
   dsimp [F]
   rw [intervalIntegral.integral_finsetSum (fun x _ => Continuous.intervalIntegrable (by unfold phase; fun_prop) _ _),
     j20,sum_filter]
   apply j7 rfl
   intro x _
   rw [intervalIntegral.integral_const_mul,k215]
   by_cases hh:k x=j <;> simp [hh,sub_eq_zero]
 have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (a:= -Real.pi) (b:=Real.pi) (fun t _ => hnorm t)
 rw [hinv,norm_mul] at hh
 have hc : ‖(2*Real.pi:ℂ)‖=2*Real.pi:=by simp [pi_pos.le]
 rw [hc] at hh
 apply le_of_mul_le_mul_right (a:=2*Real.pi) _ (by positivity)
 rw [sub_neg_eq_add,j32 (add_pos pi_pos pi_pos),← two_mul] at hh
 linarith only [hh]
private lemma k217 (n k:ℕ) (hk:0< k) (hkn:k< n) :
   let p:=(k:ℝ)/n
   1≤(n+1:ℝ)*(n.choose k*p^k*(1-p)^(n-k)):=by
 let p:=(k:ℝ)/n
 let mass i:ℝ:=n.choose i*p^i*(1-p)^(n-i)
 have hn:0< (n:ℝ):=j66.mpr (hk.trans hkn)
 have hp:0< p:=j75 (j66.mpr hk) hn
 have hp' :0< 1-p:=sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast hkn))
 have hnp:(n:ℝ)*p=k:=by dsimp [p]; field_simp
 have he (i:ℕ) (hi:i< n) :
     mass (i+1)*((i+1)*(1-p))=mass i*((n-i:ℕ)*p):=by
   have hc:=j36 (fun u:ℕ => (u:ℝ)) (Nat.choose_succ_right_eq n i)
   push_cast at hc
   have hsub:n-i=(n-(i+1))+1:=by omega
   dsimp [mass]
   rw [pow_succ,show (1-p)^(n-i)=(1-p)^(n-(i+1))*(1-p) by rw [← pow_succ,hsub]]
   linear_combination (p^(i+1)*(1-p)^(n-(i+1))*(1-p))*hc
 have hnon (i):0≤ mass i:=by unfold mass; positivity
 have hinc i (hi:i< k):mass i≤ mass (i+1):=by
   have hin:i< n:=hi.trans hkn
   have H:=he i hin
   rw [Nat.cast_sub hin.le] at H
   have hx:((i:ℝ)+1)*(1-p)≤((n:ℝ)-i)*p:=by
     have hcast:(i:ℝ)+1≤k:=by exact_mod_cast hi
     nlinarith only [hnp,hcast,hp]
   apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)*(1-p)) _ (by positivity)
   exact (j0 hx (hnon i)).trans_eq H.symm
 have hdec i (hi:k≤ i) (hin:i< n):mass (i+1)≤ mass i:=by
   have H:=he i hin
   rw [Nat.cast_sub hin.le] at H
   have hx:((n:ℝ)-i)*p≤((i:ℝ)+1)*(1-p):=by
     have hcast:(k:ℝ)≤ i:=by exact_mod_cast hi
     nlinarith only [hnp,hcast,hp']
   apply le_of_mul_le_mul_right (a:=((i:ℝ)+1)*(1-p)) _ (by positivity)
   exact H.trans_le (j0 hx (hnon i))
 have hmax (i:ℕ) (hi:i≤n):mass i≤ mass k:=by
   rcases le_total i k with h|h
   · have hup (j:ℕ) (hij:i≤j) (hjk:j≤k):mass i≤ mass j:=by
       induction j,hij using Nat.le_induction with
       | base => rfl
       | succ j _ ih => exact (ih (by omega)).trans (hinc j (by omega))
     exact hup k h le_rfl
   · induction i,h using Nat.le_induction with
     | base => rfl
     | succ j hj ih => exact (hdec j hj (by omega)).trans (ih (by omega))
 have hsum : ∑ i∈Finset.range (n+1),mass i=1:=by
   simpa [mass,j60,mul_left_comm,j24] using (add_pow p (1-p) n).symm
 have hh:=j6 (s:=Finset.range (n+1)) (fun i hi => hmax i (by simpa using hi))
 rw [hsum,j23,card_range,j17,Nat.cast_add_one] at hh
 exact hh
end KSSS
namespace KSSS
theorem k218 {V:Type*} [DecidableEq V] (S:Finset V) (k:ℕ)
   (hk:0< k) (hkn:k< S.card) (F:Finset V→ℝ) {ε:ℝ}
   (h :∀ s:ℝ, ‖∑ U∈S.powerset,(k70 S U ((k:ℝ)/S.card):ℂ) *
         phase (F U+U.card*s)‖≤ε) :
   ‖∑ U∈S.powersetCard k,phase (F U)‖ / (S.powersetCard k).card≤(S.card+1:ℝ)*ε:=by
 let n:=S.card
 let p:=(k:ℝ)/n
 let q:=p^k*(1-p)^(n-k)
 have hn:0< (n:ℝ):=j66.mpr (hk.trans hkn)
 have hp:0< p:=j75 (j66.mpr hk) hn
 have hp' :0< 1-p:=sub_pos.mpr ((div_lt_one hn).mpr (by exact_mod_cast hkn))
 have hq:0< q:=j68 (pow_pos hp _) (pow_pos hp' _)
 have hbound:=k216 S.powerset Finset.card
   (fun U => (k70 S U p:ℂ)*phase (F U)) k (M:=ε) (fun t => by
     simpa only [phase,ofReal_add,add_mul,j54,j24] using h t)
 have hset:S.powerset.filter (fun U => U.card=k)=S.powersetCard k:=by ext U; simp
 rw [hset] at hbound
 have he U (hU:U∈S.powersetCard k):k70 S U p=q:=by
   obtain ⟨hs,hc⟩:=j5.mp hU
   simp [k70,q,card_sdiff_of_subset hs,hc,n]
 have hfact:(∑ U∈S.powersetCard k,(k70 S U p:ℂ)*phase (F U)) =
     (q:ℂ)*∑ U∈S.powersetCard k,phase (F U):=by
   rw [j3]; exact j7 rfl (fun U hU => by rw [he U hU])
 rw [hfact,norm_mul,norm_real,norm_eq_abs,j32 hq] at hbound
 have hmass:=k217 n k hk hkn
 change 1≤(n+1:ℝ)*(n.choose k*p^k*(1-p)^(n-k)) at hmass
 have hm:1≤(n+1:ℝ)*(S.powersetCard k).card*q:=by
   rw [j30]; simpa [q,n,j24] using hmass
 have hcard:0< ((S.powersetCard k).card:ℝ):=by
   rw [j30]; exact_mod_cast j51 hkn.le
 apply (j15 hcard).mpr
 have hh:=j1 hm (j38 (∑ U∈S.powersetCard k,phase (F U)))
 have h':=j0 hbound
   (show 0≤(n+1:ℝ)*(S.powersetCard k).card by positivity)
 dsimp only [n] at *
 linarith only [hh,h']
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
noncomputable def fairSignLaw:Measure ℝ:=
 bernoulliMeasure 1 (-1) ⟨1/2,by constructor <;> norm_num⟩
noncomputable instance:IsProbabilityMeasure fairSignLaw:=by
 unfold fairSignLaw; infer_instance
private lemma k220 (s:ℝ) :
   ‖(∫ x:ℝ,phase (s*x) ∂fairSignLaw) - ∫ x:ℝ,phase (s*x) ∂gaussianReal 0 1‖≤2*s^4:=by
 have hs:(∫ x:ℝ,phase (s*x) ∂fairSignLaw)=(Real.cos s:ℂ):=by
   rw [fairSignLaw,integral_bernoulliMeasure]
   simp only [j43,mul_neg_one,real_smul,phase,Complex.ofReal_neg]
   push_cast
   rw [Complex.cos]
   ring
 have hg:(∫ x:ℝ,phase (s*x) ∂gaussianReal 0 1)=(Real.exp (-s^2/2):ℂ):=by
   simp_rw [phase,ofReal_mul,← charFun_apply_real,charFun_gaussianReal]
   push_cast; simp [neg_div]
 rw [hs,hg,← ofReal_sub,norm_real,norm_eq_abs]
 by_cases h :|s|≤1
 · have he:=(k128 h).2
   rw [show Real.exp (-(s^2/4))=Real.exp (s^2/4)*Real.exp (-s^2/2) by
     rw [← exp_add]; congr 1; ring,← mul_sub,j57,abs_exp] at he
   have hone:1≤Real.exp (s^2/4):=Real.one_le_exp (by positivity)
   nlinarith [j1 hone (j16 (Real.cos s-Real.exp (-s^2/2))),j8 (s^2)]
 · have one:(1:ℝ)^4≤|s|^4:=j14 zero_le_one (le_of_not_ge h) _
   rw [pow_abs,j19 (by positivity:0≤ s^4)] at one
   have he:Real.exp (-s^2/2)≤1:=exp_le_one_iff.mpr (by nlinarith [j8 s])
   linarith [abs_sub (Real.cos s) (Real.exp (-s^2/2)),abs_exp (-s^2/2),Real.abs_cos_le_one s]
theorem k221 {Ω:Type*} [MeasurableSpace Ω]
   (μ:Measure Ω) [IsProbabilityMeasure μ] (A D:Ω→ℝ) (hA:Measurable A) (hD:Measurable D)
   (h4:Integrable (fun x => (D x)^4) μ) (t:ℝ) :
   let f (p:Ω × ℝ):=phase (t*(A p.1+D p.1*p.2))
   ‖(∫ p,f p ∂μ.prod fairSignLaw)-(∫ p,f p ∂μ.prod (gaussianReal 0 1))‖≤
     2*t^4*∫ x,(D x)^4 ∂μ:=by
 intro f
 have hi (ν:Measure ℝ) [IsProbabilityMeasure ν] :Integrable f (μ.prod ν):=by
   apply Integrable.of_bound (by dsimp [f,phase]; fun_prop) 1
   exact ae_of_all _ (fun p => (norm_exp_ofReal_mul_I _).le)
 rw [integral_prod f (hi _),integral_prod f (hi _),← integral_sub (hi _).integral_prod_left
   (hi _).integral_prod_left,← integral_const_mul]
 apply norm_integral_le_of_norm_le (h4.const_mul _)
 filter_upwards with x
 have he z:f (x,z)=phase (t*A x)*phase ((t*D x)*z):=by
   unfold f phase
   rw [← j54,← add_mul,← ofReal_add]
   ring_nf
 simp_rw [he,integral_const_mul,← mul_sub,norm_mul]
 rw [show ‖phase (t*A x)‖=1 from norm_exp_ofReal_mul_I _,j56]
 simpa [j50,j24] using k220 (t*D x)
end KSSS
namespace KSSS
open MeasureTheory FourierTransform
open scoped SchwartzMap FourierTransform Convolution ComplexConjugate
theorem k222 {ν:ℝ} (hν:0< ν) :
   ∃ (B:ℕ) (g:𝓢(ℝ,ℂ)),0< (g 0).re∧
     (∀ t:ℝ,ν< |t|→ g t=0)∧
     ∀ x:ℝ,(B:ℝ)≤|x|→(𝓕 g x).re≤0:=by
 let F:ContDiffBump (0:ℝ):=⟨ν/4,ν/2,by positivity,by linarith⟩
 let f:𝓢(ℝ,ℂ):=(F.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap
   (Complex.ofRealCLM.contDiff.comp F.contDiff)
 have hf x:f x=(F x:ℂ):=rfl
 let H:=SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f f
 have hH (t:ℝ):H t= ∫ z:ℝ,(F z:ℂ)*(F (t-z):ℂ):=by
   rw [show H=_ from rfl,SchwartzMap.convolution_apply]
   rfl
 have hzero:0< (H 0).re:=by
   rw [hH]
   simp_rw [zero_sub,F.neg,← ofReal_mul,integral_complex_ofReal,ofReal_re]
   apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
     (F.continuous.mul F.continuous) (F.hasCompactSupport.mul_right) (fun x => mul_self_nonneg _)
     (x:=0)
   simp [F.one_of_mem_closedBall (Metric.mem_closedBall_self F.rIn_pos.le)]
 let I:=Set.Icc (-ν) ν
 have hsupport:tsupport (H:ℝ→ℂ) ⊆ I:=by
   apply closure_minimal _ isClosed_Icc
   intro t ht
   by_contra hn
   have ht' :ν< |t|:=lt_of_not_ge (fun h => hn (abs_le.mp h))
   apply ht
   rw [hH]; apply integral_eq_zero_of_ae
   filter_upwards with z
   have hor:ν/2≤|z|∨ν/2≤|t-z|:=by
     have h:=abs_add_le (t-z) z
     rw [sub_add_cancel] at h
     by_contra! h'; linarith [h'.1,h'.2]
   rcases hor with h|h
   · rw [F.zero_of_le_dist (by simpa [dist_eq] using h:F.rOut≤dist z 0)]; simp
   · rw [F.zero_of_le_dist (by simpa [dist_eq] using h:F.rOut≤dist (t-z) 0)]; simp
 let D:=SchwartzMap.derivCLM ℝ ℂ
 have hD (g:𝓢(ℝ,ℂ)):(D g:ℝ→ℂ)=deriv (g:ℝ→ℂ):=rfl
 have hd₂:tsupport (D (D H):ℝ→ℂ) ⊆ I:=by
   rw [hD,hD]
   exact tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hsupport)
 have hhat (g:𝓢(ℝ,ℂ)) (x:ℝ):𝓕 (D g) x=(2*Real.pi*Complex.I*x)*𝓕 g x:=by
   rw [SchwartzMap.fourier_coe,hD,Real.fourier_deriv g.integrable g.differentiable (by rw [← hD]; exact (D g).integrable)]
   rfl
 have hreal (x:ℝ):conj (𝓕 f x)=𝓕 f x:=by
   rw [SchwartzMap.fourier_coe,fourier_real_eq_integral_exp_smul,← integral_conj]
   conv_rhs => rw [← integral_neg_eq_self]
   apply integral_congr_ae
   filter_upwards with z
   simp only [hf,F.neg,smul_eq_mul,map_mul,conj_ofReal,← Complex.exp_conj,Complex.conj_I]
   push_cast
   ring_nf
 let c:=(|(D (D H) 0).re|+1)/(H 0).re
 have hc:0< c:=j75 (by positivity) hzero
 obtain ⟨B,hB⟩:=exists_nat_gt (c+1)
 let g:𝓢(ℝ,ℂ):=(c:ℂ) • H+D (D H)
 refine ⟨B,g,?_,?_,?_⟩
 · change 0< (((c:ℂ)*H 0)+D (D H) 0).re
   simp only [Complex.add_re,re_ofReal_mul]
   have he:c*(H 0).re=|(D (D H) 0).re|+1:=div_mul_cancel₀ _ hzero.ne'
   linarith [neg_abs_le ((D (D H) 0).re)]
 · intro t ht
   have hn:t ∉ I:=fun h => (not_le_of_gt ht) (abs_le.mpr h)
   have h₁:H t=0:=by_contra (fun he => hn (hsupport (subset_tsupport _ he)))
   have h₂:D (D H) t=0:=by_contra (fun he => hn (hd₂ (subset_tsupport _ he)))
   change (c:ℂ)*H t+D (D H) t=0
   rw [h₁,h₂,j73,add_zero]
 · intro x hx
   have hHhat:𝓕 H x=(‖𝓕 f x‖^2:ℝ):=by
     rw [show H=_ from rfl,SchwartzMap.fourier_convolution]
     change 𝓕 f x*𝓕 f x=_
     simpa only [hreal x,sq_norm] using Complex.mul_conj (𝓕 f x)
   have heq:𝓕 g x=((c-(2*Real.pi*x)^2:ℝ):ℂ)*𝓕 H x:=by
     rw [show g=_ from rfl,FourierTransform.fourier_add,FourierTransform.fourier_smul]
     change (c:ℂ)*𝓕 H x+𝓕 (D (D H)) x=_
     rw [hhat,hhat]
     push_cast
     linear_combination (2*(Real.pi:ℂ)*x)^2*𝓕 H x*Complex.I_sq
   rw [heq,hHhat,← ofReal_mul,ofReal_re]
   apply mul_nonpos_of_nonpos_of_nonneg _ (j8 _)
   have h1:1≤|x|:=by linarith
   have hx2:c≤x^2:=by nlinarith [j0 h1 (j16 x),sq_abs x]
   nlinarith only [hx2,j12 (show 0≤4*Real.pi^2-1 by nlinarith [pi_gt_three]) (j8 x)]
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory Filter
open scoped Topology FourierTransform SchwartzMap
private lemma k223 (u:ℝ) :
   (∫ s:ℝ,(Real.exp (-s^2/2):ℂ)*phase (u*s)) =
     ((Real.sqrt (2*Real.pi)*Real.exp (-u^2/2):ℝ):ℂ):=by
 let a:=Real.sqrt (2*Real.pi)
 have ha:a ≠ 0:=(sqrt_pos.mpr (by positivity)).ne'
 have he:charFun (gaussianReal 0 1) u=(Real.exp (-u^2/2):ℂ):=by simp [charFun_gaussianReal,neg_div]
 rw [charFun_apply_real,integral_gaussianReal_eq_integral_smul one_ne_zero] at he
 have hg (s:ℝ):gaussianPDFReal 0 1 s • Complex.exp ((u:ℂ)*s*Complex.I) =
     (a:ℂ)⁻¹*((Real.exp (-s^2/2):ℂ)*phase (u*s)):=by
   simp only [gaussianPDFReal,NNReal.coe_one,j43,sub_zero,real_smul,ofReal_mul,
     ofReal_inv,phase,a,j24]
 simp_rw [hg,integral_const_mul] at he
 change _=((a*Real.exp (-u^2/2):ℝ):ℂ)
 rw [ofReal_mul,← he,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha)]
private lemma k224 (g:𝓢(ℝ,ℂ)) :
   Tendsto (fun σ:ℝ => ∫ s:ℝ, ‖g (s/(2*Real.pi*σ))-g 0‖*Real.exp (-s^2/2)) atTop (𝓝 0):=by
 let M:=SchwartzMap.seminorm ℝ 0 0 g
 have hM (s:ℝ) : ‖g s‖≤M:=SchwartzMap.norm_le_seminorm ℝ g s
 have hi:Integrable (fun s:ℝ => Real.exp (-s^2/2)):=by
   convert integrable_exp_neg_mul_sq (by norm_num:(0:ℝ)< 1/2) using 1
   ext s; congr 1; ring
 have h:=tendsto_integral_filter_of_dominated_convergence (l:=(atTop:Filter ℝ))
   (F:=fun σ s => ‖g (s/(2*Real.pi*σ))-g 0‖*Real.exp (-s^2/2)) (f:=fun _ => 0)
   (fun s => (2*M)*Real.exp (-s^2/2)) (Eventually.of_forall (fun σ => by fun_prop))
   (Eventually.of_forall (fun σ => ae_of_all _ (fun s => by
     rw [norm_of_nonneg (j12 (j38 _) (exp_pos _).le)]
     exact j1 ((norm_sub_le ..).trans (by linarith [hM (s/(2*Real.pi*σ)),hM 0]))
       (exp_pos _).le))) (hi.const_mul _) (ae_of_all _ (fun s => by
     have hl:Tendsto (fun σ:ℝ => s/(2*Real.pi*σ)) atTop (𝓝 0):=by
       apply Filter.Tendsto.const_div_atTop
       exact tendsto_id.const_mul_atTop (by positivity)
     simpa using (((g.continuous.continuousAt.tendsto.comp hl).sub_const (g 0)).norm.mul_const (Real.exp (-s^2/2)))))
 simpa using h
theorem k225 {ν:ℝ} (hν:0< ν) :
   ∃ B:ℕ,∀ A:ℝ,0≤A→∃ δ:ℝ,0< δ∧∀ᶠ σ:ℝ in atTop,
     ∀ {Ω:Type*} (S:Finset Ω) (w X:Ω→ℝ) (u x:ℝ),
     (∀ o∈S,0≤w o)→|x-u|≤A*σ→
     (∫ s in Set.Icc (-(2*Real.pi*ν*σ)) (2*Real.pi*ν*σ),
       ‖(∑ o∈S,(w o:ℂ)*phase (-s*((X o-u)/σ)))-(Real.exp (-s^2/2):ℂ)‖)≤δ→
     ∃ o∈S,|X o-x|< B:=by
 classical
 obtain ⟨B,g,hg₀,hband,hsgn⟩:=k222 hν
 refine ⟨B,?_⟩
 intro A hA
 let M:=SchwartzMap.seminorm ℝ 0 0 g
 have hM (s:ℝ) : ‖g s‖≤M:=SchwartzMap.norm_le_seminorm ℝ g s
 have hMp:0< M:=hg₀.trans_le ((re_le_norm _).trans (hM 0))
 let c:=(g 0).re*(Real.sqrt (2*Real.pi)*Real.exp (-A^2/2))
 have hc:0< c:=j68 hg₀ (by positivity)
 refine ⟨c/(4*M),by positivity,?_⟩
 filter_upwards [(k224 g).eventually_lt_const (show 0< c/4 by positivity),
   eventually_gt_atTop (0:ℝ)] with σ hmod hσ
 intro Ω S w X u x hw hx hΔ
 let z:=(x-u)/σ
 let H:=2*Real.pi*σ
 have hH:0< H:=by dsimp [H]; positivity
 let I:=Set.Icc (-(2*Real.pi*ν*σ)) (2*Real.pi*ν*σ)
 let ψ s:= ∑ o∈S,(w o:ℂ)*phase (-s*((X o-u)/σ))
 let G (s:ℝ):=Real.exp (-s^2/2)
 let K (s:ℝ):=phase (z*s)
 have hK s : ‖K s‖=1:=norm_exp_ofReal_mul_I _
 have hG:Integrable G:=by
   convert integrable_exp_neg_mul_sq (by norm_num:(0:ℝ)< 1/2) using 1
   ext s; dsimp [G]; congr 1; ring
 let test s:=g (s/H)*K s*ψ s
 let ref s:=g (s/H)*K s*(G s:ℂ)
 let main s:=g 0*K s*(G s:ℂ)
 have gcompact:HasCompactSupport (fun s:ℝ => g (s/H)):=by
   apply HasCompactSupport.intro (K:=I) isCompact_Icc
   intro s hs
   apply hband
   rw [abs_div,j32 hH,lt_div_iff₀ hH]
   by_contra! hn
   apply hs
   change -(2*Real.pi*ν*σ)≤ s∧s≤2*Real.pi*ν*σ
   dsimp [H] at hn; constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2]
 have hg (s:ℝ) (hs:s ∉ I):g (s/H)=0:=by
   apply hband
   rw [abs_div,j32 hH,lt_div_iff₀ hH]
   by_contra! hn
   exact hs (by dsimp [I,H] at *; constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2])
 have ht:Integrable test:=by
   apply Continuous.integrable_of_hasCompactSupport (by dsimp [test,K,ψ,phase]; fun_prop)
   exact gcompact.mul_right.mul_right
 have hr:Integrable ref:=by
   apply Continuous.integrable_of_hasCompactSupport (by dsimp [ref,K,G,phase]; fun_prop)
   exact gcompact.mul_right.mul_right
 have hmain:Integrable main:=by
   refine (hG.const_mul ‖g 0‖).mono' (by dsimp [main,K,G,phase]; fun_prop) ?_
   exact ae_of_all _ (fun s => by simp only [main,norm_mul,hK,j43,norm_real,norm_eq_abs,G,abs_exp,le_refl])
 have herr : ‖(∫ s,test s)-(∫ s,ref s)‖≤c/4:=by
   rw [← integral_sub ht hr,← setIntegral_eq_integral_of_forall_compl_eq_zero
     (s:=I) (fun s hs => by simp [test,ref,hg s hs])]
   let Δ s:= ‖ψ s-(G s:ℂ)‖
   have hΔi:IntegrableOn Δ I:=ContinuousOn.integrableOn_Icc (by dsimp [Δ,ψ,G,phase]; fun_prop)
   have he:=norm_integral_le_of_norm_le (hΔi.const_mul M) (ae_of_all _ (fun s => show
       ‖test s-ref s‖≤M*Δ s by
     simp only [test,ref,← mul_sub,norm_mul,hK,j43,Δ]
     exact j1 (hM _) (j38 _)))
   apply he.trans
   rw [integral_const_mul]
   exact (j0 hΔ hMp.le).trans_eq (by field_simp)
 have herr' : ‖(∫ s,ref s)-(∫ s,main s)‖< c/4:=by
   rw [← integral_sub hr hmain]
   have hmi:Integrable (fun s:ℝ => ‖g (s/H)-g 0‖*G s):=by
     apply (hG.const_mul (2*M)).mono' (by dsimp [G]; fun_prop)
     exact ae_of_all _ (fun s => by
       rw [norm_of_nonneg (j12 (j38 _) (exp_pos _).le)]
       exact j1 ((norm_sub_le ..).trans (by linarith [hM (s/H),hM 0])) (exp_pos _).le)
   exact (norm_integral_le_of_norm_le hmi (ae_of_all _ (fun s => by
     simp only [ref,main,← sub_mul,norm_mul,hK,j43,norm_real,norm_eq_abs,G,abs_exp,le_refl]))).trans_lt hmod
 have hcenter : ∫ s,main s=g 0*((Real.sqrt (2*Real.pi)*Real.exp (-z^2/2):ℝ):ℂ):=by
   simp_rw [main,j24,j60 (K _) ((G _):ℂ),integral_const_mul]
   rw [← k223]
 have hlow:c≤(∫ s,main s).re:=by
   rw [hcenter,mul_re]
   simp only [ofReal_re,ofReal_im,j73,sub_zero]
   apply j0 _ hg₀.le
   apply j0 _ (j48 _)
   apply exp_le_exp.mpr
   have hz :|z|≤A:=by rw [abs_div,j32 hσ]; exact (j15 hσ).mpr hx
   nlinarith [mul_self_le_mul_self (j16 z) hz,sq_abs z]
 have hpos:0< (∫ s,test s).re:=by
   have h₁:=re_le_norm ((∫ s,ref s)-(∫ s,test s))
   have h₂:=re_le_norm ((∫ s,main s)-(∫ s,ref s))
   rw [sub_re,norm_sub_rev] at h₁ h₂
   linarith only [h₁,h₂,herr,herr',hlow,hc]
 by_contra! hn
 have hsum : ∫ s,test s=H* ∑ o∈S,(w o:ℂ)*𝓕 g (X o-x):=by
   have he s:test s= ∑ o∈S,(w o:ℂ) *
       (Complex.exp (((-2*Real.pi*(s/H)*(X o-x):ℝ):ℂ)*Complex.I)*g (s/H)):=by
     dsimp [test,ψ,K]
     rw [j3]
     apply j7 rfl
     intro o _
     rw [show g (s/H)*phase (z*s)*((w o:ℂ)*phase (-s*((X o-u)/σ))) =
       (w o:ℂ)*((phase (z*s)*phase (-s*((X o-u)/σ)))*g (s/H)) by ring]
     congr 2
     unfold phase
     rw [← j54,← add_mul,← ofReal_add]
     congr 3
     dsimp [z,H]; field_simp; ring
   simp_rw [he]
   have hi (o:Ω):Integrable (fun s:ℝ => (w o:ℂ)*(Complex.exp (((-2*Real.pi*(s/H)*(X o-x):ℝ):ℂ)*Complex.I)*g (s/H))):=
     Continuous.integrable_of_hasCompactSupport (by fun_prop) (gcompact.mul_left.mul_left)
   rw [integral_finsetSum _ (fun o _ => hi o),j3]
   apply j7 rfl
   intro o _
   rw [integral_const_mul,SchwartzMap.fourier_coe,fourier_real_eq_integral_exp_smul]
   simp only [smul_eq_mul]
   let A (s:ℝ):=Complex.exp (((-2*Real.pi*s*(X o-x):ℝ):ℂ)*Complex.I)*g s
   have hh:=Measure.integral_comp_mul_left A H⁻¹
   simp only [inv_inv,j32 hH,real_smul] at hh
   convert j36 (fun q:ℂ => (w o:ℂ)*q) hh using 1
   · simp [A,j39]
   · ring
 rw [hsum,re_ofReal_mul,Complex.re_sum] at hpos
 have hn':=Finset.sum_nonpos (s:=S) (fun o ho => show ((w o:ℂ)*𝓕 g (X o-x)).re≤0 by
   rw [re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hw o ho) (hsgn _ (hn o ho)))
 exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hH.le hn')) hpos
end KSSS
namespace KSSS
private lemma k226 (a b:ℝ):phase (a+b)=phase a*phase b:=by
 simp [phase,add_mul,j54]
private lemma k227 {p s:ℝ} (hp:0≤p) (hp' :p≤1) (hs :|s|≤1) :
   ‖(1-(p:ℂ))+(p:ℂ)*phase s‖≤Real.exp (-p*(1-p)*s^2/4):=by
 have hcs:=Real.cos_bound hs
 have h2:s^2≤1:=by nlinarith [mul_self_le_mul_self (j16 _) hs,sq_abs s]
 have h4:s^4≤ s^2:=by nlinarith [j12 (j8 s) (j46.mpr h2)]
 have hcos:s^2/4≤1-Real.cos s:=by
   rw [pow_abs,j19 (by positivity:0≤ s^4)] at hcs
   nlinarith [(abs_le.mp hcs).2]
 have he : ‖(1-(p:ℂ))+(p:ℂ)*phase s‖^2=1-2*p*(1-p)*(1-Real.cos s):=by
   rw [sq_norm,normSq_apply]
   simp only [phase,Complex.add_re,Complex.add_im,sub_re,Complex.sub_im,Complex.one_re,
     Complex.one_im,ofReal_re,ofReal_im,mul_re,mul_im,
     Complex.I_re,Complex.I_im,j73,zero_mul,j43,zero_add,sub_zero,Complex.exp_re,Complex.exp_im,
     exp_zero,j56,add_zero]
   nlinarith only [show p^2*((Real.sin s)^2+(Real.cos s)^2)=p^2 by rw [Real.sin_sq_add_cos_sq,j43]]
 apply le_of_sq_le_sq _ (exp_pos _).le
 rw [he,sq,← exp_add]
 have hnn:0≤2*p*(1-p):=by positivity
 nlinarith only [j0 hcos hnn,add_one_le_exp (-p*(1-p)*s^2/4+ -p*(1-p)*s^2/4)]
private lemma k228 {V:Type*} [DecidableEq V] (S:Finset V) (p s x:ℝ) :
   (∑ U∈S.powerset,(k70 S U p:ℂ)*phase (x+U.card*s)) =
     phase x*((1-(p:ℂ))+(p:ℂ)*phase s)^S.card:=by
 have he U:(k70 S U p:ℂ)*phase (x+U.card*s) =
     phase x*((∏ _i∈U,(p:ℂ)*phase s)*∏ _i∈S \ U,(1-(p:ℂ))):=by
   rw [k226]
   have hpow:phase (U.card*s)=(phase s)^U.card:=by
     unfold phase
     rw [← Complex.exp_nat_mul]; push_cast; ring_nf
   simp only [hpow,k70,ofReal_mul,ofReal_pow,ofReal_sub,Complex.ofReal_one,
     prod_const,j50]
   ring
 simp_rw [he,← j3,← prod_add]
 simp [add_comm]
open Classical in
theorem k229 {Ω:Type*} (S:Finset Ω) (w y:Ω→ℝ)
   (hw :∀ o∈S,0≤w o) (hm : ∑ o∈S,w o=1) (q:ℕ) (hq:0< q)
   {e:ℝ} (he:0≤e)
   (hh :∀ a b:ℕ,a< q→ b< q→ a ≠ b→
     ‖∑ o∈S,(w o:ℂ)*phase (((a:ℝ)-b)*y o)‖≤e) :
   (∑ o∈S.filter (fun o => ∃ z:ℤ,|y o-2*Real.pi*z|≤1/q),w o)≤4/q+4*e:=by
 classical
 let T:=S.filter (fun o => ∃ z:ℤ,|y o-2*Real.pi*z|≤1/q)
 have hqr:0< (q:ℝ):=by exact_mod_cast hq
 have hlower o (ho:o∈T):(q:ℝ)^2/4≤k169 q (y o):=by
   obtain ⟨z,hz⟩:=(j2.mp ho).2
   have hc a (ha:a∈Finset.range q):(1/2:ℝ)≤Real.cos (a*y o):=by
     have haz :|a*(y o-2*Real.pi*z)|≤1:=by
       rw [j57,j19 (j4 a)]
       calc
         _≤(q:ℝ)*(1/q):=j25 (j29.mpr (j61.mp ha).le) hz (j16 _) hqr.le
         _=1:=by field_simp
     have hshift:Real.cos (a*(y o-2*Real.pi*z))=Real.cos (a*y o):=by
       have h:=Real.cos_sub_int_mul_two_pi (a*y o) ((a:ℤ)*z)
       convert h using 2
       push_cast
       ring
     rw [← hshift]
     nlinarith only [Real.one_sub_sq_div_two_le_cos (x:=a*(y o-2*Real.pi*z)),
       mul_self_le_mul_self (j16 _) haz,sq_abs (a*(y o-2*Real.pi*z))]
   have hs:=j6 hc
   simp only [j23,card_range,j17] at hs
   dsimp [k169]
   nlinarith only [mul_self_le_mul_self (show 0≤(q:ℝ)*(1/2) by positivity) hs,
     j8 (∑ a∈Finset.range q,Real.sin (a*y o))]
 let C (a b:ℕ):= ∑ o∈S,w o*Real.cos (((a:ℝ)-b)*y o)
 have hC a b (ha:a∈Finset.range q) (hb:b∈Finset.range q) :
     C a b≤(if a=b then 1 else 0)+e:=by
   by_cases h:a=b
   · subst b; simp [C,hm,he]
   · have hreal:C a b=(∑ o∈S,(w o:ℂ)*phase (((a:ℝ)-b)*y o)).re:=by
       simp only [C,Complex.re_sum,phase,Complex.exp_re,mul_re,
         ofReal_re,ofReal_im,Complex.I_re,Complex.I_im,j73,zero_mul,sub_zero,
         mul_im,j43,exp_zero,j56,add_zero]
     rw [hreal,if_neg h,zero_add]
     exact (re_le_norm _).trans (hh _ _ (j61.mp ha) (j61.mp hb) h)
 have htotal : ∑ o∈S,w o*k169 q (y o)= ∑ a∈Finset.range q, ∑ b∈Finset.range q,C a b:=by
   have heq o:=k171 q (y o) 0
   simp only [Real.cos_zero,j43,zero_add,← sub_mul] at heq
   simp_rw [heq,j3]; unfold C
   rw [j31]
   exact j7 rfl (fun a _ => j31)
 have hhi:=j6 (fun a ha => j6 (fun b hb => hC a b ha hb))
 simp only [j11,j23,j17,card_range] at hhi
 have hsumdiag (a:ℕ) (ha:a∈Finset.range q):(∑ b∈Finset.range q,if a=b then (1:ℝ) else 0)=1:=by simp [ha]
 rw [j7 rfl hsumdiag,j23,card_range,j17,j43] at hhi
 have hlow:(∑ o∈T,w o)*((q:ℝ)^2/4)≤ ∑ o∈S,w o*k169 q (y o):=by
   rw [j20]
   apply (j6 (fun o ho => j0 (hlower o ho)
     (hw o (j2.mp ho).1))).trans
   exact sum_le_sum_of_subset_of_nonneg (j18 _ _)
     (fun o ho _ => j12 (hw o ho) (k170 _ _))
 rw [htotal] at hlow
 apply le_of_mul_le_mul_right (a:=(q:ℝ)^2/4) _ (by positivity)
 change (∑ o∈T,w o)*_≤_
 apply (hlow.trans hhi).trans
 field_simp; ring_nf; rfl
open Classical in
theorem k230 {V:Type*} [DecidableEq V] (S:Finset V)
   {p s x δ:ℝ} (hp:0≤p) (hp' :p≤1) (K q:ℕ) (hK:0< K) (hq:0< q)
   (hstep:(q:ℝ)*|(K:ℝ)*s|≤1) (hδ:(K:ℝ)*δ≤1/q) :
   (∑ U∈S.powerset.filter (fun U => ∃ z:ℤ,|x+U.card*s-2*Real.pi*z|≤δ),
     k70 S U p)≤4/q+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*S.card):=by
 classical
 let y (U:Finset V):=(K:ℝ)*(x+U.card*s)
 have hKr:0≤(K:ℝ):=(j66.mpr hK).le
 have hm U:0≤k70 S U p:=
   j12 (j45 hp _) (j45 (j46.mpr hp') _)
 have hsum : ∑ U∈S.powerset,k70 S U p=1:=by
   simpa using k71 S p 1
 apply j41 _ (k229 S.powerset (k70 S · p) y
   (fun U _ => hm U) hsum q hq (exp_pos _).le ?_)
 · apply sum_le_sum_of_subset_of_nonneg _ (fun U _ _ => hm U)
   intro U hU
   obtain ⟨hmem,z,hz⟩:=j2.mp hU
   refine j2.mpr ⟨hmem,(K:ℤ)*z,?_⟩
   have he:y U-2*Real.pi*↑((K:ℤ)*z)=(K:ℝ)*(x+U.card*s-2*Real.pi*z):=by
     dsimp [y]; push_cast; ring
   rw [he,j57,j19 hKr]
   exact (j0 hz hKr).trans hδ
 intro a b ha hb hab
 let d:=(a:ℝ)-b
 have hd :|d|≤q:=by
   have ha' :(a:ℝ)≤q:=by exact_mod_cast ha.le
   have hb' :(b:ℝ)≤q:=by exact_mod_cast hb.le
   exact abs_le.mpr ⟨by dsimp [d]; linarith [j4 (α:=ℝ) a],
     by dsimp [d]; linarith [j4 (α:=ℝ) b]⟩
 have hd' :1≤|d|:=by
   rcases lt_or_gt_of_ne hab with h|h
   · have h' :(a:ℝ)+1≤b:=by exact_mod_cast h
     rw [abs_of_nonpos (by dsimp [d]; linarith:d≤0)]
     dsimp [d]; linarith
   · have h' :(b:ℝ)+1≤a:=by exact_mod_cast h
     rw [j19 (by dsimp [d]; linarith:0≤d)]
     dsimp [d]; linarith
 have he U:((a:ℝ)-b)*y U=d*(K:ℝ)*x+U.card*(d*((K:ℝ)*s)):=by dsimp [d,y]; ring
 simp_rw [he]
 rw [k228,norm_mul,phase,norm_exp_ofReal_mul_I,j56,norm_pow]
 have hs :|d*((K:ℝ)*s)|≤1:=by
   rw [j57]
   exact (j1 hd (j16 _)).trans hstep
 apply (j14 (j38 _) (k227 hp hp' hs) _).trans
 rw [← Real.exp_nat_mul]
 apply exp_le_exp.mpr
 have hd2:1≤d^2:=by nlinarith only [mul_self_le_mul_self (by norm_num:(0:ℝ)≤1) hd',sq_abs d]
 have h1:=j1 hd2 (j8 ((K:ℝ)*s))
 have h2:=j0 h1 (j12 hp (j46.mpr hp'))
 have h3:=j0 h2 (j4 (α:=ℝ) S.card)
 linarith only [h3]
private lemma k231 {V:Type*} [DecidableEq V]
   (S T:Finset V) (h:Disjoint S T) (p:ℝ) (F:Finset V→ℝ) :
   (∑ U∈(S∪T).powerset,k70 (S∪T) U p*F U) =
     ∑ A∈S.powerset,k70 S A p*∑ B∈T.powerset,k70 T B p*F (A∪B):=by
 classical
 simp_rw [j3,← j24]
 rw [← Finset.sum_product']
 apply sum_bij' (fun U _ => (U∩S,U∩T)) (fun P _ => P.1∪P.2)
 · intro U _; simp
 · intro P hP; obtain ⟨hA,hB⟩:=j49.mp hP
   exact j9.mpr (Finset.union_subset_union (j9.mp hA) (j9.mp hB))
 · intro U hU; have hs:=j9.mp hU
   ext i; simp only [j37,Finset.mem_inter]; grind
 · rintro ⟨A,B⟩ hAB
   obtain ⟨hA,hB⟩:=j49.mp hAB
   have hAS:=j9.mp hA
   have hBT:=j9.mp hB
   have hd:=Finset.disjoint_left.mp h
   apply Prod.ext <;> ext i <;> simp only [j37,Finset.mem_inter] <;> grind
 · intro U hU
   have hs:=j9.mp hU
   have he:U∩S ∪ (U∩T)=U:=by ext i; simp only [j37,Finset.mem_inter]; grind
   have hd:=Finset.disjoint_left.mp h
   have h1:=card_union_of_disjoint (h.mono (Finset.inter_subset_right (s₁:=U)) (Finset.inter_subset_right (s₁:=U)))
   rw [he] at h1
   have hf:(S∪T) \ U=(S \ (U∩S)) ∪ (T \ (U∩T)):=by
     ext i; simp only [j13,j37,Finset.mem_inter]; tauto
   have h2:=card_union_of_disjoint (h.mono (j26 (t:=U∩S)) (j26 (t:=U∩T)))
   rw [← hf] at h2
   simp only [k70,he,h1,h2,pow_add]; ring
open Classical in
theorem k232 {V ι:Type*} [DecidableEq V] [DecidableEq ι]
   (D:Finset ι) (J:Finset V) (N H:ι→ Finset V) (p s δ:ℝ) (x:ι→ℝ)
   {e:ℝ} (hp:0≤p) (hp' :p≤1) (he:0≤e)
   (hH :∀ i∈D,H i ⊆ J∧H i ⊆ N i)
   (hpriv :∀ i∈D,∀ j∈D,i ≠ j→ Disjoint (H i) (N j))
   (hc :∀ i∈D,∀ u:ℝ,(∑ W∈(H i).powerset.filter
     (fun W => ∃ z:ℤ,|u+W.card*s-2*Real.pi*z|≤δ),k70 (H i) W p)≤e) :
   (∑ U∈J.powerset.filter (fun U => ∀ i∈D,∃ z:ℤ,|x i+(U∩N i).card*s-2*Real.pi*z|≤δ),
     k70 J U p)≤e^D.card:=by
 classical
 induction D using Finset.induction_on generalizing J with
 | empty =>
   simpa using (le_of_eq (by simpa using k71 J p 1:(∑ U∈J.powerset,k70 J U p)=1))
 | @insert i D hi ih =>
   let T:=H i
   let S:=J \ T
   have hTS:=(hH i (Finset.mem_insert_self _ _)).1
   have hu:S∪T=J:=Finset.sdiff_union_of_subset hTS
   have hd:Disjoint S T:=Finset.sdiff_disjoint
   have hm U:0≤k70 S U p:=j12 (j45 hp _) (j45 (j46.mpr hp') _)
   let good (E:Finset ι) (U:Finset V):=∀ j∈E,∃ z:ℤ,|x j+(U∩N j).card*s-2*Real.pi*z|≤δ
   have hsplit:=k231 S T hd p (fun U => if good (insert i D) U then 1 else 0)
   rw [hu] at hsplit
   have hother j (hj:j∈D):Disjoint T (N j):=
     hpriv i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
   have hT:T ⊆ N i:=(hH i (Finset.mem_insert_self _ _)).2
   have hinner A (hA:A∈S.powerset) :
       (∑ B∈T.powerset,k70 T B p*(if good (insert i D) (A∪B) then 1 else 0))≤
         if good D A then e else 0:=by
     have hAS:=j9.mp hA
     have hdec B (hB:B∈T.powerset) :
         good (insert i D) (A∪B)↔good D A∧
           ∃ z:ℤ,|(x i+(A∩N i).card*s)+B.card*s-2*Real.pi*z|≤δ:=by
       have hBT:=j9.mp hB
       have hAB:Disjoint (A∩N i) B:=hd.mono ((Finset.inter_subset_left).trans hAS) hBT
       have hf:(A∪B)∩N i=(A∩N i)∪B:=by
         rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hBT.trans hT)]
       have hor j (hj:j∈D):(A∪B)∩N j=A∩N j:=by
         rw [Finset.union_inter_distrib_right,Finset.disjoint_iff_inter_eq_empty.mp ((hother j hj).mono_left hBT),Finset.union_empty]
       simp only [good,Finset.forall_mem_insert,hf,card_union_of_disjoint hAB,j71,add_mul]
       constructor
       · rintro ⟨h₁,h₂⟩; exact ⟨fun j hj => hor j hj ▸ h₂ j hj,by simpa only [add_assoc] using h₁⟩
       · rintro ⟨h₂,h₁⟩; exact ⟨by simpa only [add_assoc] using h₁,fun j hj => (hor j hj).symm ▸ h₂ j hj⟩
     by_cases hg:good D A
     · rw [if_pos hg]
       apply j41 _ (hc i (Finset.mem_insert_self _ _) (x i+(A∩N i).card*s))
       rw [sum_filter]; apply j6
       intro B hB; simp [hdec B hB,hg,mul_ite,T]
     · rw [if_neg hg]; apply le_of_eq
       exact sum_eq_zero (fun B hB => by simp [hdec B hB,hg])
   have hih:=ih S (fun j hj => ⟨fun v hv => j13.mpr
     ⟨(hH j (Finset.mem_insert_of_mem hj)).1 hv,fun hvt =>
       Finset.disjoint_left.mp (hother j hj) hvt ((hH j (Finset.mem_insert_of_mem hj)).2 hv)⟩,
     (hH j (Finset.mem_insert_of_mem hj)).2⟩)
     (fun a ha b hb => hpriv a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb))
     (fun a ha => hc a (Finset.mem_insert_of_mem ha))
   change (∑ U∈J.powerset.filter (good (insert i D)),k70 J U p)≤_
   simp only [mul_ite,j43,j73] at hsplit
   rw [sum_filter,hsplit,card_insert_of_notMem hi,pow_succ]
   apply (j6 (fun A hA => j0
     (by simpa only [mul_ite,j43,j73] using hinner A hA) (hm A))).trans
   apply j41 _ (j1 hih he)
   rw [j20,sum_filter]
   apply j6
   intro A _; by_cases h:good D A <;> simp [good] at h ⊢
open Classical in
theorem k233 {V:Type*} [DecidableEq V] (G:SimpleGraph V) (D J:Finset V)
   (m:ℕ) (hm :∀ i∈D,m≤(switchCell G J D {i}).card)
   {p s δ:ℝ} (hp:0≤p) (hp' :p≤1) (x:V→ℝ) (K q:ℕ)
   (hK:0< K) (hq:0< q) (hstep:(q:ℝ)*|(K:ℝ)*s|≤1) (hδ:(K:ℝ)*δ≤1/q) :
   (∑ U∈J.powerset.filter (fun U => ∀ i∈D,∃ z:ℤ,
     |x i+(degreeInto G U i:ℝ)*s-2*Real.pi*z|≤δ),k70 J U p)≤
       (4/q+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m))^D.card:=by
 classical
 let N (i:V):=J.filter (G.Adj i)
 let H (i:V):=if hi:i∈D then (Finset.exists_subset_card_eq (hm i hi)).choose else ∅
 have hH i (hi:i∈D):H i ⊆ switchCell G J D {i}∧(H i).card=m:=by
   simpa only [H,dif_pos hi] using (Finset.exists_subset_card_eq (hm i hi)).choose_spec
 have hcell i (hi:i∈D) v (hv:v∈H i):v∈J∧G.Adj i v∧∀ j∈D,i ≠ j→ Gᶜ.Adj j v:=by
   have h:=(hH i hi).1 hv
   simp only [switchCell,j2] at h
   exact ⟨h.1,by simpa using h.2 i hi,fun j hj hij => by simpa [hij.symm] using h.2 j hj⟩
 have hs i (hi:i∈D):H i ⊆ J∧H i ⊆ N i:=by
   refine ⟨fun v hv => (hcell i hi v hv).1,fun v hv => j2.mpr ⟨(hcell i hi v hv).1,?_⟩⟩
   exact (hcell i hi v hv).2.1
 have hd i (hi:i∈D) j (hj:j∈D) (hij:i ≠ j):Disjoint (H i) (N j):=by
   apply Finset.disjoint_left.mpr
   intro v hv hN
   have hn:=(hcell i hi v hv).2.2 j hj hij
   exact hn.2 (j2.mp hN).2
 have h:=k232 D J N H p s δ x (e:=4/q+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m)) hp hp' (by positivity) hs hd (fun i hi u => by
   simpa only [(hH i hi).2] using k230 (H i) (x:=u) hp hp' K q hK hq hstep hδ)
 apply j41 _ h
 apply sum_le_sum_of_subset_of_nonneg _ (fun U _ _ => j12 (j45 hp _) (j45 (j46.mpr hp') _))
 intro U hU
 obtain ⟨hUJ,hg⟩:=j2.mp hU
 refine j2.mpr ⟨hUJ,fun i hi => ?_⟩
 have he:U∩N i=U.filter (G.Adj i):=by
   ext v; simp only [N,Finset.mem_inter,j2]
   exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,j9.mp hUJ h.1,h.2⟩⟩
 rw [he]
 exact hg i hi
private noncomputable def circleResidual (s:ℝ):=s-2*Real.pi*round (s/(2*Real.pi))
private lemma k234 {p:ℝ} (hp:0≤p) (hp' :p≤1) (s:ℝ) :
   ‖(1-(p:ℂ))+(p:ℂ)*phase s‖≤Real.exp (-(2/Real.pi^2)*p*(1-p)*(circleResidual s)^2):=by
 let z:=round (s/(2*Real.pi))
 have hres:circleResidual s=2*Real.pi*(s/(2*Real.pi)-z):=by
   unfold circleResidual; dsimp [z]; field_simp
 have hr :|circleResidual s|≤Real.pi:=by
   rw [hres,j57,j32 (by positivity:0< 2*Real.pi)]
   have h:=j0 (abs_sub_round (s/(2*Real.pi))) (by positivity:0≤2*Real.pi)
   linarith only [h]
 have hc:=Real.cos_le_one_sub_mul_cos_sq hr
 have hcos:Real.cos (circleResidual s)=Real.cos s:=by
   simpa only [circleResidual,j60 (2*Real.pi) (z:ℝ),j24,z] using Real.cos_sub_int_mul_two_pi s z
 rw [hcos] at hc
 have hnorm : ‖(1-(p:ℂ))+(p:ℂ)*phase s‖^2=1-2*p*(1-p)*(1-Real.cos s):=by
   rw [sq_norm,normSq_apply]
   simp only [phase,Complex.add_re,Complex.add_im,sub_re,Complex.sub_im,Complex.one_re,
     Complex.one_im,ofReal_re,ofReal_im,mul_re,mul_im,
     Complex.I_re,Complex.I_im,j73,zero_mul,j43,zero_add,sub_zero,Complex.exp_re,Complex.exp_im,
     exp_zero,j56,add_zero]
   nlinarith only [show p^2*((Real.sin s)^2+(Real.cos s)^2)=p^2 by rw [Real.sin_sq_add_cos_sq,j43]]
 apply le_of_sq_le_sq _ (exp_pos _).le
 rw [hnorm,sq,← exp_add]
 have h:=j0 hc (show 0≤2*p*(1-p) by positivity)
 linarith only [h,add_one_le_exp (-(2/Real.pi^2)*p*(1-p)*(circleResidual s)^2+
   -(2/Real.pi^2)*p*(1-p)*(circleResidual s)^2)]
private lemma k235 {V:Type*} [DecidableEq V] (I:Finset V) (p b:ℝ) (y:V→ℝ) :
   (∑ U∈I.powerset,(k70 I U p:ℂ)*phase (b+∑ v∈U,y v)) =
     phase b*∏ v∈I,((p:ℂ)*phase (y v)+(1-(p:ℂ))):=by
 have hphase U:phase (∑ v∈U,y v)= ∏ v∈U,phase (y v):=by
   simp [phase,j20,Complex.exp_sum]
 have he U:(k70 I U p:ℂ)*phase (b+∑ v∈U,y v) =
     phase b*((∏ v∈U,(p:ℂ)*phase (y v))*∏ _v∈I \ U,(1-(p:ℂ))):=by
   simp only [k226,hphase,prod_mul_distrib,prod_const,k70,
     ofReal_mul,ofReal_pow,ofReal_sub,Complex.ofReal_one]; ring
 simp_rw [he,← j3,← prod_add]
private lemma k236 {V:Type*} [DecidableEq V] (I:Finset V) {p:ℝ}
   (hp:0≤p) (hp' :p≤1) (b:ℝ) (y:V→ℝ) :
   ‖∑ U∈I.powerset,(k70 I U p:ℂ)*phase (b+∑ v∈U,y v)‖≤
     Real.exp (-(2/Real.pi^2)*p*(1-p)*∑ v∈I,(circleResidual (y v))^2):=by
 rw [k235,norm_mul,phase,norm_exp_ofReal_mul_I,j56,norm_prod,
   j3,exp_sum]
 apply prod_le_prod (fun _ _ => j38 _) (fun v _ => ?_)
 simpa only [add_comm] using k234 hp hp' (y v)
private lemma k237 {V:Type*} [DecidableEq V] (I:Finset V)
   (F:Finset (Finset V)) (hF:(F:Set (Finset V)).PairwiseDisjoint id)
   (hI :∀ D∈F,D ⊆ I) (y:V→ℝ) {δ:ℝ} (hδ:0≤δ) :
   let good:=F.filter (fun D => ∃ i∈D,δ< |circleResidual (y i)|)
   good.card*δ^2≤ ∑ v∈I,(circleResidual (y v))^2:=by
 classical
 intro good
 have hsub:good.biUnion id ⊆ I:=Finset.biUnion_subset.mpr (fun D hD => hI D (j2.mp hD).1)
 have hdis:(good:Set (Finset V)).PairwiseDisjoint id:=fun _ ha _ hb =>
   hF (j2.mp ha).1 (j2.mp hb).1
 calc
   _= ∑ _D∈good,δ^2:=by simp
   _≤ ∑ D∈good, ∑ v∈D,(circleResidual (y v))^2:=by
     apply j6
     intro D hD
     obtain ⟨v,hv,h⟩:=(j2.mp hD).2
     apply j41 _ (Finset.single_le_sum (fun v _ => j8 (circleResidual (y v))) hv)
     nlinarith only [mul_self_le_mul_self hδ h.le,sq_abs (circleResidual (y v))]
   _= ∑ v∈good.biUnion id,(circleResidual (y v))^2:=(Finset.sum_biUnion hdis).symm
   _≤_:=sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => j8 _)
end KSSS
namespace KSSS
open scoped ComplexConjugate
private lemma k238 {α:Type*} (A:Finset α) (p:α→ℝ) (K:α→ℂ) :
   ∑ a∈A,p a*(K a).re=(∑ a∈A,(p a:ℂ)*K a).re:=by simp
theorem k239 {α β:Type*} (A:Finset α) (B:Finset β)
   (w:α→ℝ) (u:β→ℝ) (hw :∀ a∈A,0≤w a) (hu :∀ b∈B,0≤u b)
   (hm : ∑ a∈A,w a=1) (K:α→β→ℂ) :
   ‖∑ a∈A,(w a:ℂ)*∑ b∈B,(u b:ℂ)*K a b‖^2≤
     ∑ b∈B, ∑ c∈B,u b*u c*‖∑ a∈A,(w a:ℂ)*(K a b*conj (K a c))‖:=by
 classical
 let f a:= ∑ b∈B,(u b:ℂ)*K a b
 have hnorm : ‖∑ a∈A,(w a:ℂ)*f a‖≤ ∑ a∈A,w a*‖f a‖:=by
   apply (norm_sum_le _ _).trans
   apply j6
   intro a ha; rw [norm_mul,norm_real,norm_eq_abs,j19 (hw a ha)]
 have hcs:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul A (r:=fun a => w a*‖f a‖) hw
   (g:=fun a => w a*‖f a‖^2) (fun a ha => j12 (hw a ha) (j8 _)) (fun _ _ => by ring_nf; rfl)
 rw [hm,j56] at hcs
 apply ((j14 (j38 _) hnorm 2).trans hcs).trans
 have hprod a:f a*conj (f a)= ∑ b∈B, ∑ c∈B,(u b:ℂ)*u c*(K a b*conj (K a c)):=by
   simp only [f,map_sum,map_mul,conj_ofReal,j20,j3]
   rw [j31]
   apply j7 rfl; intro b _; apply j7 rfl; intro c _; ring
 have hsq a : ‖f a‖^2=(∑ b∈B, ∑ c∈B,(u b:ℂ)*u c*(K a b*conj (K a c))).re:=by
   rw [← hprod,Complex.mul_conj,ofReal_re,sq_norm]
 simp_rw [hsq,Complex.re_sum,← ofReal_mul,re_ofReal_mul,j3]
 rw [j31]
 apply j6
 intro b hb
 rw [j31]
 apply j6
 intro c hc
 calc
   _=u b*u c*∑ a∈A,w a*(K a b*conj (K a c)).re:=by
     rw [j3]; apply j7 rfl; intro a _; ring
   _≤_:=by rw [k238]; exact j0 (re_le_norm _)
                 (j12 (hu b hb) (hu c hc))
end KSSS
namespace KSSS
open Classical in
private lemma k240 {V Ω:Type*} [DecidableEq V] (I:Finset V)
   (F:Finset (Finset V)) (hf:F.Nonempty) (hd:(F:Set (Finset V)).PairwiseDisjoint id)
   (hI :∀ D∈F,D ⊆ I) (S:Finset Ω) (w:Ω→ℝ) (y:Ω→ V→ℝ)
   (hw :∀ o∈S,0≤w o) (hm : ∑ o∈S,w o=1) {δ c e:ℝ} (hδ:0≤δ) (hc:0≤c)
   (harc :∀ D∈F,(∑ o∈S.filter (fun o => ∀ i∈D,|circleResidual (y o i)|≤δ),w o)≤e) :
   (∑ o∈S,w o*Real.exp (-c*∑ v∈I,(circleResidual (y o v))^2))≤
     Real.exp (-c*((F.card:ℝ)*δ^2/2))+2*e:=by
 classical
 let bad (o:Ω) (D:Finset V):=∀ i∈D,|circleResidual (y o i)|≤δ
 let a:=Real.exp (-c*((F.card:ℝ)*δ^2/2))
 have hcard:0< (F.card:ℝ):=j66.mpr (card_pos.mpr hf)
 have hone o:Real.exp (-c*∑ v∈I,(circleResidual (y o v))^2)≤
     a+(2/F.card)*∑ D∈F,if bad o D then 1 else 0:=by
   have hb:(∑ D∈F,if bad o D then (1:ℝ) else 0)=(F.filter (bad o)).card:=by
     rw [card_filter,j53]; simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,bad]
   rw [hb]
   by_cases h:(F.card:ℝ)/2≤(F.filter (bad o)).card
   · have he:Real.exp (-c*∑ v∈I,(circleResidual (y o v))^2)≤1:=
       exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (j52 (fun _ _ => j8 _)))
     have hx:1≤2/F.card*((F.filter (bad o)).card:ℝ):=by
       field_simp; linarith
     exact he.trans (by linarith [exp_pos (-c*((F.card:ℝ)*δ^2/2))])
   · let T:=F.filter (fun D => ∃ i∈D,δ< |circleResidual (y o i)|)
     have ht:(F.filter (bad o)).card+T.card=F.card:=by
       convert card_filter_add_card_filter_not (s:=F) (bad o) using 2
       congr 1; ext D; simp [T,bad]
     have ht' :(F.card:ℝ)/2≤T.card:=by
       have heq:=j36 (fun n:ℕ => (n:ℝ)) ht
       push_cast at heq; linarith
     have hz:=k237 I F hd hI (y o) hδ
     change (T.card:ℝ)*δ^2≤_ at hz
     have hz' :F.card*δ^2/2≤ ∑ v∈I,(circleResidual (y o v))^2:=
       (by linarith only [j1 ht' (j8 δ)] :(F.card:ℝ)*δ^2/2≤T.card*δ^2).trans hz
     apply j41 (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz' (neg_nonpos.mpr hc)))
     exact le_add_of_nonneg_right (by positivity)
 have hsum:=j6 (fun o ho => j0 (hone o) (hw o ho))
 apply hsum.trans
 simp_rw [mul_add,j11,← j20,hm,j56]
 apply add_le_add_right
 calc
   _=(2/F.card)*∑ D∈F, ∑ o∈S,if bad o D then w o else 0:=by
     rw [j31 (s:=F)]
     simp only [j3,mul_ite,j43,j73]
     apply j7 rfl; intro o _
     apply j7 rfl; intro D _; split <;> ring
   _≤(2/F.card)*∑ _D∈F,e:=by
     apply j0 (j6 (fun D hD => ?_)) (by positivity)
     simpa only [sum_filter,bad] using harc D hD
   _=2*e:=by simp only [j23,j17]; field_simp
end KSSS
namespace KSSS
open scoped ComplexConjugate
private lemma k241 {V:Type*} [DecidableEq V]
   (I J:Finset V) (hd:Disjoint I J) (p:ℝ) (f:Finset V→ℂ) :
   (∑ U∈(I∪J).powerset,(k70 (I∪J) U p:ℂ)*f U) =
     ∑ A∈I.powerset,(k70 I A p:ℂ)*∑ B∈J.powerset,(k70 J B p:ℂ)*f (A∪B):=by
 apply Complex.ext
 · simpa only [Complex.re_sum,re_ofReal_mul] using k231 I J hd p (fun U => (f U).re)
 · simpa only [Complex.im_sum,Complex.im_ofReal_mul] using k231 I J hd p (fun U => (f U).im)
theorem k242 {V:Type*} [DecidableEq V] (G:SimpleGraph V)
   (I J:Finset V) (hIJ:Disjoint I J) (F:Finset (Finset V)) (hf:F.Nonempty)
   (hd:(F:Set (Finset V)).PairwiseDisjoint id) (hI :∀ D∈F,D ⊆ I)
   (m t:ℕ) (ht :∀ D∈F,D.card=t)
   (hm :∀ D∈F,∀ i∈D,m≤(switchCell G J D {i}).card)
   (l:V→ℝ) (b:ℝ) {p s δ:ℝ} (hp:0≤p) (hp' :p≤1) (hδ₀:0≤δ) (K q:ℕ)
   (hK:0< K) (hq:0< q) (hstep:(q:ℝ)*|(K:ℝ)*s|≤1) (hδ:(K:ℝ)*δ≤1/q) :
   ‖∑ U∈(I∪J).powerset,(k70 (I∪J) U p:ℂ)*phase (b+(edgesOn G U:ℝ)*s+∑ i∈U,l i)‖^2≤
     Real.exp (-(2/Real.pi^2)*p*(1-p)*(F.card*δ^2/2))+
       2*(4/q+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m))^t:=by
 classical
 let X U:=b+(edgesOn G U:ℝ)*s+∑ i∈U,l i
 let w (T U:Finset V):=k70 T U p
 let c:=(2/Real.pi^2)*p*(1-p)
 let e:=(4/q+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m))^t
 let Z:=Real.exp (-c*(F.card*δ^2/2))+2*e
 have hw T U:0≤w T U:=j12 (j45 hp _) (j45 (j46.mpr hp') _)
 have hsum T : ∑ U∈T.powerset,w T U=1:=by simpa [w] using k71 T p 1
 let y (B C:Finset V) (v:V):=(degreeInto G B v:ℝ)*s-(degreeInto G C v:ℝ)*s
 let g (B C:Finset V):=(edgesOn G B:ℝ)*s-(edgesOn G C:ℝ)*s+(∑ i∈B,l i)-(∑ i∈C,l i)
 have hX A (hA:A∈I.powerset) B (hB:B∈J.powerset) :
     X (A∪B)=b+(edgesOn G A:ℝ)*s+(edgesOn G B:ℝ)*s+
       (∑ v∈A,(degreeInto G B v:ℝ)*s)+(∑ v∈A,l v)+(∑ v∈B,l v):=by
   have hh:=hIJ.mono (j9.mp hA) (j9.mp hB)
   have hE:=k18 G B A hh.symm
   rw [Finset.union_comm] at hE
   simp only [X,hE,j71,j53,sum_union hh,← j20]; ring
 have hcorr A (hA:A∈I.powerset) B (hB:B∈J.powerset) C (hC:C∈J.powerset) :
     phase (X (A∪B))*conj (phase (X (A∪C)))=phase (g B C+∑ v∈A,y B C v):=by
   have hangle:X (A∪B)-X (A∪C)=g B C+∑ v∈A,y B C v:=by
     rw [hX A hA B hB,hX A hA C hC]; simp only [g,y,j28]; ring
   rw [← hangle]
   simp only [phase,← Complex.exp_conj,map_mul,conj_ofReal,Complex.conj_I,
     ← j54,ofReal_sub,sub_mul,mul_neg,← sub_eq_add_neg]
 have hlin B (hB:B∈J.powerset) C (hC:C∈J.powerset) :
     ‖∑ A∈I.powerset,(w I A:ℂ)*(phase (X (A∪B))*conj (phase (X (A∪C))))‖≤
       Real.exp (-c*∑ v∈I,(circleResidual (y B C v))^2):=by
   convert k236 I hp hp' (g B C) (y B C) using 1
   · congr 1; apply j7 rfl; intro A hA; rw [hcorr A hA B hB C hC]
   · dsimp [c]; ring_nf
 have hmean C:(∑ B∈J.powerset,w J B*Real.exp (-c*∑ v∈I,(circleResidual (y B C v))^2))≤Z:=by
   apply k240 I F hf hd hI J.powerset (w J) (y · C) (fun B _ => hw J B) (hsum J) hδ₀ (by dsimp [c]; positivity)
   intro D hD
   have h:=k233 G D J m (hm D hD) hp hp' (fun i => -(degreeInto G C i:ℝ)*s) K q hK hq hstep hδ
   rw [ht D hD] at h
   apply j41 _ h
   apply sum_le_sum_of_subset_of_nonneg _ (fun B _ _ => hw J B)
   intro B hB
   obtain ⟨hb,hv⟩:=j2.mp hB
   refine j2.mpr ⟨hb,fun i hi => ⟨round ((y B C i)/(2*Real.pi)),?_⟩⟩
   convert hv i hi using 2
   unfold circleResidual y; ring
 change ‖∑ U∈(I∪J).powerset,(k70 (I∪J) U p:ℂ)*phase (X U)‖^2≤_
 rw [k241 I J hIJ]
 apply (k239 I.powerset J.powerset (w I) (w J) (fun A _ => hw I A)
   (fun B _ => hw J B) (hsum I) (fun A B => phase (X (A∪B)))).trans
 rw [j31]
 calc
   _≤ ∑ C∈J.powerset,w J C*(∑ B∈J.powerset,w J B*Real.exp (-c*∑ v∈I,(circleResidual (y B C v))^2)):=by
     apply j6; intro C hC; rw [j3]; apply j6; intro B hB
     rw [← j24,j60 (w J C) (w J B)]
     exact j0 (hlin B hB C hC) (j12 (hw J B) (hw J C))
   _≤ ∑ C∈J.powerset,w J C*Z:=j6 (fun C _ => j0 (hmean C) (hw J C))
   _=Z:=by rw [← j20,hsum,j56]
   _=_:=by dsimp [Z,c,e]; ring_nf
end KSSS
namespace KSSS
open Filter
private lemma k243 {a d:ℝ} (ha:0< a) (hd:0< d) {L:ℝ} (hL:0< L) :
   ∀ᶠ n:ℕ in atTop,Real.exp (-d*(n:ℝ)^a)≤(n:ℝ)^(-L):=by
 filter_upwards [k140 (a:=a/2) (b:=a) (by linarith) (L/(a/2)/d),
   eventually_ge_atTop 1] with n h hn
 have hp:0< (n:ℝ):=by exact_mod_cast hn
 have h₁:=Real.log_le_rpow_div hp.le (by linarith:0< a/2)
 have h₂:=j0 h hd.le
 rw [rpow_def_of_pos hp (-L)]; apply exp_le_exp.mpr
 have he:d*(L/(a/2)/d*(n:ℝ)^(a/2))=L*((n:ℝ)^(a/2)/(a/2)):=by field_simp
 rw [he] at h₂
 linarith only [j0 h₁ hL.le,h₂]
private lemma k244 (ζ L:ℝ) (hζ:0< ζ) (hL:0≤L) {N:ℝ} (hN:0< N) :
   (Real.exp (-L/ζ))^⌊ζ*Real.log N⌋₊≤Real.exp (L/ζ)*N^(-L):=by
 rw [← Real.exp_nat_mul,rpow_def_of_pos hN,← exp_add]
 apply exp_le_exp.mpr
 have hh:=Nat.lt_floor_add_one (ζ*Real.log N)
 have hh':=j0 hh.le (j65 hL hζ.le)
 have he:L/ζ*(ζ*Real.log N)=L*Real.log N:=by field_simp
 rw [he] at hh'; simp only [div_eq_mul_inv] at hh' ⊢; linarith only [hh']
theorem k245 {C η M:ℝ} (hC:0< C) (hη:0< η)
   (hη' :η< 1/2) (hM:0< M) :
   ∃ ν:ℝ,0< ν∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∀ p s:ℝ,η≤p→ p≤1-η→(n:ℝ)^(-1+η)≤|s|→|s|≤ν→∀ (l:Fin n→ℝ) (z:ℝ),
     ‖∑ U∈(Finset.univ:Finset (Fin n)).powerset,(k70 Finset.univ U p:ℂ)*
       phase (z+(edgesOn G U:ℝ)*s+∑ i∈U,l i)‖≤(n:ℝ)^(-M):=by
 classical
 let b:=η/4
 have hb:0< b:=by dsimp [b]; positivity
 obtain ⟨ζ,hζ,hpack⟩:=k164 hC hb
 let L:=2*M+1
 have hL:0< L:=by dsimp [L]; positivity
 let u:=Real.exp (-L/ζ)
 have hu:0< u:=exp_pos _
 let q:= ⌈8/u⌉₊
 have hq:0< q:=Nat.ceil_pos.mpr (by positivity)
 have hqr:0< (q:ℝ):=j66.mpr hq
 have hqu:4/(q:ℝ)≤u/2:=by
   have h:=(j15 hu).mp (Nat.le_ceil (8/u))
   apply (j15 hqr).mpr; linarith only [h]
 let ν:=1/(2*(q:ℝ))
 let d:=min (η^2/4) (η^2/Real.pi^2)
 have hd:0< d:=lt_min (by positivity) (by positivity)
 refine ⟨ν,by dsimp [ν]; positivity,?_⟩
 filter_upwards [hpack,eventually_ge_atTop 1,k243 hb hd hL,
   k140 (a:=b-1/2) (b:=0) (by dsimp [b]; linarith) (2*q),
   k140 (a:=2*b-η) (b:=0) (by dsimp [b]; linarith) (2*q),
   k140 (a:= -L) (b:=0) (by linarith) (8/u),
   k140 (a:= -L) (b:= -2*M) (by dsimp [L]; linarith) (1+2*Real.exp (L/ζ))]
   with n hn hn1 hex hδ₁ hδ₂ hu₀ hlast
 intro G hG p s hp₀ hp₁ hs hs' l z
 let N:ℝ:=n
 have hN:0< N:=by dsimp [N]; exact_mod_cast hn1
 have hp:0≤p:=hη.le.trans hp₀
 have hp' :p≤1:=by linarith
 have hs₀:0< |s|:=(j21 hN _).trans_le hs
 obtain ⟨F,hF,hdis,hpatterns⟩:=hn G hG
 let I:=F.biUnion id
 let J:=Finset.univ \ I
 have hIJ:Disjoint I J:=Finset.disjoint_sdiff
 have huIJ:I∪J=Finset.univ:=by simp [J]
 let m:= ⌈N^(1-b)⌉₊
 let δ:=N^(b-1/2)
 have hδpos:0< δ:=j21 hN _
 let K:= ⌈δ/|s|⌉₊
 have hK:0< K:=Nat.ceil_pos.mpr (j75 hδpos hs₀)
 have hK₁:=(j15 hs₀).mp (Nat.le_ceil (δ/|s|))
 have hK₂:(K:ℝ)≤δ/|s|+1:=(Nat.ceil_lt_add_one (j65 hδpos.le hs₀.le)).le
 simp only [Real.rpow_zero] at hδ₁ hδ₂ hu₀
 have hδsq:δ^2=N^(2*b-1):=by
   rw [← j35,← j59 hN.le]; congr 1; norm_num; ring
 have hratio:δ^2/|s|≤N^(2*b-η):=by
   apply (j15 hs₀).mpr
   calc
     _=N^(2*b-η)*N^(-1+η):=by rw [hδsq,← j34 hN]; congr 1; ring
     _≤_:=j0 hs (j27 hN.le _)
 have hstep:(q:ℝ)*|(K:ℝ)*s|≤1:=by
   rw [j57,j19 (j4 _)]
   have h:=j1 hK₂ hs₀.le
   rw [add_mul,div_mul_cancel₀ _ hs₀.ne',j56] at h
   have hv:(q:ℝ)*ν=1/2:=by dsimp [ν]; field_simp
   linarith only [j0 h hqr.le,j0 hs' hqr.le,hv,hδ₁]
 have hwidth:(K:ℝ)*δ≤1/q:=by
   have h:=j1 hK₂ hδpos.le
   have he:(δ/|s|+1)*δ=δ^2/|s|+δ:=by ring
   rw [he] at h
   apply (j42 hqr).mpr
   linarith only [j0 h hqr.le,j0 hratio hqr.le,hδ₁,hδ₂]
 have hcell D (hD:D∈F) i (hi:i∈D):m≤(switchCell G J D {i}).card:=by
   have he:switchCell G J D {i}=switchCell G Finset.univ D {i} \ I:=by
     ext v; simp only [switchCell,J,j2,j13]; tauto
   rw [he]; exact Nat.ceil_le.mpr ((hpatterns D hD).2 {i} (Finset.singleton_subset_iff.mpr hi))
 have hf:F.Nonempty:=card_pos.mp (by exact_mod_cast (j21 hN _).trans_le hF)
 have h:=k242 G I J hIJ F hf hdis (fun D hD => Finset.subset_biUnion_of_mem id hD)
   m _ (fun D hD => (hpatterns D hD).1) hcell l z hp hp' hδpos.le K q hK hq hstep hwidth
 rw [huIJ] at h
 have hprod:N^(1-b)*δ^2=N^b:=by rw [hδsq,← j34 hN]; congr 1; ring
 have hPP:η^2≤p*(1-p):=by
   simpa only [sq] using j25 hp₀ (by linarith:η≤1-p) hη.le hp
 have hmass:N^b≤F.card*δ^2:=hprod ▸ j1 hF (j8 _)
 have hscale:N^b≤(m:ℝ)*((K:ℝ)*s)^2:=by
   rw [← hprod]; apply j25 (Nat.le_ceil _) _ (j8 _) (j4 _)
   have hh:δ≤|(K:ℝ)*s|:=by rw [j57,j19 (j4 _)]; exact hK₁
   nlinarith only [mul_self_le_mul_self hδpos.le hh,sq_abs ((K:ℝ)*s)]
 have hfirst:Real.exp (-(2/Real.pi^2)*p*(1-p)*(F.card*δ^2/2))≤N^(-L):=by
   apply j41 (exp_le_exp.mpr ?_) hex
   have h₁:=j25 hPP hmass (j27 hN.le _) (j12 hp (j46.mpr hp'))
   have h₂:=j1 (min_le_right (η^2/4) (η^2/Real.pi^2)) (j27 hN.le b)
   have h₃:=j0 h₁ (by positivity:0≤1/Real.pi^2)
   dsimp only [d]; simp only [div_eq_mul_inv] at h₂ h₃ ⊢; linarith only [h₂,h₃]
 have hsecond:Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m)≤N^(-L):=by
   apply j41 (exp_le_exp.mpr ?_) hex
   have h₁:=j25 hPP hscale (j27 hN.le _) (j12 hp (j46.mpr hp'))
   have h₂:=j1 (min_le_left (η^2/4) (η^2/Real.pi^2)) (j27 hN.le b)
   dsimp only [d]; linarith only [h₁,h₂]
 have hbase:4/(q:ℝ)+4*Real.exp (-p*(1-p)*((K:ℝ)*s)^2/4*m)≤u:=by
   have hu':=j0 hu₀ hu.le
   field_simp at hu'
   linarith only [hqu,hsecond,hu']
 have ht:=(j14 (by positivity) hbase ⌊ζ*Real.log N⌋₊).trans (k244 ζ L hζ hL.le hN)
 apply le_of_sq_le_sq _ (j27 hN.le _)
 rw [show (N^(-M))^2=N^(-2*M) by rw [← j35,← j59 hN.le]; congr 1; norm_num; ring]
 apply h.trans
 linarith only [hfirst,ht,hlast]
theorem k246 {C η M:ℝ} (hC:0< C) (hη:0< η)
   (hη' :η< 1/2) (hM:0< M) :
   ∃ ν:ℝ,0< ν∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∀ k:ℕ,η*n≤k→(k:ℝ)≤(1-η)*n→∀ s:ℝ,(n:ℝ)^(-1+η)≤|s|→|s|≤ν→
     ∀ (w:Fin n→ℝ) (z:ℝ),
     ‖∑ U∈(Finset.univ:Finset (Fin n)).powersetCard k,
       phase ((z+(edgesOn G U:ℝ)+∑ i∈U,w i)*s)‖ /
       ((Finset.univ:Finset (Fin n)).powersetCard k).card≤(n:ℝ)^(-M):=by
 obtain ⟨ν,hν,h⟩:=k245 hC hη hη' (show 0< M+2 by linarith)
 refine ⟨ν,hν,?_⟩
 filter_upwards [h,eventually_ge_atTop 2] with n hn hn₂
 intro G hG k hk hk' s hs hs' w z
 have hn' :0< (n:ℝ):=by exact_mod_cast (show 0< n by omega)
 have hn2:2≤(n:ℝ):=by exact_mod_cast hn₂
 have hk₀:0< k:=by exact_mod_cast (j68 hη hn').trans_le hk
 have hkn:k< n:=by exact_mod_cast (show (k:ℝ)< n by nlinarith [j68 hη hn'])
 have hcard:(Finset.univ:Finset (Fin n)).card=n:=by simp
 let f U:=(z+(edgesOn G U:ℝ)+∑ i∈U,w i)*s
 have hbound:=k218 (Finset.univ:Finset (Fin n)) k hk₀ (by rwa [hcard]) f
   (ε:=(n:ℝ)^(-(M+2))) (fun r => by
   rw [hcard]
   have ht:=hn G hG ((k:ℝ)/n) s ((j42 hn').mpr hk) ((j15 hn').mpr hk') hs hs'
     (fun i => w i*s+r) (z*s)
   have he U:f U+U.card*r=z*s+(edgesOn G U:ℝ)*s+∑ i∈U,(w i*s+r):=by
     simp only [f,j11,j23,j17,← j20]; ring
   simpa only [he] using ht)
 rw [hcard] at hbound
 apply hbound.trans
 calc
   _≤(n:ℝ)^(2:ℝ)*(n:ℝ)^(-(M+2)):=by
     apply j1 _ (j27 hn'.le _)
     rw [Real.rpow_two]; nlinarith [j8 ((n:ℝ)-2)]
   _=_:=by rw [← j34 hn']; congr 1; ring
end KSSS
namespace KSSS
private lemma k247 {V:Type*} [DecidableEq V] (J:Finset V)
   (a:V→ℝ) (s:ℝ) :
   (∑ U∈J.powerset,Real.exp (s*∑ j∈J,a j*(if j∈U then 1 else -1)))≤
     2^J.card*Real.exp (s^2*(∑ j∈J,(a j)^2)/2):=by
 classical
 have he U (hU:U∈J.powerset):Real.exp (s*∑ j∈J,a j*(if j∈U then 1 else -1)) =
     (∏ j∈U,Real.exp (s*a j))*∏ j∈J \ U,Real.exp (-(s*a j)):=by
   have hh:=sum_sdiff (s₁:=U) (s₂:=J) (f:=fun j => a j*(if j∈U then (1:ℝ) else -1)) (j9.mp hU)
   rw [← hh,mul_add,exp_add,j60]
   congr 1
   · rw [← exp_sum,j3]; congr 1; exact j7 rfl (fun j hj => by simp [hj])
   · rw [← exp_sum,j3]; congr 1; exact j7 rfl (fun j hj => by simp [(j13.mp hj).2])
 rw [j7 rfl he,← prod_add]
 have hfac j:Real.exp (s*a j)+Real.exp (-(s*a j))≤2*Real.exp ((s*a j)^2/2):=by
   have hh:=Real.cosh_le_exp_half_sq (s*a j); rw [Real.cosh_eq] at hh; linarith only [hh]
 apply (prod_le_prod (fun _ _ => by positivity) (fun j _ => hfac j)).trans
 rw [prod_mul_distrib,prod_const,← exp_sum,← j62]
 simp only [j50,j3,le_refl]
theorem k248 {V ι:Type*} [DecidableEq V]
   (I:Finset ι) (J:Finset V) (a:ι→ V→ℝ) {N R:ℝ} (hN:0< N) (hR:0≤R)
   (ha :∀ i∈I, ∑ j∈J,(a i j)^2≤N) :
   ((J.powerset.filter (fun U => ∃ i∈I,R≤|∑ j∈J,a i j*(if j∈U then 1 else -1)|)).card:ℝ) /
     2^J.card≤2*I.card*Real.exp (-R^2/(2*N)):=by
 classical
 let T i (U:Finset V):= ∑ j∈J,a i j*(if j∈U then (1:ℝ) else -1)
 let s:=R/N
 have hs:0≤ s:=j65 hR hN.le
 have htail i (hi:i∈I) (ε:ℝ) (hε:ε^2=1) :
     ((J.powerset.filter (fun U => R≤ε*T i U)).card:ℝ)≤
       2^J.card*Real.exp (-R^2/(2*N)):=by
   let B:=J.powerset.filter (fun U => R≤ε*T i U)
   have h₁:(B.card:ℝ)*Real.exp (s*R)≤ ∑ U∈J.powerset,Real.exp (s*(ε*T i U)):=by
     apply j41 (b:= ∑ U∈B,Real.exp (s*(ε*T i U))) (by
       rw [← j17,← j23]
       exact j6 (fun U hU => exp_le_exp.mpr (j0 (j2.mp hU).2 hs))) _
     exact sum_le_sum_of_subset_of_nonneg (j18 _ _) (fun U _ _ => (exp_pos _).le)
   have h₂:=k247 J (a i) (s*ε)
   simp only [j24,j50,hε,j43] at h₂
   change (B.card:ℝ)≤_
   apply le_of_mul_le_mul_right (a:=Real.exp (s*R)) _ (exp_pos _)
   rw [j24,← exp_add]
   apply (h₁.trans h₂).trans
   apply j0 (exp_le_exp.mpr ?_) (by positivity)
   have he : -R^2/(2*N)+s*R=s^2*N/2:=by dsimp [s]; field_simp; ring
   rw [he]; exact div_le_div_of_nonneg_right (j0 (ha i hi) (j8 _)) (by norm_num)
 let B i:=J.powerset.filter (fun U => R≤|T i U|)
 have hB i (hi:i∈I):((B i).card:ℝ)≤2*(2^J.card*Real.exp (-R^2/(2*N))):=by
   let A:=J.powerset.filter (fun U => R≤(1:ℝ)*T i U)
   let A':=J.powerset.filter (fun U => R≤(-1:ℝ)*T i U)
   have hsub:B i ⊆ A∪A':=by
     intro U hU; obtain ⟨hmem,hab⟩:=j2.mp hU
     rcases le_abs.mp hab with h|h
     · exact Finset.mem_union_left _ (j2.mpr ⟨hmem,by linarith⟩)
     · exact Finset.mem_union_right _ (j2.mpr ⟨hmem,by linarith⟩)
   have hh:(B i).card≤A.card+A'.card:=(j40 hsub).trans (card_union_le _ _)
   have hh' :((B i).card:ℝ)≤A.card+A'.card:=by exact_mod_cast hh
   linarith only [hh',htail i hi 1 (by norm_num),htail i hi (-1) (by norm_num)]
 have hun:J.powerset.filter (fun U => ∃ i∈I,R≤|T i U|) ⊆ I.biUnion B:=by
   intro U hU; obtain ⟨hmem,i,hi,h⟩:=j2.mp hU
   exact j74.mpr ⟨i,hi,j2.mpr ⟨hmem,h⟩⟩
 apply (j15 (by positivity:0< (2:ℝ)^J.card)).mpr
 apply j41 (j29.mpr ((j40 hun).trans card_biUnion_le)) _
 rw [j53]
 apply (j6 hB).trans
 simp only [j23,j17]; ring_nf; rfl
end KSSS
namespace KSSS
open SimpleGraph
theorem k249 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (I B:Finset V) (hd:Disjoint I B) (w:V→ℝ) (z:ℝ) :
   ∃ (E:Finset (Finset V)) (c:ℝ),E ⊆ I.powersetCard 2∧∀ A ⊆ I,
     z+(edgesOn G (A∪B):ℝ)+(∑ i∈A∪B,w i)=c+
       (∑ i∈I,(w i/2+(degreeInto G I i:ℝ)/4+(degreeInto G B i:ℝ)/2)*(if i∈A then 1 else -1))+
       (∑ e∈E,∏ i∈e,(if i∈A then (1:ℝ) else -1))/4:=by
 classical
 let H :SimpleGraph V:= {Adj:=fun i j => i∈I∧j∈I∧G.Adj i j,
                           symm:=⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩,
                           loopless:=⟨fun i h => G.loopless.irrefl i h.2.2⟩}
 let l i:=if i∈I then w i+(degreeInto G B i:ℝ) else 0
 let E:=H.edgeFinset.image Sym2.toFinset
 have hinj:Function.Injective (Sym2.toFinset:Sym2 V→ Finset V):=fun e f h => Sym2.ext
   (fun i => by simp only [← Sym2.mem_toFinset,h])
 have hE:E ⊆ I.powersetCard 2:=by
   intro e he
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp he
   refine j5.mpr ⟨?_,H.card_toFinset_mem_edgeFinset ⟨b,hb⟩⟩
   induction b using Sym2.inductionOn with
   | _ i j =>
     have h:H.Adj i j:=H.mem_edgeFinset.mp hb
     simpa [Sym2.toFinset_mk_eq] using Finset.insert_subset_iff.mpr ⟨h.1,Finset.singleton_subset_iff.mpr h.2.1⟩
 have hdeg i:H.degree i=if i∈I then degreeInto G I i else 0:=by
   rw [← card_neighborFinset_eq_degree]
   by_cases hi:i∈I
   · rw [if_pos hi,k16]
     apply j36 Finset.card; ext j
     simp only [mem_neighborFinset,j2]; exact ⟨fun h => h.2,fun h => ⟨hi,h⟩⟩
   · rw [if_neg hi,card_eq_zero]; apply Finset.eq_empty_iff_forall_notMem.mpr
     intro j hj; exact hi ((mem_neighborFinset H i j).mp hj).1
 let z':=z+(edgesOn G B:ℝ)+∑ i∈B,w i
 refine ⟨E,z'+(∑ i,l i)/2+(H.edgeFinset.card:ℝ)/4,hE,?_⟩
 intro A hA
 let x (i:V):ℝ:=if i∈A then 1 else -1
 have hh:=hd.mono_left hA
 have heq:H.induce (A:Set V)=G.induce (A:Set V):=by
   ext i j; exact ⟨fun h => h.2.2,fun h => ⟨hA i.2,hA j.2,h⟩⟩
 have hed:=k18 G B A hh.symm
 rw [Finset.union_comm] at hed
 have hX:=k151 H l z' A
 rw [k159,heq] at hX
 have hin : ∑ i∈A,l i= ∑ i∈A,w i+(∑ i∈A,(degreeInto G B i:ℝ)):=by
   rw [← j11]; exact j7 rfl (fun i hi => if_pos (hA hi))
 have hlin:(∑ i,(l i/2+(H.degree i:ℝ)/4)*x i) =
     ∑ i∈I,(w i/2+(degreeInto G I i:ℝ)/4+(degreeInto G B i:ℝ)/2)*x i:=by
   rw [← sum_subset (Finset.subset_univ I) (fun i _ hi => by simp [l,hdeg,hi])]
   exact j7 rfl (fun i hi => by simp only [l,if_pos hi,hdeg]; ring)
 have hedge:(∑ e∈E,∏ i∈e,x i)= ∑ e∈H.edgeFinset,∏ i∈e.toFinset,x i:=Finset.sum_image hinj.injOn
 change z+(edgesOn G (A∪B):ℝ)+_=_+_+(∑ e∈E,∏ i∈e,x i)/4
 rw [hed,j71,j71,j53,sum_union hh,hedge,← hlin]
 change z'+(∑ i∈A,l i)+(edgesOn G A:ℝ)=_ at hX
 rw [← hX,hin]; dsimp only [z']; ring
private lemma k250 {V:Type*} [DecidableEq V] (I A:Finset V) (hA:A ⊆ I) :
   k70 I A (1/2)=((2:ℝ)^I.card)⁻¹:=by
 rw [k70,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,
   Nat.add_comm A.card,Finset.card_sdiff_add_card_eq_card hA,one_div,inv_pow]
private lemma k251 {V:Type*} [DecidableEq V] (I:Finset V) (f:Finset V→ℝ) :
   ‖∑ A∈I.powerset,(k70 I A (1/2):ℂ)*phase (f A)‖ =
     ‖∑ A∈I.powerset,phase (f A)‖/2^I.card:=by
 have he:(∑ A∈I.powerset,(k70 I A (1/2):ℂ)*phase (f A)) =
     (((2:ℝ)^I.card)⁻¹:ℝ)*∑ A∈I.powerset,phase (f A):=by
   rw [j3]; exact j7 rfl (fun A hA => by rw [k250 I A (j9.mp hA)])
 rw [he,norm_mul,norm_real,norm_eq_abs,j19 (by positivity),j39]
private lemma k252 {V:Type*} [DecidableEq V] (I:Finset V) (f:Finset V→ℝ) :
   ‖∑ A∈I.powerset,(k70 I A (1/2):ℂ)*phase (f A)‖≤1:=by
 rw [k251]; apply (j15 (by positivity)).mpr
 apply (norm_sum_le _ _).trans
 simp [phase,norm_exp_ofReal_mul_I]
theorem k253 {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
   (I J:Finset V) (hIJ:Disjoint I J) (hu:I∪J=Finset.univ) (w:V→ℝ) (z:ℝ)
   {N γ s L R:ℝ} (hN:1≤N) (hJ:(J.card:ℝ)≤N) (hs:0< s) (hR:0≤R)
   (hpert:(I.card:ℝ)*(s/(4*Real.pi)*R)^2≤1)
   (hvar:(I.card:ℝ)^2*(s/4)^2≤N^(-γ)) (hcoeff:(I.card:ℝ)^2*(s/4)≤N^2)
   {m:ℕ} (hm:0< m) (horder:5≤γ*m) (hbudget:2*((2*m-1:ℕ):ℝ)+5≤L^2*γ/8) :
   let d i:=w i+(degreeInto G Finset.univ i:ℝ)/2
   let r:=Real.sqrt (∑ i∈I,(d i)^2)
   let t:=s*r/(2*Real.pi)
   0< r→ N^(γ/4)≤t/L→ t< k132 I (fun i => d i/r) L→
   let k:=2*m-1
   ‖∑ U∈(Finset.univ:Finset V).powerset,(k70 Finset.univ U (1/2):ℂ)*
     phase (s*(z+(edgesOn G U:ℝ)+∑ i∈U,w i))‖≤
     ((k:ℝ)^(2*m)/(k.factorial:ℝ)+(k+1)*Real.exp ((k:ℝ)/4+1))*N^(-(5:ℝ))+
       2*I.card*Real.exp (-R^2/(2*N)):=by
 classical
 intro d r t hr hscale hLCD k
 let X U:=s*(z+(edgesOn G U:ℝ)+∑ i∈U,w i)
 let Z:=((k:ℝ)^(2*m)/(k.factorial:ℝ)+(k+1)*Real.exp ((k:ℝ)/4+1))*N^(-(5:ℝ))
 have hZ:0≤Z:=by dsimp [Z]; positivity
 let a (i j:V):ℝ:=if G.Adj i j then 1 else 0
 let T (i:V) (B:Finset V):= ∑ j∈J,a i j*(if j∈B then (1:ℝ) else -1)
 let bad (B:Finset V):=∃ i∈I,R≤|T i B|
 have htail:=k248 I J a (show 0< N by linarith) hR (fun i _ => by
   apply j41 (b:= ∑ _j∈J,(1:ℝ)) (j6 (fun j _ => by dsimp [a]; split <;> norm_num)) _
   simpa using hJ)
 have hD i:(degreeInto G Finset.univ i:ℝ)=(degreeInto G I i:ℝ)+(degreeInto G J i:ℝ):=by
   exact_mod_cast (show degreeInto G Finset.univ i=degreeInto G I i+degreeInto G J i by
     rw [← hu]; simp only [k15,sum_union hIJ])
 have hT i B (hB:B ⊆ J):T i B=2*(degreeInto G B i:ℝ)-(degreeInto G J i:ℝ):=by
   simp only [T,k15,j53]
   have he (j:V):a i j*(if j∈B then (1:ℝ) else -1) =
       (if j∈B then (2:ℝ)*((if G.Adj i j then (1:ℕ) else 0):ℝ) else 0)-((if G.Adj i j then (1:ℕ) else 0):ℝ):=by
     by_cases h:G.Adj i j <;> by_cases h' :j∈B <;> norm_num [a,h,h']
   simp_rw [he,j28,Finset.sum_ite_mem,Finset.inter_eq_right.mpr hB,j3]
   simp only [Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
 let Y B:= ∑ A∈I.powerset,(k70 I A (1/2):ℂ)*phase (X (B∪A))
 have htyp B (hB:B∈J.powerset) (hg : ¬bad B) : ‖Y B‖≤Z:=by
   have hBJ:=j9.mp hB
   obtain ⟨E,c,hE,hval⟩:=k249 G I B (hIJ.mono_right hBJ) w z
   let y i:=s/Real.pi*(w i/2+(degreeInto G I i:ℝ)/4+(degreeInto G B i:ℝ)/2)
   have hy i:y i-t*(d i/r)=s/(4*Real.pi)*T i B:=by
     simp only [y,t,d,hD,hT i B hBJ]; field_simp; ring
   have hcount:(E.card:ℝ)≤(I.card:ℝ)^2:=by
     exact_mod_cast ((j40 hE).trans (by rw [j30]; exact Nat.choose_le_pow _ _))
   have herr:=k214 I E
     (fun e he => ⟨(j5.mp (hE he)).1,(j5.mp (hE he)).2.le⟩)
     (fun _ => s/4) (fun i => d i/r) y hN (by dsimp [t]; positivity) hLCD hscale (by
       apply j41 (b:= ∑ _i∈I,(s/(4*Real.pi)*R)^2) (j6 (fun i hi => ?_)) (by simpa using hpert)
       have hh :|T i B|≤R:=le_of_lt (lt_of_not_ge (fun h => hg ⟨i,hi,h⟩))
       rw [hy,j50,j50]; apply j0 _ (j8 _)
       nlinarith only [mul_self_le_mul_self (j16 _) hh,sq_abs (T i B)])
     (by simp only [j23,j17]; exact (j1 hcount (j8 _)).trans hvar)
     (by simp only [j23,j17,j32 (by positivity:0< s/4)]
         exact (j1 hcount (by positivity)).trans hcoeff) hm horder hbudget
   let f (A:Finset V):=(∑ i∈I,(y i*Real.pi)*(if i∈A then (1:ℝ) else -1))+
     ∑ e∈E,(s/4)*∏ i∈e,(if i∈A then (1:ℝ) else -1)
   have he A (hA:A∈I.powerset):X (B∪A)=s*c+f A:=by
     rw [show X (B∪A)=s*(z+(edgesOn G (A∪B):ℝ)+∑ i∈A∪B,w i) by rw [Finset.union_comm],
       hval A (j9.mp hA)]
     have hyp i:y i*Real.pi=s*(w i/2+(degreeInto G I i:ℝ)/4+(degreeInto G B i:ℝ)/2):=by dsimp [y]; field_simp
     simp only [f,hyp,j24,← j3]; ring
   have heq:(∑ A∈I.powerset,phase (X (B∪A)))=phase (s*c)*∑ A∈I.powerset,phase (f A):=by
     rw [j3]; exact j7 rfl (fun A hA => by rw [he A hA,k226])
   change ‖∑ A∈I.powerset,(k70 I A (1/2):ℂ)*phase (X (B∪A))‖≤Z
   rw [k251,heq,norm_mul,phase,norm_exp_ofReal_mul_I,j56]
   exact herr
 have hsplit:=k241 J I hIJ.symm (1/2) (fun U => phase (X U))
 rw [Finset.union_comm,hu] at hsplit
 rw [hsplit]; apply (norm_sum_le _ _).trans
 let W B:=k70 J B (1/2)
 have hsum:(∑ B∈J.powerset,W B)=1:=by simpa [W] using k71 J (1/2) 1
 have hbound:(∑ B∈J.powerset,‖(W B:ℂ)*Y B‖)≤ ∑ B∈J.powerset,(W B*Z+(if bad B then W B else 0)):=by
   apply j6; intro B hB
   have hW:0≤W B:=by dsimp only [W]; rw [k250 _ _ (j9.mp hB)]; positivity
   rw [norm_mul,norm_real,norm_eq_abs,j19 hW]
   by_cases hg:bad B
   · rw [if_pos hg]
     have hh:=j0 (k252 I (fun A => X (B∪A))) hW
     change W B*‖Y B‖≤W B*1 at hh; linarith [j12 hW hZ]
   · rw [if_neg hg,add_zero]; exact j0 (htyp B hB hg) hW
 apply hbound.trans
 rw [j11,← j20,hsum,j56,← sum_filter]
 apply add_le_add_right
 have he B (hB:B∈J.powerset.filter bad):W B=((2:ℝ)^J.card)⁻¹:=
   k250 J B (j9.mp (j2.mp hB).1)
 rw [j7 rfl he,j23,j17,← div_eq_mul_inv]
 exact htail
end KSSS
namespace KSSS
open SimpleGraph Filter
private lemma k254 {V:Type*} [DecidableEq V] (S:Finset V) (d:V→ℝ)
   (k:ℕ) (hk:k≤S.card) (L:ℝ) :
   ∃ I∈S.powersetCard k,k132 I (fun i => d i / Real.sqrt (∑ j∈I,(d j)^2)) L =
     k135 S d k L:=by
 let f I:=k132 I (fun i => d i / Real.sqrt (∑ j∈I,(d j)^2)) L
 exact ((Finset.powersetCard_nonempty.mpr hk).to_set.image f).csSup_mem ((S.powersetCard k).finite_toSet.image f)
private lemma rpow_sq' {N:ℝ} (hN:0≤N) (a:ℝ):(N^a)^2=N^(2*a):=by
 rw [← rpow_mul_natCast hN]; congr 1; norm_num; ring
theorem k256 {C H γ L:ℝ} (hC:0< C)
   (hγ:0< γ) (hγ' :γ< 1/4) (hL:0< L) {m:ℕ} (hm:0< m)
   (ho:5≤γ*m) (hb:2*((2*m-1:ℕ):ℝ)+5≤L^2*γ/8) :
   ∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
     ∀ w:Fin n→ℝ,(∀ i,0≤w i∧w i≤H*n)→
     Real.sqrt n≤k135 Finset.univ (fun i => w i+(degreeInto G Finset.univ i:ℝ)/2)
       ⌈(n:ℝ)^(1-γ)⌉₊ L→∀ s:ℝ,(n:ℝ)^(-3/2+2*γ)≤ s→ s≤(n:ℝ)^(-1+γ/9)→
     ∀ z:ℝ, ‖∑ U∈(Finset.univ:Finset (Fin n)).powerset,(k70 Finset.univ U (1/2):ℂ)*
       phase (s*(z+(edgesOn G U:ℝ)+∑ i∈U,w i))‖≤(n:ℝ)^(-(4:ℝ)):=by
 classical
 obtain ⟨c,hc,hmass⟩:=k157 hC (by norm_num:0< (1/2:ℝ))
 let k:=2*m-1
 let D:=(k:ℝ)^(2*m)/(k.factorial:ℝ)+(k+1)*Real.exp ((k:ℝ)/4+1)
 filter_upwards [hmass,eventually_ge_atTop 2,
   k140 (a:=3-13*γ/4) (b:=3-3*γ) (by linarith) (1/c),
   k140 (a:=3-γ) (b:=3-3*γ/4) (by linarith) (2*(H+1)^2),
   k140 (a:=γ/4) (b:=3*γ/8) (by linarith) (2*Real.pi*L),
   k140 (a:= -γ+2*(γ/9+γ/8)) (b:=0) (by linarith) 2,
   k140 (a:= -2*γ+2*γ/9) (b:= -γ) (by linarith) 4,
   k243 (by linarith:0< γ/4) (by norm_num:0< (1/2:ℝ)) (by norm_num:0< (6:ℝ)),
   k140 (a:= -(5:ℝ)) (b:= -4) (by norm_num) (D+2)]
   with n hd hn hlo hhi hscale hpert hvar htail hlast
 intro G hG w hw hLCD s hs₀ hs z
 let N:ℝ:=n
 have hN:0< N:=by dsimp [N]; exact_mod_cast (show 0< n by omega)
 have hN₁:1≤N:=by dsimp [N]; exact_mod_cast (show 1≤n by omega)
 let d i:=w i+(degreeInto G Finset.univ i:ℝ)/2
 have hk : ⌈N^(1-γ)⌉₊≤(Finset.univ:Finset (Fin n)).card:=by
   apply Nat.ceil_le.mpr; simp only [j47,j44]
   exact (j10 hN₁ (by linarith:1-γ≤1)).trans_eq (rpow_one _)
 obtain ⟨I,hI,hmax⟩:=k254 Finset.univ d _ hk L
 have hic:=(j5.mp hI).2
 let J:=Finset.univ \ I
 let r:=Real.sqrt (∑ i∈I,(d i)^2)
 let R:=N^(1/2+γ/8)
 have hI₁:N^(1-γ)≤I.card:=hic ▸ Nat.le_ceil _
 have hI₂:(I.card:ℝ)≤2*N^(1-γ):=by
   rw [hic]; linarith only [Nat.ceil_lt_add_one (j27 hN.le (1-γ)),
     one_le_rpow hN₁ (show 0≤1-γ by linarith)]
 have hI₃:(I.card:ℝ)≤N:=by dsimp [N]; exact_mod_cast (Finset.card_le_univ I).trans_eq (j44 n)
 have hdense:=hd G hG w (fun i => (hw i).1) I ((j10 hN₁ (by linarith:1/2≤1-γ)).trans hI₁)
 have hr₂:r^2=∑ i∈I,(d i)^2:=j70 (j52 (fun _ _ => j8 _))
 have hrlow:N^(3/2-13*γ/8)≤r:=by
   apply le_of_sq_le_sq _ (j48 _)
   rw [rpow_sq' hN.le,hr₂,show 2*(3/2-13*γ/8)=3-13*γ/4 by ring]
   have h₁:=j0 hlo hc.le
   have h₂:=j0 (j14 (j27 hN.le _) hI₁ 3) hc.le
   rw [← rpow_mul_natCast hN.le,show (1-γ)*(3:ℕ)=3-3*γ by norm_num; ring] at h₂
   change c*(I.card:ℝ)^3≤ ∑ i∈I,(d i)^2 at hdense
   dsimp only [N] at h₂ ⊢
   rw [← j24,mul_one_div_cancel hc.ne',j56] at h₁; exact h₁.trans (h₂.trans hdense)
 have hrhigh:r≤N^(3/2-3*γ/8):=by
   apply le_of_sq_le_sq _ (j27 hN.le _)
   rw [rpow_sq' hN.le,hr₂,show 2*(3/2-3*γ/8)=3-3*γ/4 by ring]
   apply j41 (b:= ∑ _i∈I,((H+1)*N)^2)
   · apply j6; intro i _
     have hv:(degreeInto G Finset.univ i:ℝ)≤N:=by dsimp [N]; exact_mod_cast (k14 G Finset.univ i).trans_eq (show (Finset.univ:Finset (Fin n)).card=n by simp)
     apply j14 (by dsimp [d]; have:=(hw i).1; positivity) _ 2
     dsimp only [d]; dsimp only [N] at hv ⊢; linarith [(hw i).2]
   · simp only [j23,j17]
     apply j41 (j1 hI₂ (j8 _)) (j41 ?_ hhi)
     change _≤2*(H+1)^2*N^(3-γ)
     rw [show N^(3-γ)=N^(1-γ)*N^2 by rw [← j35 N 2,← j34 hN]; congr 1; norm_num; ring]
     ring_nf; rfl
 have hr:=(j21 hN _).trans_le hrlow
 have hspos:=(j21 hN _).trans_le hs₀
 have hR:0< R:=j21 hN _
 have hscale' :N^(γ/4)≤ s*r/(2*Real.pi)/L:=by
   apply (j42 hL).mpr; apply (j42 (by positivity)).mpr
   have h:=j25 hs₀ hrlow (j27 hN.le _) hspos.le
   rw [← j34 hN,show -3/2+2*γ+(3/2-13*γ/8)=3*γ/8 by ring] at h
   linarith only [h,hscale]
 have hlcd' :s*r/(2*Real.pi)< k132 I (fun i => d i/r) L:=by
   rw [hmax]; apply lt_of_lt_of_le _ hLCD; rw [sqrt_eq_rpow]
   have h:=j25 hs hrhigh hr.le (j27 hN.le _)
   rw [← j34 hN] at h
   have h':=j10 hN₁ (by linarith : -1+γ/9+(3/2-3*γ/8)≤1/2)
   apply (div_lt_iff₀ (by positivity)).mpr
   linarith only [h,h',mul_lt_mul_of_pos_left (show 1< 2*Real.pi by linarith [pi_gt_three]) (j21 hN (1/2))]
 have hsr:s*R≤N^(-1/2+γ/9+γ/8):=by
   apply (j1 hs hR.le).trans
   dsimp [R]; rw [← j34 hN]; ring_nf; rfl
 have hpert' :I.card*(s/(4*Real.pi)*R)^2≤1:=by
   have h₁:s/(4*Real.pi)*R≤N^(-1/2+γ/9+γ/8):=by
     apply j41 _ hsr; apply j1 _ hR.le
     exact div_le_self hspos.le (by linarith [pi_gt_three])
   have h:=j25 hI₂ (j14 (by positivity) h₁ 2)
     (j8 _) (by positivity)
   apply h.trans
   rw [rpow_sq' hN.le,j24,← j34 hN,show 1-γ+2*(-1/2+γ/9+γ/8)= -γ+2*(γ/9+γ/8) by ring]
   simpa only [Real.rpow_zero] using hpert
 have hvar' :(I.card:ℝ)^2*(s/4)^2≤N^(-γ):=by
   have h:=j25 (j14 (j4 _) hI₂ 2)
     (j14 (by positivity) ((div_le_self hspos.le (by norm_num:(1:ℝ)≤4)).trans hs) 2)
     (j8 _) (j8 _)
   apply h.trans
   rw [j50,rpow_sq' hN.le,rpow_sq' hN.le,j24,← j34 hN,
     show 2*(1-γ)+2*(-1+γ/9)= -2*γ+2*γ/9 by ring]
   norm_num only [j72,show (2:ℝ)^2=4 by norm_num]; exact hvar
 have hcoeff:(I.card:ℝ)^2*(s/4)≤N^2:=by
   apply (j0 ((div_le_self hspos.le (by norm_num:(1:ℝ)≤4)).trans
     (hs.trans (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith)))) (j8 _)).trans
   rw [j43]; exact j14 (j4 _) hI₃ 2
 have he:=k253 G I J Finset.disjoint_sdiff (by simp [J]) w z hN₁
   (by dsimp [N]; exact_mod_cast (Finset.card_le_univ J).trans_eq (j44 n)) hspos hR.le hpert' hvar' hcoeff hm ho hb hr hscale' hlcd'
 apply he.trans
 have hex:Real.exp (-R^2/(2*N))≤N^(-(6:ℝ)):=by
   convert htail using 2
   dsimp [R]; rw [rpow_sq' hN.le,show 2*(1/2+γ/8)=γ/4+1 by ring,j34 hN,rpow_one]; field_simp; rfl
 have ht:=j25 (j0 hI₃ (by norm_num:0≤(2:ℝ))) hex
   (exp_pos _).le (by positivity)
 have heq:2*N*N^(-(6:ℝ))=2*N^(-(5:ℝ)):=by
   rw [j24,show N*N^(-(6:ℝ))=N^(1+(-6:ℝ)) by rw [j34 hN,rpow_one]]; norm_num
 rw [heq] at ht
 change D*N^(-(5:ℝ))+_≤_
 linarith only [ht,hlast]
end KSSS
namespace KSSS
open MeasureTheory
private lemma k257 (f:ℝ→ℝ) (hf:Continuous f) {T P a b:ℝ}
   (hT:0≤T) (hP:T≤P)
   (hlo :∀ t:ℝ,|t|≤T→ f t≤a)
   (hhi :∀ t:ℝ,T≤|t|→|t|≤P→ f t≤b) :
   (∫ t in Set.Icc (-P) P,f t)≤2*T*a+2*P*b - 2*T*b:=by
 have h₁ : -P≤ -T:=neg_le_neg hP
 have h₂ : -T≤T:=by linarith
 have h₃ : -P≤P:=h₁.trans (h₂.trans hP)
 have hi (x y z:ℝ) (hxy:x≤y) (h :∀ t∈Set.Icc x y,f t≤z) :
     (∫ t in x..y,f t)≤(y-x)*z:=by
   have h':=intervalIntegral.integral_mono_on (μ:=volume) hxy (hf.intervalIntegrable x y)
     (continuous_const.intervalIntegrable x y) h
   simpa only [intervalIntegral.integral_const,smul_eq_mul] using h'
 have hl:=hi (-P) (-T) b h₁ (fun t ht => hhi t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
   (abs_le.mpr ⟨ht.1,ht.2.trans (h₂.trans hP)⟩))
 have hm:=hi (-T) T a h₂ (fun t ht => hlo t (abs_le.mpr ht))
 have hr:=hi T P b hP (fun t ht => hhi t ((le_abs_self t).trans' ht.1)
   (abs_le.mpr ⟨(h₁.trans h₂).trans ht.1,ht.2⟩))
 rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h₃,
   ← intervalIntegral.integral_add_adjacent_intervals (a:= -P) (b:= -T) (c:=P)
     (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
   ← intervalIntegral.integral_add_adjacent_intervals (a:= -T) (b:=T) (c:=P)
     (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
 linarith only [hl,hm,hr]
end KSSS
namespace KSSS
open Filter MeasureTheory
theorem k258 {ν γ:ℝ} (hν:0< ν) (hγ:0< γ) (hγ' :γ< 1/8) :
   ∃ B:ℕ,∀ {A c C D:ℝ},0≤A→0< c→0< C→0< D→
     ∀ᶠ n:ℕ in atTop,∀ {Ω:Type*} (S:Finset Ω) (w X:Ω→ℝ) (u x σ:ℝ),
     (∀ o∈S,0≤w o)→|x-u|≤A*σ→ c*(n:ℝ)^(3/2:ℝ)≤σ→σ≤C*(n:ℝ)^(3/2:ℝ)→
     let f t:= ∑ o∈S,(w o:ℂ)*phase (t*(X o-u))
     (∀ t, ‖f t-(Real.exp (-(σ*t)^2/2):ℂ)‖≤|t| *(D*n))→
     (∀ t,(n:ℝ)^(-3/2+2*γ)≤|t|→|t|≤ν→ ‖f t‖≤(n:ℝ)^(-(4:ℝ)))→
     ∃ o∈S,|X o-x|< B:=by
 obtain ⟨B,hB⟩:=k225 (ν:=ν/(2*Real.pi)) (by positivity)
 refine ⟨B,?_⟩
 intro A c C D hA hc hC hD
 obtain ⟨δ,hδ,hcut⟩:=hB A hA
 obtain ⟨σ₀,hσ₀⟩:=eventually_atTop.mp hcut
 have hlim:Tendsto (fun n:ℕ => (n:ℝ)^(3/2:ℝ)) atTop atTop:=
   (tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/2)).comp tendsto_natCast_atTop_atTop
 filter_upwards [eventually_ge_atTop 1,hlim.eventually_ge_atTop (σ₀/c),
   k140 (a:= -3/2+2*γ) (b:=0) (by linarith) (1/ν),
   k140 (a:= -1/2+4*γ) (b:=0) (by linarith) (4*C*D/δ),
   k140 (a:= -(5/2:ℝ)) (b:=0) (by norm_num) (8*ν*C/δ),
   k243 (show 0< 4*γ by linarith) (show 0< c^2/2 by positivity) (by norm_num:0< (4:ℝ))]
   with n hn hlim' hτ h₁ h₂ hex
 intro Ω S w X u x σ hw hx hσlo hσhi f hlo hhi
 let N:ℝ:=n
 let τ:=N^(-3/2+2*γ)
 have hN:0< N:=by dsimp [N]; exact_mod_cast hn
 have hσ:0< σ:=(j68 hc (j21 hN _)).trans_le hσlo
 have hτpos:0< τ:=j21 hN _
 simp only [Real.rpow_zero] at hτ h₁ h₂
 have hτν:τ≤ν:=by
   change (1/ν)*τ≤1 at hτ
   rwa [one_div,← j39,div_le_one hν] at hτ
 have hσmin:σ₀≤σ:=((j15 hc).mp hlim').trans (by simpa only [j60] using hσlo)
 apply hσ₀ σ hσmin S w X u x hw hx
 let g t:= ‖f (-t/σ)-(Real.exp (-t^2/2):ℂ)‖
 have he t:(∑ o∈S,(w o:ℂ)*phase (-t*((X o-u)/σ)))=f (-t/σ):=by
   apply j7 rfl; intro o _; congr 2; ring
 simp_rw [he]
 rw [show 2*Real.pi*(ν/(2*Real.pi))*σ=ν*σ by field_simp]
 have hg:Continuous g:=by dsimp [g,f,phase]; fun_prop
 have herr:=k257 g hg (T:=σ*τ) (P:=ν*σ)
   (j12 hσ.le hτpos.le) (by nlinarith only [j0 hτν hσ.le])
   (a:=τ*(D*N)) (b:=2*N^(-(4:ℝ))) (fun t ht => by
     have hl:=hlo (-t/σ)
     have hs:σ*(-t/σ)= -t:=by field_simp
     rw [hs,neg_sq,abs_div,abs_neg,j32 hσ] at hl
     exact hl.trans (j1 ((j15 hσ).mpr (by linarith only [ht])) (by positivity)))
   (fun t ht ht' => by
     have hfreq:τ≤|-t/σ|∧|-t/σ|≤ν:=by
       rw [abs_div,abs_neg,j32 hσ]
       exact ⟨(j42 hσ).mpr (by linarith only [ht]),(j15 hσ).mpr ht'⟩
     have htail:Real.exp (-t^2/2)≤N^(-(4:ℝ)):=by
       apply j41 (exp_le_exp.mpr ?_) hex
       have h:=(j1 hσlo hτpos.le).trans ht
       have hp:c*N^(3/2:ℝ)*τ=c*N^(2*γ):=by
         dsimp only [τ]; rw [j24,← j34 hN]; congr 2; ring
       rw [hp] at h
       have hh:=j14 (j12 hc.le (j27 hN.le _)) h 2
       rw [sq_abs,j50,rpow_sq' hN.le,show 2*(2*γ)=4*γ by ring] at hh
       linarith only [hh]
     apply (norm_sub_le _ _).trans
     rw [norm_real,norm_eq_abs,j32 (exp_pos _)]
     linarith only [hhi _ hfreq.1 hfreq.2,htail])
 apply herr.trans
 have hlow:2*(σ*τ)*(τ*(D*N))≤2*C*D*N^(-1/2+4*γ):=by
   calc
     _=2*D*(σ*(τ^2*N)):=by ring
     _≤2*D*((C*N^(3/2:ℝ))*(τ^2*N)):=by gcongr
     _=_:=by
       dsimp [τ]; rw [rpow_sq' hN.le]
       have heq:N^(3/2:ℝ)*(N^(2*(-3/2+2*γ))*N)=N^(-1/2+4*γ):=by
         rw [show N^(2*(-3/2+2*γ))*N=N^(2*(-3/2+2*γ)+1) by rw [j34 hN,rpow_one],
           ← j34 hN]; congr 1; ring
       linear_combination 2*D*C*heq
 have hhigh:2*(ν*σ)*(2*N^(-(4:ℝ)))≤4*ν*C*N^(-(5/2:ℝ)):=by
   have h:=j1 hσhi (show 0≤4*ν*N^(-(4:ℝ)) by positivity)
   have heq:N^(3/2:ℝ)*N^(-(4:ℝ))=N^(-(5/2:ℝ)):=by rw [← j34 hN]; norm_num
   nlinarith only [h,show (4*ν*C)*(N^(3/2:ℝ)*N^(-(4:ℝ)))=(4*ν*C)*N^(-(5/2:ℝ)) by rw [heq]]
 have hδ₁:=j0 h₁ hδ.le
 have hδ₂:=j0 h₂ hδ.le
 have hcancel (a:ℝ):δ*(a/δ)=a:=by field_simp
 rw [← j24,hcancel,j43] at hδ₁ hδ₂
 have hnon:0≤2*(σ*τ)*(2*N^(-(4:ℝ))):=by positivity
 linarith only [hlow,hhigh,hδ₁,hδ₂,hnon]
end KSSS
namespace KSSS
open Filter SimpleGraph
open scoped ComplexConjugate
private lemma k259 {Ω:Type*} (S:Finset Ω) (w X:Ω→ℝ) (u t:ℝ) :
   ‖∑ o∈S,(w o:ℂ)*phase (t*(X o-u))‖= ‖∑ o∈S,(w o:ℂ)*phase (|t| *X o)‖:=by
 have he o:(w o:ℂ)*phase (t*(X o-u))=phase (-(t*u))*((w o:ℂ)*phase (t*X o)):=by
   rw [show t*(X o-u)= -(t*u)+t*X o by ring,k226]; ring
 simp_rw [he,← j3,norm_mul,phase,norm_exp_ofReal_mul_I,j56]
 rcases le_or_gt 0 t with ht|ht
 · rw [j19 ht]
 rw [abs_of_neg ht]
 have hconj:conj (∑ o∈S,(w o:ℂ)*Complex.exp ((t*X o:ℝ)*Complex.I)) =
     ∑ o∈S,(w o:ℂ)*Complex.exp ((-t*X o:ℝ)*Complex.I):=by
   simp only [map_sum,map_mul,conj_ofReal,← Complex.exp_conj,Complex.conj_I,
     mul_neg,neg_mul,Complex.ofReal_neg]
 rw [← hconj,Complex.norm_conj]
private lemma k260 {V:Type*} [Fintype V] (G:SimpleGraph V)
   [DecidableRel G.Adj] (i:V):degreeInto G Finset.univ i=G.degree i:=by
 rw [k16,← card_neighborFinset_eq_degree]; apply j36 Finset.card
 ext j; simp
theorem k261 {C:ℝ} (hC:0< C) :
   ∃ B:ℕ,∀ H A:ℝ,0< H→0< A→∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),
     RamseyGraph G C n→∀ (w:Fin n→ℕ) (z x:ℕ),(∀ i,(w i:ℝ)≤H*n)→
     Real.sqrt n≤k135 Finset.univ (fun i => (w i:ℝ)+(degreeInto G Finset.univ i:ℝ)/2)
       ⌈(n:ℝ)^(1-1/10000:ℝ)⌉₊ 1000000→
     |(x:ℝ)-fairCenter G w z|≤A*(n:ℝ)^(3/2:ℝ)→
     ∃ U:Finset (Fin n),|(x:ℤ)-k62 G w z U|≤B:=by
 classical
 let γ:=(1/10000:ℝ)
 have hγ:0< γ:=by norm_num [γ]
 have hγ' :γ< 1/8:=by norm_num [γ]
 obtain ⟨ν,hν,hhi⟩:=k245 hC (η:=γ/9) (by positivity) (by norm_num [γ]) (by norm_num:0< (4:ℝ))
 obtain ⟨B,hsup⟩:=k258 hν hγ hγ'
 refine ⟨B,?_⟩
 intro H A hH hA
 obtain ⟨c,hc,hdense⟩:=k157 hC (by norm_num:0< (1/2:ℝ))
 let l:=Real.sqrt c/2
 let K:=H+1
 have hl:0< l:=by dsimp [l]; positivity
 have hK:0< K:=by dsimp [K]; positivity
 have hmid:=k256 (H:=H) hC hγ (by norm_num [γ]) (by norm_num:0< (1000000:ℝ))
   (by decide:0< (50000:ℕ)) (by norm_num [γ]) (by norm_num [γ])
 filter_upwards [hdense,hhi,hmid,hsup (A:=A/l) (c:=l) (C:=K) (D:=5*K) (by positivity)
   hl hK (by positivity),eventually_ge_atTop 1] with n hden hhigh hmiddle hS hn
 intro G hG w z x hw hLCD hx
 let N:ℝ:=n
 have hN:0< N:=by dsimp [N]; exact_mod_cast hn
 have hN₁:1≤N:=by dsimp [N]; exact_mod_cast hn
 let d i:=(w i:ℝ)+(degreeInto G Finset.univ i:ℝ)/2
 let r:=Real.sqrt (∑ i,(d i)^2)
 let σ:=r/2
 let X U:=(k62 G w z U:ℝ)
 let μ:=fairCenter G w z
 let W U:=k70 (Finset.univ:Finset (Fin n)) U (1/2)
 have hsum:r^2=∑ i,(d i)^2:=j70 (j52 (fun _ _ => j8 _))
 have hdeg i:(degreeInto G Finset.univ i:ℝ)≤N:=by
   dsimp [N]; exact_mod_cast (k14 G Finset.univ i).trans_eq (show (Finset.univ:Finset (Fin n)).card=n by simp)
 have hd i:d i≤K*N:=by dsimp [d,K,N] at *; linarith [hw i,hdeg i]
 have hd₀ i:0≤d i:=by dsimp [d]; positivity
 have hpow:(N^(3/2:ℝ))^2=N^3:=by
   rw [rpow_sq' hN.le,show 2*(3/2:ℝ)=(3:ℕ) by norm_num,j35]
 have hloσ:l*N^(3/2:ℝ)≤σ:=by
   have hmass:=hden G hG (fun i => (w i:ℝ)) (fun i => j4 _) Finset.univ
     (by simp only [j47,j44]; exact (j10 hN₁
       (by norm_num:(1/2:ℝ)≤1)).trans_eq (rpow_one _))
   simp only [j47,j44] at hmass
   change c*N^3≤ ∑ i,(d i)^2 at hmass
   have h:Real.sqrt c*N^(3/2:ℝ)≤r:=by
     apply le_of_sq_le_sq _ (j48 _)
     rw [j50,j70 hc.le,hpow,hsum]; exact hmass
   dsimp only [l,σ]; linarith only [h]
 have hhiσ:σ≤K*N^(3/2:ℝ):=by
   have h:r≤K*N^(3/2:ℝ):=by
     apply le_of_sq_le_sq _ (by positivity); rw [hsum,j50,hpow]
     apply (j6 (fun i (_:i∈(Finset.univ:Finset (Fin n))) =>
       j14 (hd₀ i) (hd i) 2)).trans
     simp only [j23,j47,j44,j17]
     dsimp only [N]; ring_nf; rfl
   dsimp only [σ]; linarith [j48 (∑ i,(d i)^2)]
 have hW U (_:U∈(Finset.univ:Finset (Fin n)).powerset):0≤W U:=by
   dsimp [W]; rw [k250 _ _ (Finset.subset_univ _)]; positivity
 have hx' :|(x:ℝ)-μ|≤A/l*σ:=by
   apply hx.trans
   have h:=j0 hloσ (j65 hA.le hl.le)
   rwa [← j24,div_mul_cancel₀ _ hl.ne'] at h
 have hX U:X U=z+(edgesOn G U:ℝ)+∑ i∈U,(w i:ℝ):=by simp [X,k62]; ring
 have hcX U:X U=z+(∑ i∈U,(w i:ℝ))+((G.induce (U:Set (Fin n))).edgeFinset.card:ℝ):=by
   rw [hX,k159]; dsimp [edgesOn]; ring
 have hμ:μ=z+(∑ i,(w i:ℝ))/2+(G.edgeFinset.card:ℝ)/4:=by simp [μ,fairCenter,k159]
 let S:=(Finset.univ:Finset (Fin n)).powerset
 let f (t:ℝ):= ∑ o∈S,(W o:ℂ)*phase (t*(X o-μ))
 have hlow t : ‖f t-(Real.exp (-(σ*t)^2/2):ℂ)‖≤|t| *(5*K*N):=by
   have hlin i:(w i:ℝ)/2+(G.degree i:ℝ)/4=d i/2:=by dsimp [d]; rw [k260]; ring
   have hbound i :|(w i:ℝ)/2+(G.degree i:ℝ)/4|≤K*N:=by
     rw [hlin,j19 (j65 (hd₀ i) (by norm_num))]; linarith [hd i,hd₀ i]
   have h:=k156 G (fun i => (w i:ℝ)) (z:ℝ) t (by positivity:0≤K*N) hbound
   dsimp only at h
   have hv:(∑ i,((w i:ℝ)/2+(G.degree i:ℝ)/4)^2)=σ^2:=by
     simp_rw [hlin,div_pow,← j62]; dsimp only [σ]; rw [div_pow,hsum]
   have hnorm:f t=(∑ U:Finset (Fin n),phase (t*(X U-μ)))/(2:ℂ)^n:=by
     dsimp only [f,S,W]; rw [Finset.powerset_univ,j62]; apply j7 rfl
     intro U _; rw [k250 _ _ (Finset.subset_univ _)]
     simp only [j47,j44,ofReal_inv,ofReal_pow,Complex.ofReal_ofNat,j39]
   rw [hnorm]
   simp only [← hcX,← hμ,hv,j44] at h
   change ‖_-(Real.exp (-(σ*t)^2/2):ℂ)‖≤_
   rw [show -(σ*t)^2/2= -(t^2*σ^2)/2 by ring]
   apply h.trans
   have he:(G.edgeFinset.card:ℝ)≤N^2:=by
     dsimp only [N]; exact_mod_cast G.card_edgeFinset_le_card_choose_two.trans ((Nat.choose_le_pow _ _).trans_eq (by simp))
   have hs:Real.sqrt G.edgeFinset.card≤N:=(Real.sqrt_le_iff.mpr ⟨hN.le,he⟩)
   apply j0 _ (j16 _)
   have hKN:N≤K*N:=by dsimp [K]; nlinarith only [j12 hH.le hN.le]
   linarith only [hs,hKN,hN.le]
 have hh t (ht:N^(-3/2+2*γ)≤|t|) (ht' :|t|≤ν) : ‖f t‖≤N^(-(4:ℝ)):=by
   dsimp only [f]; rw [k259]
   by_cases hi:N^(-1+γ/9)≤|t|
   · have h:=hhigh G hG (1/2) |t| (by norm_num [γ]) (by norm_num [γ]) (by simpa only [abs_abs] using hi) (by simpa only [abs_abs] using ht')
       (fun i => (w i:ℝ)*|t|) ((z:ℝ)*|t|)
     have he U :|t| *X U=z*|t|+(edgesOn G U:ℝ)*|t|+∑ i∈U,(w i:ℝ)*|t|:=by
       rw [hX,← j20]; ring
     simpa only [S,W,he] using h
   · have h:=hmiddle G hG (fun i => (w i:ℝ)) (fun i => ⟨j4 _,hw i⟩) hLCD |t| ht (le_of_not_ge hi) z
     simpa only [S,W,hX] using h
 obtain ⟨U,_,hU⟩:=hS S W X μ x σ hW hx' hloσ hhiσ hlow hh
 refine ⟨U,?_⟩
 have hdiff :|(x:ℝ)-(k62 G w z U:ℝ)|≤B:=by rw [abs_sub_comm]; exact hU.le
 exact_mod_cast hdiff
end KSSS
namespace KSSS
theorem k264 {ι V:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (S:ι→ Finset V) (X:(ι→ Finset V)→ℝ) :
    let C:=Fintype.piFinset fun i => (S i).powerset
    let P (q:ι→ℕ):=Fintype.piFinset fun i => (S i).powersetCard (q i)
    (∑ U∈C,X U) / C.card =
      ∑ q∈Fintype.piFinset (fun i => Finset.range ((S i).card+1)),
        (∏ i,(((S i).card.choose (q i):ℝ)/2^(S i).card)) *
        ((∑ U∈P q,X U) / (P q).card):=by
 classical
 intro C P
 let Q:=Fintype.piFinset fun i => Finset.range ((S i).card+1)
 let quota (A:ι→ Finset V) i:=(A i).card
 have hmap (A) (hA:A∈C):quota A∈Q:=by
   apply j55.mpr
   intro i
   exact j61.mpr (Nat.lt_succ_of_le (j40
     (j9.mp (j55.mp hA i))))
 have hf (q:ι→ℕ):C.filter (fun A => quota A=q)=P q:=by
   ext A
   simp only [j2,C,P,j55,j9,j5]
   exact ⟨fun h i => ⟨h.1 i,congrFun h.2 i⟩,fun h => ⟨fun i => (h i).1,funext fun i => (h i).2⟩⟩
 rw [← Finset.sum_fiberwise_of_maps_to hmap X,j62]
 apply j7 rfl
 intro q hq
 rw [hf]
 have hcard:((P q).card:ℝ)= ∏ i,((S i).card.choose (q i):ℝ):=by
   simp [P,card_piFinset]
 have hcube:(C.card:ℝ)= ∏ i,(2:ℝ)^(S i).card:=by simp [C,card_piFinset]
 have hpos:0< ((P q).card:ℝ):=by
   rw [hcard]
   apply Finset.prod_pos
   intro i _
   exact_mod_cast j51 (Nat.le_of_lt_succ (j61.mp (j55.mp hq i)))
 rw [Finset.prod_div_distrib,← hcard,← hcube]
 field_simp
end KSSS
namespace KSSS
open Filter SimpleGraph Matrix
private theorem k265 {k:ℕ} (A B:Matrix (Fin k) (Fin k) ℝ) :
    (A+B).rank≤A.rank+B.rank:=by
 change Module.finrank ℝ (LinearMap.range (A+B).mulVecLin)≤_
 rw [Matrix.mulVecLin_add]
 change _≤Module.finrank ℝ (LinearMap.range A.mulVecLin)+Module.finrank ℝ (LinearMap.range B.mulVecLin)
 have h:=Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
 have he:=Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
 omega

theorem k266 {C a:ℝ} (hC:0< C) (ha:0< a) (r:ℕ) :
    ∃ c:ℝ,0< c∧∃ m₀:ℕ,∀ᶠ n:ℕ in atTop,∀ (G:SimpleGraph (Fin n))
      [DecidableRel G.Adj],RamseyGraph G C n→∀ m k:ℕ,m₀≤ m→(n:ℝ)^a≤k→
      ∀ (v:Fin m × Fin k ↪ Fin n) (u w:Fin m→ Fin m→ Fin k→ℝ)
        (D:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ),D.rank≤r→
      c*(m:ℝ)^2*(k:ℝ)^2≤ ∑ i, ∑ j,
        (((if G.Adj (v i) (v j) then (1:ℝ) else 0)-u i.1 j.1 i.2-w i.1 j.1 j.2)/8-D i j)^2:=by
 obtain ⟨c,hc,m₀,h⟩:=k188 hC ha (r+2)
 refine ⟨c/64,by positivity,m₀,?_⟩
 filter_upwards [h] with n hn
 intro G _ hG m k hm hk v u w D hD
 let E i j:=D.submatrix (fun s => (i,s)) (fun t => (j,t))
 let B i j:=(8:ℝ) • E i j+vecMulVec (u i j) (fun _ => (1:ℝ))+vecMulVec (fun _ => (1:ℝ)) (w i j)
 have hB i j:(B i j).rank≤r+2:=by
   have h₁:=(D.rank_submatrix_le (fun s => (i,s)) (fun t => (j,t))).trans hD
   have h₂:=rank_vecMulVec_le (u i j) (fun _:Fin k => (1:ℝ))
   have h₃:=rank_vecMulVec_le (fun _:Fin k => (1:ℝ)) (w i j)
   apply (k265 _ _).trans
   apply (Nat.add_le_add (k265 _ _) h₃).trans
   rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num:(8:ℝ) ≠ 0))]
   exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1
 have hraw:=hn G hG m k hm hk v B hB
 let F (i j:Fin m × Fin k):=(((if G.Adj (v i) (v j) then (1:ℝ) else 0)-u i.1 j.1 i.2-w i.1 j.1 j.2)/8-D i j)^2
 change c/64*(m:ℝ)^2*(k:ℝ)^2≤ ∑ i, ∑ j,F i j
 have eqn (p:Fin m × Fin m) (z:Fin k × Fin k) :
     (B p.1 p.2 z.1 z.2-(if G.Adj (v (p.1,z.1)) (v (p.2,z.2)) then 1 else 0))^2 =
       64*F (p.1,z.1) (p.2,z.2):=by
   simp only [B,E,F,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,vecMulVec_apply,j43,j56]
   ring
 simp_rw [eqn] at hraw
 simp only [j58,← j3] at hraw ⊢
 have hreorder (i:Fin m):(∑ j:Fin m, ∑ s:Fin k, ∑ t:Fin k,F (i,s) (j,t)) =
     ∑ s:Fin k, ∑ j:Fin m, ∑ t:Fin k,F (i,s) (j,t):=j31
 simp_rw [hreorder] at hraw
 linarith only [hraw]
end KSSS
namespace KSSS
open Filter SimpleGraph
theorem ramsey_bucket_high_frequency {C a η M:ℝ} (hC:0< C) (ha:0< a)
    (hη:0< η) (hη' :η< 1/2) (hM:0< M) :
    ∃ ν:ℝ,0< ν∧∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
      ∀ {k} {J:SimpleGraph (Fin k)} (f:J ↪g G),(n:ℝ)^a≤k→
      ∀ q:ℕ,η*k≤q→(q:ℝ)≤(1-η)*k→∀ t:ℝ,(n:ℝ)^(a*(-1+η))≤|t|→|t|≤ν→
      ∀ (w:Fin n→ℕ) (z:ℕ) {Ω:Type} (S:Finset Ω) (p:Ω→ℝ) (P:Ω→ Finset (Fin n)),
      (∀ o∈S,0≤p o)→(∑ o∈S,p o)=1→(∀ o∈S,∀ i,f i ∉ P o)→
      ‖∑ o∈S,(p o:ℂ)*((∑ U∈(Finset.univ:Finset (Fin k)).powersetCard q,
        phase ((k62 G w z (P o ∪ U.map f.toEmbedding):ℝ)*t)) /
        (((Finset.univ:Finset (Fin k)).powersetCard q).card:ℂ))‖≤(n:ℝ)^(-M):=by
 classical
 obtain ⟨ν,hν,h⟩:=k246 (C:=2*C/a) (by positivity) hη hη' (j75 hM ha)
 obtain ⟨N,hN⟩:=eventually_atTop.mp h
 have ht:Tendsto (fun n:ℕ => (n:ℝ)^a) atTop atTop:=(tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
 refine ⟨ν,hν,?_⟩
 filter_upwards [ht.eventually_ge_atTop (N:ℝ),eventually_ge_atTop 1] with n hn hn₁
 intro G hG k J f hk q hq hq' t ht₁ ht₂ w z Ω S p P hp htotal hP
 have hn₀:0< (n:ℝ):=by exact_mod_cast hn₁
 have hJ:=k10 hC ha f hG hn₀ (hk.trans (by exact_mod_cast Nat.le_mul_self k |>.trans_eq (pow_two k).symm))
 have hfreq:(k:ℝ)^(-1+η)≤|t|:=by
   apply LE.le.trans _ ht₁
   rw [j59 hn₀.le]
   exact Real.rpow_le_rpow_of_nonpos (j21 hn₀ a) hk (by linarith)
 have hsize:(k:ℝ)^(-(M/a))≤(n:ℝ)^(-M):=by
   calc
     _≤((n:ℝ)^a)^(-(M/a)):=Real.rpow_le_rpow_of_nonpos (j21 hn₀ a) hk (neg_nonpos.mpr (j65 hM.le ha.le))
     _=_:=by rw [← j59 hn₀.le]; congr 1; field_simp
 have hj:=hN k (by exact_mod_cast hn.trans hk) J hJ q hq hq' t hfreq ht₂
 let T:=(Finset.univ:Finset (Fin k)).powersetCard q
 have hlocal o (ho:o∈S) : ‖(∑ U∈T,phase ((k62 G w z (P o ∪ U.map f.toEmbedding):ℝ)*t)) /
     (T.card:ℂ)‖≤(n:ℝ)^(-M):=by
   have he U:(k62 G w z (P o ∪ Finset.map f.toEmbedding U):ℝ) =
       (z+(∑ j∈P o,w j)+(edgesOn G (P o):ℝ))+(edgesOn J U:ℝ)+
       ∑ i∈U,((w (f.toEmbedding i):ℝ)+(degreeInto G (P o) (f.toEmbedding i):ℝ)):=by
     have hd:Disjoint (P o) (U.map f.toEmbedding):=Finset.disjoint_left.mpr (by
       intro j hj hm
       obtain ⟨i,_,rfl⟩:=j33.mp hm
       exact hP o ho i hj)
     simp only [k62,sum_union hd,k18 G _ _ hd,edgesOn_map f,
       sum_map,j11]
     push_cast
     ring
   simp_rw [he]
   rw [norm_div,Complex.norm_natCast]
   exact (hj (fun i => (w (f.toEmbedding i):ℝ)+(degreeInto G (P o) (f.toEmbedding i):ℝ))
     (z+(∑ j∈P o,w j)+(edgesOn G (P o):ℝ))).trans hsize
 apply (norm_sum_le ..).trans
 calc
   _≤ ∑ o∈S,p o*(n:ℝ)^(-M):=j6 fun o ho => by
     rw [norm_mul,norm_real,norm_eq_abs,j19 (hp o ho)]
     exact j0 (hlocal o ho) (hp o ho)
   _=_:=by rw [← j20,htotal,j56]
end KSSS
namespace KSSS
open MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap

theorem support_from_fourier_first_moment {ν:ℝ} (hν:0< ν) :
    ∃ (B:ℕ) (M L:ℝ),0≤M∧0≤L∧
    ∀ {Ω:Type*} (S:Finset Ω) (p X:Ω→ℝ) (x:ℝ) (φ:ℝ→ℂ) (ρ:ℝ),
      (∀ o∈S,0≤p o)→ Continuous φ→ Integrable φ→
      Integrable (fun t:ℝ => |t| *‖φ t‖)→(∫ t,φ t)=(ρ:ℂ)→
      M*(∫ t in Set.Icc (-ν) ν, ‖(∑ o∈S,(p o:ℂ)*
        Complex.exp (((-2*Real.pi*t*(X o-x):ℝ):ℂ)*Complex.I))-φ t‖) +
        L*(∫ t:ℝ,|t| *‖φ t‖)< ρ→∃ o∈S,|X o-x|< B:=by
 classical
 obtain ⟨B,g,h₀,hband,hsgn⟩:=k222 hν
 let M:=SchwartzMap.seminorm ℝ 0 0 g
 let L:=SchwartzMap.seminorm ℝ 0 1 g
 have hM t : ‖g t‖≤M:=SchwartzMap.norm_le_seminorm ℝ g t
 have hL (t:ℝ) : ‖g t-g 0‖≤L*|t|:=by
   have hd (y:ℝ) : ‖fderiv ℝ (g:ℝ→ℂ) y‖≤L:=by
     simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 y
   simpa using (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
     (fun z _ => g.differentiableAt (x:=z))
     (fun z _ => hd z) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
 refine ⟨B,M/(g 0).re,L/(g 0).re,j65 ((j38 _).trans (hM 0)) h₀.le,
   j65 (apply_nonneg ..) h₀.le,?_⟩
 intro Ω S p X x φ ρ hp hφ hφi h₁ hρ hcut
 let K (o:Ω) (t:ℝ):=Complex.exp (((-2*Real.pi*t*(X o-x):ℝ):ℂ)*Complex.I)
 let ψ (t:ℝ):= ∑ o∈S,(p o:ℂ)*K o t
 let I:=Set.Icc (-ν) ν
 have hc:HasCompactSupport (g:ℝ→ℂ):=HasCompactSupport.intro (K:=I) isCompact_Icc
   (fun t ht => hband t (lt_of_not_ge (fun h => ht (abs_le.mp h))))
 have hψ:Continuous ψ:=by dsimp [ψ,K]; fun_prop
 have hiψ:Integrable (fun t => g t*ψ t):=(g.continuous.mul hψ).integrable_of_hasCompactSupport hc.mul_right
 have hiφ:Integrable (fun t => g t*φ t):=(g.continuous.mul hφ).integrable_of_hasCompactSupport hc.mul_right
 let d:= ∫ t in I, ‖ψ t-φ t‖
 let m:= ∫ t:ℝ,|t| *‖φ t‖
 have h₁₂ : ‖(∫ t,g t*ψ t)-(∫ t,g t*φ t)‖≤M*d:=by
   rw [← integral_sub hiψ hiφ,← setIntegral_eq_integral_of_forall_compl_eq_zero
     (s:=I) (fun t ht => by simp [hband t (lt_of_not_ge (fun h => ht (abs_le.mp h)))])]
   have hi:IntegrableOn (fun t => ‖ψ t-φ t‖) I:=(hψ.sub hφ).norm.continuousOn.integrableOn_Icc
   simpa only [integral_const_mul,d] using norm_integral_le_of_norm_le (hi.const_mul M)
     (ae_of_all _ (fun t => show ‖g t*ψ t-g t*φ t‖≤M*‖ψ t-φ t‖ by
       rw [← mul_sub,norm_mul]; exact j1 (hM _) (j38 _)))
 have h₂₃ : ‖(∫ t,g t*φ t)-g 0*(ρ:ℂ)‖≤L*m:=by
   rw [← hρ,← integral_const_mul,← integral_sub hiφ (hφi.const_mul _)]
   simpa only [integral_const_mul,m] using norm_integral_le_of_norm_le (h₁.const_mul L)
     (ae_of_all _ (fun t => show ‖g t*φ t-g 0*φ t‖≤L*(|t| *‖φ t‖) by
       rw [← sub_mul,norm_mul,← j24]; exact j1 (hL _) (j38 _)))
 have hpos:0< (∫ t,g t*ψ t).re:=by
   change M/(g 0).re*d+L/(g 0).re*m< ρ at hcut
   have ht:M*d+L*m< ρ*(g 0).re:=by
     apply (div_lt_iff₀ h₀).mp
     rw [add_div]
     simpa only [div_mul_eq_mul_div] using hcut
   have hb:=dist_triangle (∫ t,g t*ψ t) (∫ t,g t*φ t) (g 0*(ρ:ℂ))
   simp only [dist_eq_norm] at hb
   have hr:=re_le_norm (g 0*(ρ:ℂ)-(∫ t,g t*ψ t))
   rw [norm_sub_rev,sub_re,mul_re] at hr
   simp only [ofReal_re,ofReal_im,j73,sub_zero] at hr
   linarith only [ht,hb,hr,h₁₂,h₂₃]
 have hid:(∫ t,g t*ψ t)= ∑ o∈S,(p o:ℂ)*𝓕 g (X o-x):=by
   simp only [ψ,j3]
   have hterm (o:Ω):Integrable (fun t => g t*((p o:ℂ)*K o t)):=
     Continuous.integrable_of_hasCompactSupport (by dsimp [K]; fun_prop) hc.mul_right
   rw [integral_finsetSum _ (fun o _ => hterm o)]
   apply j7 rfl
   intro o _
   rw [SchwartzMap.fourier_coe,fourier_real_eq_integral_exp_smul,← integral_const_mul]
   apply integral_congr_ae
   exact ae_of_all _ (fun t => by dsimp [K]; ring)
 by_contra! h
 rw [hid,Complex.re_sum] at hpos
 exact (not_lt_of_ge (Finset.sum_nonpos (fun o ho => show ((p o:ℂ)*𝓕 g (X o-x)).re≤0 by
   rw [re_ofReal_mul]; exact mul_nonpos_of_nonneg_of_nonpos (hp o ho) (hsgn _ (h o ho))))) hpos
end KSSS
namespace KSSS
open Filter SimpleGraph

def BucketedDegrees {n:ℕ} (G:SimpleGraph (Fin n)) (w:Fin n→ℕ):Prop:=
 ∃ (R:Finset (Fin n)) (B:Finset (Finset (Fin n))),(R.card:ℝ)≤(n:ℝ)^(1-1/10000:ℝ)∧
   (∀ I∈B,I.card= ⌈(n:ℝ)^(1-2*(1/10000:ℝ))⌉₊∧
     (∃ κ:ℝ,0≤κ∧∀ i∈I,|(w i:ℝ)+(degreeInto G Finset.univ i:ℝ)/2-κ|≤
       (n:ℝ)^(1/2+4*(1/10000:ℝ)))∧Disjoint I R)∧
   (B:Set (Finset (Fin n))).PairwiseDisjoint id∧R ∪ B.biUnion id=Finset.univ

theorem short_interval_of_bucketed
    (structured :∀ C:ℝ,0< C→∃ B:ℕ,∀ H A:ℝ,0< H→0< A→
      ∀ᶠ n:ℕ in atTop,∀ G:SimpleGraph (Fin n),RamseyGraph G C n→
        ∀ (w:Fin n→ℕ) (z x:ℕ),(∀ i,(w i:ℝ)≤H*n)→ BucketedDegrees G w→
          |(x:ℝ)-fairCenter G w z|≤A*(n:ℝ)^(3/2:ℝ)→
          ∃ U:Finset (Fin n),|(x:ℤ)-k62 G w z U|≤B):k84:=by
 classical
 intro C hC
 obtain ⟨B,hB⟩:=structured C hC
 obtain ⟨D,hD⟩:=k261 hC
 refine ⟨max B D,?_⟩
 intro H A hH hA
 let γ:ℝ:=1/10000
 obtain ⟨c,hc,hmass⟩:=k157 hC (a:=1-γ) (by norm_num [γ])
 have hdec:=k141 (γ:=γ) (by norm_num [γ]) (by norm_num [γ])
   (show 0< H+1 by linarith) (by norm_num:(1:ℝ)≤1000000)
 obtain ⟨N,hN⟩:=eventually_atTop.mp ((hB H A hH hA).and ((hD H A hH hA).and
   (hdec.and (hmass.and (eventually_ge_atTop 1)))))
 refine ⟨N,?_⟩
 intro V _ G hn hG w z x hw hx
 let n:=Fintype.card V
 let e:=Fintype.equivFin V
 let J:=G.map e.toEmbedding
 let f:J ≃g G:=(SimpleGraph.Iso.map e G).symm
 have hj:RamseyGraph J C n:=
   ⟨lt_of_le_of_lt (by exact_mod_cast clique_mono f.toEmbedding) hG.1,
    lt_of_le_of_lt (by exact_mod_cast indep_mono f.toEmbedding) hG.2⟩
 let v i:=w (f.toEmbedding i)
 have hv i:(v i:ℝ)≤H*n:=hw (f i)
 have hsum:(∑ i,v i)= ∑ i,w i:=f.toEquiv.sum_comp w
 have hcenter:fairCenter J v z=fairCenter G w z:=by simp only [fairCenter,hsum,iso_edges f]
 rw [← hcenter] at hx
 obtain ⟨hs,hu,hb,hm,hn₁⟩:=hN n hn
 let d i:=(v i:ℝ)+(degreeInto J Finset.univ i:ℝ)/2
 have hfin :∃ U:Finset (Fin n),|(x:ℤ)-k62 J v z U|≤(max B D:ℕ):=by
   by_cases h:Real.sqrt n≤k135 Finset.univ d ⌈(n:ℝ)^(1-γ)⌉₊ 1000000
   · obtain ⟨U,hU⟩:=hu J hj v z x hv h hx
     exact ⟨U,hU.trans (by exact_mod_cast j69 B D)⟩
   · have hd i:0≤d i∧d i≤(H+1)*n:=by
       have hv' :(degreeInto J Finset.univ i:ℝ)≤n:=by
         exact_mod_cast (k14 J Finset.univ i).trans_eq (by simp [n])
       dsimp only [d]
       exact ⟨by positivity,by linarith [hv i,j4 (α:=ℝ) n]⟩
     have hp (I:Finset (Fin n)) (hI:I∈Finset.univ.powersetCard ⌈(n:ℝ)^(1-γ)⌉₊) :
         0< ∑ i∈I,(d i)^2:=by
       have hi:(n:ℝ)^(1-γ)≤I.card:=(j5.mp hI).2 ▸ Nat.le_ceil _
       have hn₀:0< (n:ℝ):=by exact_mod_cast hn₁
       have hI₀:=(j21 hn₀ (1-γ)).trans_le hi
       exact (j68 hc (pow_pos hI₀ 3)).trans_le (hm J hj (fun i => (v i:ℝ)) (fun _ => by positivity) I hi)
     have hpart:BucketedDegrees J v:=hb Finset.univ d (fun i _ => hd i) hp (le_of_not_ge h)
     obtain ⟨U,hU⟩:=hs J hj v z x hv hpart hx
     exact ⟨U,hU.trans (by exact_mod_cast j67 B D)⟩
 obtain ⟨U,hU⟩:=hfin
 refine ⟨U.map f.toEmbedding.toEmbedding,?_⟩
 have he:k62 G w z (U.map f.toEmbedding.toEmbedding)=k62 J v z U:=by
   unfold k62
   rw [edgesOn_map f.toEmbedding,sum_map]
   rfl
 rw [he]
 exact hU
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
noncomputable def hybridSignGaussian {d:ℕ} (k:ℕ) (i:Fin d):Measure ℝ:=
 if i.val< k then gaussianReal 0 1 else fairSignLaw

noncomputable instance {d:ℕ} (k:ℕ) (i:Fin d):IsProbabilityMeasure (hybridSignGaussian k i):=by
 unfold hybridSignGaussian; split <;> infer_instance

theorem sign_gaussian_replacement_sum {n:ℕ} (F:(Fin (n+1)→ℝ)→ℝ)
    (A D:Fin (n+1)→(Fin n→ℝ)→ℝ) (t:ℝ)
    (hA :∀ i,Measurable (A i)) (hD :∀ i,Measurable (D i))
    (hF :∀ (i:Fin (n+1)) (z:ℝ) (y:Fin n→ℝ),F (i.insertNth z y)=A i y+D i y*z)
    (h4 :∀ i:Fin (n+1),Integrable (fun y => (D i y)^4)
      (Measure.pi (fun j => hybridSignGaussian i.val (i.succAbove j)))) :
    ‖(∫ y,phase (t*F y) ∂Measure.pi (fun _ => fairSignLaw))-
      (∫ y,phase (t*F y) ∂Measure.pi (fun _ => gaussianReal 0 1))‖≤
    2*t^4* ∑ i:Fin (n+1), ∫ y,(D i y)^4 ∂Measure.pi (fun j => hybridSignGaussian i.val (i.succAbove j)):=by
 classical
 let H k:= ∫ y,phase (t*F y) ∂Measure.pi (hybridSignGaussian k)
 let E (i:Fin (n+1)):= ∫ y,(D i y)^4 ∂Measure.pi (fun j => hybridSignGaussian i.val (i.succAbove j))
 have hstep (j:Fin (n+1)) : ‖H j.val-H (j.val+1)‖≤2*t^4*E j:=by
   let P:=Measure.pi fun i => hybridSignGaussian j.val (j.succAbove i)
   have hprod k:H k= ∫ p:(Fin n→ℝ) × ℝ,phase (t*(A j p.1+D j p.1*p.2))
       ∂(Measure.pi (fun i => hybridSignGaussian k (j.succAbove i))).prod (hybridSignGaussian k j):=by
     let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1) => ℝ) j
     have he:=(measurePreserving_piFinSuccAbove (hybridSignGaussian k) j).symm e
     have h:=he.integral_comp e.symm.measurableEmbedding (fun y => phase (t*F y))
     dsimp only [H]
     rw [← h]
     conv_rhs => rw [← MeasureTheory.integral_prod_swap]
     apply integral_congr_ae
     filter_upwards with p
     change phase (t*F (j.insertNth p.1 p.2))=_
     rw [hF]
     rfl
   have he (i:Fin n):hybridSignGaussian (j.val+1) (j.succAbove i) =
       hybridSignGaussian j.val (j.succAbove i):=by
     have hn:(j.succAbove i).val ≠ j.val:=fun h => Fin.succAbove_ne _ _ (Fin.ext h)
     simp only [hybridSignGaussian,show (j.succAbove i).val< j.val+1↔(j.succAbove i).val< j.val by omega]
   rw [hprod,hprod]
   simp_rw [he]
   simp only [hybridSignGaussian,lt_irrefl,if_false,Nat.lt_succ_self,if_true]
   exact k221 P (A j) (D j) (hA j) (hD j) (h4 j) t
 have htel:=norm_sum_le (Finset.univ:Finset (Fin (n+1))) (fun i => H i.val-H (i.val+1))
 have htel':=htel.trans (j6 (fun i _ => hstep i))
 rw [← j3,Fin.sum_univ_eq_sum_range (fun k => H k-H (k+1)),Finset.sum_range_sub'] at htel'
 have hl (i:Fin (n+1)):hybridSignGaussian 0 i=fairSignLaw:=by simp [hybridSignGaussian]
 have hr (i:Fin (n+1)):hybridSignGaussian (n+1) i=gaussianReal 0 1:=by simp [hybridSignGaussian,i.isLt]
 simpa only [H,funext hl,funext hr,E] using htel'
private theorem hybrid_linear_fourth {ι:Type*} [Fintype ι] (b:ι→ℝ) (d:ℝ)
    (μ:ι→ Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (hmix :∀ i,μ i=fairSignLaw∨μ i=gaussianReal 0 1) :
    let F (y:ι→ℝ):=d+∑ i,b i*y i
    Integrable (fun y => (F y)^4) (Measure.pi μ)∧
      (∫ y,(F y)^4 ∂Measure.pi μ)≤8*(d^4+15*(∑ i,(b i)^2)^2):=by
 classical
 let g i (z:ℝ):=b i*z
 let X i (y:ι→ℝ):=g i (y i)
 let P:=Measure.pi μ
 have hm i:Measurable (X i):=by dsimp [X,g]; fun_prop
 have lp i (k:ℕ):MemLp (g i) k (μ i):=by
   rcases hmix i with h | h <;> rw [h]
   · by_cases hz:k=0
     · subst k; simpa only [Nat.cast_zero,memLp_zero_iff_aestronglyMeasurable] using
         (show AEStronglyMeasurable (g i) fairSignLaw by dsimp [g]; fun_prop)
     · apply (integrable_norm_rpow_iff (by dsimp [g]; fun_prop) (by exact_mod_cast hz) (by simp)).mp
       exact integrable_bernoulliMeasure _ _ _ _
   · simpa [g] using k193 (b i) 0 k
 have hlp i (k:ℕ):MemLp (X i) k P:=(lp i k).comp_measurePreserving (measurePreserving_eval μ i)
 have hgi i:(∫ z,g i z ∂μ i)=0∧(∫ z,(g i z)^2 ∂μ i)=(b i)^2∧
     (∫ z,(g i z)^4 ∂μ i)≤15*((b i)^2)^2:=by
   rcases hmix i with h | h <;> rw [h]
   · simp only [g,fairSignLaw,integral_bernoulliMeasure]
     norm_num
     constructor <;> nlinarith [j45 (j8 (b i)) 2]
   · have hh:=k191 (b i) 0
     norm_num at hh
     exact ⟨hh.1,hh.2.1,by dsimp [g]; rw [hh.2.2]; nlinarith [j8 ((b i)^2)]⟩
 have hpow i (k:ℕ):(∫ y,(X i y)^k ∂P)= ∫ z,(g i z)^k ∂μ i:=by
   rw [← (measurePreserving_eval μ i).map_eq,integral_map (measurable_pi_apply i).aemeasurable (by dsimp [g]; fun_prop)]
 have hsum:=k205 P X (fun i => (b i)^2) hm
   (iIndepFun_pi (X:=g) (fun i => by dsimp [g]; fun_prop)) hlp (fun i => j8 _)
   (fun i => by simpa only [pow_one] using (hpow i 1).trans (by simpa only [pow_one] using (hgi i).1))
   (fun i => (hpow i 2).trans (hgi i).2.1) (fun i => (hpow i 4).le.trans (hgi i).2.2) Finset.univ
 let Y (y:ι→ℝ):= ∑ i,X i y
 have hY:MemLp Y 4 P:=memLp_finsetSum _ (fun i _ => hlp i 4)
 have hi:Integrable (fun y => (Y y)^4) P:=by
   simpa only [norm_eq_abs,Even.pow_abs (by decide:Even 4)] using (hY.integrable_norm_pow' (p:=4))
 have hF:Integrable (fun y => (d+Y y)^4) P:=by
   have h:=(memLp_const d (p:=(4:ℕ)) (μ:=P)).add hY
   simpa only [norm_eq_abs,Even.pow_abs (by decide:Even 4),Pi.add_apply] using (h.integrable_norm_pow' (p:=4))
 refine ⟨hF,?_⟩
 change (∫ y,(d+Y y)^4 ∂P)≤_
 calc
   _≤ ∫ y,8*(d^4+(Y y)^4) ∂P:=integral_mono hF ((integrable_const _ |>.add hi).const_mul _)
     (fun y => by have h:=(by decide:Even 4).add_pow_le (a:=d) (b:=Y y); norm_num at h; exact h)
   _=8*(d^4+∫ y,(Y y)^4 ∂P):=by rw [integral_const_mul,integral_add (integrable_const _) hi]; simp
   _≤_:=by gcongr; exact hsum.2.2

theorem multilinear_quadratic_gaussian_transfer {n:ℕ} (F:(Fin (n+1)→ℝ)→ℝ)
    (A:Fin (n+1)→(Fin n→ℝ)→ℝ) (d:Fin (n+1)→ℝ) (b:Fin (n+1)→ Fin n→ℝ)
    (hA :∀ i,Measurable (A i))
    (hF :∀ (i:Fin (n+1)) z y,F (i.insertNth z y)=A i y+(d i+∑ j,b i j*y j)*z) (t:ℝ) :
    ‖(∫ y,phase (t*F y) ∂Measure.pi (fun _ => fairSignLaw))-
      (∫ y,phase (t*F y) ∂Measure.pi (fun _ => gaussianReal 0 1))‖≤
      16*t^4*∑ i,((d i)^4+15*(∑ j,(b i j)^2)^2):=by
 let D i (y:Fin n→ℝ):=d i+∑ j,b i j*y j
 have h i:=hybrid_linear_fourth (b i) (d i) (fun j => hybridSignGaussian i.val (i.succAbove j))
   (fun j => by unfold hybridSignGaussian; split <;> simp)
 apply (sign_gaussian_replacement_sum F A D t hA (fun i => by dsimp [D]; fun_prop) hF (fun i => (h i).1)).trans
 calc
   _≤2*t^4*∑ i,8*((d i)^4+15*(∑ j,(b i j)^2)^2):=by
     apply j0 (j6 fun i _ => (h i).2) (by positivity)
   _=_:=by rw [← j3]; ring
theorem gaussian_diagonal_correction {ι:Type*} [Fintype ι] (b:ι→ℝ) (F:(ι→ℝ)→ℝ)
    (hF:Measurable F) (t:ℝ) {D:ℝ} (hD:0< D) (hvar:2*∑ i,(b i)^2≤D^2) :
    let P:=Measure.pi fun _:ι => gaussianReal 0 1
    let Y (x:ι→ℝ):= ∑ i,b i*((x i)^2-1)
    ‖(∫ x,phase (t*F x) ∂P) - ∫ x,phase (t*(F x+Y x)) ∂P‖≤2*|t| *D:=by
 classical
 intro P Y
 let g i (z:ℝ):=b i*(z^2-1)
 let X i (x:ι→ℝ):=g i (x i)
 have hm i:Measurable (X i):=by dsimp [X,g]; fun_prop
 have hY:Measurable Y:=by dsimp [Y]; fun_prop
 have hlp i (k:ℕ):MemLp (X i) k P:=by
   have hl:MemLp (g i) k (gaussianReal 0 1):=by simpa only [g,zero_mul,zero_add] using k193 0 (b i) k
   exact hl.comp_measurePreserving (measurePreserving_eval (fun _:ι => gaussianReal 0 1) i)
 have he i (k:ℕ):(∫ x,(X i x)^k ∂P)= ∫ z,(g i z)^k ∂gaussianReal 0 1:=by
   rw [← (measurePreserving_eval (fun _:ι => gaussianReal 0 1) i).map_eq,integral_map (measurable_pi_apply i).aemeasurable (by dsimp [g]; fun_prop)]
 have hg i:(∫ z,g i z ∂gaussianReal 0 1)=0∧(∫ z,(g i z)^2 ∂gaussianReal 0 1)=2*(b i)^2∧
     (∫ z,(g i z)^4 ∂gaussianReal 0 1)≤15*(2*(b i)^2)^2:=by
   have h:=k191 0 (b i)
   norm_num at h
   exact ⟨h.1,h.2.1,by dsimp [g]; rw [h.2.2]; linarith only⟩
 have hs:=k205 P X (fun i => 2*(b i)^2) hm
   (iIndepFun_pi (X:=g) (fun i => by dsimp [g]; fun_prop)) hlp (fun _ => by positivity)
   (fun i => by simpa only [pow_one] using (he i 1).trans (by simpa only [pow_one] using (hg i).1))
   (fun i => (he i 2).trans (hg i).2.1) (fun i => (he i 4).le.trans (hg i).2.2) Finset.univ
 have hsq:(∫ x,(Y x)^2 ∂P)≤D^2:=hs.2.1.le.trans (by rwa [← j3])
 have hl₁:MemLp Y 1 P:=memLp_finsetSum _ (fun i _ => by simpa only [Nat.cast_one,X,g] using hlp i 1)
 have hl₂:MemLp Y 2 P:=memLp_finsetSum _ (fun i _ => hlp i 2)
 have hiY:Integrable (fun x => (Y x)^2) P:=by simpa only [norm_eq_abs,sq_abs] using hl₂.integrable_norm_pow' (p:=2)
 have habs:=(memLp_one_iff_integrable.mp hl₁).abs
 have hbound:(∫ x,|Y x| ∂P)≤D:=by
   have h:=integral_mono (habs.const_mul (2*D)) (hiY.add (integrable_const (D^2)))
     (fun x => show 2*D*|Y x|≤(Y x)^2+D^2 by nlinarith [j8 (|Y x|-D),sq_abs (Y x)])
   simp only [Pi.add_apply] at h
   rw [integral_const_mul,integral_add hiY (integrable_const _)] at h
   simp only [integral_const,probReal_univ,one_smul] at h
   nlinarith only [h,hsq,hD]
 have hi (f:(ι→ℝ)→ℝ) (hf:Measurable f):Integrable (fun x => phase (t*f x)) P:=
   Integrable.of_bound (by unfold phase; fun_prop) 1 (ae_of_all _ (fun x => (norm_exp_ofReal_mul_I _).le))
 rw [← integral_sub (hi _ hF) (hi (fun x => F x+Y x) (hF.add hY))]
 apply (norm_integral_le_of_norm_le (habs.const_mul (2*|t|)) (ae_of_all _ (fun x => show
     ‖phase (t*F x)-phase (t*(F x+Y x))‖≤2*|t| *|Y x| by
   apply (k153 _ _).trans
   rw [show t*F x-t*(F x+Y x)= -(t*Y x) by ring,abs_neg,j57,j24]))).trans
 rw [integral_const_mul]
 exact j0 hbound (by positivity)
end KSSS
namespace KSSS
open Matrix Filter SimpleGraph
noncomputable def blockAverage (m k:ℕ):Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=
 fun p q => if p.1=q.1 then (k:ℝ)⁻¹ else 0

theorem blockAverage_mul {m k:ℕ} (A:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (p q) :
    (blockAverage m k*A) p q=(k:ℝ)⁻¹* ∑ j,A (p.1,j) q:=by
 simp only [Matrix.mul_apply,j58,blockAverage,ite_mul,zero_mul,j3]
 rw [j31]
 simp

theorem mul_blockAverage {m k:ℕ} (A:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (p q) :
    (A*blockAverage m k) p q=(∑ j,A p (q.1,j))*(k:ℝ)⁻¹:=by
 simp only [Matrix.mul_apply,j58,blockAverage,mul_ite,j73,j20]
 rw [j31]
 simp

theorem projected_adjacency_rank {C a:ℝ} (hC:0< C) (ha:0< a) (r:ℕ) :
    ∃ c:ℝ,0< c∧∃ m₀:ℕ,∀ᶠ n:ℕ in atTop,∀ (G:SimpleGraph (Fin n))
      [DecidableRel G.Adj],RamseyGraph G C n→∀ m k:ℕ,m₀≤ m→(n:ℝ)^a≤k→
      ∀ (v:Fin m × Fin k ↪ Fin n),
      let M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=fun i j => if G.Adj (v i) (v j) then 1 else 0
      let P:=1-blockAverage m k
      ∀ D:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ,D.rank≤r→
        c*(m:ℝ)^2*(k:ℝ)^2≤ ∑ i, ∑ j,(((P*M*P) i j)/8-D i j)^2:=by
 obtain ⟨c,hc,m₀,h⟩:=k266 hC ha r
 refine ⟨c,hc,m₀,?_⟩
 filter_upwards [h] with n hn
 intro G _ hG m k hm hk v M P D hD
 let Q:=blockAverage m k
 have he:P*M*P=M-M*Q-Q*M+Q*M*Q:=by dsimp only [P,Q]; noncomm_ring
 rw [he]
 let u (i j:Fin m) (s:Fin k):=(∑ t:Fin k,M (i,s) (j,t))*(k:ℝ)⁻¹
 let w (i j:Fin m) (t:Fin k):=(k:ℝ)⁻¹*(∑ s:Fin k,M (i,s) (j,t))-
   (∑ l:Fin k,(k:ℝ)⁻¹*∑ s:Fin k,M (i,s) (j,l))*(k:ℝ)⁻¹
 apply (hn G hG m k hm hk v u w D hD).trans_eq
 apply j7 rfl
 intro i _
 apply j7 rfl
 intro j _
 simp only [Matrix.add_apply,Matrix.sub_apply,Q,mul_blockAverage,blockAverage_mul,u,w]
 change ((M i j-_-_)/8-D i j)^2=_
 ring

theorem centered_quadratic_identity {ι:Type*} [Fintype ι] (P M:Matrix ι ι ℝ)
    (hP:P.IsSymm) (hM:M.IsSymm) (x y Δ:ι→ℝ) (E:ℝ) (hx:Δ+P *ᵥ x=x) :
    E+(y ⬝ᵥ x)/2+(x ⬝ᵥ M *ᵥ x)/8 =
      (E+(y ⬝ᵥ Δ)/2+(Δ ⬝ᵥ M *ᵥ Δ)/8)+((P *ᵥ y) ⬝ᵥ x)/2+
      ((P *ᵥ (M *ᵥ Δ)) ⬝ᵥ x)/4+(x ⬝ᵥ (P*M*P) *ᵥ x)/8:=by
 have hs (A:Matrix ι ι ℝ) (h:A.IsSymm) (v w:ι→ℝ) :
     v ⬝ᵥ (A *ᵥ w)=(A *ᵥ v) ⬝ᵥ w:=by
   rw [dotProduct_mulVec,← mulVec_transpose,h.eq]
 have hc:=(hs M hM Δ (P *ᵥ x)).trans (dotProduct_comm _ _)
 have hy:=hs P hP y x
 have hl:=hs P hP (M *ᵥ Δ) x
 have hq:x ⬝ᵥ (P*M*P) *ᵥ x=(P *ᵥ x) ⬝ᵥ (M *ᵥ (P *ᵥ x)):=by
   rw [← mulVec_mulVec,← mulVec_mulVec,hs P hP]
 rw [hq,← hy,← hl]
 conv_lhs => rw [← hx]
 simp only [mulVec_add,dotProduct_add,add_dotProduct,hc]
 rw [dotProduct_comm (M *ᵥ Δ)]
 ring
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory FourierTransform
open scoped FourierTransform SchwartzMap ComplexConjugate
theorem support_from_comparison_mass {ν:ℝ} (hν:0< ν) :
    ∃ (B:ℕ) (M L:ℝ),0≤M∧0≤L∧
    ∀ {Ω:Type*} (S:Finset Ω) (p X:Ω→ℝ) (x:ℝ) (μ:Measure ℝ) [IsProbabilityMeasure μ],
      let φ t:=charFun μ (2*Real.pi*t)
      (∀ o∈S,0≤p o)→ Integrable φ→ Integrable (fun t:ℝ => |t| *‖φ t‖)→
      M*(∫ t in Set.Icc (-ν) ν, ‖(∑ o∈S,(p o:ℂ)*
        Complex.exp (((-2*Real.pi*t*(X o-x):ℝ):ℂ)*Complex.I))-φ t‖) +
        L*(∫ t:ℝ,|t| *‖φ t‖)< μ.real (Metric.closedBall 0 1)→∃ o∈S,|X o-x|< B:=by
 obtain ⟨B,M,L,hM,hL,h⟩:=support_from_fourier_first_moment hν
 let F:ContDiffBump (0:ℝ):=⟨1,2,by norm_num,by norm_num⟩
 let f:𝓢(ℝ,ℂ):=(F.hasCompactSupport.comp_left ofReal_zero).toSchwartzMap
   (Complex.ofRealCLM.contDiff.comp F.contDiff)
 have hf (y:ℝ):f y=(F y:ℂ):=rfl
 let α:= ∫ y:ℝ,F y
 have hα:0< α:=F.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero F.hasCompactSupport
   (fun y => F.nonneg' y) (x:=0) (by simp [F.one_of_mem_closedBall (Metric.mem_closedBall_self F.rIn_pos.le)])
 let g:𝓢(ℝ,ℂ):=𝓕 f
 have hg₀:g 0=(α:ℂ):=by
   dsimp only [g,α]; rw [SchwartzMap.fourier_coe,fourier_real_eq_integral_exp_smul]
   simp [hf,integral_complex_ofReal]
 let C:=SchwartzMap.seminorm ℝ 0 1 g
 have hC:0≤C:=apply_nonneg ..
 have hLip (t:ℝ) : ‖g t-g 0‖≤C*|t|:=by
   have hd (y:ℝ) : ‖fderiv ℝ (g:ℝ→ℂ) y‖≤C:=by
     simpa only [norm_iteratedFDeriv_one] using SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ g 1 y
   simpa using (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_fderiv_le
     (fun z _ => g.differentiableAt (x:=z)) (fun z _ => hd z) (Set.mem_univ (0:ℝ)) (Set.mem_univ t)
 refine ⟨B,α*M,α*L+C,j12 hα.le hM,add_nonneg (j12 hα.le hL) hC,?_⟩
 intro Ω S p X x μ _ φ hp hi h₁ hcut
 let m:= ∫ t:ℝ,|t| *‖φ t‖
 let ρ:=(∫ t,φ t).re
 have hφ:Continuous φ:=by dsimp [φ]; fun_prop
 have he : ∫ t,φ t=(ρ:ℂ):=by
   have hc:conj (∫ t,φ t)= ∫ t,φ t:=by
     rw [← integral_conj]
     calc
       _= ∫ t:ℝ,φ (-t):=by
         apply integral_congr_ae; exact ae_of_all _ (fun t => by simp [φ,charFun_neg])
       _=_:=integral_neg_eq_self _ volume
   apply Complex.ext <;> simp [ρ]
   have hh:=j36 Complex.im hc
   simp only [Complex.conj_im] at hh
   linarith
 have hμ:=k198 μ f
 change (∫ y,f y ∂μ)= ∫ t,g t*φ t at hμ
 have hi' :Integrable (fun t => g t*φ t):=by
   apply (g.integrable (μ:=volume)).norm.mono' (by fun_prop)
   exact ae_of_all _ (fun t => by rw [norm_mul]; exact mul_le_of_le_one_right (j38 _) (norm_charFun_le_one _))
 have herr : ‖(∫ y,f y ∂μ)-(α:ℂ)*(ρ:ℂ)‖≤C*m:=by
   rw [hμ,← he,← hg₀,← integral_const_mul,← integral_sub hi' (hi.const_mul _)]
   simpa only [integral_const_mul,m] using norm_integral_le_of_norm_le (h₁.const_mul C)
     (ae_of_all _ (fun t => show ‖g t*φ t-g 0*φ t‖≤C*(|t| *‖φ t‖) by
       rw [← sub_mul,norm_mul,← j24]; exact j1 (hLip _) (j38 _)))
 let E:=Metric.closedBall (0:ℝ) 1
 have hE:MeasurableSet E:=Metric.isClosed_closedBall.measurableSet
 have hminor:E.indicator (fun _:ℝ => (1:ℝ))≤F:=by
   intro y; by_cases hy:y∈E
   · rw [Set.indicator_of_mem hy,F.one_of_mem_closedBall hy]
   · rw [Set.indicator_of_notMem hy]; exact F.nonneg
 have hl:=integral_mono ((integrable_const (μ:=μ) (1:ℝ)).indicator hE)
   (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport) hminor
 rw [integral_indicator hE,setIntegral_const,smul_eq_mul,j43] at hl
 simp_rw [hf,integral_complex_ofReal,← ofReal_mul,← ofReal_sub,norm_real,norm_eq_abs] at herr
 apply h S p X x φ ρ hp hφ hi h₁ he
 let d:= ∫ t in Set.Icc (-ν) ν, ‖(∑ o∈S,(p o:ℂ)*Complex.exp (((-2*Real.pi*t*(X o-x):ℝ):ℂ)*Complex.I))-φ t‖
 change M*d+L*m< ρ
 change α*M*d+(α*L+C)*m< μ.real E at hcut
 apply lt_of_mul_lt_mul_left (a:=α)
 nlinarith only [hcut,hl,(abs_le.mp herr).2]
 exact hα.le
end KSSS
namespace KSSS
open MeasureTheory
theorem first_moment_of_quartic_decay {φ:ℝ→ℂ} (hc:Continuous φ) {h:ℝ} (hh:0< h)
    (hφ :∀ t, ‖φ t‖≤((1+(h*t)^2)^2)⁻¹) :
    Integrable φ∧Integrable (fun t => |t| *‖φ t‖)∧(∫ t,|t| *‖φ t‖)≤Real.pi/h^2:=by
 let K (t:ℝ):=(1+(h*t)^2)⁻¹
 have hi:Integrable K:=integrable_inv_one_add_sq.comp_mul_left' hh.ne'
 have hb (t:ℝ) :|t| *‖φ t‖≤h⁻¹*K t:=by
   apply (j0 (hφ t) (j16 t)).trans
   have hd:0< 1+(h*t)^2:=by positivity
   dsimp only [K]
   field_simp
   have hs:=j8 (h*|t|-1/2)
   nlinarith only [hs,j50 h |t| 2,sq_abs t,show h^2*|t|^2=h^2*t^2 by rw [sq_abs]]
 have h₀:=hi.mono' hc.aestronglyMeasurable (ae_of_all _ (fun t => (hφ t).trans
   (inv_anti₀ (by positivity) (show 1+(h*t)^2≤(1+(h*t)^2)^2 by nlinarith [j8 (h*t),j8 ((h*t)^2)]))))
 have h₁:=(hi.const_mul h⁻¹).mono' (show AEStronglyMeasurable (fun t => |t| *‖φ t‖) volume by fun_prop)
   (ae_of_all _ (fun t => by simpa only [norm_of_nonneg (j12 (j16 t) (j38 _))] using hb t))
 refine ⟨h₀,h₁,(integral_mono h₁ (hi.const_mul _) hb).trans_eq ?_⟩
 have he:=Measure.integral_comp_mul_left (fun y:ℝ => (1+y^2)⁻¹) h
 rw [integral_univ_inv_one_add_sq,j32 (inv_pos.mpr hh)] at he
 rw [integral_const_mul]; change h⁻¹*(∫ t,(1+(h*t)^2)⁻¹)=_
 rw [he]; simp only [smul_eq_mul]; ring
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
theorem gaussian_signed_unit_ball {A:ℝ} (hA:1≤A) :
    ∃ c:ℝ,0< c∧∀ {ι:Type*} [Fintype ι] (a b:ι→ℝ) (m x σ s:ℝ),
      1≤σ→σ^2= ∑ i,((a i)^2+2*(b i)^2)→(s=1∨s= -1)→
      (∃ j,∀ i,|b i|≤ s*b j)→0≤ s*(x-m)→ s*(x-m)≤A*σ→
      let Z (y:ι→ℝ):=m+ ∑ i,(a i*y i+b i*((y i)^2-1))
      c/σ≤((Measure.pi (fun _:ι => gaussianReal 0 1)).map (fun y => x-Z y)).real
        (Metric.closedBall 0 1):=by
 obtain ⟨c,hc,h⟩:=k208 hA
 refine ⟨c,hc,?_⟩
 intro ι _ a b m x σ s hσ hv hs hj hu hu' Z
 have hσ₀:0< σ:=by linarith
 have hs₂:s^2=1:=by rcases hs with rfl | rfl <;> norm_num
 have hs₁ :|s|=1:=by rcases hs with rfl | rfl <;> norm_num
 let d i:=s*a i/σ
 let e i:=s*b i/σ
 let v i:=Real.sqrt ((a i)^2+2*(b i)^2)/σ
 have hsi i:(v i)^2=((a i)^2+2*(b i)^2)/σ^2:=by
   dsimp only [v]; rw [div_pow,j70 (by positivity)]
 have hve i:(v i)^2=(d i)^2+2*(e i)^2:=by rw [hsi]; simp only [d,e,div_pow,j50,hs₂,j56]; ring
 have hV : ∑ i,(v i)^2=1:=by simp_rw [hsi,← j62,← hv]; exact div_self (pow_ne_zero _ hσ₀.ne')
 obtain ⟨j,hj⟩:=hj
 have he :∀ i,|e i|≤e j:=by
   intro i; dsimp only [e]; rw [abs_div,j57,hs₁,j56,j32 hσ₀]
   exact div_le_div_of_nonneg_right (hj i) hσ₀.le
 let u:=s*(x-m)/σ
 have hz:=h d e v (fun _ => j65 (j48 _) hσ₀.le) hve hV ⟨j,he⟩ u (1/σ)
   (j65 hu hσ₀.le) ((j15 hσ₀).mpr hu') (by positivity) ((div_le_one hσ₀).mpr hσ)
 rw [map_measureReal_apply (by dsimp [Z]; fun_prop) Metric.isClosed_closedBall.measurableSet]
 rw [div_eq_mul_one_div c]
 apply hz.trans
 apply measureReal_mono ?_ (measure_ne_top _ _)
 intro y hy
 change u≤ ∑ i,(d i*y i+e i*((y i)^2-1))∧_ at hy
 have hi i:d i*y i+e i*((y i)^2-1)=s*(a i*y i+b i*((y i)^2-1))/σ:=by dsimp [d,e]; ring
 simp_rw [hi,← j62,← j3] at hy
 dsimp only [u] at hy
 have hy₁:=(div_le_div_iff_of_pos_right hσ₀).mp hy.1
 have hy₂:=(div_le_div_iff_of_pos_right hσ₀).mp (hy.2.trans_eq (add_div _ _ _).symm)
 change dist (x-Z y) 0≤1
 rw [dist_eq,sub_zero,abs_le]
 dsimp only [Z]
 rcases hs with rfl | rfl <;> constructor <;> linarith only [hy₁,hy₂]
theorem structured_gaussian_support {ν:ℝ} (hν:0< ν) :
    ∃ B:ℕ,∀ A:ℝ,1≤A→∃ δ:ℝ,0< δ∧
    ∀ {Ω ι:Type*} [Fintype ι] (S:Finset Ω) (p X:Ω→ℝ) (a b:ι→ℝ) (m x σ s h:ℝ),
      let Z (y:ι→ℝ):=m+∑ i,(a i*y i+b i*((y i)^2-1))
      let μ:=(Measure.pi (fun _:ι => gaussianReal 0 1)).map (fun y => x-Z y)
      let φ t:=charFun μ (2*Real.pi*t)
      (∀ o∈S,0≤p o)→1≤σ→σ^2= ∑ i,((a i)^2+2*(b i)^2)→(s=1∨s= -1)→
      (∃ j,∀ i,|b i|≤ s*b j)→0≤ s*(x-m)→ s*(x-m)≤A*σ→
      0< h→ Real.pi/h^2≤δ/σ→(∀ t, ‖φ t‖≤((1+(h*t)^2)^2)⁻¹)→
      (∫ t in Set.Icc (-ν) ν, ‖(∑ o∈S,(p o:ℂ)*
        Complex.exp (((-2*Real.pi*t*(X o-x):ℝ):ℂ)*Complex.I))-φ t‖)≤δ/σ→
      ∃ o∈S,|X o-x|< B:=by
 obtain ⟨B,M,L,hM,hL,h⟩:=support_from_comparison_mass hν
 refine ⟨B,?_⟩
 intro A hA
 obtain ⟨c,hc,hc'⟩:=gaussian_signed_unit_ball hA
 let δ:=c/(M+L+1)
 have hd:0< M+L+1:=by linarith
 have hδ:0< δ:=j75 hc hd
 refine ⟨δ,hδ,?_⟩
 intro Ω ι _ S p X a b m x σ s k Z μ φ hp hσ hv hs hj hu hu' hk hk' hφ herr
 let:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (by dsimp [Z]; fun_prop)
 have hlo:=hc' a b m x σ s hσ hv hs hj hu hu'
 have he:=first_moment_of_quartic_decay (φ:=φ) (by dsimp [φ]; fun_prop) hk hφ
 apply h S p X x μ hp he.1 he.2.1
 apply lt_of_lt_of_le _ hlo
 have hl:=j0 (he.2.2.trans hk') hL
 have hm:=j0 herr hM
 apply (j63 hm hl).trans_lt
 have hσ₀:0< σ:=by linarith
 have hid:δ*(M+L+1)=c:=div_mul_cancel₀ c hd.ne'
 rw [← hid]
 rw [← add_mul]
 calc
   _=δ*(M+L)/σ:=by ring
   _< _:=(div_lt_div_iff_of_pos_right hσ₀).mpr (by nlinarith only [hδ])
theorem translated_gaussian_quadratic_decay {ι:Type*} [Fintype ι] [DecidableEq ι]
    (a b:ι→ℝ) (m x:ℝ) {r:ℕ} (hr:0< r) {s:ℝ} (hs:0≤ s)
    (htail :∀ I:Finset ι,I.card≤r→ s≤ ∑ i∈Iᶜ,(b i)^2) (t:ℝ) :
    let Z (y:ι→ℝ):=m+∑ i,(a i*y i+b i*((y i)^2-1))
    let μ:=(Measure.pi (fun _:ι => gaussianReal 0 1)).map (fun y => x-Z y)
    ‖charFun μ t‖≤(1+4*t^2*s/r)^(-(r:ℝ)/4):=by
 classical
 intro Z μ
 let P:=Measure.pi (fun _:ι => gaussianReal 0 1)
 let c:=x-m+∑ i,b i
 let Q (y:ι→ℝ):= ∑ i,(a i*y i+b i*(y i)^2)
 have he y:x-Z y=c-Q y:=by
   dsimp only [c,Q,Z]
   simp_rw [mul_sub,j43]
   simp only [← add_sub_assoc,j28]; ring
 have hf y:Complex.exp (((t:ℂ)*((x-Z y:ℝ):ℂ))*Complex.I) =
     phase (t*c)*Complex.exp ((((-t)*Q y:ℝ):ℂ)*Complex.I):=by
   rw [he]; unfold phase
   rw [← j54,← add_mul]; push_cast; ring_nf
 rw [charFun_apply_real]
 dsimp only [μ]
 rw [integral_map (show Measurable (fun y => x-Z y) by dsimp [Z]; fun_prop).aemeasurable (by fun_prop)]
 simp_rw [hf,integral_const_mul,norm_mul,phase,norm_exp_ofReal_mul_I,j56]
 simpa only [Q,neg_sq] using k126 a b hr hs htail (-t)

end KSSS
namespace KSSS
theorem centered_subset_second_moment {V:Type*} [DecidableEq V] (S:Finset V) (q:ℕ)
    (b:V→ℝ) (hzero : ∑ i∈S,b i=0) :
    (∑ U∈S.powersetCard q,(∑ i∈U,b i)^2)≤
      ((S.powersetCard q).card:ℝ)*((q:ℝ)/S.card)*∑ i∈S,(b i)^2:=by
 classical
 by_cases hq₀:q=0
 · subst q; simp
 by_cases hq:q≤S.card
 · let P:=S.powersetCard q
   let n₁:ℝ:=(S.card-1).choose (q-1)
   let n₂:ℝ:=if 2≤q then ((S.card-2).choose (q-2):ℕ) else 0
   have hpair i (hi:i∈S) j (hj:j∈S) :
       (((P.filter (fun U => ({i,j}:Finset V) ⊆ U)).card):ℝ)=if i=j then n₁ else n₂:=by
     by_cases e:i=j
     · subst j; simp only [Finset.pair_eq_singleton]
       rw [card_filter_powersetCard_subset _ _ _ (Finset.singleton_subset_iff.mpr hi) (by simp; omega)]
       simp [n₁]
     · rw [if_neg e]
       have hp:({i,j}:Finset V).card=2:=Finset.card_pair e
       by_cases h:2≤q
       · rw [card_filter_powersetCard_subset _ _ _ (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)) (hp ▸ h),hp]
         simp [n₂,h]
       · have hz:P.filter (fun U => ({i,j}:Finset V) ⊆ U)= ∅:=by
           apply Finset.eq_empty_iff_forall_notMem.mpr
           intro U hu
           obtain ⟨hU,hs⟩:=j2.mp hu
           have hh:=j40 hs
           rw [hp,(j5.mp hU).2] at hh
           exact h hh
         simp [hz,n₂,h]
   have hU (U:Finset V) (hu:U∈P):(∑ i∈U,b i)= ∑ i∈S,if i∈U then b i else 0:=by
     rw [← sum_filter]; congr 1
     ext i; simp only [j2]; exact ⟨fun h => ⟨(j5.mp hu).1 h,h⟩,fun h => h.2⟩
   have hb (i j:V) (U:Finset V):(if i∈U then b i else 0)*(if j∈U then b j else 0) =
       if ({i,j}:Finset V) ⊆ U then b i*b j else 0:=by
     by_cases hi:i∈U <;> by_cases hj:j∈U <;> simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hi,hj]
   have heq i (hi:i∈S) j (hj:j∈S) :
       (∑ U∈P,if ({i,j}:Finset V) ⊆ U then b i*b j else 0) =
       (if i=j then n₁ else n₂)*(b i*b j):=by
     rw [← sum_filter,j23,j17,hpair i hi j hj]
   have hs:(∑ U∈P,(∑ i∈U,b i)^2)=(n₁-n₂)*∑ i∈S,(b i)^2:=by
     rw [j7 rfl (fun U h => j36 (fun v:ℝ => v^2) (hU U h))]
     simp only [sq,j20,j3,hb]
     rw [j31]; simp_rw [j31 (s:=P) (t:=S)]
     rw [j31 (s:=S) (t:=S)]
     apply j7 rfl
     intro i hi
     rw [j7 rfl (fun j hj => heq i hi j hj)]
     have hsplit (j:V):(if i=j then n₁ else n₂)*(b i*b j) =
         (if i=j then (n₁-n₂)*(b i*b j) else 0)+(n₂*b i)*b j:=by by_cases e:i=j <;> simp [e] <;> ring
     simp_rw [hsplit]; rw [j11,Finset.sum_ite_eq,if_pos hi,← j3,hzero,j73,add_zero]
   have hcount:(P.card:ℝ)*((q:ℝ)/S.card)=n₁:=by
     have hh:=Nat.choose_mul (n:=S.card) (k:=q) (s:=1) (by omega)
     simp only [Nat.choose_one_right] at hh
     have hS:0< (S.card:ℝ):=by exact_mod_cast (show 0< S.card by omega)
     dsimp only [P]; rw [j30,← mul_div_assoc]
     apply (div_eq_iff hS.ne').mpr
     dsimp [n₁]; exact_mod_cast hh.trans (Nat.mul_comm _ _)
   change (∑ U∈P,(∑ i∈U,b i)^2)≤(P.card:ℝ)*_*_
   rw [hs,hcount]
   apply j1 _ (j52 fun _ _ => j8 _)
   have hp:0≤n₂:=by dsimp [n₂]; split <;> positivity
   linarith
 · have h:=Finset.powersetCard_eq_empty.mpr (lt_of_not_ge hq)
   simp [h]
private theorem slice_chain_sum {V:Type*} [DecidableEq V] (S:Finset V) (a b:ℕ)
    (hab:a≤b) (g:Finset V→ℝ) :
    (∑ B∈S.powersetCard b, ∑ A∈B.powersetCard a,g A) =
      ((S.card-a).choose (b-a):ℝ)*∑ A∈S.powersetCard a,g A:=by
 classical
 have hf B (hB:B∈S.powersetCard b) :
     (S.powersetCard a).filter (· ⊆ B)=B.powersetCard a:=by
   ext A; simp only [j2,j5]
   exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans (j5.mp hB).1,h.2⟩,h.1⟩⟩
 rw [j7 rfl (fun B hB => j36 (fun T:Finset (Finset V) => ∑ A∈T,g A) (hf B hB).symm)]
 simp only [sum_filter]
 rw [j31,j3]
 apply j7 rfl
 intro A hA
 rw [← sum_filter,j23,j17,
   card_filter_powersetCard_subset A S b (j5.mp hA).1
     ((j5.mp hA).2 ▸ hab),(j5.mp hA).2]

theorem signed_quota_rounding {ι:Type*} [Fintype ι] [DecidableEq ι] (k:ℕ)
    (b:ι→ℝ) (G:(ι→ℕ)→ℝ) (E x s r D R δ:ℝ) (hs:s=1∨s= -1)
    (hD:0≤D) (hb :∀ i,0≤b i∧b i≤D) (hpos:0< ∑ i,b i)
    (hδ:δ≤(k:ℝ)/2-1) (ht :|x-E-s*(r+D+R)|≤δ*∑ i,b i)
    (hG :∀ q:ι→ℕ,(∀ i,q i≤k∧|(q i:ℝ)-(k:ℝ)/2|≤δ+1)→
       |G q-(E+∑ i,b i*((q i:ℝ)-(k:ℝ)/2))|≤R) :
    ∃ q:ι→ℕ,(∀ i,q i≤k∧|(q i:ℝ)-(k:ℝ)/2|≤δ+1)∧
      r≤ s*(x-G q)∧s*(x-G q)≤r+2*(D+R):=by
 classical
 let T:=x-E-s*(r+D+R)
 let u:=(k:ℝ)/2+T/(∑ i,b i)
 have hu :|u-(k:ℝ)/2|≤δ:=by
   dsimp only [u]; rw [add_sub_cancel_left,abs_div,j32 hpos]
   exact (j15 hpos).mpr ht
 obtain ⟨hul,hur⟩:=abs_le.mp hu
 have hu₀:0≤u:=by linarith
 let l:= ⌊u⌋₊
 have hl:(l:ℝ)≤u:=Nat.floor_le hu₀
 have hl' :u< (l:ℝ)+1:=Nat.lt_floor_add_one _
 have hcap:l+1≤k:=by exact_mod_cast (show (l:ℝ)+1≤k by linarith)
 let q (S:Finset ι) i:=if i∈S then l+1 else l
 let f (S:Finset ι):=E+((l:ℝ)-(k:ℝ)/2)*(∑ i,b i)+∑ i∈S,b i
 have hlin S:f S=E+∑ i,b i*((q S i:ℝ)-(k:ℝ)/2):=by
   have he i:b i*((q S i:ℝ)-(k:ℝ)/2)=((l:ℝ)-(k:ℝ)/2)*b i+(if i∈S then b i else 0):=by
     by_cases hi:i∈S <;> simp [q,hi] <;> ring
   simp_rw [he]
   rw [j11,← j3,← sum_filter]
   simp [f,add_assoc]
 have hcal:E+(u-(k:ℝ)/2)*(∑ i,b i)=E+T:=by dsimp only [u]; rw [add_sub_cancel_left,div_mul_cancel₀ _ hpos.ne']
 have hstep (S:Finset ι) i (hi:i ∉ S):f (insert i S)≤f S+D:=by
   dsimp only [f]; rw [sum_insert hi]; linarith [(hb i).2]
 have hstart:f ∅≤(E+T)+D:=by
   dsimp only [f]; rw [Finset.sum_empty,add_zero,← hcal]
   linarith only [j1 (sub_le_sub_right hl ((k:ℝ)/2)) hpos.le,hD]
 have hend:E+T≤f Finset.univ+D:=by
   dsimp only [f]; rw [← hcal]
   nlinarith only [j1 hl'.le hpos.le,hD]
 obtain ⟨S,_,hS⟩:=k25 f hD hstep Finset.univ hstart hend
 have hq i:q S i≤k∧|(q S i:ℝ)-(k:ℝ)/2|≤δ+1:=by
   by_cases hi:i∈S
   · simp only [q,if_pos hi,Nat.cast_add_one]
     exact ⟨hcap,abs_le.mpr ⟨by linarith,by linarith⟩⟩
   · simp only [q,if_neg hi]
     exact ⟨by omega,abs_le.mpr ⟨by linarith,by linarith⟩⟩
 have he:=abs_le.mp (hG (q S) hq)
 rw [← hlin] at he
 obtain ⟨h₁,h₂⟩:=abs_le.mp hS
 refine ⟨q S,hq,?_⟩
 dsimp only [T] at h₁ h₂
 rcases hs with rfl | rfl <;> constructor <;> linarith only [h₁,h₂,he.1,he.2]
theorem signed_quadratic_quota {m:ℕ} (k:ℕ) (b:Fin m→ℝ) (A:Fin m→ Fin m→ℝ)
    (E x s r D δ:ℝ) (hs:s=1∨s= -1) (hD:0≤D) (hb :∀ i,0≤b i∧b i≤D)
    (hpos:0< ∑ i,b i) (hA :∀ i j,|A i j|≤1/2) (hδ:δ≤(k:ℝ)/2-1) :
    let R:=((m:ℝ)*(δ+1))^2/2
    let d (q:Fin m→ℕ) i:=(q i:ℝ)-(k:ℝ)/2
    let G (q:Fin m→ℕ):=E+(∑ i:Fin m,(b i*d q i+ ∑ j:Fin m,A i j*d q i*d q j))
    |x-E-s*(r+D+R)|≤δ*∑ i,b i→
    ∃ q:Fin m→ℕ,(∀ i,q i≤k∧|d q i|≤δ+1)∧r≤ s*(x-G q)∧s*(x-G q)≤r+2*(D+R):=by
 classical
 intro R d G ht
 apply signed_quota_rounding k b G E x s r D R δ hs hD hb hpos hδ ht
 intro q hq
 have he:G q-(E+∑ i,b i*((q i:ℝ)-(k:ℝ)/2))= ∑ i, ∑ j,A i j*d q i*d q j:=by
   dsimp only [G,d]; rw [j11]; ring
 rw [he]
 apply (abs_sum_le_sum_abs _ _).trans
 calc
   _≤ ∑ _i:Fin m, ∑ _j:Fin m,(1/2:ℝ)*(δ+1)*(δ+1):=j6 fun i _ =>
     (abs_sum_le_sum_abs _ _).trans (j6 fun j _ => by
       simp only [j57]
       exact j25 (j25 (hA i j) (hq i).2 (j16 _) (by norm_num)) (hq j).2
         (j16 _) (j12 (by norm_num) ((j16 _).trans (hq i).2)))
   _=_:=by simp only [j23,j47,j44,j17,R]; ring
theorem independent_block_second_moment {V W:Type*} [DecidableEq V] [DecidableEq W]
    (S:Finset V) (T:Finset W) (d q:ℕ) (F:V→ W→ℝ)
    (hr :∀ i∈S, ∑ j∈T,F i j=0) (hc :∀ j∈T, ∑ i∈S,F i j=0) :
    (∑ A∈S.powersetCard d, ∑ B∈T.powersetCard q,(∑ i∈A, ∑ j∈B,F i j)^2)≤
      (((S.powersetCard d).card:ℝ)*(d/S.card))*(((T.powersetCard q).card:ℝ)*(q/T.card))*
        ∑ i∈S, ∑ j∈T,(F i j)^2:=by
 classical
 let u:ℝ:=(S.powersetCard d).card*((d:ℝ)/S.card)
 let v:ℝ:=(T.powersetCard q).card*((q:ℝ)/T.card)

 have hA A (hA:A∈S.powersetCard d):(∑ B∈T.powersetCard q,(∑ i∈A, ∑ j∈B,F i j)^2)≤
     v* ∑ j∈T,(∑ i∈A,F i j)^2:=by
   have hz:(∑ j∈T, ∑ i∈A,F i j)=0:=by
     rw [j31]; exact sum_eq_zero fun i hi => hr i ((j5.mp hA).1 hi)
   simpa only [j31 (s:=A),v] using
     centered_subset_second_moment T q (fun j => ∑ i∈A,F i j) hz
 apply (j6 hA).trans
 rw [← j3,j31 (s:=S.powersetCard d),j60 u v]
 conv_rhs => rw [j24]
 apply j0 _ (by dsimp [v]; positivity)
 rw [j31 (s:=S),j3]
 exact j6 fun j hj => centered_subset_second_moment S d (fun i => F i j) (hc j hj)

theorem restricted_block_second_moment {V:Type*} [DecidableEq V] (S:Finset V) (d:ℕ)
    (hd:2*d≤S.card) (F:V→ V→ℝ) (hr :∀ i∈S, ∑ j∈S,F i j=0)
    (hF :∀ i∈S,∀ j∈S,|F i j|≤1) :
    (∑ U∈S.powersetCard d,(∑ i∈U, ∑ j∈U,F i j)^2)≤
      (S.powersetCard d).card*(4*(d:ℝ)^3):=by
 classical
 cases d with
 | zero => simp
 | succ d =>
   let Q:=S.powersetCard d
   let P:=S.powersetCard (d+1)
   let w i (U:Finset V):= ∑ j∈U,F i j
   have hS:0< (S.card:ℝ):=by exact_mod_cast (show 0< S.card by omega)
   have hrow i (hi:i∈S):(∑ A∈Q,(w i A)^2)≤Q.card*d:=by
     have h:=centered_subset_second_moment S d (F i) (hr i hi)
     have he:(∑ j∈S,(F i j)^2)≤S.card:=by
       apply (j6 (fun j hj => (show (F i j)^2≤1 by simpa only [sq_abs,one_pow] using j14 (j16 _) (hF i hi j hj) 2))).trans_eq
       simp
     exact h.trans ((j0 he (by positivity)).trans_eq (by dsimp [Q]; field_simp))
   have hsum i (hi:i∈S) :
       (∑ U∈P.filter (i∈ ·),(w i U)^2)≤Q.card*(2*(d+1):ℝ):=by
     let Q₀:=Q.filter (i ∉ ·)
     have hmap:(∑ U∈P.filter (i∈ ·),(w i U)^2)= ∑ A∈Q₀,(F i i+w i A)^2:=by
       refine sum_bij' (fun U _ => U.erase i) (fun A _ => insert i A) ?_ ?_ ?_ ?_ ?_
       · intro U hU
         obtain ⟨hp,hiU⟩:=j2.mp hU
         obtain ⟨hs,hn⟩:=j5.mp hp
         change U.erase i∈(S.powersetCard d).filter (i ∉ ·)
         exact j2.mpr ⟨j5.mpr ⟨(Finset.erase_subset _ _).trans hs,by
           rw [Finset.card_erase_of_mem hiU,hn]; omega⟩,Finset.notMem_erase _ _⟩
       · intro A hA
         obtain ⟨hq,hia⟩:=j2.mp hA
         obtain ⟨hs,hn⟩:=j5.mp hq
         exact j2.mpr ⟨j5.mpr ⟨Finset.insert_subset hi hs,by
           rw [card_insert_of_notMem hia,hn]⟩,Finset.mem_insert_self _ _⟩
       · intro U hU; exact Finset.insert_erase (j2.mp hU).2
       · intro A hA; exact Finset.erase_insert (j2.mp hA).2
       · intro U hU
         have he:=Finset.add_sum_erase U (F i) (j2.mp hU).2
         dsimp only [w]; rw [he]
     rw [hmap]
     apply (sum_le_sum_of_subset_of_nonneg (j18 _ _) (fun A _ _ => j8 (F i i+w i A))).trans
     have hdiag:(F i i)^2≤1:=by simpa only [sq_abs,one_pow] using j14 (j16 _) (hF i hi i hi) 2
     apply (j6 (fun A (_:A∈Q) => show (F i i+w i A)^2≤2+2*(w i A)^2 by
       nlinarith only [j8 (F i i-w i A),hdiag])).trans
     rw [j11,j23,j17,← j3]
     nlinarith only [hrow i hi]
   have hchoose:(S.card:ℝ)*Q.card≤2*(d+1:ℝ)*P.card:=by
     have h:=Nat.choose_succ_right_eq S.card d
     have hn:S.card≤2*(S.card-d):=by omega
     have hh:=Nat.mul_le_mul_right (S.card.choose d) hn
     dsimp [Q,P]; simp only [j30]
     exact_mod_cast (by nlinarith only [h,hh] :
       S.card*S.card.choose d≤2*(d+1)*S.card.choose (d+1))
   have hc U (hU:U∈P):(∑ i∈U,w i U)^2≤(d+1:ℝ)*∑ i∈U,(w i U)^2:=by
     have hh:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun i => w i U)
     simpa only [(j5.mp hU).2,Nat.cast_add_one] using hh
   apply (j6 hc).trans
   rw [← j3]
   have he U (hU:U∈P):(∑ i∈U,(w i U)^2)= ∑ i∈S,if i∈U then (w i U)^2 else 0:=by
     rw [← sum_filter]; congr 1
     ext i; simp only [j2]
     exact ⟨fun h => ⟨(j5.mp hU).1 h,h⟩,And.right⟩
   rw [j7 rfl he,j31]
   simp_rw [← sum_filter]
   have hbound:=j6 hsum
   simp only [j23,j17] at hbound
   apply (j0 hbound (by positivity:0≤(d+1:ℝ))).trans
   change _≤P.card*(4*((d+1:ℕ):ℝ)^3)
   push_cast
   nlinarith only [j1 hchoose (j8 ((d:ℝ)+1))]
private theorem subset_second_moment_bound {V:Type*} [DecidableEq V] (S:Finset V) (a:ℕ)
    (ha:a≤S.card) (b:V→ℝ) :
    (∑ A∈S.powersetCard a,(∑ i∈A,b i)^2)≤
      (S.powersetCard a).card*(2*∑ i∈S,(b i)^2)+(S.powersetCard a).card*(2*(∑ i∈S,b i)^2):=by
 classical
 by_cases he:S.card=0
 · have hz:a=0:=by omega
   simp [card_eq_zero.mp he,hz]
 have hS:0< (S.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero he
 let c:=(∑ i∈S,b i)/S.card
 have heq:S.card*c=∑ i∈S,b i:=mul_div_cancel₀ _ hS.ne'
 have hsum:(∑ i∈S,(b i-c))=0:=by rw [j28]; simp [heq]
 let P:=S.powersetCard a
 have hvar:=centered_subset_second_moment S a (fun i => b i-c) hsum
 have hvariance:(∑ i∈S,(b i-c)^2)≤ ∑ i∈S,(b i)^2:=by
   simp_rw [sub_sq,j11,j28,j23,j17,
     ← j20,← j3,← heq]
   nlinarith only [j12 hS.le (j8 c)]
 have hratio:(a:ℝ)/S.card≤1:=(div_le_one hS).mpr (by exact_mod_cast ha)
 have hh:(∑ A∈P,(∑ i∈A,(b i-c))^2)≤P.card*∑ i∈S,(b i)^2:=
   hvar.trans (j25 (mul_le_of_le_one_right (j4 _) hratio) hvariance
     (j52 fun _ _ => j8 _) (j4 _))
 have heA A (hA:A∈P):(∑ i∈A,b i)=(∑ i∈A,(b i-c))+a*c:=by
   simp [j28,(j5.mp hA).2]
 have hpoint A (hA:A∈P):(∑ i∈A,b i)^2≤2*(∑ i∈A,(b i-c))^2+2*(a*c)^2:=by
   rw [heA A hA]; nlinarith only [j8 ((∑ i∈A,(b i-c))-a*c)]
 apply (j6 hpoint).trans
 rw [j11,← j3,j23,j17]
 have h₁:(a*c)^2≤(∑ i∈S,b i)^2:=by
   rw [← heq,j50,j50]
   exact j1 (j14 (j4 _) (by exact_mod_cast ha) 2) (j8 _)
 change _≤(P.card:ℝ)*(2*_)+(P.card:ℝ)*(2*_)
 nlinarith only [hh,j0 h₁ (j4 (α:=ℝ) P.card)]

theorem mixed_block_second_moment {V:Type*} [DecidableEq V] (S:Finset V) (d a:ℕ)
    (hd:2*d≤S.card) (ha:a≤S.card-d) (F:V→ V→ℝ)
    (hr :∀ i∈S, ∑ j∈S,F i j=0) (hc :∀ j∈S, ∑ i∈S,F i j=0)
    (hf :∀ i∈S,∀ j∈S,|F i j|≤1) :
    (∑ D∈S.powersetCard d, ∑ A∈(S \ D).powersetCard a,(∑ j∈A, ∑ i∈D,F i j)^2)≤
      ((S.card-d).choose a:ℝ)*(S.powersetCard d).card*(2*(S.card:ℝ)*d+8*(d:ℝ)^3):=by
 classical
 let P:=S.powersetCard d
 let n:ℝ:=(S.card-d).choose a
 let w (D:Finset V) j:= ∑ i∈D,F i j
 have hpoint D (hD:D∈P):(∑ A∈(S \ D).powersetCard a,(∑ j∈A,w D j)^2)≤
     n*(2*∑ j∈S,(w D j)^2)+n*(2*(∑ i∈D,∑ j∈D,F i j)^2):=by
   obtain ⟨hsub,hcard⟩:=j5.mp hD
   have hsd:(S \ D).card=S.card-d:=by rw [card_sdiff_of_subset hsub,hcard]
   have h:=subset_second_moment_bound (S \ D) a (hsd ▸ ha) (w D)
   rw [j30,hsd] at h
   have hsum : ∑ j∈S \ D,w D j= -(∑ i∈D,∑ j∈D,F i j):=by
     have h₁:=sum_sdiff hsub (f:=w D)
     have h₂ : ∑ j∈S,w D j=0:=by dsimp [w]; rw [j31]; exact sum_eq_zero fun i hi => hr i (hsub hi)
     rw [h₂] at h₁
     rw [j31 (s:=D) (t:=D)]; dsimp [w] at h₁
     linarith
   rw [hsum,neg_sq] at h
   apply h.trans
   apply add_le_add_left
   apply j0 _ (by positivity)
   exact j0 (sum_le_sum_of_subset_of_nonneg j26 (fun _ _ _ => j8 _)) (by norm_num)
 have hh j (hj:j∈S):(∑ D∈P,(w D j)^2)≤P.card*d:=by
   by_cases he:S.card=0
   · exact (Finset.notMem_empty _ (card_eq_zero.mp he ▸ hj)).elim
   have hp:=centered_subset_second_moment S d (fun i => F i j) (hc j hj)
   have hsum : ∑ i∈S,(F i j)^2≤S.card:=
     (j6 fun i hi => (show (F i j)^2≤1 by simpa only [sq_abs,one_pow] using j14 (j16 _) (hf i hi j hj) 2)).trans_eq (by simp)
   have hs:(S.card:ℝ) ≠ 0:=by exact_mod_cast he
   exact hp.trans ((j0 hsum (by positivity)).trans_eq (by dsimp [P]; field_simp))
 have h₁:(∑ D∈P,∑ j∈S,(w D j)^2)≤S.card*(P.card*(d:ℝ)):=by
   rw [j31]; simpa only [j23,j17] using j6 hh
 have h₂:=restricted_block_second_moment S d hd F hr hf
 apply (j6 hpoint).trans
 simp only [j11,← j3]
 change n*(2*_)+n*(2*_)≤n*P.card*_
 have hn:0≤n:=by dsimp [n]; positivity
 nlinarith only [j0 h₁ hn,j0 h₂ hn]
theorem one_bucket_quadratic_flip {V:Type*} [DecidableEq V] (S:Finset V) (d a:ℕ)
    (hd:2*d≤S.card) (ha:a≤S.card-d) (F:V→ V→ℝ) (hs :∀ i j,F i j=F j i)
    (hr :∀ i∈S, ∑ j∈S,F i j=0) (hf :∀ i∈S,∀ j∈S,|F i j|≤1) :
    let Q (U:Finset V):= ∑ i∈U,∑ j∈U,F i j
    (∑ D∈S.powersetCard d, ∑ A∈(S \ D).powersetCard a,(Q (A ∪ D)-Q A)^2)≤
      ((S.card-d).choose a:ℝ)*(S.powersetCard d).card*(16*(S.card:ℝ)*d+72*(d:ℝ)^3):=by
 classical
 intro Q
 let n:ℝ:=(S.card-d).choose a
 let P:=S.powersetCard d
 let W (D A:Finset V):= ∑ j∈A,∑ i∈D,F i j
 have hpoint D (hD:D∈P) A (hA:A∈(S \ D).powersetCard a) :
     (Q (A ∪ D)-Q A)^2≤2*(Q D)^2+8*(W D A)^2:=by
   have hadd:Disjoint A D:=Finset.disjoint_left.mpr (fun _ hv => (j13.mp ((j5.mp hA).1 hv)).2)
   have he:Q (A ∪ D)-Q A=Q D+2*W D A:=by
     simp only [Q,W,sum_union hadd,j11]
     have h₁:(∑ i∈A,∑ j∈D,F i j)= ∑ i∈A,∑ j∈D,F j i:=by
       apply j7 rfl; intro i _; exact j7 rfl (fun j _ => hs i j)
     rw [h₁,j31 (s:=D) (t:=A)]; ring
   rw [he]; nlinarith only [j8 (Q D-2*W D A)]
 have hsum:=j6 (fun D hD => j6 (hpoint D hD))
 have hcard D (hD:D∈P):(((S \ D).powersetCard a).card:ℝ)=n:=by
   rw [j30,card_sdiff_of_subset (j5.mp hD).1,(j5.mp hD).2]
 have hrow D (hD:D∈P):(∑ A∈(S \ D).powersetCard a,(2*(Q D)^2+8*(W D A)^2)) =
     n*(2*(Q D)^2)+8*(∑ A∈(S \ D).powersetCard a,(W D A)^2):=by
   rw [j11,j23,j17,← j3,hcard D hD]
 rw [j7 rfl hrow,j11,← j3,← j3,← j3] at hsum
 have hc j (hj:j∈S) : ∑ i∈S,F i j=0:=by
   rw [j7 rfl (fun i (_:i∈S) => hs i j)]; exact hr j hj
 have hm:=mixed_block_second_moment S d a hd ha F hr hc hf
 have hq:=restricted_block_second_moment S d hd F hr hf
 change (∑ D∈P,∑ A∈(S \ D).powersetCard a,(W D A)^2)≤n*P.card*_ at hm
 change (∑ D∈P,(Q D)^2)≤P.card*(4*(d:ℝ)^3) at hq
 apply hsum.trans
 change _≤n*P.card*(16*(S.card:ℝ)*d+72*(d:ℝ)^3)
 nlinarith only [hm,j0 hq (show 0≤n by dsimp [n]; positivity)]
end KSSS
namespace KSSS
open SimpleGraph
theorem condition_garbage {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V) (w:V→ℕ)
    (z:ℕ) (R:Finset V) {H N K M:ℝ} (hw :∀ i,(w i:ℝ)≤H*Fintype.card V)
    (hN:0< N) (hR:(R.card:ℝ)≤N) (hK:0≤K) (hM:0< M)
    (htail:2*Fintype.card V*Real.exp (-K^2/(2*N))≤1/2)
    (hvar:R.card*((H+2)*Fintype.card V)^2≤M^2) :
    ∃ U ⊆ R,|k105 G w z Rᶜ U-fairCenter G w z|≤M∧
      ∀ v,|(degreeInto G U v:ℝ)-(degreeInto G R v:ℝ)/2|≤K/2:=by
 classical
 let F:=k105 G w z Rᶜ
 let μ:=fairCenter G w z
 let T:=R.powerset
 let L:=(H+2)*Fintype.card V
 have hμ:cubeMean R F=μ:=by simpa only [compl_compl] using k109 G w z Rᶜ
 have hv:=k95 R F L (fun A _ i _ hi => k110 G w z Rᶜ hw A hi)
 rw [hμ] at hv
 let a (i j:V):ℝ:=if G.Adj i j then 1 else 0
 let Z i (U:Finset V):= ∑ j∈R,a i j*(if j∈U then 1 else -1)
 let B:=T.filter (fun U => ∃ i∈(Finset.univ:Finset V),K≤|Z i U|)
 have hb:(B.card:ℝ)/2^R.card≤1/2:=by
   apply (k248 Finset.univ R a hN hK (fun i _ => ?_)).trans
   · simpa only [j47] using htail
   · apply LE.le.trans _ hR
     apply (j6 fun j (_:j∈R) => show (a i j)^2≤1 by dsimp [a]; split <;> norm_num).trans_eq
     simp
 have hP:0< (2:ℝ)^R.card:=by positivity
 have hTc:(T.card:ℝ)=2^R.card:=by simp [T]
 have hBc:B.card≤T.card:=j40 (j18 _ _)
 have hdiff:2^R.card/2≤((T \ B).card:ℝ):=by
   rw [card_sdiff_of_subset (j18 _ _),Nat.cast_sub hBc,hTc]
   linarith only [(j15 hP).mp hb]
 have he (U:Finset V) (hu:U ⊆ R) (v:V):Z v U=2*(degreeInto G U v:ℝ)-(degreeInto G R v:ℝ):=by
   have hh j:a v j*(if j∈U then (1:ℝ) else -1)=2*(if j∈U then a v j else 0)-a v j:=by
     by_cases hj:j∈U <;> simp [hj]; ring
   simp only [Z,hh,j28,← j3,← sum_filter]
   have hfilter:R.filter (·∈U)=U:=by ext j; simp only [j2]; exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
   rw [hfilter]
   have ha S : ∑ j∈S,a v j=(degreeInto G S v:ℝ):=by
     simp [a,k16,Finset.sum_boole]
   rw [ha,ha]
 by_contra! h
 have hbad U (hU:U∈T \ B):M< |F U-μ|:=by
   obtain ⟨hu,hnb⟩:=j13.mp hU
   have hsub:=j9.mp hu
   by_contra! hh
   obtain ⟨v,hv⟩:=h U hsub hh
   have hZ:K≤|Z v U|:=by
     rw [he U hsub v,show 2*(degreeInto G U v:ℝ)-(degreeInto G R v:ℝ)=2*((degreeInto G U v:ℝ)-(degreeInto G R v:ℝ)/2) by ring,j57]
     norm_num; linarith
   exact hnb (j2.mpr ⟨hu,v,j22 _,hZ⟩)
 have hl:((T \ B).card:ℝ)*M^2≤ ∑ U∈T,(F U-μ)^2:=by
   rw [← j17,← j23]
   exact (j6 (fun U hU => (j14 hM.le (hbad U hU).le 2).trans_eq (sq_abs _))).trans
     (sum_le_sum_of_subset_of_nonneg j26 (fun _ _ _ => j8 _))
 have hq:=(j15 hP).mp hv
 change (∑ U∈T,(F U-μ)^2)≤R.card*L^2/4*2^R.card at hq
 change R.card*L^2≤M^2 at hvar
 nlinarith only [j1 hdiff (j8 M),hl,hq,
   j1 hvar hP.le,j68 (sq_pos_of_pos hM) hP]
end KSSS
namespace KSSS
open Filter SimpleGraph
theorem structured_garbage_conditioning {γ:ℝ} (hγ:0< γ) (H:ℝ) :
    ∀ᶠ n:ℕ in atTop,∀ (G:SimpleGraph (Fin n)) (w:Fin n→ℕ) (z:ℕ) (R:Finset (Fin n)),
    (∀ i,(w i:ℝ)≤H*n)→(R.card:ℝ)≤(n:ℝ)^(1-γ)→
    ∃ U ⊆ R,|k105 G w z Rᶜ U-fairCenter G w z|≤(n:ℝ)^(3/2:ℝ)∧
      ∀ v,|(degreeInto G U v:ℝ)-(degreeInto G R v:ℝ)/2|≤Real.sqrt n/2:=by
 have ht:=k243 hγ (by norm_num:0< (1/2:ℝ)) (by norm_num:0< (2:ℝ))
 have hv:=k140 (a:=1-γ) (b:=1) (by linarith) ((H+2)^2)
 filter_upwards [ht,hv,eventually_ge_atTop 4] with n he hL hn
 intro G w z R hw hR
 have hn₄:4≤(n:ℝ):=by exact_mod_cast hn
 have hn₀:0< (n:ℝ):=by linarith
 apply condition_garbage G w z R (H:=H) (fun i => by simpa using hw i) (j21 hn₀ _) hR
   (j48 _) (j21 hn₀ _)
 · rw [j44,j70 hn₀.le]
   have hh : -(n:ℝ)/(2*(n:ℝ)^(1-γ))= -(1/2:ℝ)*(n:ℝ)^γ:=by
     apply (div_eq_iff (by positivity)).mpr
     rw [show -(1/2:ℝ)*(n:ℝ)^γ*(2*(n:ℝ)^(1-γ))= -((n:ℝ)^γ*(n:ℝ)^(1-γ)) by ring,
       ← j34 hn₀]; ring_nf; simp
   rw [hh]
   apply (j0 he (by positivity)).trans
   rw [rpow_neg hn₀.le,Real.rpow_two]
   field_simp
   nlinarith only [hn₄]
 · rw [j44,rpow_sq' hn₀.le,show 2*(3/2:ℝ)=(3:ℕ) by norm_num,j35]
   rw [rpow_one] at hL
   have hh:=(j0 hR (j8 (H+2))).trans hL
   nlinarith only [j1 hh (j8 (n:ℝ))]
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
theorem structured_support_from_slice_decay {ν:ℝ} (hν:0< ν) :
    ∃ B:ℕ,∀ A:ℝ,1≤A→∃ δ:ℝ,0< δ∧
    ∀ {Ω ι:Type*} [Fintype ι] [DecidableEq ι] (S:Finset Ω) (p X:Ω→ℝ) (a b:ι→ℝ)
      (m x σ s h T low high:ℝ),
      let Z (y:ι→ℝ):=m+∑ i,(a i*y i+b i*((y i)^2-1))
      let μ:=(Measure.pi (fun _:ι => gaussianReal 0 1)).map (fun y => x-Z y)
      let φ t:=charFun μ (2*Real.pi*t)
      let ψ (t:ℝ):= ∑ o∈S,(p o:ℂ)*phase (-2*Real.pi*t*(X o-x))
      (∀ o∈S,0≤p o)→1≤σ→σ^2= ∑ i,((a i)^2+2*(b i)^2)→(s=1∨s= -1)→
      (∃ j,∀ i,|b i|≤ s*b j)→0≤ s*(x-m)→ s*(x-m)≤A*σ→
      0< h→ Real.pi/h^2≤δ/σ→(∀ I:Finset ι,I.card≤8→2*h^2≤ ∑ i∈Iᶜ,(b i)^2)→
      0< T→ T≤ν→(∀ t,|t|≤T→ ‖ψ t-φ t‖≤low)→
      (∀ t,T≤|t|→|t|≤ν→ ‖ψ t‖≤high)→
      2*T*low+2*ν*high-2*T*high+Real.pi/h^2/T≤δ/σ→∃ o∈S,|X o-x|< B:=by
 obtain ⟨B,h⟩:=structured_gaussian_support hν
 refine ⟨B,?_⟩
 intro A hA
 obtain ⟨δ,hδ,hh⟩:=h A hA
 refine ⟨δ,hδ,?_⟩
 intro Ω ι _ _ S p X a b m x σ s k T low high Z μ φ ψ hp hσ hv hs hj hu hu' hk hk' htail hT hνT hl hhi hsum
 have hφ (t:ℝ) : ‖φ t‖≤((1+(k*t)^2)^2)⁻¹:=by
   have hd:=translated_gaussian_quadratic_decay a b m x (r:=8) (by decide) (by positivity:0≤2*k^2) htail (2*Real.pi*t)
   change ‖φ t‖≤_
   apply hd.trans
   change (1+4*(2*Real.pi*t)^2*(2*k^2)/8)^(-(8:ℝ)/4)≤_
   rw [show -(8:ℝ)/4= -((2:ℕ):ℝ) by norm_num,rpow_neg (by positivity),j35]
   apply inv_anti₀ (by positivity)
   apply j14 (by positivity)
   have hpi:1≤(2*Real.pi)^2:=by nlinarith [pi_gt_three,j8 (Real.pi-3)]
   nlinarith only [j1 hpi (j8 (k*t))]
 apply hh S p X a b m x σ s k hp hσ hv hs hj hu hu' hk hk' hφ
 have hc:Continuous φ:=by dsimp [φ]; fun_prop
 have hf:Continuous (fun t => ‖ψ t-φ t‖):=by dsimp [ψ,phase,φ]; fun_prop
 let g (t:ℝ):=|t| *‖φ t‖/T
 have hg:Continuous g:=by dsimp [g]; fun_prop
 have hi:=first_moment_of_quartic_decay hc hk hφ
 have hI:(∫ t in Set.Icc (-ν) ν,g t)≤Real.pi/k^2/T:=by
   rw [show g=fun t => (|t| *‖φ t‖)/T by rfl,integral_div]
   exact div_le_div_of_nonneg_right ((setIntegral_le_integral hi.2.1
     (ae_of_all _ fun t => j12 (j16 t) (j38 _))).trans hi.2.2) hT.le
 have he:=k257 (fun t => ‖ψ t-φ t‖-g t) (hf.sub hg) hT.le hνT
   (fun t ht => (sub_le_self _ (by dsimp [g]; positivity)).trans (hl t ht))
   (fun t ht hνt => by
     have h : ‖φ t‖≤g t:=(j42 hT).mpr (by
       simpa only [j60] using j1 ht (j38 (φ t)))
     linarith only [norm_sub_le (ψ t) (φ t),hhi t ht hνt,h])
 rw [integral_sub (hf.integrableOn_Icc) (hg.integrableOn_Icc)] at he
 change (∫ t in Set.Icc (-ν) ν, ‖ψ t-φ t‖)≤_
 linarith only [he,hI,hsum]
end KSSS
namespace KSSS
theorem quota_choice_at_scale {m k:ℕ} (b:Fin m→ℝ) (A:Fin m→ Fin m→ℝ)
    (E x s u c H L:ℝ) (hs:s=1∨s= -1) (hu:1≤u) (hc:0< c)
    (hL:1≤L) (hH:0≤H) (hsize:(m:ℝ)*k≤u^2)
    (hδ:1≤L*k/u) (hδ' :L*k/u≤(k:ℝ)/2-1)
    (hb :∀ i,0≤b i∧b i≤H*u^2) (hA :∀ i j,|A i j|≤1/2)
    (hmass:c*u^4≤(k:ℝ)*∑ i,b i) (hx :|x-E|≤(L*c/2)*u^3)
    (hroom:H+2*L^2≤(L*c/2)*u) :
    let d (q:Fin m→ℕ) i:=(q i:ℝ)-(k:ℝ)/2
    let G (q:Fin m→ℕ):=E+∑ i,(b i*d q i+∑ j,A i j*d q i*d q j)
    ∃ q:Fin m→ℕ,(∀ i,q i≤k∧|d q i|≤2*L*k/u)∧
      0≤ s*(x-G q)∧s*(x-G q)≤2*(H+2*L^2)*u^2:=by
 classical
 intro d G
 have hu' :0< u:=by linarith
 have hL' :0< L:=by linarith
 let δ:=L*k/u
 let R:=((m:ℝ)*(δ+1))^2/2
 have hk:0< (k:ℝ):=by
   by_contra! h; have:=le_antisymm h (j4 k); norm_num [this] at hδ
 have hsumb:0< ∑ i,b i:=by
   by_contra! h
   exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hk.le h))
     ((j68 hc (pow_pos hu' 4)).trans_le hmass)
 have hwidth:δ+1≤2*L*k/u:=by rw [show 2*L*k/u=2*δ by dsimp [δ]; ring]; change 1≤δ at hδ; linarith
 have hR:R≤2*L^2*u^2:=by
   have h:(m:ℝ)*(δ+1)≤2*L*u:=by
     apply (j0 hwidth (j4 m)).trans
     rw [← mul_div_assoc]
     apply (j15 hu').mpr
     nlinarith only [j0 hsize (show 0≤2*L by positivity)]
   have hn:0≤(m:ℝ)*(δ+1):=by dsimp [δ]; positivity
   dsimp only [R]; nlinarith only [j14 hn h 2]
 have hsp:L*c*u^3≤δ*∑ i,b i:=by
   dsimp only [δ]; rw [div_mul_eq_mul_div,(j42 hu')]
   nlinarith only [j0 hmass hL'.le]
 have hR₀:0≤R:=by dsimp only [R]; positivity
 have habs :|s|=1:=by rcases hs with rfl | rfl <;> norm_num
 have hbudget :|x-E-s*(0+H*u^2+R)|≤δ*∑ i,b i:=by
   apply (abs_sub _ _).trans
   rw [j57,habs,j56,j19 (by positivity:0≤0+H*u^2+R)]
   apply j41 _ hsp
   nlinarith only [hx,hR,j1 hroom (j8 u)]
 obtain ⟨q,hq,h₁,h₂⟩:=signed_quadratic_quota k b A E x s 0 (H*u^2) δ hs (by positivity)
   hb hsumb hA hδ' hbudget
 change s*(x-G q)≤0+2*(H*u^2+R) at h₂
 exact ⟨q,fun i => ⟨(hq i).1,((hq i).2).trans hwidth⟩,h₁,by linarith only [h₂,hR]⟩
end KSSS
namespace KSSS
open ProbabilityTheory MeasureTheory Matrix WithLp
open scoped InnerProductSpace
theorem gaussian_quadratic_eigen_law {ι:Type*} [Fintype ι] [DecidableEq ι]
    (F:Matrix ι ι ℝ) (hF:F.IsHermitian) (w:ι→ℝ) (c:ℝ) :
    let b:=hF.eigenvalues
    let a i:= ⟪toLp 2 w,hF.eigenvectorBasis i⟫_ℝ
    let P:=Measure.pi (fun _:ι => gaussianReal 0 1)
    P.map (fun x => c+(w ⬝ᵥ x)+(x ⬝ᵥ F *ᵥ x)) =
      P.map (fun y => (c+F.trace)+∑ i,(a i*y i+b i*((y i)^2-1))):=by
 classical
 intro b a P
 let B:=hF.eigenvectorBasis
 let T (x:ι→ℝ):= ∑ i,x i • B i
 let f (x:EuclideanSpace ℝ ι):=c+⟪toLp 2 w,x⟫_ℝ+⟪x,F.toEuclideanLin x⟫_ℝ
 have hf:Measurable f:=by dsimp [f]; fun_prop
 have he i:F.toEuclideanLin (B i)=b i • B i:=j36 (toLp 2) (hF.mulVec_eigenvectorBasis i)
 have hq x:f (T x)=c+∑ i,(a i*x i+b i*(x i)^2):=by
   dsimp only [f,T]
   simp only [map_sum,map_smul,he,inner_sum,inner_smul_right,B.orthonormal.inner_left_fintype,
     starRingEnd_apply,star_trivial,j11]
   rw [add_assoc]
   congr 2 <;> apply j7 rfl <;> intro i _ <;> dsimp only [a,b,B] <;> ring
 have heq:(fun x => c+(w ⬝ᵥ x)+(x ⬝ᵥ F *ᵥ x))=f ∘ toLp 2:=by
   funext x
   change _=c+⟪toLp 2 w,toLp 2 x⟫_ℝ+⟪toLp 2 x,toLp 2 (F *ᵥ x)⟫_ℝ
   simp only [EuclideanSpace.inner_toLp_toLp,star_trivial]
   rw [dotProduct_comm x w,dotProduct_comm (F *ᵥ x) x]
 rw [heq,← Measure.map_map hf (by fun_prop),show P.map (toLp 2)=stdGaussian (EuclideanSpace ℝ ι) from map_pi_eq_stdGaussian,
   stdGaussian_eq_map_pi_orthonormalBasis B,Measure.map_map hf (by fun_prop)]
 apply j36 (Measure.map · P)
 funext y
 change f (T y)=_
 rw [hq,hF.trace_eq_sum_eigenvalues]
 simp only [RCLike.ofReal_real_eq_id,id_eq]
 simp only [mul_sub,j43,← add_sub_assoc,j28,b]
 ring
end KSSS
namespace KSSS
open ProbabilityTheory MeasureTheory
theorem affine_quadratic_coordinate {n:ℕ} (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hd :∀ i,M i i=0) (w:Fin (n+1)→ℝ) (c:ℝ) :
    let F (x:Fin (n+1)→ℝ):=c+∑ i,(w i+∑ j,M i j*x j)*x i
    ∀ (i:Fin (n+1)) (z:ℝ) (y:Fin n→ℝ),
    F (i.insertNth (α:=fun _ => ℝ) z y)=F (i.insertNth (α:=fun _ => ℝ) 0 y)+
      (w i+∑ j,(M i (i.succAbove j)+M (i.succAbove j) i)*y j)*z:=by
 classical
 intro F i z y
 let v:=i.succAbove
 let f (u:ℝ) (a:Fin (n+1)):=(w a+∑ j,M a j*(i.insertNth (α:=fun _ => ℝ) u y) j)*(i.insertNth (α:=fun _ => ℝ) u y) a
 have he a u:(∑ j,M a j*(i.insertNth (α:=fun _ => ℝ) u y) j)=M a i*u+∑ j,M a (v j)*y j:=by
   rw [Fin.sum_univ_succAbove _ i]
   simp [v]
 have h z' :F (i.insertNth (α:=fun _ => ℝ) z' y)=c+f z' i+∑ j,f z' (v j):=by
   change c+∑ j,f z' j=_
   rw [Fin.sum_univ_succAbove _ i,add_assoc]
 rw [h,h]
 simp only [f,he,hd,zero_mul,zero_add,j73,add_zero,v,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
 simp only [j20,add_mul,j11]
 ring_nf
theorem gaussian_transfer_for_matrix {n:ℕ}
    (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hd :∀ i,M i i=0)
    (w:Fin (n+1)→ℝ) (c t:ℝ) :
    let F (x:Fin (n+1)→ℝ):=c+∑ i,(w i+∑ j,M i j*x j)*x i
    ‖(∫ y,phase (t*F y) ∂Measure.pi (fun _ => fairSignLaw))-
      (∫ y,phase (t*F y) ∂Measure.pi (fun _ => gaussianReal 0 1))‖≤
      16*t^4*∑ i,((w i)^4+15*(∑ j,(M i (i.succAbove j)+M (i.succAbove j) i)^2)^2):=by
 intro F
 apply multilinear_quadratic_gaussian_transfer F (fun i y => F (i.insertNth 0 y)) w
   (fun i j => M i (i.succAbove j)+M (i.succAbove j) i) _ (affine_quadratic_coordinate M hd w c) t
 intro i
 dsimp only [F]
 fun_prop
end KSSS
namespace KSSS
theorem coupled_phase_blocks {Ω ι:Type*} [Fintype ι] (S:Finset Ω) (p X Y:Ω→ℝ)
    (D:ι→Ω→ℝ) (v:ι→ℝ) (t:ℝ)
    (hp :∀ o∈S,0≤p o) (hm : ∑ o∈S,p o=1)
    (he :∀ o∈S,X o-Y o=∑ i,D i o) (hv :∀ i, ∑ o∈S,p o*(D i o)^2≤v i) :
    ‖(∑ o∈S,(p o:ℂ)*phase (t*X o))-(∑ o∈S,(p o:ℂ)*phase (t*Y o))‖≤
      2*|t| *Real.sqrt ((Fintype.card ι:ℝ)*∑ i,v i):=by
 classical
 let f o:=X o-Y o
 have hvar : ∑ o∈S,p o*(f o)^2≤(Fintype.card ι:ℝ)*∑ i,v i:=by
   calc
     _≤ ∑ o∈S,p o*((Fintype.card ι:ℝ)*∑ i,(D i o)^2):=j6 fun o ho =>
       j0 (by simpa only [f,he o ho,j47] using (sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=fun i => D i o))) (hp o ho)
     _=(Fintype.card ι:ℝ)*∑ i, ∑ o∈S,p o*(D i o)^2:=by
       rw [j31]; simp only [j3]; exact j7 rfl fun _ _ => j7 rfl fun _ _ => by ring
     _≤_:=j0 (j6 fun i _ => hv i) (j4 _)
 have hcs:=Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (r:=fun o => p o*|f o|) hp
   (g:=fun o => p o*(f o)^2) (fun o ho => j12 (hp o ho) (j8 _))
   (fun o _ => by rw [j50,sq_abs]; ring_nf; rfl)
 rw [hm,j56] at hcs
 have h:=Real.le_sqrt_of_sq_le (hcs.trans hvar)
 rw [← j28]
 apply (norm_sum_le _ _).trans
 calc
   _≤ ∑ o∈S,(2*|t|)*(p o*|f o|):=j6 fun o ho => by
     rw [← mul_sub,norm_mul,norm_real,norm_eq_abs,j19 (hp o ho)]
     apply (j0 (k153 _ _) (hp o ho)).trans_eq
     rw [← mul_sub,j57]; dsimp only [f]; ring
   _≤_:=by rw [← j3]; exact j0 h (by positivity)
end KSSS
namespace KSSS
open Matrix SimpleGraph
theorem blockAverage_mulVec {m k:ℕ} (x:Fin m × Fin k→ℝ) (p:Fin m × Fin k) :
    (blockAverage m k *ᵥ x) p=(∑ j,x (p.1,j))/(k:ℝ):=by
  simp only [Matrix.mulVec,dotProduct,j58,blockAverage,ite_mul,zero_mul]
  rw [j31]
  simp [j39,j3]
theorem projected_vector_bounds {m k:ℕ} (hk:0< k) (x:Fin m × Fin k→ℝ)
    (u:Fin m→ℝ) (L:ℝ) (hx :∀ i j,|x (i,j)-u i|≤L) :
    let P:=1-blockAverage m k
    (∀ i, ∑ j,(P *ᵥ x) (i,j)=0)∧∀ p,|(P *ᵥ x) p|≤2*L:=by
 classical
 intro P
 have hk' :0< (k:ℝ):=by exact_mod_cast hk
 have he p:(P *ᵥ x) p=x p-(∑ j,x (p.1,j))/(k:ℝ):=by
   simp only [P,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.sub_apply,blockAverage_mulVec]
 refine ⟨fun i => ?_,fun p => ?_⟩
 · simp only [he,j28,j23,j47,j44,j17]
   field_simp; ring
 · have h :|(∑ j,(x (p.1,j)-u p.1))/(k:ℝ)|≤L:=by
     rw [abs_div,j32 hk']
     apply (j15 hk').mpr
     apply (abs_sum_le_sum_abs _ _).trans
     simpa [j60] using j6 (s:=Finset.univ) (fun j _ => hx p.1 j)
   rw [j28,j23,j47,j44,j17,
     sub_div,mul_div_cancel_left₀ _ hk'.ne'] at h
   rw [he,show x p-(∑ j,x (p.1,j))/(k:ℝ)=(x p-u p.1)-((∑ j,x (p.1,j))/(k:ℝ)-u p.1) by ring]
   exact (abs_sub _ _).trans (by linarith only [h,hx p.1 p.2])
theorem graph_quadratic_form {V:Type*} [Fintype V] [DecidableEq V] (G:SimpleGraph V)
    [DecidableRel G.Adj] (w:V→ℕ) (z:ℕ) (U:Finset V) :
    let M:Matrix V V ℝ:=fun i j => if G.Adj i j then 1 else 0
    let x (i:V):ℝ:=if i∈U then 1 else -1
    let y (i:V):ℝ:=w i+(degreeInto G Finset.univ i:ℝ)/2
    (k62 G w z U:ℝ)=fairCenter G w z+(y ⬝ᵥ x)/2+(x ⬝ᵥ M *ᵥ x)/8:=by
 classical
 intro M x y
 let u (i:V):ℝ:=if i∈U then 1 else 0
 let e (_:V):ℝ:=1
 let v (i:V):ℝ:=w i
 have hx:x=2 • u-e:=by funext i; by_cases h:i∈U <;> norm_num [u,e,x,h]
 have hU (f:V→ℝ):u ⬝ᵥ f=∑ i∈U,f i:=by
   simp only [u,dotProduct,ite_mul,j56,zero_mul,← sum_filter]; simp
 have hM i:(M *ᵥ u) i=(degreeInto G U i:ℝ):=by
   change (fun j => M i j) ⬝ᵥ u=_
   rw [dotProduct_comm,hU,k15]
   simp [M]
 have hE i:(M *ᵥ e) i=(degreeInto G Finset.univ i:ℝ):=by
   simp [Matrix.mulVec,dotProduct,M,e,k15]
 have hquad:u ⬝ᵥ M *ᵥ u=2*(edgesOn G U:ℝ):=by
   rw [hU]; simp_rw [hM]; exact_mod_cast (k17 G U).symm
 have hone:e ⬝ᵥ M *ᵥ e=2*(G.edgeSet.ncard:ℝ):=by
   simp only [e,dotProduct,j56,hE]
   simp_rw [k260]
   rw [← j53,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,j72,
     G.edgeFinset_card,← Nat.card_eq_fintype_card]
   rfl
 have hsym:M.IsSymm:=Matrix.IsSymm.ext (fun i j => by by_cases h:G.Adj i j <;> simp [M,h,G.adj_comm j i])
 have hcross:e ⬝ᵥ M *ᵥ u=u ⬝ᵥ M *ᵥ e:=by rw [dotProduct_mulVec,← mulVec_transpose,hsym.eq,dotProduct_comm]
 have hy:y=v+(1/2:ℝ) • (M *ᵥ e):=by funext i; simp [y,v,hE]; ring
 have hwu:v ⬝ᵥ u=∑ i∈U,(w i:ℝ):=(dotProduct_comm _ _).trans (hU v)
 have hwe:v ⬝ᵥ e=∑ i,(w i:ℝ):=by simp [v,e,dotProduct]
 rw [hx,hy]
 simp only [Matrix.mulVec_sub,Matrix.mulVec_smul,sub_dotProduct,dotProduct_sub,
   add_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,hcross,hquad,hone,hwu,hwe]
 rw [dotProduct_comm (M *ᵥ e) u,dotProduct_comm (M *ᵥ e) e,hone]
 dsimp only [fairCenter,k62]; push_cast; ring
end KSSS
namespace KSSS
open Matrix
theorem projected_block_properties {m k:ℕ} (hk:0< k)
    (M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (hM:M.IsSymm)
    (h₀ :∀ i j,0≤M i j) (h₁ :∀ i j,M i j≤1) :
    let P:=1-blockAverage m k
    let F:=P*M*P
    F.IsSymm∧(∀ p j, ∑ t,F p (j,t)=0)∧(∀ i q, ∑ t,F (i,t) q=0)∧
      ∀ p q,|F p q|≤2:=by
 classical
 intro P F
 let Q:=blockAverage m k
 have hk' :0< (k:ℝ):=by exact_mod_cast hk
 have hQ:Q.IsSymm:=by
   apply Matrix.IsSymm.ext
   intro i j
   simp [Q,blockAverage,eq_comm]
 have hP:P.IsSymm:=Matrix.isSymm_one.sub hQ
 have hs:F.IsSymm:=by
   change (P*M*P)ᵀ=P*M*P
   rw [Matrix.transpose_mul,Matrix.transpose_mul,hP.eq,hM.eq,Matrix.mul_assoc]
 have hav (f:Fin k→ℝ) (hf :∀ i,0≤f i∧f i≤1) :
     0≤(∑ i,f i)*(k:ℝ)⁻¹∧(∑ i,f i)*(k:ℝ)⁻¹≤1:=by
   rw [← div_eq_mul_inv]
   refine ⟨j65 (j52 fun i _ => (hf i).1) hk'.le,(div_le_one hk').mpr ?_⟩
   simpa using j6 (s:=Finset.univ) (fun i _ => (hf i).2)
 have hr p j : ∑ t,F p (j,t)=0:=by
   have he:F=P*M-(P*M)*Q:=by dsimp only [F]; change P*M*(1-Q)=_; rw [Matrix.mul_sub,Matrix.mul_one]
   simp only [he,Matrix.sub_apply,Q,mul_blockAverage,j28,j23,
     j47,j44,j17]
   field_simp; ring
 refine ⟨hs,hr,fun i q => ?_,fun p q => ?_⟩
 · simpa only [hs.apply] using hr q i
 · have he:F=M-M*Q-Q*M+Q*M*Q:=by dsimp only [F,P,Q]; noncomm_ring
   have hav' i j:0≤(Q*M) i j∧(Q*M) i j≤1:=by
     rw [show Q=blockAverage m k by rfl,blockAverage_mul,j60]
     exact hav _ fun _ => ⟨h₀ ..,h₁ ..⟩
   have h1:=hav (fun t => M p (q.1,t)) (fun _ => ⟨h₀ ..,h₁ ..⟩)
   have h2:=hav' p q
   have h3:=hav (fun t => (Q*M) p (q.1,t)) (fun _ => hav' ..)
   rw [he,Matrix.add_apply,Matrix.sub_apply,Matrix.sub_apply]
   change |M p q - (M*blockAverage m k) p q - (Q*M) p q+((Q*M)*blockAverage m k) p q|≤2
   rw [mul_blockAverage,mul_blockAverage,abs_le]
   constructor <;> linarith [h₀ p q,h₁ p q]
theorem quota_center_expansion {m k:ℕ} (M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)
    (y:Fin m × Fin k→ℝ) (d:Fin m→ℝ) (E:ℝ) :
    let Δ (p:Fin m × Fin k):=2*d p.1/(k:ℝ)
    let b i:=(∑ j,y (i,j))/(k:ℝ)
    let A i l:=(∑ j,∑ t,M (i,j) (l,t))/(2*(k:ℝ)^2)
    E+(y ⬝ᵥ Δ)/2+(Δ ⬝ᵥ M *ᵥ Δ)/8=E+∑ i,(b i*d i+∑ l,A i l*d i*d l):=by
 classical
 intro Δ b A
 have hl:(y ⬝ᵥ Δ)/2=∑ i,b i*d i:=by
   simp only [dotProduct,j58,Δ,b,j62,j20]
   exact j7 rfl fun i _ => j7 rfl fun j _ => by ring
 have hq:(Δ ⬝ᵥ M *ᵥ Δ)/8=∑ i,∑ l,A i l*d i*d l:=by
   simp only [Matrix.mulVec,dotProduct,j58,Δ,A,j62,j3,j20]
   apply j7 rfl
   intro i _
   rw [j31 (s:=(Finset.univ:Finset (Fin k))) (t:=(Finset.univ:Finset (Fin m)))]
   exact j7 rfl fun l _ => j7 rfl fun j _ =>
     j7 rfl fun t _ => by ring
 rw [hl,hq,j11,add_assoc]
end KSSS
namespace KSSS
theorem enumerate_buckets {V:Type*} [DecidableEq V] (B:Finset (Finset V)) (k:ℕ)
    (hk :∀ I∈B,I.card=k) (hd:(B:Set (Finset V)).PairwiseDisjoint id) :
    ∃ (I:Fin B.card ↪ Finset V) (v:Fin B.card × Fin k ↪ V),
      (∀ i,I i∈B)∧(∀ i,Set.range (fun j => v (i,j))=(I i:Set V))∧
      Set.range v=(B.biUnion id:Set V):=by
 classical
 let e:=B.equivFin.symm
 let I (i:Fin B.card):Finset V:=(e i).1
 have hi i:I i∈B:=(e i).2
 have hinj:Function.Injective I:=Subtype.val_injective.comp e.injective
 let f i:=((I i).equivFinOfCardEq (hk _ (hi i))).symm
 let v (p:Fin B.card × Fin k):V:=(f p.1 p.2).1
 have hv (p):v p∈I p.1:=(f p.1 p.2).2
 have hvinj:Function.Injective v:=by
   rintro ⟨i,j⟩ ⟨i',j'⟩ he
   have h:I i=I i':=by
     by_contra hn
     exact (Finset.disjoint_left.mp (hd (hi i) (hi i') hn)) (hv (i,j)) (he ▸ hv (i',j'))
   obtain rfl:=hinj h
   exact j36 (Prod.mk i) ((f i).injective (Subtype.ext he))
 refine ⟨⟨I,hinj⟩,⟨v,hvinj⟩,hi,?_,?_⟩
 · intro i
   ext x
   exact ⟨fun ⟨j,h⟩ => h ▸ hv (i,j),fun hx => ⟨(f i).symm ⟨x,hx⟩,
     j36 Subtype.val ((f i).apply_symm_apply ⟨x,hx⟩)⟩⟩
 · ext x
   change (∃ p,v p=x)↔x∈B.biUnion id
   rw [j74]
   constructor
   · rintro ⟨p,rfl⟩
     exact ⟨I p.1,hi _,hv p⟩
   · rintro ⟨s,hs,hx⟩
     obtain ⟨i,he⟩:=e.surjective ⟨s,hs⟩
     have hh:I i=s:=j36 Subtype.val he
     have hxi:x∈I i:=hh.symm ▸ hx
     exact ⟨(i,(f i).symm ⟨x,hxi⟩),j36 Subtype.val ((f i).apply_symm_apply ⟨x,hxi⟩)⟩
theorem cross_bucket_quadratic_flip {V W:Type*} [DecidableEq V] [DecidableEq W]
    (S:Finset V) (T:Finset W) (d a q:ℕ) (F:V→ W→ℝ)
    (hr :∀ i∈S, ∑ j∈T,F i j=0) (hc :∀ j∈T, ∑ i∈S,F i j=0)
    (hf :∀ i∈S,∀ j∈T,|F i j|≤1) :
    let Q (A:Finset V) (B:Finset W):= ∑ i∈A,∑ j∈B,F i j
    (∑ D∈S.powersetCard d,∑ A∈(S \ D).powersetCard a,∑ B∈T.powersetCard q,
      (Q (A ∪ D) B-Q A B)^2)≤
      ((S.card-d).choose a:ℝ)*(S.powersetCard d).card*(T.powersetCard q).card*d*q:=by
 classical
 intro Q
 have he D A (hA:A∈(S \ D).powersetCard a) B :
     Q (A ∪ D) B-Q A B=Q D B:=by
   have hh:Disjoint A D:=Finset.disjoint_left.mpr fun i hi =>
     (j13.mp ((j5.mp hA).1 hi)).2
   simp [Q,sum_union hh]
 have hrow D (hD:D∈S.powersetCard d):(∑ A∈(S \ D).powersetCard a,∑ B∈T.powersetCard q,
     (Q (A ∪ D) B-Q A B)^2)=((S.card-d).choose a:ℝ)*∑ B∈T.powersetCard q,(Q D B)^2:=by
   calc
     _= ∑ _A∈(S \ D).powersetCard a,∑ B∈T.powersetCard q,(Q D B)^2:=
       j7 rfl fun A hA => j7 rfl fun B _ => j36 (·^2) (he D A hA B)
     _=_:=by rw [j23,j17,j30,
       card_sdiff_of_subset (j5.mp hD).1,(j5.mp hD).2]
 rw [j7 rfl hrow,← j3]
 have hs : ∑ i∈S,∑ j∈T,(F i j)^2≤(S.card:ℝ)*T.card:=by
   calc
     _≤ ∑ _i∈S,∑ _j∈T,(1:ℝ):=j6 fun i hi => j6 fun j hj => by
       simpa only [sq_abs,one_pow] using j14 (j16 _) (hf i hi j hj) 2
     _=_:=by simp
 have hh:=independent_block_second_moment S T d q F hr hc
 have hdiv (v k:ℕ):((v:ℝ)/k)*k≤v:=by
   by_cases h:(k:ℝ)=0
   · simp [h]
   · rw [div_mul_cancel₀ _ h]
 have hbound:=j25 (hdiv d S.card) (hdiv q T.card) (by positivity) (j4 _)
 have hmass:=j0 hbound (show 0≤((S.powersetCard d).card:ℝ)*(T.powersetCard q).card by positivity)
 have hh':=hh.trans (j0 hs (by positivity))
 apply (j0 hh' (j4 ((S.card-d).choose a))).trans
 nlinarith only [j0 hmass (j4 (α:=ℝ) ((S.card-d).choose a))]
theorem product_two_marginal {ι V:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (S:ι→ Finset V) (p:ι→ V→ℝ) (hm :∀ i, ∑ a∈S i,p i a=1)
    (i j:ι) (hij:i ≠ j) (F:V→ V→ℝ) :
    (∑ x∈Fintype.piFinset S,(∏ l,p l (x l))*F (x i) (x j)) =
      ∑ a∈S i,∑ b∈S j,p i a*p j b*F a b:=by
 classical
 let W (x:ι→ V):= ∏ l,p l (x l)
 let w (a b:V) (l:ι) (v:V):ℝ:=
   if l=i then (if v=a then p l v else 0) else if l=j then (if v=b then p l v else 0) else p l v
 have hw a b (x:ι→ V):(∏ l,w a b l (x l))=if x i=a∧x j=b then W x else 0:=by
   split_ifs with h
   · apply prod_congr rfl
     intro l _
     by_cases hi:l=i
     · subst l; simp [w,h.1]
     by_cases hj:l=j
     · subst l; simp [w,h.2,hi]
     · simp [w,hi,hj]
   · push Not at h
     by_cases hi:x i=a
     · exact prod_eq_zero (j22 j) (by simp [w,hij.symm,h hi])
     · exact prod_eq_zero (j22 i) (by simp [w,hi])
 have hmarg a (ha:a∈S i) b (hb:b∈S j) :
     (∑ x∈Fintype.piFinset S,if x i=a∧x j=b then W x else 0)=p i a*p j b:=by
   simp_rw [← hw]
   rw [← prod_univ_sum]
   have he l:(∑ v∈S l,w a b l v)=
       (if l=i then p i a else 1)*(if l=j then p j b else 1):=by
     by_cases hi:l=i
     · subst l; simp [w,hij,ha]
     by_cases hj:l=j
     · subst l; simp [w,hi,hb]
     · simp [w,hi,hj,hm]
   simp only [he,prod_mul_distrib]; simp
 have hex x (hx:x∈Fintype.piFinset S):W x*F (x i) (x j)=
     ∑ a∈S i,∑ b∈S j,(if x i=a∧x j=b then W x else 0)*F a b:=by
   simp [ite_and,ite_mul,j55.mp hx i,j55.mp hx j]
 change (∑ x∈Fintype.piFinset S,W x*F (x i) (x j))=_
 rw [j7 rfl hex,j31]
 apply j7 rfl; intro a ha
 rw [j31]
 exact j7 rfl fun b hb => by rw [← j20,hmarg a ha b hb]
theorem slice_chain_change_variables {V α:Type*} [DecidableEq V] [AddCommMonoid α]
    (S:Finset V) (a d:ℕ) (F:Finset V→ Finset V→α) :
    (∑ B∈S.powersetCard (a+d),∑ A∈B.powersetCard a,F A B) =
    ∑ D∈S.powersetCard d,∑ A∈(S \ D).powersetCard a,F A (A ∪ D):=by
 classical
 rw [Finset.sum_sigma',Finset.sum_sigma']
 have hback (D A:Finset V) (ha:A ⊆ S \ D):(A ∪ D) \ A=D:=by
   ext i; simp only [j13,j37]
   have hn (hi:i∈A):=(j13.mp (ha hi)).2
   tauto
 have hfwd (B A:Finset V) (ha:A ⊆ B):A ∪ (B \ A)=B:=by
   ext i; simp only [j13,j37]; exact ⟨fun h => h.elim (fun h => ha h) And.left,fun h => by tauto⟩
 refine sum_bij' (fun p _ => ⟨p.1 \ p.2,p.2⟩) (fun p _ => ⟨p.2 ∪ p.1,p.2⟩) ?_ ?_ ?_ ?_ ?_
 · rintro ⟨B,A⟩ hp
   obtain ⟨hB,hA⟩:=Finset.mem_sigma.mp hp
   obtain ⟨hs,hb⟩:=j5.mp hB
   obtain ⟨ha,hc⟩:=j5.mp hA
   apply Finset.mem_sigma.mpr
   exact ⟨j5.mpr ⟨j26.trans hs,by rw [card_sdiff_of_subset ha,hb,hc]; omega⟩,
     j5.mpr ⟨fun i hi => j13.mpr ⟨hs (ha hi),fun h => (j13.mp h).2 hi⟩,hc⟩⟩
 · rintro ⟨D,A⟩ hp
   obtain ⟨hD,hA⟩:=Finset.mem_sigma.mp hp
   obtain ⟨hs,hd⟩:=j5.mp hD
   obtain ⟨ha,hc⟩:=j5.mp hA
   have hh:=Finset.disjoint_left.mpr fun i (hi:i∈A) => (j13.mp (ha hi)).2
   exact Finset.mem_sigma.mpr ⟨j5.mpr ⟨Finset.union_subset (ha.trans j26) hs,
     by rw [card_union_of_disjoint hh,hc,hd]⟩,j5.mpr ⟨Finset.subset_union_left,hc⟩⟩
 · rintro ⟨B,A⟩ hp
   simp only [hfwd B A (j5.mp (Finset.mem_sigma.mp hp).2).1]
 · rintro ⟨D,A⟩ hp
   simp only [hback D A (j5.mp (Finset.mem_sigma.mp hp).2).1]
 · rintro ⟨B,A⟩ hp
   simp only [hfwd B A (j5.mp (Finset.mem_sigma.mp hp).2).1]
end KSSS
namespace KSSS
open MeasureTheory ProbabilityTheory
theorem fair_sign_integral {ι:Type*} [Fintype ι] [DecidableEq ι] (F:(ι→ℝ)→ℂ) :
    let x (U:Finset ι) (i:ι):ℝ:=if i∈U then 1 else -1
    (∫ y,F y ∂Measure.pi (fun _:ι => fairSignLaw)) =
      (∑ U:Finset ι,F (x U))/(2:ℂ)^(Fintype.card ι):=by
 classical
 intro x
 have hi:Function.Injective x:=by
   intro A B h; ext i; have he:=congrFun h i
   by_cases ha:i∈A <;> by_cases hb:i∈B <;> simp [ha,hb] <;> norm_num [x,ha,hb] at he
 let e:Finset ι ↪ (ι→ℝ):=⟨x,hi⟩
 let S:=Finset.univ.map e
 let P:=Measure.pi (fun _:ι => fairSignLaw)
 have hset:(S:Set (ι→ℝ))=Set.univ.pi (fun _ => ({1,-1} :Set ℝ)):=by
   ext y
   constructor
   · intro h
     obtain ⟨U,_,rfl⟩:=j33.mp h
     intro i _; by_cases h:i∈U <;> simp [e,x,h]
   · intro h
     let U:=Finset.univ.filter fun i => y i=1
     apply j33.mpr
     refine ⟨U,j22 _,funext fun i => ?_⟩
     have hy:y i=1∨y i= -1:=h i (Set.mem_univ i)
     rcases hy with hy | hy <;> norm_num [e,x,U,hy]
 have hfull:(S:Set (ι→ℝ))∈ae P:=by
   apply (mem_ae_iff_prob_eq_one S.measurableSet).mpr
   rw [hset,Measure.pi_pi]
   simp [fairSignLaw]
 have hat U:P.real {x U}=(2:ℝ)⁻¹^(Fintype.card ι):=by
   rw [measureReal_def,Measure.pi_singleton,ENNReal.toReal_prod]
   have h i:(fairSignLaw {x U i}).toReal=(2:ℝ)⁻¹:=by
     change fairSignLaw.real {x U i}=_
     rw [fairSignLaw,bernoulliMeasure_real_apply _ (measurableSet_singleton _)]
     by_cases h:i∈U <;> norm_num [x,h,unitInterval.symm]
   simp only [h,prod_const,j47]
 change (∫ y,F y ∂P)=_
 have hInt:(∫ y,F y ∂P)=(∑ y∈S,P.real {y} • F y):=by
   calc
     _= ∫ y in (S:Set _),F y ∂P:=by rw [Measure.restrict_eq_self_of_ae_mem (μ:=P) (s:=(S:Set (ι→ℝ))) hfull]
     _=_:=setIntegral_finset S IntegrableOn.finset
 rw [hInt]
 simp only [S,sum_map,Function.Embedding.coeFn_mk,e,hat,real_smul,
   ofReal_pow,ofReal_inv,Complex.ofReal_ofNat,← j3]
 rw [j39,inv_pow]
end KSSS
namespace KSSS
open Matrix SimpleGraph
theorem weighted_slice_coordinates {m k:ℕ} (G:SimpleGraph (Fin m × Fin k))
    [DecidableRel G.Adj] (w:Fin m × Fin k→ℕ) (z:ℕ) (U:Finset (Fin m × Fin k)) :
    let M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=fun i j => if G.Adj i j then 1 else 0
    let x (i:Fin m × Fin k):ℝ:=if i∈U then 1 else -1
    let y (i:Fin m × Fin k):ℝ:=w i+(degreeInto G Finset.univ i:ℝ)/2
    let q (i:Fin m):=(Finset.univ.filter fun j:Fin k => (i,j)∈U).card
    let d i:=(q i:ℝ)-(k:ℝ)/2
    let Δ (p:Fin m × Fin k):=2*d p.1/(k:ℝ)
    let b i:=(∑ j,y (i,j))/(k:ℝ)
    let A i l:=(∑ j,∑ t,M (i,j) (l,t))/(2*(k:ℝ)^2)
    let P:=1-blockAverage m k
    (k62 G w z U:ℝ) =
      (fairCenter G w z+∑ i,(b i*d i+∑ l,A i l*d i*d l))+
      ((P *ᵥ y) ⬝ᵥ x)/2+((P *ᵥ (M *ᵥ Δ)) ⬝ᵥ x)/4+(x ⬝ᵥ (P*M*P) *ᵥ x)/8:=by
 classical
 intro M x y q d Δ b A P
 have hP:P.IsSymm:=Matrix.isSymm_one.sub (Matrix.IsSymm.ext fun i j => by simp [blockAverage,eq_comm])
 have hM:M.IsSymm:=Matrix.IsSymm.ext (fun i j => by by_cases h:G.Adj i j <;> simp [M,h,G.adj_comm j i])
 have hx i : ∑ j,x (i,j)=2*(q i:ℝ)-k:=by
   have he j:x (i,j)=2*(if (i,j)∈U then (1:ℝ) else 0)-1:=by
     by_cases h:(i,j)∈U <;> norm_num [x,h]
   simp only [he,j28,← j3,j23,j47,
     j44,j17,j43,q,Finset.sum_boole]
 have hΔ:Δ+P *ᵥ x=x:=by
   funext p
   simp only [P,Matrix.sub_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.sub_apply,blockAverage_mulVec,hx,Δ,d]
   ring
 have he:=centered_quadratic_identity P M hP hM x y Δ (fairCenter G w z) hΔ
 rw [graph_quadratic_form G w z U,he,quota_center_expansion M y d (fairCenter G w z)]
theorem graph_quota_coefficients {m k:ℕ} (hk:0< k) (G:SimpleGraph (Fin m × Fin k))
    [DecidableRel G.Adj] (w:Fin m × Fin k→ℕ) (D:ℝ)
    (hw :∀ v,(w v:ℝ)+(degreeInto G Finset.univ v:ℝ)/2≤D) :
    let y (i:Fin m × Fin k):ℝ:=w i+(degreeInto G Finset.univ i:ℝ)/2
    let M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=fun i j => if G.Adj i j then 1 else 0
    let b i:=(∑ j,y (i,j))/(k:ℝ)
    let A i l:=(∑ j,∑ t,M (i,j) (l,t))/(2*(k:ℝ)^2)
    (∀ i,0≤b i∧b i≤D)∧(∀ i l,|A i l|≤1/2)∧
      (G.edgeSet.ncard:ℝ)≤(k:ℝ)*∑ i,b i:=by
 classical
 intro y M b A
 have hk' :0< (k:ℝ):=by exact_mod_cast hk
 refine ⟨fun i => ⟨by dsimp [b,y]; positivity,?_⟩,fun i l => ?_,?_⟩
 · apply (j15 hk').mpr
   simpa [j60] using j6 (s:=Finset.univ) fun j _ => hw (i,j)
 · have hM i j:0≤M i j∧M i j≤1:=by dsimp only [M]; split <;> norm_num
   rw [j19 (by dsimp only [A]; exact j65 (j52 fun j _ =>
     j52 fun t _ => (hM (i,j) (l,t)).1) (by positivity))]
   apply (j15 (by positivity)).mpr
   apply (j6 (s:=Finset.univ) fun j _ =>
     j6 (s:=Finset.univ) fun t _ => (hM (i,j) (l,t)).2).trans
   simp; ring_nf; rfl
 · have he:(k:ℝ)*∑ i,b i=∑ p,y p:=by
     rw [j58,j3]
     exact j7 rfl fun i _ => by dsimp only [b]; field_simp
   rw [he]
   have hd:(∑ i,(degreeInto G Finset.univ i:ℝ))=2*(G.edgeSet.ncard:ℝ):=by
     simp_rw [k260]
     rw [← j53,G.sum_degrees_eq_twice_card_edges,Nat.cast_mul,j72,
       G.edgeFinset_card,← Nat.card_eq_fintype_card]; rfl
   simp only [y,j11,← j62,hd]
   have h:0≤ ∑ p,(w p:ℝ):=j52 fun _ _ => j4 _
   linarith
end KSSS
namespace KSSS
theorem bucket_cube_tail {m k:ℕ} (hk:0< k) (r:ℝ) (hr:0≤r) :
    let q (U:Finset (Fin m × Fin k)) (i:Fin m):=(Finset.univ.filter fun t => (i,t)∈U).card
    ((Finset.univ.filter (fun U => ∃ i,r≤|(q U i:ℝ)-(k:ℝ)/2|)).card:ℝ) /
      2^(m*k)≤2*m*Real.exp (-(2*r)^2/(2*k)):=by
 classical
 intro q
 let b (i:Fin m) (p:Fin m × Fin k):ℝ:=if p.1=i then 1 else 0
 have hs i : ∑ p,(b i p)^2≤k:=by
   rw [j58,j31]; simp [b,ite_pow]
 have h:=k248 Finset.univ Finset.univ b (by exact_mod_cast hk)
   (show 0≤2*r by positivity) (fun i _ => hs i)
 have he (U:Finset (Fin m × Fin k)) i:(∑ p,b i p*(if p∈U then 1 else -1))=
     2*((q U i:ℝ)-(k:ℝ)/2):=by
   simp only [b,j58,ite_mul,j56,zero_mul]
   rw [j31]
   simp only [Finset.sum_ite_eq',j22,if_true]
   have ht j:(if (i,j)∈U then (1:ℝ) else -1)=2*(if (i,j)∈U then (1:ℝ) else 0)-1:=by
     by_cases h:(i,j)∈U <;> norm_num [h]
   simp only [ht,j28,← j3,j23,j17,j47,
     j44,j43,Finset.sum_boole,q]; ring
 simp only [Finset.powerset_univ,he,j57,j32 (by norm_num:(0:ℝ)<2),
   mul_le_mul_iff_right₀ (by norm_num:(0:ℝ)<2),j22,true_and,j47,
   Fintype.card_prod,j44] at h
 exact h
end KSSS
namespace KSSS
open Matrix Unitary WithLp
open scoped InnerProductSpace
theorem gaussian_eigen_variance {ι:Type*} [Fintype ι] [DecidableEq ι]
    (F:Matrix ι ι ℝ) (hF:F.IsHermitian) (w:ι→ℝ) :
    (∑ i,(⟪toLp 2 w,hF.eigenvectorBasis i⟫_ℝ^2+2*(hF.eigenvalues i)^2)) =
      (∑ i,(w i)^2)+2*∑ i,∑ j,(F i j)^2:=by
 classical
 have hw:=hF.eigenvectorBasis.sum_sq_inner_left (toLp 2 w)
 rw [EuclideanSpace.real_norm_sq_eq] at hw
 rw [j11,hw,← j3]
 congr 2
 let U:=conjStarAlgAut ℝ _ hF.eigenvectorUnitary
 let D:=diagonal hF.eigenvalues
 have hd:F=U D:=hF.spectral_theorem
 have ht (A:Matrix ι ι ℝ):(U A).trace=A.trace:=by
   dsimp only [U,conjStarAlgAut_apply]
   rw [trace_mul_cycle,coe_star_mul_self,j56]
 have hnorm:(star F*F).trace=∑ i,∑ j,(F i j)^2:=by
   rw [j31]; simp [trace,Matrix.mul_apply,sq,Matrix.star_eq_conjTranspose]
 rw [← hnorm,j36 (fun A:Matrix ι ι ℝ => (star A*A).trace) hd,← map_star,← map_mul,ht,show star D=D from isHermitian_diagonal _]
 simp [D,diagonal_mul_diagonal,sq]
end KSSS
namespace KSSS
open Matrix
theorem projected_slice_slope {m k:ℕ} (hk:0< k)
    (M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (hM :∀ i j,|M i j|≤1)
    (y:Fin m × Fin k→ℝ) (u d:Fin m→ℝ) (L H:ℝ)
    (hy :∀ i j,|y (i,j)-u i|≤L) (hd :∀ i,|d i|≤H) :
    let P:=1-blockAverage m k
    let Δ (p:Fin m × Fin k):=2*d p.1/(k:ℝ)
    let w p:=(P *ᵥ y) p/2+(P *ᵥ (M *ᵥ Δ)) p/4
    (∀ i,∑ j,w (i,j)=0)∧∀ p,|w p|≤L+m*H:=by
 classical
 intro P Δ w
 have hk' :0< (k:ℝ):=by exact_mod_cast hk
 have h₁:=projected_vector_bounds hk y u L hy
 have hΔ p :|Δ p|≤2*H/k:=by
   dsimp only [Δ]; rw [abs_div,j57,j32 hk',j32 (by norm_num:(0:ℝ)<2)]
   exact div_le_div_of_nonneg_right (j0 (hd _) (by norm_num)) hk'.le
 have hz p :|(M *ᵥ Δ) p|≤2*m*H:=by
   apply (abs_sum_le_sum_abs _ _).trans
   calc
     _≤ ∑ _q:Fin m × Fin k,2*H/k:=j6 fun q _ => by
       rw [j57]
       simpa only [j56] using j25 (hM p q) (hΔ q) (j16 _) zero_le_one
     _=_:=by simp; field_simp
 have h₂:=projected_vector_bounds hk (M *ᵥ Δ) (fun _ => 0) (2*m*H) (fun i j => by simpa using hz (i,j))
 refine ⟨fun i => ?_,fun p => ?_⟩
 · simp only [w,j11,← j62,h₁.1,h₂.1,zero_div,add_zero,P]
 · apply (abs_add_le ..).trans
   simp only [abs_div,j32 (by norm_num:(0:ℝ)<2),j32 (by norm_num:(0:ℝ)<4)]
   linarith only [h₁.2 p,h₂.2 p]
end KSSS
namespace KSSS
open Filter Matrix SimpleGraph
theorem bucket_spectral_scale {C a:ℝ} (hC:0< C) (ha:0< a) :
    ∃ c:ℝ,0< c∧∃ m₀:ℕ,∀ᶠ n:ℕ in atTop,∀ (G:SimpleGraph (Fin n)) [DecidableRel G.Adj],
      RamseyGraph G C n→∀ m k:ℕ,m₀≤ m→(n:ℝ)^a≤k→0< k→ n≤2*m*k→
      ∀ v:Fin m × Fin k ↪ Fin n,
      let M:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=fun i j => if G.Adj (v i) (v j) then 1 else 0
      let P:=1-blockAverage m k
      let F:Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ:=fun i j => (P*M*P) i j/8
      ∃ hF:F.IsHermitian,∀ I:Finset (Fin m × Fin k),I.card≤8→
        2*(c*n)^2≤ ∑ i∈Iᶜ,(hF.eigenvalues i)^2:=by
 obtain ⟨s,hs,m₀,h⟩:=projected_adjacency_rank hC ha 8
 refine ⟨Real.sqrt s/4,by positivity,m₀,?_⟩
 filter_upwards [h] with n hn
 intro G _ hG m k hm hk hk' hsize v M P F
 have hM:M.IsSymm:=Matrix.IsSymm.ext fun i j => by by_cases h:G.Adj (v i) (v j) <;> simp [M,h,G.adj_comm (v j) (v i)]
 have h01 i j:0≤M i j∧M i j≤1:=by dsimp only [M]; split <;> norm_num
 have hsym:=(projected_block_properties hk' M hM (fun i j => (h01 i j).1) (fun i j => (h01 i j).2)).1
 have hF:F.IsHermitian:=Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j => j36 (·/8) (hsym.apply i j))
 refine ⟨hF,fun I hI => ?_⟩
 apply LE.le.trans _ (k127 F hF (hn G hG m k hm hk v) I hI)
 have hsz:(n:ℝ)≤2*m*k:=by exact_mod_cast hsize
 nlinarith only [j0 (j14 (j4 _) hsz 2) hs.le,
   j70 hs.le,j12 hs.le (j8 (m*k:ℝ)),
   show (Real.sqrt s/4*n)^2=s*n^2/16 by rw [j50,div_pow,j70 hs.le]; ring]
end KSSS
namespace KSSS
theorem canonical_flip_sample {V:Type*} [DecidableEq V] (S:Finset V) (a d:ℕ) (hk:a+d≤S.card) :
    let A:=S.powersetCard a
    let B:=S.powersetCard (a+d)
    let D:=S.powersetCard d
    let Ω:=B.sigma (fun U => U.powersetCard a)
    let N:=(Ω.card:ℝ)
    0< N∧
    (∀ f:Finset V→ℝ,(∑ o∈Ω,f o.1)/N=(∑ U∈B,f U)/B.card)∧
    (∀ f:Finset V→ℝ,(∑ o∈Ω,f o.2)/N=(∑ U∈A,f U)/A.card)∧
    (∀ f:Finset V→ℝ,(∑ o∈Ω,f (o.1 \ o.2))/N=(∑ U∈D,f U)/D.card)∧
    ∀ F:Finset V→ Finset V→ℝ,(∑ o∈Ω,F o.2 o.1)/N =
      (∑ U∈D,∑ T∈(S \ U).powersetCard a,F T (T ∪ U))/
        ((D.card:ℝ)*(S.card-d).choose a):=by
 classical
 intro A B D Ω N
 have hA:0< (A.card:ℝ):=by dsimp [A]; rw [j30]; exact_mod_cast j51 (by omega:a≤S.card)
 have hB:0< (B.card:ℝ):=by dsimp [B]; rw [j30]; exact_mod_cast j51 hk
 have hD:0< (D.card:ℝ):=by dsimp [D]; rw [j30]; exact_mod_cast j51 (by omega:d≤S.card)
 have hsum (F:Finset V→ Finset V→ℝ):(∑ o∈Ω,F o.2 o.1)=∑ U∈B,∑ T∈U.powersetCard a,F T U:=Finset.sum_sigma _ _ _
 have hu U (hU:U∈B):(U.powersetCard a).card=(a+d).choose a:=by rw [j30,(j5.mp hU).2]
 have hb (f:Finset V→ℝ):(∑ o∈Ω,f o.1)=((a+d).choose a:ℝ)*∑ U∈B,f U:=by
   rw [hsum (fun _ U => f U),j3]
   exact j7 rfl fun U hU => by rw [j23,j17,hu U hU]
 have ha (f:Finset V→ℝ):(∑ o∈Ω,f o.2)=((S.card-a).choose d:ℝ)*∑ U∈A,f U:=by
   rw [hsum (fun T _ => f T)]
   simpa [A,B] using slice_chain_sum S a (a+d) (by omega) f
 have hc (F:Finset V→ Finset V→ℝ):(∑ o∈Ω,F o.2 o.1)=
     ∑ U∈D,∑ T∈(S \ U).powersetCard a,F T (T ∪ U):=(hsum F).trans (slice_chain_change_variables S a d F)
 have hd (f:Finset V→ℝ):(∑ o∈Ω,f (o.1 \ o.2))=((S.card-d).choose a:ℝ)*∑ U∈D,f U:=by
   rw [hc (fun T U => f (U \ T)),j3]
   apply j7 rfl
   intro U hU
   have h T (hT:T∈(S \ U).powersetCard a):(T ∪ U) \ T=U:=by
     have hn i (hi:i∈T):=(j13.mp ((j5.mp hT).1 hi)).2
     ext i; simp only [j13,j37]; specialize hn i; tauto
   rw [j7 rfl (fun T hT => j36 f (h T hT)),j23,j17,j30,
     card_sdiff_of_subset (j5.mp hU).1,(j5.mp hU).2]
 have hNb:=hb (fun _ => 1)
 have hNa:=ha (fun _ => 1)
 have hNd:=hd (fun _ => 1)
 simp only [j23,j17,j43] at hNb hNa hNd
 have hN:0< N:=by rw [← show (Ω.card:ℝ)=N from rfl,hNb]; exact j68 (by exact_mod_cast j51 (by omega:a≤a+d)) hB
 refine ⟨hN,fun f => ?_,fun f => ?_,fun f => ?_,fun f => ?_⟩
 · rw [hb]; apply (div_eq_div_iff hN.ne' hB.ne').mpr; change _=_*(Ω.card:ℝ); rw [hNb]; ring
 · rw [ha]; apply (div_eq_div_iff hN.ne' hA.ne').mpr; change _=_*(Ω.card:ℝ); rw [hNa]; ring
 · rw [hd]; apply (div_eq_div_iff hN.ne' hD.ne').mpr; change _=_*(Ω.card:ℝ); rw [hNd]; ring
 · rw [hc]; congr 1; exact hNd.trans (j60 _ _)
theorem nested_flip_moments {V:Type*} [DecidableEq V] (S:Finset V) (a d:ℕ)
    (ha:a+d≤S.card) (hd:2*d≤S.card) (w:V→ℝ) (F:V→ V→ℝ)
    (hw : ∑ i∈S,w i=0) (hs :∀ i j,F i j=F j i)
    (hr :∀ i∈S,∑ j∈S,F i j=0) (hf :∀ i∈S,∀ j∈S,|F i j|≤1) :
    let Ω:=(S.powersetCard (a+d)).sigma (fun B => B.powersetCard a)
    let Q (U:Finset V):= ∑ i∈U,∑ j∈U,F i j
    (∑ o∈Ω,(∑ i∈o.1 \ o.2,w i)^2)/(Ω.card:ℝ)≤(d:ℝ)/S.card*∑ i∈S,(w i)^2∧
    (∑ o∈Ω,(Q o.1-Q o.2)^2)/(Ω.card:ℝ)≤16*(S.card:ℝ)*d+72*(d:ℝ)^3:=by
 classical
 intro Ω Q
 obtain ⟨_,_,_,hD,hQ⟩:=canonical_flip_sample S a d ha
 have h₁:0< ((S.powersetCard d).card:ℝ):=by rw [j30]; exact_mod_cast j51 (by omega:d≤S.card)
 have h₂:0< ((S.card-d).choose a:ℝ):=by exact_mod_cast j51 (by omega:a≤S.card-d)
 constructor
 · rw [hD (fun D => (∑ i∈D,w i)^2),(j15 h₁)]
   exact (centered_subset_second_moment S d w hw).trans_eq (by ring)
 · rw [hQ (fun A B => (Q B-Q A)^2),(j15 (j68 h₁ h₂))]
   exact (one_bucket_quadratic_flip S d a hd (by omega) F hs hr hf).trans_eq (by ring)
theorem independent_flip_observation {α β V W:Type*} [DecidableEq V] [DecidableEq W]
    (A:Finset α) (B:Finset β) (p:α→ℝ) (q:β→ℝ)
    (D:α→ Finset V) (U:β→ Finset W) (S:Finset V) (T:Finset W) (d r:ℕ)
    (hd:d≤S.card) (hr:r≤T.card)
    (hD :∀ f:Finset V→ℝ, ∑ a∈A,p a*f (D a)=(∑ I∈S.powersetCard d,f I)/(S.powersetCard d).card)
    (hU :∀ f:Finset W→ℝ, ∑ b∈B,q b*f (U b)=(∑ J∈T.powersetCard r,f J)/(T.powersetCard r).card)
    (F:V→ W→ℝ) (hrow :∀ i∈S,∑ j∈T,F i j=0) (hcol :∀ j∈T,∑ i∈S,F i j=0)
    (hf :∀ i∈S,∀ j∈T,|F i j|≤1) :
    (∑ a∈A,∑ b∈B,p a*q b*(∑ i∈D a,∑ j∈U b,F i j)^2)≤(d:ℝ)*r:=by
 classical
 let Z (I:Finset V) (J:Finset W):=(∑ i∈I,∑ j∈J,F i j)^2
 let E (I:Finset V):=(∑ J∈T.powersetCard r,Z I J)/(T.powersetCard r).card
 have he a:(∑ b∈B,p a*q b*Z (D a) (U b))=p a*E (D a):=by
   simp only [j24,← j3,hU (Z (D a)),E]
 change (∑ a∈A,∑ b∈B,p a*q b*Z (D a) (U b))≤_
 rw [j7 rfl (fun a _ => he a),hD E]
 have h₁:0< ((S.powersetCard d).card:ℝ):=by rw [j30]; exact_mod_cast j51 hd
 have h₂:0< ((T.powersetCard r).card:ℝ):=by rw [j30]; exact_mod_cast j51 hr
 dsimp only [E]
 rw [← j62,(j15 h₁),(j15 h₂)]
 have hh:=cross_bucket_quadratic_flip S T d 0 r F hrow hcol hf
 simpa only [Finset.powersetCard_zero,Finset.sum_singleton,Finset.empty_union,Finset.sum_empty,sub_zero,Nat.choose_zero_right,
   Nat.cast_one,j56,j43,Z,j60,j24,mul_left_comm] using hh
theorem product_one_marginal {ι V:Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι] [DecidableEq V]
    (S:ι→ Finset V) (p:ι→ V→ℝ) (hm :∀ i, ∑ a∈S i,p i a=1)
    (i:ι) (F:V→ℝ):(∑ x∈Fintype.piFinset S,(∏ l,p l (x l))*F (x i))=∑ a∈S i,p i a*F a:=by
 obtain ⟨j,hj⟩:=exists_ne i
 rw [product_two_marginal S p hm i j hj.symm (fun a _ => F a)]
 simp_rw [← j20,← j3,hm,j43]
theorem product_quadratic_phase_transfer {ι V:Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι] [DecidableEq V]
    (S:ι→ Finset V) (p:ι→ V→ℝ) (hp :∀ i,∀ v∈S i,0≤p i v)
    (hm :∀ i, ∑ a∈S i,p i a=1)
    (l:ι→ V→ℝ) (q:ι→ι→ V→ V→ℝ) (X Y:(ι→ V)→ℝ) (L Q:ℝ)
    (he :∀ x∈Fintype.piFinset S,X x-Y x=(∑ i,l i (x i))+∑ i,∑ j,q i j (x i) (x j))
    (hl :∀ i,∑ a∈S i,p i a*(l i a)^2≤L)
    (hd :∀ i,∑ a∈S i,p i a*(q i i a a)^2≤Q)
    (hq :∀ i j,i ≠ j→(∑ a∈S i,∑ b∈S j,p i a*p j b*(q i j a b)^2)≤Q) (t:ℝ) :
    let Ω:=Fintype.piFinset S
    let W (x:ι→ V):= ∏ i,p i (x i)
    let m:ℝ:=Fintype.card ι
    ‖(∑ x∈Ω,(W x:ℂ)*phase (t*X x))-(∑ x∈Ω,(W x:ℂ)*phase (t*Y x))‖≤
      2*|t| *Real.sqrt ((m+m^2)*(m*L+m^2*Q)):=by
 classical
 intro Ω W m
 let D:ι ⊕ (ι × ι)→(ι→ V)→ℝ:=Sum.elim (fun i x => l i (x i)) (fun b x => q b.1 b.2 (x b.1) (x b.2))
 let v:ι ⊕ (ι × ι)→ℝ:=Sum.elim (fun _ => L) (fun _ => Q)
 have hw : ∑ x∈Ω,W x=1:=by rw [show (∑ x∈Ω,W x)=∏ i,∑ a∈S i,p i a from (prod_univ_sum ..).symm]; simp [hm]
 have h:=coupled_phase_blocks Ω W X Y D v t (fun x hx => Finset.prod_nonneg fun i _ => hp i _ (j55.mp hx i))
   hw (fun x hx => by simpa only [D,Fintype.sum_sum_type,j58,Sum.elim_inl,Sum.elim_inr] using he x hx) (by
     intro k; cases k with
     | inl i => exact (product_one_marginal S p hm i (fun a => (l i a)^2)).le.trans (hl i)
     | inr b =>
       obtain ⟨i,j⟩:=b
       by_cases hij:i=j
       · subst j; exact (product_one_marginal S p hm i (fun a => (q i i a a)^2)).le.trans (hd i)
       · exact (product_two_marginal S p hm i j hij (fun a b => (q i j a b)^2)).le.trans (hq i j hij))
 simpa only [v,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.card_sum,Fintype.card_prod,
   j71,Nat.cast_mul,j23,j47,j17,m,pow_two] using h
theorem centered_sign_sum {V:Type*} [Fintype V] [DecidableEq V] (U:Finset V) (f:V→ℝ)
    (hf : ∑ i,f i=0):(∑ i,f i*(if i∈U then 1 else -1))=2*∑ i∈U,f i:=by
 classical
 have he i:f i*(if i∈U then 1 else -1)=2*(if i∈U then f i else 0)-f i:=by
   by_cases h:i∈U <;> simp [h]; ring
 simp only [he,j28,← j3,hf,sub_zero,← sum_filter]; simp
theorem centered_block_sign_sum {V W:Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (U:Finset V) (T:Finset W) (F:V→ W→ℝ) (hr :∀ i,∑ j,F i j=0) (hc :∀ j,∑ i,F i j=0) :
    (∑ i,(∑ j,F i j*(if j∈T then 1 else -1))*(if i∈U then 1 else -1))=4*∑ i∈U,∑ j∈T,F i j:=by
 classical
 have hz:(∑ i,∑ j∈T,F i j)=0:=by rw [j31]; simp [hc]
 simp only [centered_sign_sum T _ (hr _),j24,← j3,centered_sign_sum U _ hz]
 ring
private lemma nested_sum_delta {α:Type*} [DecidableEq α] (f:α→ℝ) (X Y:Finset α) (h:X ⊆ Y∨Y ⊆ X) :
     ((∑ i∈Y,f i)-∑ i∈X,f i)^2=(∑ i∈(Y \ X) ∪ (X \ Y),f i)^2:=by
   rcases h with h | h
   · rw [Finset.sdiff_eq_empty_iff_subset.mpr h,Finset.union_empty,Finset.sum_sdiff_eq_sub h]
   · rw [Finset.sdiff_eq_empty_iff_subset.mpr h,Finset.empty_union,Finset.sum_sdiff_eq_sub h]; ring
theorem nested_block_delta {V W:Type*} [DecidableEq V] [DecidableEq W]
    (F:V→ W→ℝ) (A B:Finset V) (C D:Finset W) (h₁:A ⊆ B∨B ⊆ A) (h₂:C ⊆ D∨D ⊆ C) :
    let Q (I:Finset V) (J:Finset W):= ∑ i∈I,∑ j∈J,F i j
    (Q B D-Q A C)^2≤2*(Q ((B \ A) ∪ (A \ B)) D)^2+2*(Q A ((D \ C) ∪ (C \ D)))^2:=by
 classical
 intro Q
 have hr:=nested_sum_delta (fun i => ∑ j∈D,F i j) A B h₁
 have hc:=nested_sum_delta (fun j => ∑ i∈A,F i j) C D h₂
 simp only [j31 (t:=A)] at hc
 change (Q B D-Q A D)^2=_ at hr
 change (Q A D-Q A C)^2=_ at hc
 rw [← hr,← hc]
 nlinarith only [j8 ((Q B D-Q A D)-(Q A D-Q A C))]
def SliceLaw {γ δ:Type*} (Z:Finset γ) (m:γ→ℝ) (H:γ→ Finset δ) (L:Finset δ) (v:ℕ):=
      ∀ f:Finset δ→ℝ, ∑ z∈Z,m z*f (H z)=(∑ X∈L.powersetCard v,f X)/(L.powersetCard v).card
theorem independent_nested_block_delta {α β V W:Type*} [DecidableEq V] [DecidableEq W]
    (A:Finset α) (B:Finset β) (p:α→ℝ) (q:β→ℝ)
    (U U' :α→ Finset V) (T T' :β→ Finset W) (F:V→ W→ℝ)
    (hp :∀ a∈A,0≤p a) (hq :∀ b∈B,0≤q b)
    (hu :∀ a∈A,U a ⊆ U' a∨U' a ⊆ U a) (ht :∀ b∈B,T b ⊆ T' b∨T' b ⊆ T b)
    (S:Finset V) (J:Finset W) (d e r s:ℕ) (hd:d≤S.card) (he:e≤J.card) (hr:r≤S.card) (hs:s≤J.card)
    (hrow :∀ i∈S,∑ j∈J,F i j=0) (hcol :∀ j∈J,∑ i∈S,F i j=0)
    (hf :∀ i∈S,∀ j∈J,|F i j|≤1) :
    let D a:=(U' a \ U a) ∪ (U a \ U' a)
    let E b:=(T' b \ T b) ∪ (T b \ T' b)
    let Q (I:Finset V) (K:Finset W):= ∑ i∈I,∑ j∈K,F i j
    SliceLaw A p D S d→ SliceLaw A p U S r→ SliceLaw B q E J e→ SliceLaw B q T' J s→
    (∑ a∈A,∑ b∈B,p a*q b*(Q (U' a) (T' b)-Q (U a) (T b))^2)≤2*((d:ℝ)*s+e*r):=by
 classical
 intro D E Q hD hU hE hT
 have h₁:=independent_flip_observation A B p q D T' S J d s hd hs hD hT F hrow hcol hf
 have h₂:=independent_flip_observation B A q p E U J S e r he hr hE hU (fun j i => F i j)
   hcol hrow (fun j hj i hi => hf i hi j hj)
 have heq b a:(∑ j∈E b,∑ i∈U a,F i j)=Q (U a) (E b):=j31
 simp_rw [heq] at h₂
 rw [j31] at h₂
 calc
   _≤ ∑ a∈A,∑ b∈B,p a*q b*(2*(Q (D a) (T' b))^2+2*(Q (U a) (E b))^2):=
     j6 fun a ha => j6 fun b hb =>
       j0 (nested_block_delta F _ _ _ _ (hu a ha) (ht b hb)) (j12 (hp a ha) (hq b hb))
   _=2*((∑ a∈A,∑ b∈B,p a*q b*(Q (D a) (T' b))^2)+(∑ a∈A,∑ b∈B,q b*p a*(Q (U a) (E b))^2)):=by
     rw [mul_add]; simp only [j3,← j11]
     exact j7 rfl fun a _ => j7 rfl fun b _ => by ring
   _≤_:=j0 (j63 h₁ h₂) (by norm_num)
theorem cube_quota_fourier {ι V:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (S:ι→ Finset V) (X:(ι→ Finset V)→ℂ) :
    let C:=Fintype.piFinset fun i => (S i).powerset
    let P (q:ι→ℕ):=Fintype.piFinset fun i => (S i).powersetCard (q i)
    (∑ U∈C,X U)/(C.card:ℂ) =
      ∑ q∈Fintype.piFinset (fun i => Finset.range ((S i).card+1)),
        ((∏ i,(((S i).card.choose (q i):ℝ)/2^(S i).card)):ℝ) *
          ((∑ U∈P q,X U)/((P q).card:ℂ)):=by
 intro C P
 have hc (n:ℕ) (z:ℂ):z/(n:ℂ)=((n:ℝ)⁻¹:ℝ)*z:=by push_cast; rw [j39]
 simp only [hc]
 apply Complex.ext
 · simp only [re_ofReal_mul,Complex.re_sum]
   simpa only [j39] using k264 S (fun U => (X U).re)
 · simp only [Complex.im_ofReal_mul,Complex.im_sum]
   simpa only [j39] using k264 S (fun U => (X U).im)
theorem quota_fourier_average {ι:Type*} (S B:Finset ι) (p:ι→ℝ) (f:ι→ℂ) (z:ℂ)
    (err ε:ℝ) (hp :∀ i∈S,0≤p i) (hm : ∑ i∈S,p i=1) (hz : ‖z‖≤1)
    (hf :∀ i∈S,‖f i‖≤1) (hg :∀ i∈S,i ∉ B→ ‖z-f i‖≤err)
    (he:0≤err) (hB : ∑ i∈B,p i≤ε) (hb:B ⊆ S) :
    ‖z-∑ i∈S,(p i:ℂ)*f i‖≤err+2*ε:=by
 classical
 have htotal:(∑ i∈S,(p i:ℂ))*z=z:=by rw [← ofReal_sum,hm]; simp
 rw [← htotal,j20,← j28]
 apply (norm_sum_le ..).trans
 have hl i (hi:i∈S) : ‖(p i:ℂ)*z-p i*f i‖≤p i*err+(if i∈B then 2*p i else 0):=by
   rw [← mul_sub,norm_mul,norm_real,norm_eq_abs,j19 (hp i hi)]
   by_cases hh:i∈B
   · rw [if_pos hh]
     have hh' : ‖z-f i‖≤2:=(norm_sub_le _ _).trans (by linarith [hf i hi])
     nlinarith only [j0 hh' (hp i hi),j12 (hp i hi) he]
   · simpa [hh] using j0 (hg i hi hh) (hp i hi)
 apply (j6 hl).trans
 rw [j11,← j20,hm,j56,← sum_filter]
 have hh:S.filter (·∈B)=B:=by ext i; simp only [j2]; exact ⟨And.right,fun h => ⟨hb h,h⟩⟩
 rw [hh,← j3]; linarith
theorem product_slice_marginal {ι V W:Type*} [Fintype ι] [DecidableEq ι] [DecidableEq W]
    (S:ι→ Finset V) (T:ι→ Finset W) (p:ι→ V→ℝ) (g:ι→ V→ W)
    (hg :∀ i,∀ x∈S i,g i x∈T i)
    (hm :∀ i,∀ f:W→ℝ,∑ x∈S i,p i x*f (g i x)=(∑ y∈T i,f y)/(T i).card)
    (F:(ι→ W)→ℝ) :
    (∑ x∈Fintype.piFinset S,(∏ i,p i (x i))*F (fun i => g i (x i)))=
      (∑ y∈Fintype.piFinset T,F y)/(Fintype.piFinset T).card:=by
 classical
 let w (y:ι→ W) (i:ι) (v:V):=p i v*(if g i v=y i then 1 else 0)
 have he x (hx:x∈Fintype.piFinset S) :
     (∏ i,p i (x i))*F (fun i => g i (x i))=∑ y∈Fintype.piFinset T,(∏ i,w y i (x i))*F y:=by
   have h y:(∏ i,w y i (x i))=if (fun i => g i (x i))=y then ∏ i,p i (x i) else 0:=by
     split_ifs with h
     · subst y; simp [w]
     · obtain ⟨i,hi⟩:=Function.ne_iff.mp h
       exact prod_eq_zero (j22 i) (by simp [w,hi])
   have hy:(fun i => g i (x i))∈Fintype.piFinset T:=j55.mpr fun i => hg i _ (j55.mp hx i)
   simp [h,ite_mul,hy]
 rw [j7 rfl he,j31,j62]
 apply j7 rfl
 intro y hy
 rw [← j20,← prod_univ_sum]
 have h i:(∑ v∈S i,w y i v)=((T i).card:ℝ)⁻¹:=by
   simpa only [Finset.sum_ite_eq',j55.mp hy i,if_true,one_div] using hm i (fun v => if v=y i then 1 else 0)
 simp only [h,prod_inv_distrib,card_piFinset,Nat.cast_prod,j39]
end KSSS
namespace KSSS
abbrev PairSet (V : Type*) := (Σ _ : Finset V, Finset V)
structure QuotaFlip {V : Type*} [DecidableEq V] (S : Finset V) (a b d : ℕ) where
 Ω : Finset (PairSet V)
 p : PairSet V → ℝ
 U : PairSet V → Finset V
 T : PairSet V → Finset V
 pos : ∀ o ∈ Ω, 0 ≤ p o
 mass : ∑ o ∈ Ω,p o=1
 memU : ∀ o ∈ Ω,U o ∈ S.powersetCard a
 memT : ∀ o ∈ Ω,T o ∈ S.powersetCard b
 nested : ∀ o ∈ Ω,U o ⊆ T o ∨ T o ⊆ U o
 leftLaw : SliceLaw Ω p U S a
 rightLaw : SliceLaw Ω p T S b
 diffLaw : SliceLaw Ω p (fun o => (T o \ U o) ∪ (U o \ T o)) S d
 linear : ∀ w : V → ℝ, (∑ i ∈ S,w i)=0 →
   ∑ o ∈ Ω,p o*((∑ i ∈ T o,w i)-∑ i ∈ U o,w i)^2 ≤ (d:ℝ)/S.card*∑ i ∈ S,(w i)^2
 diag : ∀ F : V → V → ℝ, (∀ i j,F i j=F j i) → (∀ i ∈ S,∑ j ∈ S,F i j=0) →
   (∀ i ∈ S,∀ j ∈ S,|F i j| ≤ 1) →
   let Q (I : Finset V) := ∑ i ∈ I,∑ j ∈ I,F i j
   ∑ o ∈ Ω,p o*(Q (T o)-Q (U o))^2 ≤ 16*(S.card:ℝ)*d+72*(d:ℝ)^3

def QuotaFlip.rev {V : Type*} [DecidableEq V] {S : Finset V} {a b d : ℕ}
    (f : QuotaFlip S a b d) : QuotaFlip S b a d where
 Ω := f.Ω
 p := f.p
 U := f.T
 T := f.U
 pos := f.pos
 mass := f.mass
 memU := f.memT
 memT := f.memU
 nested o ho := (f.nested o ho).symm
 leftLaw := f.rightLaw
 rightLaw := f.leftLaw
 diffLaw := by simpa only [Finset.union_comm] using f.diffLaw
 linear w hw := by
   convert f.linear w hw using 1
   apply j7 rfl; intro o _; ring
 diag F hs hr hf := by
   dsimp only
   convert f.diag F hs hr hf using 1
   apply j7 rfl; intro o _
   dsimp only; ring

theorem increasing_quota_flip {V : Type*} [DecidableEq V] (S : Finset V) (a d : ℕ)
    (hk : a+d ≤ S.card) (hd : 2*d ≤ S.card) : Nonempty (QuotaFlip S a (a+d) d) := by
 classical
 let Ω := (S.powersetCard (a+d)).sigma (fun U => U.powersetCard a)
 let N := (Ω.card:ℝ)
 obtain ⟨hn,hb,ha,he,_⟩ := canonical_flip_sample S a d hk
 change 0 < N at hn
 have av (g : PairSet V → ℝ) : (∑ o ∈ Ω,N⁻¹*g o)=(∑ o ∈ Ω,g o)/N := by rw [← j3,j39]
 have sub o (ho : o ∈ Ω) : o.2 ⊆ o.1 := (j5.mp (Finset.mem_sigma.mp ho).2).1
 refine ⟨⟨Ω,fun _ => N⁻¹,Sigma.snd,Sigma.fst,fun _ _ => (inv_pos.mpr hn).le,?_,?_,?_,
   fun o h => Or.inl (sub o h),fun f => (av _).trans (ha f),fun f => (av _).trans (hb f),?_,?_,?_⟩⟩
 · simp only [j23,j17,N,mul_inv_cancel₀ hn.ne']
 · intro o ho
   obtain ⟨h₁,h₂⟩ := Finset.mem_sigma.mp ho
   exact j5.mpr ⟨(sub o ho).trans (j5.mp h₁).1,(j5.mp h₂).2⟩
 · exact fun _ h => (Finset.mem_sigma.mp h).1
 · intro f
   rw [av,← he f]
   congr 1
   apply j7 rfl; intro o ho
   dsimp only
   rw [Finset.sdiff_eq_empty_iff_subset.mpr (sub o ho),Finset.union_empty]
 · intro w hw
   rw [av]
   have h := (nested_flip_moments S a d hk hd w (fun _ _ => 0) hw (by simp) (by simp) (by simp)).1
   apply j41 (le_of_eq ?_) h
   congr 1
   exact j7 rfl fun o ho => j36 (·^2) (Finset.sum_sdiff_eq_sub (sub o ho)).symm
 · intro F hs hr hf
   dsimp only
   rw [av]
   exact (nested_flip_moments S a d hk hd (fun _ => 0) F (by simp) hs hr hf).2

theorem oriented_quota_flip {V : Type*} [DecidableEq V] (S : Finset V) (a b : ℕ)
    (ha : a ≤ S.card) (hb : b ≤ S.card) (hd : 2*((a-b)+(b-a)) ≤ S.card) :
    Nonempty (QuotaFlip S a b ((a-b)+(b-a))) := by
 rcases le_total a b with h|h
 · have e : a+((a-b)+(b-a))=b := by omega
   simpa only [e] using increasing_quota_flip S a _ (e.trans_le hb) hd
 · have e : b+((a-b)+(b-a))=a := by omega
   obtain ⟨f⟩ := increasing_quota_flip S b _ (e.trans_le ha) hd
   exact ⟨by simpa only [e] using f.rev⟩
theorem complex_product_marginal {ι V W : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq W]
    (S : ι → Finset V) (T : ι → Finset W) (p : ι → V → ℝ) (g : ι → V → W)
    (hg : ∀ i,∀ x ∈ S i,g i x ∈ T i)
    (hm : ∀ i,∀ f : W → ℝ,∑ x ∈ S i,p i x*f (g i x)=(∑ y ∈ T i,f y)/(T i).card)
    (F : (ι → W) → ℂ) :
    (∑ x ∈ Fintype.piFinset S,((∏ i,p i (x i)):ℝ)*F (fun i => g i (x i)))=
      (∑ y ∈ Fintype.piFinset T,F y)/((Fintype.piFinset T).card:ℂ) := by
 rw [j39,← Complex.ofReal_natCast,← Complex.ofReal_inv]
 apply Complex.ext
 · simpa only [Complex.re_sum,Complex.re_ofReal_mul,j39] using
     product_slice_marginal S T p g hg hm (fun y => (F y).re)
 · simpa only [Complex.im_sum,Complex.im_ofReal_mul,j39] using
     product_slice_marginal S T p g hg hm (fun y => (F y).im)

theorem quota_pair_transfer {ι V : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι] [DecidableEq V]
    (S : Finset V) (a b : ι → ℕ) (w : ι → V → ℝ) (F : ι → ι → V → V → ℝ)
    (ha : ∀ i,a i≤S.card) (hb : ∀ i,b i≤S.card)
    (hw : ∀ i,∑ v ∈ S,w i v=0) (hs : ∀ i x y,F i i x y=F i i y x)
    (hr : ∀ i j,∀ x ∈ S,∑ y ∈ S,F i j x y=0) (hc : ∀ i j,∀ y ∈ S,∑ x ∈ S,F i j x y=0)
    (hf : ∀ i j,∀ x ∈ S,∀ y ∈ S,|F i j x y|≤1) (c t L Q : ℝ) :
    let d i := (a i-b i)+(b i-a i)
    let lin i (U : Finset V) := ∑ x ∈ U,w i x
    let quad i j (U B : Finset V) := ∑ x ∈ U,∑ y ∈ B,F i j x y
    let X (U : ι → Finset V) := c+∑ i,lin i (U i)+∑ i,∑ j,quad i j (U i) (U j)
    let cf (q : ι → ℕ) :=
      let A := Fintype.piFinset fun i => S.powersetCard (q i)
      (∑ u ∈ A,phase (t*X u))/(A.card:ℂ)
    (∀ i,2*d i≤S.card) → (∀ i,(d i:ℝ)/S.card*∑ v ∈ S,(w i v)^2 ≤ L) →
    (∀ i,16*(S.card:ℝ)*d i+72*(d i:ℝ)^3 ≤ Q) →
    (∀ i j,i≠j → 2*((d i:ℝ)*b j+d j*a i) ≤ Q) →
    let m : ℝ := Fintype.card ι; ‖cf b-cf a‖ ≤ 2*|t| *Real.sqrt ((m+m^2)*(m*L+m^2*Q)) := by
 classical
 intro d lin quad X cf hd hl hq hq' m
 let f i := Classical.choice (oriented_quota_flip S (a i) (b i) (ha i) (hb i) (hd i))
 let u i := (f i).U
 let v i := (f i).T
 let l i o := lin i (v i o)-lin i (u i o)
 let q i j o z := quad i j (v i o) (v j z)-quad i j (u i o) (u j z)
 have h := product_quadratic_phase_transfer (fun i => (f i).Ω) (fun i => (f i).p)
   (fun i => (f i).pos) (fun i => (f i).mass) l q
   (fun x => X (fun i => v i (x i))) (fun x => X (fun i => u i (x i))) L Q
   (fun x _ => by simp only [X,l,q,j28]; ring)
   (fun i => ((f i).linear (w i) (hw i)).trans (hl i))
   (fun i => ((f i).diag (F i i) (hs i) (hr i i) (hf i i)).trans (hq i)) (by
     intro i j hij
     exact (independent_nested_block_delta (f i).Ω (f j).Ω (f i).p (f j).p (u i) (v i)
       (u j) (v j) (F i j) (f i).pos (f j).pos (f i).nested (f j).nested S S (d i) (d j)
       (a i) (b j) (by have := hd i; omega) (by have := hd j; omega) (ha i) (hb j)
       (hr i j) (hc i j) (hf i j) (f i).diffLaw (f i).leftLaw (f j).diffLaw (f j).rightLaw).trans (hq' i j hij)) t
 have hv := complex_product_marginal (fun i => (f i).Ω) (fun i => S.powersetCard (b i))
   (fun i => (f i).p) v (fun i => (f i).memT) (fun i => (f i).rightLaw) (fun x => phase (t*X x))
 have hu := complex_product_marginal (fun i => (f i).Ω) (fun i => S.powersetCard (a i))
   (fun i => (f i).p) u (fun i => (f i).memU) (fun i => (f i).leftLaw) (fun x => phase (t*X x))
 change _=cf b at hv
 change _=cf a at hu
 rw [← hv,← hu]; exact h
theorem cutoff_budget {c ν δ : ℝ} (hv : 0<ν) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ σ : ℝ, 0<σ → σ ≤ (n:ℝ)^(101/100:ℝ) →
    let T := (n:ℝ)^(-31/32:ℝ)
    let lo := (n:ℝ)^(-1/8:ℝ)
    let hi := (n:ℝ)^(-2:ℝ)
    0<T ∧ T≤ν ∧ Real.pi/(c*n)^2≤δ/σ ∧
      2*T*lo+2*ν*hi-2*T*hi+Real.pi/(c*n)^2/T≤δ/σ := by
 have absorb (a K : ℝ) (ha : a < -101/100) :
     ∀ᶠ n : ℕ in atTop,K*(n:ℝ)^a≤δ/4*(n:ℝ)^(-101/100:ℝ) := by
   filter_upwards [k140 ha (4*K/δ)] with n h
   calc
     K*(n:ℝ)^a = δ/4*((4*K/δ)*(n:ℝ)^a) := by field_simp
     _ ≤ _ := j0 h (by positivity)
 filter_upwards [eventually_ge_atTop 1,k140 (a := -31/32) (b := 0) (by norm_num) (1/ν),
   absorb (-35/32) 2 (by norm_num),absorb (-2) (2*ν) (by norm_num),
   absorb (-2) (Real.pi/c^2) (by norm_num),absorb (-33/32) (Real.pi/c^2) (by norm_num)] with n hn hT hL hH hd ht
 intro σ hs hσ T lo hi
 have hN : 0 < (n:ℝ) := by exact_mod_cast hn
 have h₁ : (n:ℝ)^(-101/100:ℝ) ≤ σ⁻¹ := by
   rw [show (-101/100:ℝ)= -(101/100:ℝ) by norm_num,Real.rpow_neg hN.le]
   exact inv_anti₀ hs hσ
 have h₂ := j0 h₁ hδ.le
 rw [← div_eq_mul_inv] at h₂
 have h₃ : Real.pi/(c*n)^2=Real.pi/c^2*(n:ℝ)^(-2:ℝ) := by
   rw [Real.rpow_neg hN.le,Real.rpow_two,j50]; ring
 have h₄ : Real.pi/(c*n)^2/T=Real.pi/c^2*(n:ℝ)^(-33/32:ℝ) := by
   rw [h₃,mul_div_assoc,← Real.rpow_sub hN]; norm_num
 have h₅ : 2*T*lo=2*(n:ℝ)^(-35/32:ℝ) := by
   rw [j24,← j34 hN]; norm_num
 have hpos : 0<T := j21 hN _
 have hhi : 0≤hi := j27 hN.le _
 rw [one_div,j60,Real.rpow_zero,← div_eq_mul_inv,div_le_one hv] at hT
 refine ⟨hpos,hT,?_,?_⟩
 · rw [h₃]; linarith only [hd,h₂,j12 hδ.le (j27 hN.le (-101/100))]
 · rw [h₄,h₅]
   change 2*(n:ℝ)^(-35/32:ℝ)+(2*ν)*(n:ℝ)^(-2:ℝ)-2*T*hi+_≤_
   linarith only [hL,hH,ht,h₂,j12 hpos.le hhi,j12 hδ.le (j27 hN.le (-101/100))]
open Matrix in
theorem sign_block_coordinates {m k : ℕ} (w : Fin m × Fin k → ℝ)
    (F : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ) (U : Fin m → Finset (Fin k))
    (hw : ∀ i,∑ j,w (i,j)=0) (hr : ∀ p j,∑ t,F p (j,t)=0)
    (hc : ∀ i q,∑ t,F (i,t) q=0) :
    let x (p : Fin m × Fin k) : ℝ := if p.2 ∈ U p.1 then 1 else -1
    (w ⬝ᵥ x)+(x ⬝ᵥ F *ᵥ x)=
      (∑ i,∑ j ∈ U i,2*w (i,j))+∑ i,∑ j,∑ a ∈ U i,∑ b ∈ U j,4*F (i,a) (j,b) := by
 classical
 intro x
 have hl : w ⬝ᵥ x = ∑ i,∑ j ∈ U i,2*w (i,j) := by
   rw [dotProduct,j58]
   apply j7 rfl; intro i _
   rw [← j3]
   exact centered_sign_sum (U i) (fun j => w (i,j)) (hw i)
 rw [hl]; congr 1
 simp only [dotProduct,Matrix.mulVec,j58,j3]
 apply j7 rfl; intro i _
 rw [j31]
 apply j7 rfl; intro j _
 simp only [← j3]
 convert centered_block_sign_sum (U i) (U j) (fun a b => F (i,a) (j,b))
   (fun a => hr (i,a) j) (fun b => hc i (j,b)) using 1
 apply j7 rfl; intro a _
 rw [j60]
open Matrix WithLp
open scoped InnerProductSpace
theorem signed_spectral_scale {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (hF : F.IsHermitian) {h : ℝ}
    (tail : ∀ I : Finset ι,I.card≤8 → 2*h^2≤∑ i ∈ Iᶜ,(hF.eigenvalues i)^2)
    (hf : ∀ i j,|F i j|≤1) :
    ∃ s : ℝ,(s=1 ∨ s= -1) ∧ (∃ j,∀ i,|hF.eigenvalues i|≤ s*hF.eigenvalues j) ∧
    ∀ (w : ι → ℝ) (L : ℝ), (∀ i,|w i|≤L) →
    let a i := ⟪toLp 2 w,hF.eigenvectorBasis i⟫_ℝ
    let V := ∑ i,((a i)^2+2*(hF.eigenvalues i)^2)
    let σ := Real.sqrt V
    h≤σ ∧ σ^2=V ∧ σ^2≤Fintype.card ι*L^2+2*(Fintype.card ι:ℝ)^2 := by
 classical
 obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |hF.eigenvalues i|) Finset.univ_nonempty
 let s : ℝ := if 0≤hF.eigenvalues j then 1 else -1
 have hsj : s*hF.eigenvalues j=|hF.eigenvalues j| := by
   dsimp [s]; split_ifs with he <;> simp [j19,abs_of_neg,he,lt_of_not_ge]
 refine ⟨s,by dsimp [s]; split <;> simp,⟨j,fun i => hsj ▸ hj i (j22 i)⟩,?_⟩
 intro w L hw a V σ
 have he : V=(∑ i,(w i)^2)+2*∑ i,∑ j,(F i j)^2 := gaussian_eigen_variance F hF w
 have hn : 0≤V := by dsimp [V]; positivity
 have hv : σ^2=V := j70 hn
 have hl : 2*h^2≤∑ i,(hF.eigenvalues i)^2 := by simpa using tail ∅ (by simp)
 have hle : 2*(∑ i,(hF.eigenvalues i)^2)≤V := by
   dsimp only [V]; rw [j11,← j3]; exact le_add_of_nonneg_left (by positivity)
 have hrow i : (∑ j,(F i j)^2) ≤ Fintype.card ι := by
   simpa using j6 (s := Finset.univ) fun j _ =>
     (show (F i j)^2≤(1:ℝ) by simpa using j14 (j16 _) (hf i j) 2)
 have hsum : (∑ i,∑ j,(F i j)^2) ≤ (Fintype.card ι:ℝ)^2 := by
   simpa [sq] using j6 (s := Finset.univ) fun i _ => hrow i
 have hlin : (∑ i,(w i)^2) ≤ Fintype.card ι*L^2 := by
   simpa using j6 (s := Finset.univ) fun i _ =>
     (show (w i)^2≤L^2 by simpa using j14 (j16 _) (hw i) 2)
 exact ⟨by nlinarith only [hl,hle,hv,j48 V],hv,by linarith only [hv,he,hsum,hlin]⟩
def bucket_sections {m k : ℕ} : Finset (Fin m × Fin k) ≃ (Fin m → Finset (Fin k)) where
 toFun U i := Finset.univ.filter fun j => (i,j) ∈ U
 invFun u := Finset.univ.filter fun p => p.2 ∈ u p.1
 left_inv U := by ext p; simp
 right_inv u := by funext i; ext j; simp

theorem cube_slice_compare {m k : ℕ} (hk : 0<k) (r : ℝ) (hr : 0≤r)
    (X : (Fin m → Finset (Fin k)) → ℝ) (q : Fin m → ℕ) (t ε : ℝ) (hε : 0≤ε) :
    let S := (Finset.univ : Finset (Fin k))
    let A (a : Fin m → ℕ) := Fintype.piFinset fun i => S.powersetCard (a i)
    let cf a := (∑ u ∈ A a,phase (t*X u))/((A a).card:ℂ)
    (∀ b : Fin m → ℕ,(∀ i,b i≤k) → (∀ i,|(b i:ℝ)-(k:ℝ)/2|<r) → ‖cf q-cf b‖≤ε) →
    ‖cf q-(∑ U : Finset (Fin m × Fin k),phase (t*X (bucket_sections U)))/(2:ℂ)^(m*k)‖ ≤
      ε+2*(2*m*Real.exp (-(2*r)^2/(2*k))) := by
 classical
 intro S A cf hg
 let R := Fintype.piFinset fun _ : Fin m => Finset.range (k+1)
 let bad (a : Fin m → ℕ) := ∃ i,r≤|(a i:ℝ)-(k:ℝ)/2|
 let B := R.filter bad
 let p (a : Fin m → ℕ) := ∏ i, ((k.choose (a i):ℝ)/2^k)
 let E := Fintype.piFinset fun _ : Fin m => S.powerset
 have he : E=Finset.univ := by ext; simp [E,S]
 have ec : E.card=2^(m*k) := by simp [E,S,← pow_mul,Nat.mul_comm]
 have rq b (hb : b∈R) i : b i≤k := by have := j61.mp (j55.mp hb i); omega
 have ac a (ha : a∈R) : 0<((A a).card:ℝ) := by
   apply j66.mpr
   dsimp only [A]; rw [card_piFinset]; apply Finset.prod_pos
   intro i _; simpa [S] using j51 (rq a ha i)
 have mu (g : (Fin m → ℕ) → ℝ) :
     (∑ u ∈ E,g (fun i => (u i).card))/(E.card:ℝ)=∑ a ∈ R,p a*g a := by
   have h := k264 (fun _ : Fin m => S) (fun u => g (fun i => (u i).card))
   simp only [S,j47,j44] at h
   apply h.trans
   apply j7 rfl; intro a ha
   congr 1
   have eq u (hu : u∈A a) : (fun i => (u i).card)=a :=
     funext fun i => (j5.mp (j55.mp hu i)).2
   change (∑ u ∈ A a,g (fun i => (u i).card))/((A a).card:ℝ)=g a
   rw [j7 rfl (fun u hu => j36 g (eq u hu)),j23,j17]
   field_simp [(ac a ha).ne']
 have pm : ∑ a ∈ R,p a=1 := by
   simpa [ec] using (mu (fun _ => 1)).symm
 have tb : ∑ a ∈ B,p a≤2*m*Real.exp (-(2*r)^2/(2*k)) := by
   have h := mu (fun a => if bad a then 1 else 0)
   simp only [mul_ite,j43,j73] at h
   rw [show (∑ a ∈ B,p a)=∑ a ∈ R,if bad a then p a else 0 from Finset.sum_filter ..,← h,ec,he] 
   have h' := bucket_cube_tail (m := m) hk r hr
   rw [← (bucket_sections (m := m) (k := k)).sum_comp (fun u => if bad (fun i => (u i).card) then (1:ℝ) else 0)]
   rw [Finset.sum_boole (fun U : Finset (Fin m × Fin k) => bad (fun i => (bucket_sections U i).card)) Finset.univ]
   have he : Finset.univ.filter (fun U : Finset (Fin m × Fin k) => bad (fun i => (bucket_sections U i).card)) =
       Finset.univ.filter (fun U => ∃ i,r≤|((Finset.univ.filter fun j => (i,j)∈U).card:ℝ)-(k:ℝ)/2|) := by
     ext U; simp only [j2,j22,true_and]; rfl
   rw [he]; simpa only [Nat.cast_pow,j72] using h'
 have bound a : ‖cf a‖≤1 := by
   dsimp only [cf]; rw [norm_div,Complex.norm_natCast]
   by_cases hn : (A a).card=0
   · simp [hn]
   apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr
   apply (norm_sum_le ..).trans
   simp only [phase,norm_exp_ofReal_mul_I,j23,j17,j43,le_refl]
 have h := quota_fourier_average R B p cf (cf q) ε _ (fun i _ => Finset.prod_nonneg fun _ _ => by positivity)
   pm (bound q) (fun i _ => bound i) (fun b hb h => hg b (rq b hb) (by
     have hn : ¬bad b := fun hh => h (j2.mpr ⟨hb,hh⟩)
     exact fun i => lt_of_not_ge fun hh => hn ⟨i,hh⟩)) hε tb (j18 ..)
 have heq := cube_quota_fourier (fun _ : Fin m => S) (fun u => phase (t*X u))
 simp only [S,j47,j44] at heq
 change (∑ u ∈ E,phase (t*X u))/(E.card:ℂ)=_ at heq
 rw [ec,he,Nat.cast_pow,j72] at heq
 rw [← (bucket_sections (m := m) (k := k)).sum_comp (fun u => phase (t*X u))] at heq
 rw [heq]; exact h
theorem slice_cube_at_cutoff :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, [Nontrivial (Fin m)] → 0<k → k≤n → 4*(n:ℝ)^(51/100:ℝ)≤k →
    (m:ℝ)≤(n:ℝ)^(1/1000:ℝ) → ∀ (a : Fin m → ℕ) (w : Fin m → Fin k → ℝ)
    (F : Fin m → Fin m → Fin k → Fin k → ℝ) (c t : ℝ),
    (∀ i,a i≤k ∧ |(a i:ℝ)-(k:ℝ)/2|≤(n:ℝ)^(51/100:ℝ)) →
    (∀ i,∑ v,w i v=0) → (∀ i v,|w i v|≤(n:ℝ)^(51/100:ℝ)) →
    (∀ i x y,F i i x y=F i i y x) → (∀ i j x,∑ y,F i j x y=0) →
    (∀ i j y,∑ x,F i j x y=0) → (∀ i j x y,|F i j x y|≤1) →
    |t|≤2*Real.pi*(n:ℝ)^(-31/32:ℝ) →
    let X (U : Fin m → Finset (Fin k)) := c+(∑ i,∑ v ∈ U i,w i v)+
      ∑ i,∑ j,∑ x ∈ U i,∑ y ∈ U j,F i j x y
    let A := Fintype.piFinset fun i => Finset.univ.powersetCard (a i)
    ‖(∑ u ∈ A,phase (t*X u))/(A.card:ℂ)-
      (∑ U : Finset (Fin m × Fin k),phase (t*X (bucket_sections U)))/(2:ℂ)^(m*k)‖≤(n:ℝ)^(-3/20:ℝ) := by
 filter_upwards [eventually_ge_atTop 1,k140 (a := 153/100) (b := 8/5) (by norm_num) 608,
   k140 (a := -31/32+2/1000+4/5) (b := -3/20) (by norm_num) (16*Real.pi),
   k140 (a := 1/1000-2) (b := -3/20) (by norm_num) 8,
   k243 (a := 1/50) (by norm_num) (d := 2) (by norm_num) (L := 2) (by norm_num)] with n hn hK hsmall htail hexp
 intro m k _ hk hkn hnear hm a w F c t ha hw hwb hs hr hc hf ht X A
 let N : ℝ := n
 let r := N^(51/100:ℝ)
 let K := N^(8/5:ℝ)
 have hN : 1≤N := by dsimp [N]; exact_mod_cast hn
 have hN' : 0<N := by positivity
 have hkr : 0<(k:ℝ) := by exact_mod_cast hk
 have hkN : (k:ℝ)≤N := by dsimp [N]; exact_mod_cast hkn
 have hr' : 0≤r := by positivity
 have hpow (u v : ℝ) (h : u≤v) : N^u≤N^v := j10 hN h
 have powr (j : ℕ) : r^j=N^(51/100*(j:ℝ)) := by rw [← j35,← j59 hN'.le]
 have nr : N*r≤N^(153/100:ℝ) := by
   calc
     N*r=N^(151/100:ℝ) := by rw [show (151/100:ℝ)=1+51/100 by norm_num,j34 hN',Real.rpow_one]
     _≤_ := hpow _ _ (by norm_num)
 have hcub : r^3=N^(153/100:ℝ) := by rw [powr]; norm_num
 have hK' : 608*N^(153/100:ℝ)≤K := hK
 let err := 2*|t| *Real.sqrt (((m:ℝ)+m^2)*(m*K+m^2*K))
 have he : 0≤err := by positivity
 refine (cube_slice_compare hk r hr' X a t err he ?_).trans ?_
 · intro b hb hgood
   let d i := (a i-b i)+(b i-a i)
   have hd i : (d i:ℝ)≤2*r := by
     have ee : (d i:ℝ)=|(a i:ℝ)-b i| := by
       dsimp [d]; rcases le_total (a i) (b i) with hh|hh
       · rw [Nat.sub_eq_zero_of_le hh,Nat.zero_add,Nat.cast_sub hh,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hh))]; ring
       · rw [Nat.sub_eq_zero_of_le hh,Nat.add_zero,Nat.cast_sub hh,j19 (j46.mpr (by exact_mod_cast hh))]
     rw [ee]
     calc
       _≤|(a i:ℝ)-(k:ℝ)/2|+|(k:ℝ)/2-b i| := abs_sub_le .. 
       _≤2*r := by rw [abs_sub_comm _ (b i:ℝ)]; linarith only [(ha i).2,hgood i]
   have hd' i : 2*d i≤k := by exact_mod_cast (show 2*(d i:ℝ)≤k by linarith only [hd i,hnear])
   have hlin i : (d i:ℝ)/k*∑ v,(w i v)^2 ≤ K := by
     have hh : (∑ v,(w i v)^2)≤k*r^2 := by
       simpa using j6 (s := Finset.univ) fun v _ =>
         (show (w i v)^2≤r^2 by simpa using j14 (j16 _) (hwb i v) 2)
     apply (j0 hh (by positivity : 0≤(d i:ℝ)/k)).trans
     have e : (d i:ℝ)/k*(k*r^2)=d i*r^2 := by field_simp
     rw [e]
     apply (j1 (hd i) (j8 _)).trans
     nlinarith only [hK',hcub,hr',j45 hr' 3]
   have hdiag i : 16*(k:ℝ)*d i+72*(d i:ℝ)^3≤K := by
     have h₁ := j25 hkN (hd i) (j4 _) hN'.le
     have h₂ := j14 (j4 _) (hd i) 3
     nlinarith only [h₁,h₂,nr,hcub,hK']
   have h := quota_pair_transfer Finset.univ b a w F (by simpa using hb) (by simpa using fun i => (ha i).1)
     hw hs (fun i j x _ => hr i j x) (fun i j y _ => hc i j y) (fun i j x _ y _ => hf i j x y)
     c t K K
   simp only [j47,j44,add_comm (b _-a _) (a _-b _)] at h
   apply h hd' hlin hdiag
   intro i j _
   have h₁ := j25 (hd i) (show (a j:ℝ)≤N by dsimp [N]; exact_mod_cast ((ha j).1).trans hkn) (j4 _) (by positivity)
   have h₂ := j25 (hd j) (show (b i:ℝ)≤N by dsimp [N]; exact_mod_cast (hb i).trans hkn) (j4 _) (by positivity)
   nlinarith only [h₁,h₂,nr,hK',j27 hN'.le (153/100:ℝ)]
 · have hr2 : r^2=N^(1/50:ℝ)*N := by rw [powr,← Real.rpow_add_one hN'.ne']; norm_num
   have hdec : Real.exp (-(2*r)^2/(2*k))≤N^(-(2:ℝ)) := by
     apply LE.le.trans (Real.exp_le_exp.mpr ?_) hexp
     apply (j15 (by positivity)).mpr
     nlinarith only [hr2,j0 hkN (j27 hN'.le (1/50:ℝ))]
   have tail := j25 hm hdec (Real.exp_pos _).le (j27 hN'.le _)
   have tail' : 8*((m:ℝ)*Real.exp (-(2*r)^2/(2*k)))≤N^(-3/20:ℝ) := by
     apply (j0 tail (by norm_num : 0≤(8:ℝ))).trans
     rwa [← j34 hN']
   have mk : (m:ℝ)+m^2≤2*N^(2/1000:ℝ) := by
     have e : (N^(1/1000:ℝ))^2=N^(2/1000:ℝ) := by rw [← j35,← j59 hN'.le]; norm_num
     linarith only [j14 (j4 _) hm 2,e,hm,hpow (1/1000) (2/1000) (by norm_num)]
   have hrt : Real.sqrt (((m:ℝ)+m^2)*(m*K+m^2*K))=((m:ℝ)+m^2)*N^(4/5:ℝ) := by
     rw [← Real.sqrt_sq (by positivity : 0≤((m:ℝ)+m^2)*N^(4/5:ℝ))]
     congr 1
     have hh : (N^(4/5:ℝ))^2=K := by rw [← j35,← j59 hN'.le]; dsimp [K]; norm_num
     rw [j50,hh]; ring
   have hsmall' : 2*err≤N^(-3/20:ℝ) := by
     dsimp [err]; rw [hrt]
     have h := j25 ht mk (by positivity) (by positivity)
     have h' := j1 h (j27 hN'.le (4/5:ℝ))
     change 16*Real.pi*N^(-31/32+2/1000+4/5:ℝ)≤_ at hsmall
     rw [j34 hN',j34 hN'] at hsmall
     linarith only [h',hsmall]
   linarith only [hsmall',tail']
open MeasureTheory ProbabilityTheory Matrix
theorem matrix_zero_diag_compare {ι : Type*} [Fintype ι] [Nonempty ι] (F : Matrix ι ι ℝ)
    (hd : ∀ i,F i i=0) (hf : ∀ i j,|F i j|≤1) (w : ι → ℝ) (L c t : ℝ) (hw : ∀ i,|w i|≤L) :
    let X (x : ι → ℝ) := c+∑ i,(w i+∑ j,F i j*x j)*x i
    let J (μ : Measure ℝ) := ∫ x,phase (t*X x) ∂Measure.pi (fun _ => μ)
    ‖J fairSignLaw-J (gaussianReal 0 1)‖ ≤
      16*t^4*Fintype.card ι*(L^4+15*(4*(Fintype.card ι:ℝ))^2) := by
 classical
 intro X J
 obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
 let e : Fin (n+1) ≃ ι := (Fintype.equivFinOfCardEq hn).symm
 let M (i j : Fin (n+1)) := F (e i) (e j)
 let v i := w (e i)
 let Y (x : Fin (n+1) → ℝ) := c+∑ i,(v i+∑ j,M i j*x j)*x i
 have hJ (μ : Measure ℝ) [IsProbabilityMeasure μ] :
     J μ=∫ x,phase (t*Y x) ∂Measure.pi (fun _ => μ) := by
   let g := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
   have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) e).integral_comp g.measurableEmbedding (fun x => phase (t*X x))
   dsimp only [J]; rw [← h]
   apply integral_congr_ae
   filter_upwards with x
   have hg i : g x (e i)=x i := MeasurableEquiv.piCongrLeft_apply_apply .. 
   change phase (t*X (g x))=phase (t*Y x)
   congr 2
   dsimp only [X,Y]
   rw [← e.sum_comp (fun i => (w i+∑ j,F i j*g x j)*g x i)]
   congr 1
   apply j7 rfl; intro i _
   rw [hg,← e.sum_comp (fun j => F (e i) j*g x j)]
   simp only [hg,M,v]
 rw [hJ,hJ]
 have h := gaussian_transfer_for_matrix M (fun i => hd (e i)) v c t
 apply h.trans
 rw [j24 (16*t^4)]
 apply j0 _ (by positivity)
 rw [hn,Nat.cast_succ]
 have hb i : (∑ j,(M i (Fin.succAbove i j)+M (Fin.succAbove i j) i)^2)≤4*((n:ℝ)+1) := by
   have hh (j : Fin n) : (M i (Fin.succAbove i j)+M (Fin.succAbove i j) i)^2 ≤ 4 := by
     have h := (abs_add_le (M i _) (M _ i)).trans (j63 (hf (e i) (e (i.succAbove j))) (hf (e (i.succAbove j)) (e i)))
     nlinarith only [j14 (j16 _) h 2,sq_abs (M i (i.succAbove j)+M (i.succAbove j) i)]
   have h := j6 (s := Finset.univ) fun j _ => hh j
   simp only [j23,j17,j47,j44] at h
   linarith
 have hh := j6 (s := Finset.univ) fun i _ =>
   j63 (show (v i)^4≤L^4 by simpa only [v,show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs] using j14 (j16 _) (hw (e i)) 4)
     (j0 (j14 (by positivity) (hb i) 2) (by norm_num : (0:ℝ)≤15))
 simpa only [j23,j17,j47,j44,j71,Nat.cast_one] using hh

theorem full_matrix_compare {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) (hf : ∀ i j,|F i j|≤1) (w : ι → ℝ) (L c t : ℝ) (hw : ∀ i,|w i|≤L) :
    let X (x : ι → ℝ) := c+(w ⬝ᵥ x)+(x ⬝ᵥ F *ᵥ x)
    let x (U : Finset ι) (i : ι) : ℝ := if i∈U then 1 else -1
    let d : ℝ := Fintype.card ι
    ‖(∑ U,phase (t*X (x U)))/(2:ℂ)^Fintype.card ι-
      ∫ y,phase (t*X y) ∂Measure.pi (fun _ => gaussianReal 0 1)‖ ≤
      16*t^4*d*(L^4+15*(4*d)^2)+2*|t| *Real.sqrt (2*d) := by
 classical
 intro X x d
 let M : Matrix ι ι ℝ := fun i j => if i=j then 0 else F i j
 let Y (z : ι → ℝ) := c+F.trace+∑ i,(w i+∑ j,M i j*z j)*z i
 let D (z : ι → ℝ) := ∑ i,F i i*((z i)^2-1)
 have he z : Y z+D z=X z := by
   have h i : (∑ j,M i j*z j)+F i i*z i=∑ j,F i j*z j := by
     have ee : F i i*z i=∑ j,if i=j then F i j*z j else 0 := by simp
     rw [ee,← j11]
     apply j7 rfl; intro j _
     by_cases hh : i=j <;> simp [M,hh]
   dsimp only [Y,X,D,trace,dotProduct,Matrix.mulVec,diag_apply]
   simp only [add_assoc,← j11]
   apply j36 (c+·)
   apply j7 rfl; intro i _
   rw [← h i]; ring
 have hx U : Y (x U)=X (x U) := by
   rw [← he]; suffices D (x U)=0 by rw [this,add_zero]
   apply Finset.sum_eq_zero; intro i _; dsimp [x]; split <;> ring
 have hz := matrix_zero_diag_compare M (by simp [M]) (fun i j => by by_cases h : i=j <;> simp [M,h,hf])
   w L (c+F.trace) t hw
 have hreal := fair_sign_integral (fun z => phase (t*Y z))
 have hd : 2*(∑ i,(F i i)^2)≤(Real.sqrt (2*d))^2 := by
   rw [j70 (by positivity)]
   apply j0 _ (by norm_num)
   simpa [d] using j6 (s := Finset.univ) fun i _ =>
     (show (F i i)^2≤1 by simpa using j14 (j16 _) (hf i i) 2)
 have hd' : 0<d := by dsimp [d]; exact_mod_cast Fintype.card_pos
 have hg := gaussian_diagonal_correction (fun i => F i i) Y (by dsimp [Y]; fun_prop) t (Real.sqrt_pos.mpr (by positivity)) hd
 have hY : (∑ U,phase (t*X (x U)))/(2:ℂ)^Fintype.card ι=∫ z,phase (t*Y z) ∂Measure.pi (fun _ => fairSignLaw) := by
   change (∫ z,phase (t*Y z) ∂Measure.pi (fun _ => fairSignLaw))=(∑ U,phase (t*Y (x U)))/(2:ℂ)^Fintype.card ι at hreal
   rw [hreal]; simp only [hx]
 rw [hY]
 have hh : ‖(∫ y,phase (t*Y y) ∂Measure.pi (fun _ => gaussianReal 0 1))-
     ∫ y,phase (t*X y) ∂Measure.pi (fun _ => gaussianReal 0 1)‖ ≤ 2*|t| *Real.sqrt (2*d) := by
   simp_rw [← he]; exact hg
 exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (j63 hz hh)
theorem resample_coordinate {ι V : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (S : ι → Finset V) (i : ι) (f : (ι → V) → ℂ) :
    let A := Fintype.piFinset S
    (∑ u ∈ A,∑ v ∈ S i,f (Function.update u i v))=(S i).card*∑ u ∈ A,f u := by
 classical
 intro A
 let swap (p : (ι → V) × V) := (Function.update p.1 i p.2,p.1 i)
 have inv p : swap (swap p)=p := by
   obtain ⟨u,v⟩ := p
   simp [swap,Function.update_idem]
 have mem p (hp : p∈A ×ˢ S i) : swap p∈A ×ˢ S i := by
   obtain ⟨hu,hv⟩ := j49.mp hp
   refine j49.mpr ⟨j55.mpr fun j => ?_,j55.mp hu i⟩
   by_cases h : j=i
   · subst j; simpa [swap] using hv
   · simpa [swap,Function.update_of_ne h] using j55.mp hu j
 have h : (∑ p ∈ A ×ˢ S i,f (swap p).1)=∑ p ∈ A ×ˢ S i,f p.1 :=
   sum_bij' (fun p _ => swap p) (fun p _ => swap p) mem mem (fun p _ => inv p) (fun p _ => inv p) (fun _ _ => rfl)
 simpa only [Finset.sum_product,swap,j23,j17,j3] using h

set_option maxHeartbeats 800000 in
theorem graph_slice_high {C : ℝ} (hC : 0<C) :
    ∃ ν : ℝ,0<ν ∧ ∀ᶠ n : ℕ in atTop,∀ G : SimpleGraph (Fin n),RamseyGraph G C n →
      ∀ m k : ℕ,(n:ℝ)^(99/100:ℝ)≤k → ∀ (i : Fin m) (e : Fin m × Fin k ↪ Fin n)
      (q : Fin m → ℕ),(∀ j,q j≤k) → (k:ℝ)/100≤q i → (q i:ℝ)≤(1-1/100:ℝ)*k →
      ∀ (P : Finset (Fin n)),(∀ p,e p∉P) → ∀ (w : Fin n → ℕ) (z : ℕ) (x t : ℝ),
      (n:ℝ)^(-31/32:ℝ)≤|t| → |t|≤ν →
      let A := Fintype.piFinset fun j => Finset.univ.powersetCard (q j)
      let V (u : Fin m → Finset (Fin k)) := (k62 G w z (P ∪ ((bucket_sections.symm u).map e)):ℝ)
      ‖(∑ u ∈ A,phase (-2*Real.pi*t*(V u-x)))/(A.card:ℂ)‖≤(n:ℝ)^(-(2:ℝ)) := by
 classical
 obtain ⟨ν,hν,H⟩ := ramsey_bucket_high_frequency (a := 99/100) (η := 1/100) (M := 2)
   hC (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 refine ⟨ν/(2*Real.pi),by positivity,?_⟩
 filter_upwards [H,eventually_ge_atTop 1] with n hn hn1
 intro G hG m k hk i e q hq hlo hhi P hP w z x t hT ht A V
 let f : Fin k ↪ Fin n := ⟨fun j => e (i,j),fun a b h => j36 Prod.snd (e.injective h)⟩
 let g := SimpleGraph.Embedding.comap f G
 let B (u : Fin m → Finset (Fin k)) := P ∪ ((bucket_sections.symm (Function.update u i ∅)).map e)
 let S (j : Fin m) := (Finset.univ : Finset (Fin k)).powersetCard (q j)
 have ha : 0<(A.card:ℝ) := by
   apply j66.mpr; dsimp only [A]; rw [card_piFinset]
   apply Finset.prod_pos; intro j _; simpa using j51 (hq j)
 have hb : 0<((S i).card:ℝ) := by exact_mod_cast (show 0<(S i).card by simpa [S] using j51 (hq i))
 have hex u j : f j∉B u := by
   intro h
   rcases j37.mp h with h|h
   · exact hP (i,j) h
   · obtain ⟨p,hp,eq⟩ := j33.mp h
     have hh : p=(i,j) := e.injective eq
     subst p; simp [bucket_sections] at hp
 have hid u v : B u ∪ v.map f=P ∪ ((bucket_sections.symm (Function.update u i v)).map e) := by
   ext p
   by_cases hp : p∈P
   · simp [B,hp]
   · simp only [B,j37,hp,false_or,j33]
     constructor
     · rintro (⟨⟨j,b⟩,hj,rfl⟩|⟨a,ha,rfl⟩)
       · refine ⟨(j,b),?_,rfl⟩
         by_cases hh : j=i
         · subst j; simp [bucket_sections] at hj
         · simpa [bucket_sections,Function.update_of_ne hh] using hj
       · exact ⟨(i,a),by simpa [bucket_sections] using ha,rfl⟩
     · rintro ⟨⟨j,b⟩,hj,rfl⟩
       by_cases hh : j=i
       · subst j; exact Or.inr ⟨b,by simpa [bucket_sections] using hj,rfl⟩
       · exact Or.inl ⟨(j,b),by simpa [bucket_sections,Function.update_of_ne hh] using hj,rfl⟩
 let τ := -2*Real.pi*t
 have hτ : |τ|=2*Real.pi*|t| := by simp [τ,j57,j32 Real.pi_pos]
 have hπ : 1≤2*Real.pi := by linarith [Real.pi_gt_three]
 have ht' : (n:ℝ)^((99/100:ℝ)*(-1+1/100))≤|τ| := by
   rw [hτ]; apply (j10 (by exact_mod_cast hn1) (by norm_num : (99/100:ℝ)*(-1+1/100)≤ -31/32)).trans
   exact hT.trans (le_mul_of_one_le_left (j16 _) hπ)
 have hh := hn G hG g hk (q i) (by linarith only [hlo]) hhi τ ht'
   (by rw [hτ,j60]; exact (j42 (by positivity)).mp ht) w z A
   (fun _ => (A.card:ℝ)⁻¹) B (fun _ _ => by positivity) (by simp [ha.ne']) (fun u _ j => hex u j)
 let Z (u : Fin m → Finset (Fin k)) := phase (V u*τ)
 have hz : ∀ u v,phase ((k62 G w z (B u ∪ v.map g.toEmbedding):ℝ)*τ)=Z (Function.update u i v) := by
   intro u v; change phase ((k62 G w z (B u ∪ v.map f):ℝ)*τ)=_; rw [hid]
 change ‖∑ u ∈ A,(((A.card:ℝ)⁻¹:ℝ):ℂ)*((∑ v ∈ S i,phase ((k62 G w z (B u ∪ v.map g.toEmbedding):ℝ)*τ))/((S i).card:ℂ))‖ ≤ _ at hh
 simp only [hz,Complex.ofReal_inv,Complex.ofReal_natCast,← j3,← j62] at hh
 change ‖(A.card:ℂ)⁻¹*((∑ u ∈ A,∑ v ∈ S i,Z (Function.update u i v))/((S i).card:ℂ))‖≤_ at hh
 rw [resample_coordinate S i Z] at hh
 have hb' : ((S i).card:ℂ)≠0 := by exact_mod_cast hb.ne'
 have hZ : ‖(∑ u ∈ A,Z u)/(A.card:ℂ)‖≤(n:ℝ)^(-(2:ℝ)) := by
   rw [j39]; convert hh using 2; field_simp; rfl
 have he u : phase (-2*Real.pi*t*(V u-x))=phase (-τ*x)*Z u := by
   dsimp only [Z]; rw [← k226]; congr 1; dsimp [τ]; ring
 rw [show (∑ u ∈ A,phase (-2*Real.pi*t*(V u-x)))=phase (-τ*x)*∑ u ∈ A,Z u by simp only [he,j3],
   mul_div_assoc,norm_mul,show ‖phase (-τ*x)‖=1 from norm_exp_ofReal_mul_I _,j56]
 exact hZ
theorem gaussian_budget :
    ∀ᶠ n : ℕ in atTop,∀ d L t : ℝ,0≤d → d≤n → 0≤L → L≤(n:ℝ)^(51/100:ℝ) →
    |t|≤2*Real.pi*(n:ℝ)^(-31/32:ℝ) →
    (n:ℝ)^(-3/20:ℝ)+16*t^4*d*(L^4+15*(4*d)^2)+2*|t| *Real.sqrt (2*d)≤(n:ℝ)^(-1/8:ℝ) := by
 filter_upwards [eventually_ge_atTop 1,k140 (a := -3/20) (b := -1/8) (by norm_num) 3,
   k140 (a := (-31/32)*4+1+51/25) (b := -1/8) (by norm_num) (3*16*(2*Real.pi)^4*241),
   k140 (a := -31/32+1/2) (b := -1/8) (by norm_num) (24*Real.pi)] with n hn h₁ h₂ h₃
 intro d L t hd hd' hL hL' ht
 have hN : 1≤(n:ℝ) := by exact_mod_cast hn
 have hp : 0<(n:ℝ) := by positivity
 have E (a : ℝ) (j : ℕ) : ((n:ℝ)^a)^j=(n:ℝ)^(a*j) := by rw [← j35,← j59 hp.le]
 have hs : Real.sqrt (2*d)≤2*(n:ℝ)^(1/2:ℝ) := by
   apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
   rw [j50,E]; norm_num; linarith
 have hP : L^4+15*(4*d)^2≤241*(n:ℝ)^(51/25:ℝ) := by
   have h := j14 hL hL' 4
   rw [E] at h; norm_num at h
   have h' := j10 hN (by norm_num : (2:ℝ)≤51/25)
   rw [Real.rpow_two] at h'
   nlinarith only [h,h',j14 hd hd' 2]
 have h4 : t^4≤(2*Real.pi)^4*(n:ℝ)^((-31/32:ℝ)*4) := by
   have h := j14 (j16 _) ht 4
   rwa [j50,E,show |t|^4=t^4 by rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_abs,pow_mul]] at h
 have hmain := j25 (j25 h4 hd' hd (by positivity)) hP (by positivity) (by positivity)
 have hdr := j25 ht hs (j48 _) (by positivity)
 rw [j34 hp,j34 hp,Real.rpow_one] at h₂
 rw [j34 hp] at h₃
 linarith only [h₁,h₂,h₃,hmain,hdr]
theorem slice_gaussian_low :
    ∀ᶠ n : ℕ in atTop,∀ m k : ℕ,[Nontrivial (Fin m)] → [Nonempty (Fin k)] → 0<k →
    m*k≤n → 4*(n:ℝ)^(51/100:ℝ)≤k → (m:ℝ)≤(n:ℝ)^(1/1000:ℝ) →
    ∀ (q : Fin m → ℕ) (w : Fin m × Fin k → ℝ) (F : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ)
      (hF : F.IsHermitian) (c x t : ℝ),
    (∀ i,q i≤k ∧ |(q i:ℝ)-(k:ℝ)/2|≤(n:ℝ)^(51/100:ℝ)) →
    (∀ i,∑ j,w (i,j)=0) → (∀ i,|2*w i|≤(n:ℝ)^(51/100:ℝ)) →
    (∀ p j,∑ y,F p (j,y)=0) → (∀ i p,∑ y,F (i,y) p=0) →
    (∀ i j,|4*F i j|≤1) → |t|≤(n:ℝ)^(-31/32:ℝ) →
    let A := Fintype.piFinset fun i => (Finset.univ : Finset (Fin k)).powersetCard (q i)
    let X (y : Fin m × Fin k → ℝ) := c+(w ⬝ᵥ y)+(y ⬝ᵥ F *ᵥ y)
    let z (u : Fin m → Finset (Fin k)) (p : Fin m × Fin k) : ℝ := if p.2∈u p.1 then 1 else -1
    let a i := ⟪toLp 2 w,hF.eigenvectorBasis i⟫_ℝ
    let E (y : Fin m × Fin k → ℝ) := (c+F.trace)+∑ i,(a i*y i+hF.eigenvalues i*((y i)^2-1))
    let P := Measure.pi (fun _ : Fin m × Fin k => gaussianReal 0 1)
    ‖(∑ u ∈ A,phase (-2*Real.pi*t*(X (z u)-x)))/(A.card:ℂ)-
      charFun (P.map (fun y => x-E y)) (2*Real.pi*t)‖≤(n:ℝ)^(-1/8:ℝ) := by
 filter_upwards [slice_cube_at_cutoff,gaussian_budget,eventually_ge_atTop 1] with n hs hg hn
 intro m k _ _ hk hsz hwide hm q w F hF c x t hq hw hwb hr hc hf ht A X z a E P
 let τ := -2*Real.pi*t
 have ht' : |τ|≤2*Real.pi*(n:ℝ)^(-31/32:ℝ) := by
   dsimp [τ]; rw [j57,abs_of_nonpos (by linarith [Real.pi_pos] : -2*Real.pi≤0)]
   simpa using j0 ht (by positivity : 0≤2*Real.pi)
 let r := (n:ℝ)^(51/100:ℝ)
 have hwb' i : |w i|≤r := by
   have h := hwb i; rw [j57,j32 (by norm_num : (0:ℝ)<2)] at h; linarith [j16 (w i)]
 have hf' i j : |F i j|≤1 := by
   have h := hf i j; rw [j57,j32 (by norm_num : (0:ℝ)<4)] at h; linarith
 have hkn : k≤n := by have := Fintype.card_pos (α := Fin m); rw [j44] at this; exact (Nat.le_mul_of_pos_left k this).trans hsz
 have h := hs m k hk hkn hwide hm q (fun i j => 2*w (i,j)) (fun i j a b => 4*F (i,a) (j,b))
   c τ hq (fun i => by rw [← j3,hw,j73]) (fun i j => hwb (i,j))
   (fun i j l => by rw [(Matrix.isHermitian_iff_isSymm.mp hF).apply (i,j) (i,l)])
   (fun i j v => by rw [← j3,hr,j73]) (fun i j v => by rw [← j3,hc,j73])
   (fun i j a b => hf (i,a) (j,b)) ht'
 let Y (u : Fin m → Finset (Fin k)) := c+(∑ i,∑ j ∈ u i,2*w (i,j))+∑ i,∑ j,∑ a ∈ u i,∑ b ∈ u j,4*F (i,a) (j,b)
 have hY u : X (z u)=Y u := by
   dsimp only [X,Y]; rw [add_assoc,sign_block_coordinates w F u hw hr hc,add_assoc]
 let v (U : Finset (Fin m × Fin k)) (i : Fin m × Fin k) : ℝ := if i∈U then 1 else -1
 have hv U : z (bucket_sections U)=v U := by funext p; simp [v,z,bucket_sections]
 let I := (∑ u ∈ A,phase (τ*X (z u)))/(A.card:ℂ)
 let J := (∑ U,phase (τ*X (v U)))/(2:ℂ)^(m*k)
 let K := ∫ y,phase (τ*X y) ∂P
 have h₁ : ‖I-J‖≤(n:ℝ)^(-3/20:ℝ) := by
   change ‖(∑ u ∈ A,phase (τ*Y u))/(A.card:ℂ)-(∑ U,phase (τ*Y (bucket_sections U)))/(2:ℂ)^(m*k)‖≤_ at h
   simpa only [← hY,hv] using h
 have h₂ := full_matrix_compare F hf' w r c τ hwb'
 simp only [Fintype.card_prod,j44,Nat.cast_mul] at h₂
 have h₃ := hg (m*k) r τ (by positivity) (by exact_mod_cast hsz) (by positivity) le_rfl ht'
 have hb : ‖I-K‖≤(n:ℝ)^(-1/8:ℝ) := ((norm_sub_le_norm_sub_add_norm_sub I J K).trans (j63 h₁ h₂)).trans (by linarith only [h₃])
 let factor := phase (-τ*x)
 have eq (v : ℝ) : phase (-2*Real.pi*t*(v-x))=factor*phase (τ*v) := by dsimp [factor]; rw [← k226]; congr 1; dsimp [τ]; ring
 have hI : (∑ u ∈ A,phase (-2*Real.pi*t*(X (z u)-x)))/(A.card:ℂ)=factor*I := by simp only [eq,← j3,mul_div_assoc,I]
 have hK : charFun (P.map (fun y => x-E y)) (2*Real.pi*t)=factor*K := by
   have hmE : Measurable E := by dsimp [E]; fun_prop
   have hmX : Measurable X := by dsimp [X,Matrix.mulVec,dotProduct]; fun_prop
   have law : P.map X=P.map E := gaussian_quadratic_eigen_law F hF w c
   have he : P.map (fun y => x-E y)=(P.map X).map (fun a => x-a) := by
     rw [law,Measure.map_map (by fun_prop) hmE]; rfl
   rw [he,charFun_apply_real,integral_map (show Measurable (fun a : ℝ => x-a) by fun_prop).aemeasurable (by fun_prop),
     integral_map hmX.aemeasurable (by fun_prop),← integral_const_mul]
   apply integral_congr_ae; filter_upwards with y
   rw [← eq]
   dsimp [phase]; push_cast; congr 1; ring
 rw [hI,hK,← mul_sub,norm_mul,show ‖factor‖=1 from norm_exp_ofReal_mul_I _,j56]; exact hb
theorem residual_graph_data {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℕ) (z : ℕ)
    (R P : Finset (Fin n)) (hP : P ⊆ R) (e : Fin m × Fin k ↪ Fin n) (he : Finset.univ.map e=Rᶜ) :
    let J := G.comap e
    let v p := w (e p)+degreeInto G P (e p)
    let b := z+(∑ i ∈ P,w i)+edgesOn G P
    J.edgeSet.ncard=edgesOn G Rᶜ ∧ fairCenter J v b=k105 G w z Rᶜ P ∧
    (∀ U,k62 J v b U=k62 G w z (P ∪ U.map e)) ∧
    ∀ p,degreeInto J Finset.univ p+degreeInto G R (e p)=degreeInto G Finset.univ (e p) := by
 classical
 intro J v b
 let f := SimpleGraph.Embedding.comap e G
 have eE (U : Finset (Fin m × Fin k)) : edgesOn G (U.map e)=edgesOn J U := edgesOn_map f U
 have hE : J.edgeSet.ncard=edgesOn G Rᶜ := by rw [← he,eE,edgesOn_univ]
 refine ⟨hE,?_,?_,?_⟩
 · dsimp only [fairCenter,k105,k62,v,b]
   rw [hE,← he,sum_map]
   push_cast; simp only [j11]
 · intro U
   have hdis : Disjoint P (U.map e) := by
     apply Finset.disjoint_left.mpr
     intro a ha h
     have hz := Finset.map_subset_map.mpr (Finset.subset_univ U) h
     rw [he] at hz
     exact (Finset.mem_compl.mp hz) (hP ha)
   dsimp only [k62,v,b]; rw [k18 G _ _ hdis,sum_union hdis,sum_map,sum_map,eE,j11]
   congr 1; omega
 · intro p
   have h : degreeInto J Finset.univ p=degreeInto G Rᶜ (e p) := by
     rw [← he,k15,k15,sum_map]; rfl
   rw [h,k15,k15,k15,← sum_union disjoint_compl_left,Finset.union_comm,Finset.union_compl]

theorem bucket_dimensions {m₀ : ℕ} :
    ∀ᶠ n : ℕ in atTop,∀ m k : ℕ,k=⌈(n:ℝ)^(1-2*(1/10000:ℝ))⌉₊ → m*k≤n →
    (n:ℝ)≤ m*k+(n:ℝ)^(1-1/10000:ℝ) →
    max 2 m₀≤ m ∧ 0<k ∧ n≤2*m*k ∧ (n:ℝ)^(99/100:ℝ)≤k ∧
      (m:ℝ)≤(n:ℝ)^(1/1000:ℝ) ∧ 4*(n:ℝ)^(51/100:ℝ)≤k := by
 let a : ℝ := 1-2*(1/10000:ℝ)
 filter_upwards [eventually_ge_atTop 1,k140 (a := 1-1/10000) (b := 1) (by norm_num) 2,
   k140 (a := a) (b := 1) (by norm_num [a]) (4*max 2 (m₀:ℝ)),
   k140 (a := 51/100) (b := a) (by norm_num [a]) 4] with n hn hR hm ht
 intro m k hk hsz hb
 have hN : 1≤(n:ℝ) := by exact_mod_cast hn
 have hp : 0<(n:ℝ) := by positivity
 change k=⌈(n:ℝ)^a⌉₊ at hk
 have hk' : (n:ℝ)^a≤k := hk ▸ Nat.le_ceil _
 have h₁ : 1≤(n:ℝ)^a := Real.one_le_rpow hN (by norm_num [a])
 have h₂ : (k:ℝ)≤2*(n:ℝ)^a := by
   have := Nat.ceil_lt_add_one (j27 hp.le a)
   rw [← hk] at this; linarith
 rw [rpow_one] at hR hm
 have hsz' : n≤2*m*k := by exact_mod_cast (show (n:ℝ)≤2*m*k by linarith only [hR,hb])
 have hl : max 2 (m₀:ℝ)≤ m := by
   by_contra! h
   have hh := mul_lt_mul_of_pos_right h (show 0<4*(n:ℝ)^a by positivity)
   nlinarith only [hR,hb,hm,hh,j0 h₂ (j4 m)]
 have hsum : (m:ℝ)*(n:ℝ)^a≤n := (j0 hk' (j4 m)).trans (by exact_mod_cast hsz)
 have he : (n:ℝ)=(n:ℝ)^(1-a)*(n:ℝ)^a := by rw [← j34 hp,sub_add_cancel,rpow_one]
 refine ⟨by exact_mod_cast hl,by exact_mod_cast (show 0<(k:ℝ) by linarith),hsz',
   (j10 hN (by norm_num [a] : (99/100:ℝ)≤a)).trans hk',?_,ht.trans hk'⟩
 apply LE.le.trans _ (j10 hN (by norm_num [a] : 1-a≤1/1000))
 apply (le_of_mul_le_mul_right ?_ (j21 hp a))
 calc
   _ ≤ (n:ℝ) := hsum
   _ = _ := he
theorem extract_buckets {C : ℝ} (hC : 0<C) :
    ∃ ρ : ℝ,0<ρ ∧ ∀ (H A : ℝ) (m₀ : ℕ),∀ᶠ n : ℕ in atTop,∀ G : SimpleGraph (Fin n),RamseyGraph G C n →
    ∀ (w : Fin n → ℕ) (z x : ℕ),(∀ i,(w i:ℝ)≤H*n) → BucketedDegrees G w →
    |(x:ℝ)-fairCenter G w z|≤A*(n:ℝ)^(3/2:ℝ) →
    ∃ (m k : ℕ) (e : Fin m × Fin k ↪ Fin n) (P : Finset (Fin n)) (v : Fin m × Fin k → ℕ) (b : ℕ) (u : Fin m → ℝ),
    let J := G.comap e
    let y p : ℝ := v p+(degreeInto J Finset.univ p:ℝ)/2
    max 2 m₀≤ m ∧ 0<k ∧ m*k≤n ∧ n≤2*m*k ∧ (n:ℝ)^(99/100:ℝ)≤k ∧
    (m:ℝ)≤(n:ℝ)^(1/1000:ℝ) ∧ 4*(n:ℝ)^(51/100:ℝ)≤k ∧
    (∀ p,e p∉P) ∧ (∀ U,k62 J v b U=k62 G w z (P ∪ U.map e)) ∧
    ρ*(n:ℝ)^2≤J.edgeSet.ncard ∧ |(x:ℝ)-fairCenter J v b|≤(A+1)*(n:ℝ)^(3/2:ℝ) ∧
    (∀ p,y p≤(H+2)*n) ∧ ∀ i j,|y (i,j)-u i|≤(n:ℝ)^(1/2+4*(1/10000:ℝ))+Real.sqrt n/2 := by
 classical
 obtain ⟨ε,hε,hdens⟩ := k42 (a := 1/2) hC (by norm_num)
 refine ⟨ε/16,by positivity,?_⟩
 intro H A m₀
 filter_upwards [hdens,bucket_dimensions (m₀ := m₀),structured_garbage_conditioning (γ := 1/10000) (by norm_num) H,eventually_ge_atTop 16] with n hden hb hg hn
 intro G hG w z x hw hB hx
 obtain ⟨R,B,hR,hi,hdis,hu⟩ := hB
 let m := B.card
 let k := ⌈(n:ℝ)^(1-2*(1/10000:ℝ))⌉₊
 obtain ⟨I,e,hI,hiE,hE⟩ := enumerate_buckets B k (fun i h => (hi i h).1) hdis
 have hrc : B.biUnion id=Rᶜ := by
   ext p
   have dis : p∈B.biUnion id → p∉R := by
     intro h; obtain ⟨i,hb,hp⟩ := j74.mp h
     exact Finset.disjoint_left.mp (hi i hb).2.2 hp
   have h : p∈R ∪ B.biUnion id := hu ▸ j22 _
   simp only [j37] at h
   simp only [Finset.mem_compl]; tauto
 have he : Finset.univ.map e=Rᶜ := by
   apply Finset.coe_injective
   simpa only [Finset.coe_map,Finset.coe_univ,Set.image_univ,hrc] using hE
 have hcard : Rᶜ.card=m*k := by rw [← he]; simp [m]
 have hn' : R.card+m*k=n := by rw [← hcard,add_comm,Finset.card_compl_add_card,j44]
 obtain ⟨hm,hk,hn₁,hkn,hmb,hwide⟩ := hb m k rfl (by omega) (by
   have hh : (R.card:ℝ)+m*k=n := by exact_mod_cast hn'
   linarith)
 obtain ⟨P,hP,hμ,hdeg⟩ := hg G w z R hw hR
 obtain ⟨hEc,hC',hval,hd⟩ := residual_graph_data G w z R P hP e he
 let J := G.comap e
 let v p := w (e p)+degreeInto G P (e p)
 let b := z+(∑ i ∈ P,w i)+edgesOn G P
 let y p : ℝ := v p+(degreeInto J Finset.univ p:ℝ)/2
 choose u _ hu' using fun i => (hi (I i) (hI i)).2.1
 refine ⟨m,k,e,P,v,b,u,hm,hk,by omega,hn₁,hkn,hmb,hwide,?_,hval,?_,?_,?_,?_⟩
 · intro p hp
   have hh : e p ∈ Finset.univ.map e := j33.mpr ⟨p,j22 _,rfl⟩
   rw [he] at hh; exact (Finset.mem_compl.mp hh) (hP hp)
 · rw [hEc]
   let l := Rᶜ.card
   have hl : n≤2*l := by dsimp [l]; rw [hcard,← j24]; exact hn₁
   have hnr : 16≤(n:ℝ) := by exact_mod_cast hn
   have hlr : (n:ℝ)≤2*l := by exact_mod_cast hl
   have hroot : (n:ℝ)^(1/2:ℝ)≤l := by
     rw [← Real.sqrt_eq_rpow]; apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
     nlinarith only [hlr,hnr,j8 ((l:ℝ)-2)]
   have hD := (hden G hG Rᶜ hroot).1
   have hh' : (n:ℝ)^2≤16*(l.choose 2:ℝ) := by
     nlinarith only [k51 (show 2≤l by omega),j14 (j4 n) hlr 2]
   nlinarith only [j0 hh' hε.le,hD]
 · rw [hC']
   have h := abs_sub_le (x:ℝ) (fairCenter G w z) (k105 G w z Rᶜ P)
   rw [abs_sub_comm (fairCenter ..)] at h; linarith
 · intro p
   have h₁ := k14 G P (e p)
   have h₂ := P.card_le_univ
   have h₃ := k14 J Finset.univ p
   simp only [j44,j47,Fintype.card_prod] at h₂ h₃
   have hw' := hw (e p)
   change (v p:ℝ)+(degreeInto J Finset.univ p:ℝ)/2≤_
   dsimp [v]; push_cast
   have hsz : m*k≤n := by omega
   have ha : (degreeInto G P (e p):ℝ)≤n := by exact_mod_cast h₁.trans h₂
   have hb : (degreeInto J Finset.univ p:ℝ)≤n := by exact_mod_cast h₃.trans hsz
   linarith only [ha,hb,hw',j4 (α := ℝ) n]
 · intro i j
   have hmem : e (i,j) ∈ I i := by
     change e (i,j)∈(I i:Set _); rw [← hiE]; exact ⟨j,rfl⟩
   have h₁ := hu' i (e (i,j)) hmem
   have h₂ := hdeg (e (i,j))
   have h₃ : (degreeInto J Finset.univ (i,j):ℝ)+degreeInto G R (e (i,j))=degreeInto G Finset.univ (e (i,j)) := by exact_mod_cast hd (i,j)
   apply abs_le.mpr
   dsimp [v]; push_cast
   constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2,h₃]
theorem scaled_rounding {ρ H A : ℝ} (hρ : 0<ρ) (hH : 0<H) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ,m*k≤n → k≤n → (n:ℝ)^(99/100:ℝ)≤k →
    ∀ (v : Fin m → ℝ) (F : Fin m → Fin m → ℝ) (E x s : ℝ),
    (s=1 ∨ s= -1) → (∀ i,0≤v i ∧ v i≤H*n) → (∀ i j,|F i j|≤1/2) →
    ρ*(n:ℝ)^2≤(k:ℝ)*∑ i,v i → |x-E|≤A*(n:ℝ)^(3/2:ℝ) →
    let d (q : Fin m → ℕ) i := (q i:ℝ)-(k:ℝ)/2
    let Z q := E+∑ i,(v i*d q i+∑ j,F i j*d q i*d q j)
    ∃ (q : Fin m → ℕ) (W : ℝ),(∀ i,q i≤k ∧ |d q i|≤W ∧
      (k:ℝ)/100≤q i ∧ (q i:ℝ)≤(1-1/100:ℝ)*k) ∧ W≤(n:ℝ)^(51/100:ℝ) ∧
      2*((n:ℝ)^(1/2+4*(1/10000:ℝ))+Real.sqrt n/2+m*W)≤(n:ℝ)^(51/100:ℝ) ∧
      0≤ s*(x-Z q) ∧ s*(x-Z q)≤D*n := by
 let L := max 1 (2*A/ρ)
 have hL : 1≤L := j67 .. 
 have hLc : A≤L*ρ/2 := by
   have := (j15 hρ).mp (j69 1 (2*A/ρ)); dsimp [L]; linarith
 let D := 2*(H+2*L^2)
 have hD : 0<D := by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 filter_upwards [eventually_ge_atTop 16,k140 (a := 0) (b := 1/2) (by norm_num) (8*L),
   k140 (a := 0) (b := 1/2) (by norm_num) ((H+2*L^2)/(L*ρ/2)),
   k140 (a := 1/2+4*(1/10000)) (b := 51/100) (by norm_num) (3+4*L)] with n hn hwide hroom hg
 intro m k hsz hkn hk v F E x s hs hv hF hmass hx d Z
 let N : ℝ := n
 let u := Real.sqrt N
 have hN : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤n by omega)
 have hN' : 0<N := by linarith
 have hu : 1≤u := by simpa [u] using Real.sqrt_le_sqrt hN
 have hu' : 0<u := by linarith
 have hsq : u^2=N := j70 hN'.le
 have huN : N^(1/2:ℝ)=u := (Real.sqrt_eq_rpow _).symm
 have hN3 : N^(3/2:ℝ)=u^3 := by rw [← huN,← j35,← j59 hN'.le]; norm_num
 change 8*L*N^0≤N^(1/2:ℝ) at hwide
 change (H+2*L^2)/(L*ρ/2)*N^0≤N^(1/2:ℝ) at hroom
 rw [Real.rpow_zero,j43,huN] at hwide hroom
 have hkN : (k:ℝ)≤N := by dsimp [N]; exact_mod_cast hkn
 have huk : u≤k := (huN ▸ j10 hN (by norm_num : (1/2:ℝ)≤99/100)).trans hk
 have hkn' : 4≤(k:ℝ) := by linarith
 have h₁ : 1≤L*k/u := (j42 hu').mpr (by nlinarith only [huk,hL,j12 (j46.mpr hL) (j4 k)])
 have h₂ : L*k/u≤(k:ℝ)/2-1 := by
   calc
     _ ≤ (k:ℝ)/8 := (j15 hu').mpr (by nlinarith only [j1 hwide (j4 k)])
     _ ≤ _ := by linarith only [hkn']
 have eqM : u^4=N^2 := by rw [show (4:ℕ)=2*2 from rfl,pow_mul,hsq]
 obtain ⟨q,hq,hlo,hhi⟩ := quota_choice_at_scale v F E x s u ρ H L hs hu hρ hL hH.le
   (by rw [hsq]; dsimp [N]; exact_mod_cast hsz) h₁ h₂ (fun i => by simpa only [hsq] using hv i) hF
   (by rwa [eqM]) (by rw [← hN3]; exact hx.trans (j1 hLc (by positivity)))
   (by have hLρ : 0<L*ρ/2 := by positivity
       linarith only [(j15 hLρ).mp hroom])
 let W := 2*L*k/u
 have hw : W*u=2*L*k := div_mul_cancel₀ _ hu'.ne'
 have hsmall : W≤(k:ℝ)/4 := by
   apply (j15 hu').mpr
   nlinarith only [j1 hwide (j4 k)]
 have hW : W≤2*L*u := by
   apply (j15 hu').mpr
   rw [j24 (2*L) u u,← sq,hsq]
   exact j0 hkN (by positivity)
 have hmW : (m:ℝ)*W≤2*L*u := by
   apply (mul_le_mul_iff_left₀ hu').mp
   rw [j24,hw]
   have hsz' : (m:ℝ)*k≤N := by dsimp [N]; exact_mod_cast hsz
   rw [j24 (2*L),← sq,hsq]
   linarith only [j0 hsz' (show 0≤2*L by positivity)]
 let V := N^(1/2+4*(1/10000:ℝ))
 have hV : u≤V := huN ▸ j10 hN (by norm_num : (1/2:ℝ)≤1/2+4*(1/10000:ℝ))
 change (3+4*L)*V≤_ at hg
 have hLV := j0 hV (show 0≤2*L by positivity)
 refine ⟨q,W,fun i => ⟨(hq i).1,(hq i).2,?_,?_⟩,?_,?_,hlo,?_⟩
 · linarith only [(abs_le.mp (hq i).2).1,hsmall,j4 (α := ℝ) k]
 · linarith only [(abs_le.mp (hq i).2).2,hsmall,j4 (α := ℝ) k]
 · linarith only [hW,hLV,hg,(show 0≤V by positivity),j12 (show 0≤L by linarith) (show 0≤V by positivity)]
 · change 2*(V+u/2+m*W)≤_
   linarith only [hmW,hV,hLV,hg]
 · simpa only [hsq,D] using hhi
theorem graph_slice_value {m k : ℕ} (J : SimpleGraph (Fin m × Fin k)) [DecidableRel J.Adj]
    (v : Fin m × Fin k → ℕ) (b : ℕ) (q : Fin m → ℕ) (u : Fin m → Finset (Fin k))
    (hu : ∀ i,(u i).card=q i) :
    let M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := fun i j => if J.Adj i j then 1 else 0
    let y p : ℝ := v p+(degreeInto J Finset.univ p:ℝ)/2
    let d i := (q i:ℝ)-(k:ℝ)/2
    let Δ (p : Fin m × Fin k) := 2*d p.1/(k:ℝ)
    let A i j := (∑ a,∑ b,M (i,a) (j,b))/(2*(k:ℝ)^2)
    let l i := (∑ j,y (i,j))/(k:ℝ)
    let P := 1-blockAverage m k
    let F : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := fun i j => (P*M*P) i j/8
    let w p := (P *ᵥ y) p/2+(P *ᵥ (M *ᵥ Δ)) p/4
    let c := fairCenter J v b+∑ i,(l i*d i+∑ j,A i j*d i*d j)
    let x (p : Fin m × Fin k) : ℝ := if p.2∈u p.1 then 1 else -1
    (k62 J v b (bucket_sections.symm u):ℝ)=c+(w ⬝ᵥ x)+(x ⬝ᵥ F *ᵥ x) := by
 classical
 intro M y d Δ A l P F w c x
 let U := bucket_sections.symm u
 have hU (p : Fin m × Fin k) : p∈U ↔ p.2∈u p.1 := by simp [U,bucket_sections]
 have hq i : (Finset.univ.filter (fun j : Fin k => (i,j)∈U)).card=q i := by
   convert hu i using 2; ext j; simp [hU]
 have h := weighted_slice_coordinates J v b U
 dsimp only at h
 simp only [hU,Finset.filter_mem_eq_inter,Finset.univ_inter,hu] at h
 change (k62 J v b U:ℝ)=c+((P *ᵥ y) ⬝ᵥ x)/2+((P *ᵥ (M *ᵥ Δ)) ⬝ᵥ x)/4+
   (x ⬝ᵥ (P*M*P) *ᵥ x)/8 at h
 rw [h]
 have lin : w ⬝ᵥ x=((P *ᵥ y) ⬝ᵥ x)/2+((P *ᵥ (M *ᵥ Δ)) ⬝ᵥ x)/4 := by
   dsimp only [w,dotProduct]; rw [j62,j62,← j11]
   apply j7 rfl; intro p _; ring
 have quad : (x ⬝ᵥ F *ᵥ x)=(x ⬝ᵥ (P*M*P) *ᵥ x)/8 := by
   dsimp only [F,Matrix.mulVec,dotProduct]; rw [j62]
   apply j7 rfl; intro p _
   simp only [div_mul_eq_mul_div,← j62]; ring
 rw [lin,quad]; ring
theorem standard_deviation_budget :
    ∀ᶠ n : ℕ in atTop,∀ d σ : ℝ,0≤d → d≤n →
      σ^2≤d*((n:ℝ)^(51/100:ℝ)/2)^2+2*d^2 → σ≤(n:ℝ)^(101/100:ℝ) := by
 filter_upwards [k140 (a := 2) (b := 202/100) (by norm_num) 4,eventually_ge_atTop 1] with n h hn
 intro d σ hd hdn hv
 have hp : 0<(n:ℝ) := by exact_mod_cast hn
 have e (a : ℝ) : ((n:ℝ)^a)^2=(n:ℝ)^(a*2) := by rw [← j35,← j59 hp.le]; norm_num
 have hx : (n:ℝ)*((n:ℝ)^(51/100:ℝ))^2=(n:ℝ)^(202/100:ℝ) := by
   rw [e,show (202/100:ℝ)=1+51/100*2 by norm_num,j34 hp,Real.rpow_one]
 have hy : ((n:ℝ)^(101/100:ℝ))^2=(n:ℝ)^(202/100:ℝ) := by rw [e]; norm_num
 rw [Real.rpow_two] at h
 nlinarith only [hv,h,hx,hy,j27 hp.le (101/100:ℝ),j14 hd hdn 2,
   j1 hdn (j8 ((n:ℝ)^(51/100:ℝ)))]
set_option maxHeartbeats 1200000 in
theorem bucketed_window (C : ℝ) (hC : 0<C) : ∃ B : ℕ,∀ H A : ℝ,0<H → 0<A →
    ∀ᶠ n : ℕ in atTop,∀ G : SimpleGraph (Fin n),RamseyGraph G C n →
    ∀ (w : Fin n → ℕ) (z x : ℕ),(∀ i,(w i:ℝ)≤H*n) → BucketedDegrees G w →
    |(x:ℝ)-fairCenter G w z|≤A*(n:ℝ)^(3/2:ℝ) →
    ∃ U : Finset (Fin n),|(x:ℤ)-k62 G w z U|≤B := by
 classical
 obtain ⟨ν,hν,hhigh⟩ := graph_slice_high hC
 obtain ⟨B,hB⟩ := structured_support_from_slice_decay hν
 obtain ⟨ρ,hρ,hdata⟩ := extract_buckets hC
 obtain ⟨c,hc,m₀,hscale⟩ := bucket_spectral_scale (a := 99/100) hC (by norm_num)
 refine ⟨B,?_⟩
 intro H A hH hA
 obtain ⟨D,hD,hround⟩ := scaled_rounding (H := H+2) (A := A+2) hρ (by positivity)
 let U₀ := max 1 (D/c)
 obtain ⟨δ,hδ,hsup⟩ := hB U₀ (j67 ..)
 filter_upwards [hhigh,hdata H A m₀,hscale,hround,slice_gaussian_low,cutoff_budget (c := c) hν hδ,
   standard_deviation_budget,eventually_ge_atTop 1,k140 (a := 0) (b := 1) (by norm_num) (1/c)] with n hh he hsp hq hl hcut hstd hn hn'
 intro G hG w z x hw hdeg hx
 obtain ⟨m,k,e,P,v,b,u,hm,hk,hsize,hnsize,hkn,hmn,hwide,hout,hvalue,hmass,hcenter,hv,hu⟩ :=
   he G hG w z x hw hdeg hx
 let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr ((j67 ..).trans hm)
 let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
 let J := G.comap e
 change ∀ U,k62 J v b U=k62 G w z (P ∪ U.map e) at hvalue
 let M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := fun p r => if G.Adj (e p) (e r) then 1 else 0
 let Q := 1-blockAverage m k
 let F : Matrix (Fin m × Fin k) (Fin m × Fin k) ℝ := fun i j => (Q*M*Q) i j/8
 let y (p : Fin m × Fin k) : ℝ := v p+(degreeInto J Finset.univ p:ℝ)/2
 let l i := (∑ j,y (i,j))/(k:ℝ)
 let K i j := (∑ a,∑ b,M (i,a) (j,b))/(2*(k:ℝ)^2)
 have hN : 1≤(n:ℝ) := by exact_mod_cast hn
 have hp : 0<(n:ℝ) := by positivity
 have hsz : (Fintype.card (Fin m × Fin k):ℝ)≤n := by simpa using (show (m:ℝ)*k≤n by exact_mod_cast hsize)
 have hk' : k≤n := (Nat.le_mul_of_pos_left k (by have := (j67 2 m₀).trans hm; omega)).trans hsize
 have hcN : 1≤c*n := by
   rw [Real.rpow_zero,Real.rpow_one,j43] at hn'
   linarith only [(j15 hc).mp hn']
 have hM : M.IsSymm := Matrix.IsSymm.ext fun i j => by by_cases h : G.Adj (e i) (e j) <;> simp [M,h,G.adj_comm (e j) (e i)]
 have h01 i j : 0≤M i j ∧ M i j≤1 := by dsimp [M]; split <;> norm_num
 obtain ⟨_,hrow,hcol,hentry⟩ := projected_block_properties hk M hM (fun i j => (h01 i j).1) (fun i j => (h01 i j).2)
 have hF4 i j : |4*F i j|≤1 := by
   dsimp only [F]; rw [j57,abs_div]; norm_num
   linarith only [hentry i j]
 have hF1 i j : |F i j|≤1 := by have h := hF4 i j; rw [j57] at h; norm_num at h; linarith
 obtain ⟨hF,htail⟩ := hsp G hG m k ((j69 ..).trans hm) hkn hk hnsize e
 change F.IsHermitian at hF
 obtain ⟨s,hs,hj,hvar⟩ := signed_spectral_scale F hF htail hF1
 have hcfs := graph_quota_coefficients hk J v ((H+2)*n) hv
 change (∀ i,0≤l i ∧ l i≤(H+2)*n) ∧ (∀ i j,|K i j|≤1/2) ∧ (J.edgeSet.ncard:ℝ)≤k*∑ i,l i at hcfs
 have htr : |F.trace|≤n := by
   apply (abs_sum_le_sum_abs _ _).trans
   apply (j6 (s := Finset.univ) (fun i _ => hF1 i i)).trans
   simpa using hsz
 have hgrowth : (n:ℝ)≤(n:ℝ)^(3/2:ℝ) := by simpa only [Real.rpow_one] using j10 hN (by norm_num : (1:ℝ)≤3/2)
 have hdist : |(x:ℝ)-(fairCenter J v b+F.trace)|≤(A+2)*(n:ℝ)^(3/2:ℝ) := by
   rw [← sub_sub]; exact (abs_sub ..).trans (by linarith only [hcenter,htr,hgrowth])
 obtain ⟨q,W,hbal,hW,hsl,hle,hgap⟩ := hq m k hsize hk' hkn l K (fairCenter J v b+F.trace) x s hs
   hcfs.1 hcfs.2.1 (hmass.trans hcfs.2.2) hdist
 let d i := (q i:ℝ)-(k:ℝ)/2
 let Δ (p : Fin m × Fin k) := 2*d p.1/(k:ℝ)
 let g p := (Q *ᵥ y) p/2+(Q *ᵥ (M *ᵥ Δ)) p/4
 let base := fairCenter J v b+∑ i,(l i*d i+∑ j,K i j*d i*d j)
 have hg₀ : 0≤ s*((x:ℝ)-(base+F.trace)) := by convert hle using 1; dsimp [base,d]; ring
 have hg₁ : s*((x:ℝ)-(base+F.trace))≤D*n := by convert hgap using 1; dsimp [base,d]; ring
 obtain ⟨hg,hg'⟩ := projected_slice_slope hk M (fun i j => by rw [j19 (h01 i j).1]; exact (h01 i j).2)
   y u d _ W hu (fun i => (hbal i).2.1)
 let r := (n:ℝ)^(51/100:ℝ)
 have hgb p : |g p|≤r/2 := by
   have h := hg' p
   change |g p|≤_ at h; linarith only [h,hsl]
 have hgw p : |2*g p|≤r := by rw [j57,j32 (by norm_num : (0:ℝ)<2)]; linarith only [hgb p]
 let a i := ⟪toLp 2 g,hF.eigenvectorBasis i⟫_ℝ
 let V := ∑ i,((a i)^2+2*(hF.eigenvalues i)^2)
 let σ := Real.sqrt V
 obtain ⟨hs₀,hs₂,hs₃⟩ := hvar g (r/2) hgb
 change c*n≤σ at hs₀
 have hs₁ := hcN.trans hs₀
 have hσ := hstd _ σ (j4 _) hsz hs₃
 obtain ⟨hT,hTν,hπ,hbudget⟩ := hcut σ (by linarith) hσ
 have hsg : s*((x:ℝ)-(base+F.trace))≤U₀*σ := by
   apply hg₁.trans
   have h := j1 (j69 1 (D/c)) (by positivity : 0≤c*n)
   have e : D/c*(c*n)=D*n := by field_simp
   rw [e] at h
   exact h.trans (j0 hs₀ (j41 zero_le_one (j67 ..)))
 let S := Fintype.piFinset fun i => (Finset.univ : Finset (Fin k)).powersetCard (q i)
 let X (u : Fin m → Finset (Fin k)) := (k62 J v b (bucket_sections.symm u):ℝ)
 have high (t : ℝ) (hlo : (n:ℝ)^(-31/32:ℝ)≤|t|) (hhi : |t|≤ν) :
     ‖(∑ u ∈ S,phase (-2*Real.pi*t*(X u-x)))/(S.card:ℂ)‖≤(n:ℝ)^(-2:ℝ) := by
   let i : Fin m := Classical.choice inferInstance
   have h := hh G hG m k hkn i e q (fun i => (hbal i).1) (hbal i).2.2.1 (hbal i).2.2.2 P hout w z x t hlo hhi
   simpa only [X,hvalue] using h
 let z' (u : Fin m → Finset (Fin k)) (p : Fin m × Fin k) : ℝ := if p.2∈u p.1 then 1 else -1
 have hX u (h : u∈S) : X u=base+(g ⬝ᵥ z' u)+(z' u ⬝ᵥ F *ᵥ z' u) :=
   graph_slice_value J v b q u (fun i => (j5.mp (j55.mp h i)).2)
 let mass (t : ℝ) := ∑ u ∈ S,(((S.card:ℝ)⁻¹:ℝ):ℂ)*phase (-2*Real.pi*t*(X u-x))
 have avg (t : ℝ) : mass t=
       (∑ u ∈ S,phase (-2*Real.pi*t*(X u-x)))/(S.card:ℂ) := by
   dsimp only [mass]; rw [← j3,Complex.ofReal_inv,Complex.ofReal_natCast,j39]
 obtain ⟨o,ho,houtcome⟩ := hsup S (fun _ => (S.card:ℝ)⁻¹) X a hF.eigenvalues
   (base+F.trace) x σ s (c*n) ((n:ℝ)^(-31/32:ℝ)) ((n:ℝ)^(-1/8:ℝ)) ((n:ℝ)^(-2:ℝ))
   (fun _ _ => by positivity) hs₁ hs₂ hs hj hg₀ hsg (by positivity) hπ htail hT hTν (by
     intro t ht; change ‖mass t-_‖≤_; rw [avg]
     have les := hl m k hk hsize hwide hmn q g F hF base x t (fun i => ⟨(hbal i).1,((hbal i).2.1).trans hW⟩)
       hg hgw (fun p j => by dsimp [F]; rw [← j62,hrow,zero_div])
       (fun i p => by dsimp [F]; rw [← j62,hcol,zero_div]) hF4 ht
     have heq := j7 (s₁ := S) rfl fun u hu => j36 (fun z : ℝ => phase (-2*Real.pi*t*(z-x))) (hX u hu)
     rw [heq]; exact les) (fun t h₁ h₂ => by change ‖mass t‖≤_; rw [avg]; exact high t h₁ h₂) hbudget
 refine ⟨P ∪ (bucket_sections.symm o).map e,?_⟩
 rw [← hvalue,abs_sub_comm]
 dsimp only [X] at houtcome
 exact_mod_cast houtcome.le
end KSSS

theorem Erdos88RootCopy.root_solution : type_of% @Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney :=
 KSSS.solution_of_short_interval (KSSS.short_interval_of_bucketed KSSS.bucketed_window)


theorem OMA.solution : OMA.R_Erdos88_erdos_88_variants_kwan_sah_sauermann_sawhney_R1.H2 := by
  intro C hC a ha
  obtain ⟨ε, hε, hdens⟩ := KSSS.k40 C hC
  have hroot := Erdos88RootCopy.root_solution C hC (a / 2) (by positivity)
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, (2 / (a * ε)) ^ 2 ≤ (N0 : ℝ) := exists_nat_ge _
  filter_upwards [hdens, hroot, Filter.eventually_ge_atTop (max N0 1)] with n hd hr hn
  intro G hcl hind p hp0 hap hp1 m hm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hnN : (2 / (a * ε)) ^ 2 ≤ (n : ℝ) :=
    hN0.trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have hsq : 2 / (a * ε) ≤ Real.sqrt n := by
    have h := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_sq (by positivity)] at h
  have h1 : 1 ≤ (a * ε / 2) * Real.sqrt n := by
    have h := mul_le_mul_of_nonneg_left hsq (le_of_lt (by positivity : (0:ℝ) < a * ε / 2))
    rwa [show a * ε / 2 * (2 / (a * ε)) = 1 by field_simp] at h
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hnpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hbound : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (a / 2) * (ε * (n : ℝ) ^ 2) := by
    rw [hpow]
    calc (n : ℝ) * Real.sqrt n ≤ n * Real.sqrt n * ((a * ε / 2) * Real.sqrt n) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (a * ε / 2) * n * (Real.sqrt n * Real.sqrt n) := by ring
      _ = (a / 2) * (ε * (n : ℝ) ^ 2) := by rw [hss]; ring
  have he := hd G ⟨hcl, hind⟩
  have he0 : (0 : ℝ) ≤ G.edgeSet.ncard := Nat.cast_nonneg _
  have hm' := (abs_le.mp hm).2
  apply hr G hcl hind m
  nlinarith [mul_nonneg (sub_nonneg.2 hp1) he0, mul_nonneg ha.le (sub_nonneg.2 he)]
