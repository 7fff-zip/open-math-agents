import OMAStatements.S_mo_258308
import Mathlib

open OMA.S_mo_258308 Set Filter
open scoped Topology

namespace TwoLevelGraph

noncomputable def f : ℝ → ℝ := {x | Irrational x}.indicator 1

lemma f_range (x : ℝ) : f x = 0 ∨ f x = 1 := by
  by_cases h : Irrational x <;> simp [f, h]

lemma not_continuous (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    ¬ ContinuousWithinAt f (Icc 0 1) x := by
  intro h
  have key {D : Set ℝ} (hD : Dense D) {c : ℝ} (hc : ∀ y ∈ D, f y = c) : f x = c := by
    have hx' : x ∈ closure (Ioo (0 : ℝ) 1 ∩ D) :=
      closure_minimal (hD.open_subset_closure_inter isOpen_Ioo) isClosed_closure
        (by rw [closure_Ioo zero_ne_one]; exact hx)
    have := (h.mono (inter_subset_left.trans Ioo_subset_Icc_self)).mem_closure_image hx'
    have h2 : f '' (Ioo (0 : ℝ) 1 ∩ D) ⊆ {c} := by
      rintro _ ⟨y, hy, rfl⟩
      exact hc y hy.2
    exact closure_minimal h2 isClosed_singleton this
  have h1 := key dense_irrational (c := 1) fun y hy => by simp [f, hy]
  have h0 := key (c := 0) Rat.denseRange_cast fun y ⟨q, hq⟩ => by
    simp [f, ← hq, Rat.not_irrational]
  rw [h0] at h1
  norm_num at h1

lemma cover_bound (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    (coverNum (OMA.S_mo_258308.graphOn f) ε : ℝ) ≤ 6/ε := by
  classical
  let n := ⌈1 / ε⌉₊
  let cell : ℕ × Bool → Set (ℝ × ℝ) := fun jb =>
    Icc ((jb.1 : ℝ)*ε) (((jb.1 : ℝ)+1)*ε) ×ˢ {if jb.2 then 1 else 0}
  let ids : Finset (ℕ × Bool) := (Finset.range (n+1)).product Finset.univ
  let T := ids.image cell
  have hd (jb : ℕ × Bool) : Metric.ediam (cell jb) ≤ ENNReal.ofReal ε := by
    apply Metric.ediam_le_of_forall_dist_le
    intro u hu v hv
    change u.1 ∈ Icc _ _ ∧ u.2 = _ at hu
    change v.1 ∈ Icc _ _ ∧ v.2 = _ at hv
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, hu.2, hv.2, dist_self]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,hε.le⟩ <;> linarith [hu.1.1,hu.1.2,hv.1.1,hv.1.2]
  have hcover : OMA.S_mo_258308.graphOn f ⊆ ⋃ U ∈ T, U := by
    rintro _ ⟨x,hx,rfl⟩
    let j := ⌊x/ε⌋₊
    have hfl : (j : ℝ) ≤ x/ε := Nat.floor_le (div_nonneg hx.1 hε.le)
    have hfu : x/ε < (j : ℝ)+1 := Nat.lt_floor_add_one _
    have hj : j ≤ n := by
      have hcast : (j : ℝ) ≤ (n : ℝ) :=
        hfl.trans ((div_le_div_of_nonneg_right hx.2 hε.le).trans (Nat.le_ceil _))
      exact_mod_cast hcast
    have hmem (b : Bool) : cell (j,b) ∈ T :=
      Finset.mem_image.mpr ⟨(j,b),Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),Finset.mem_univ _⟩,rfl⟩
    have hlow := (le_div_iff₀ hε).mp hfl
    have hupp := (div_lt_iff₀ hε).mp hfu
    rcases f_range x with hf | hf
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hmem false,⟨⟨hlow,hupp.le⟩,hf⟩⟩⟩
    · exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hmem true,⟨⟨hlow,hupp.le⟩,hf⟩⟩⟩
  have hc : coverNum (OMA.S_mo_258308.graphOn f) ε ≤ T.card := by
    apply Nat.sInf_le
    refine ⟨T,rfl,?_,hcover⟩
    intro U hU
    obtain ⟨jb,_,rfl⟩ := Finset.mem_image.mp hU
    exact hd jb
  have hcard : T.card ≤ (n+1)*2 :=
    Finset.card_image_le.trans (by simp [ids])
  have hc' : (coverNum (OMA.S_mo_258308.graphOn f) ε : ℝ) ≤ ((n : ℝ)+1)*2 := by exact_mod_cast hc.trans hcard
  have hn : (n : ℝ) < 1/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have he : 1 ≤ 1/ε := (le_div_iff₀ hε).mpr (by linarith)
  rw [show (6:ℝ)/ε = 6*(1/ε) by ring]
  linarith

lemma box_bound : lowerBoxDim (OMA.S_mo_258308.graphOn f) ≤ (1 : EReal) := by
  let l := nhdsWithin (0 : ℝ) (Ioi 0)
  let J (ε : ℝ) := 1 + Real.log 6 / (-Real.log ε)
  have hlog : Tendsto (fun ε : ℝ => -Real.log ε) l atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hJ : Tendsto J l (𝓝 1) := by
    simpa [J, div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (hlog.inv_tendsto_atTop.const_mul (Real.log 6))
  have hJE : Tendsto (fun ε => (J ε : EReal)) l (𝓝 (1 : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hJ
  have hl : ∀ᶠ ε : ℝ in l, 0 < ε ∧ ε < 1 := by
    exact (show ∀ᶠ ε : ℝ in l, 0 < ε from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  change Filter.liminf _ l ≤ (1 : EReal)
  rw [← hJE.liminf_eq]
  refine Filter.liminf_le_liminf ?_ (isBoundedUnder_of ⟨⊥, fun _ => bot_le⟩)
    (isCoboundedUnder_ge_of_eventually_le l (Eventually.of_forall fun _ => le_top))
  filter_upwards [hl] with ε ⟨he,he'⟩
  apply EReal.coe_le_coe_iff.mpr
  have hd : 0 < -Real.log ε := neg_pos.mpr (Real.log_neg he he')
  have hn : Real.log (coverNum (OMA.S_mo_258308.graphOn f) ε) ≤ Real.log (6/ε) := by
    by_cases hz : coverNum (OMA.S_mo_258308.graphOn f) ε = 0
    · rw [hz, Nat.cast_zero, Real.log_zero]
      apply Real.log_nonneg
      exact (le_div_iff₀ he).mpr (by linarith)
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hz) (cover_bound ε he he')
  dsimp [J]
  rw [Real.log_div (by norm_num) he.ne'] at hn
  apply (div_le_iff₀ hd).mpr
  rw [add_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end TwoLevelGraph

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258308.main) := by
  intro h
  exact (not_lt_of_ge TwoLevelGraph.box_bound)
    (h TwoLevelGraph.f TwoLevelGraph.not_continuous)