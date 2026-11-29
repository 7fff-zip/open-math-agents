import OMAStatements.S_mo_226362
import Mathlib

/-!
Both signs occur. Take `x_ε = y_ε = a / (1 + √ε) ∈ (0, a)` and `f(x, z) = |x - z|^{3/2}`.
On the interval of integration `x_ε - z > 0`, so `f(x_ε, z) / (x_ε - z)^{3/2} = 1` and the first
integral is `x_ε - ε`.

* `g = 0`: `I(ε) = x_ε - ε → a > 0`.
* `g(y, z) = a - y` (so `g(a, ·) = 0`): the second integral is
  `(a - y_ε) ∫_ε^{y_ε} u^{-3/2} du = 2 (a - y_ε) (ε^{-1/2} - y_ε^{-1/2})`, and
  `(a - y_ε) ε^{-1/2} = a / (1 + √ε) → a`, so `I(ε) → a - 2a = -a < 0`.
-/

namespace OMA.MO226362Proof

open OMA.S_mo_226362 Filter Topology Set

/-- The family `x_ε = a / (1 + √ε)`. -/
noncomputable def xf (a ε : ℝ) : ℝ := a / (1 + Real.sqrt ε)

/-- `f(x, z) = |x - z|^{3/2}`. -/
noncomputable def F : ℝ × ℝ → ℝ := fun p => |p.1 - p.2| ^ (3 / 2 : ℝ)

/-- `g(y, z) = a - y`. -/
def G (a : ℝ) : ℝ × ℝ → ℝ := fun p => a - p.1

theorem xf_mem {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) : 0 < xf a ε ∧ xf a ε < a := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  unfold xf
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ha hs]

theorem xf_tendsto (a : ℝ) : Tendsto (xf a) (𝓝[>] 0) (𝓝 a) := by
  have h : Tendsto (fun ε : ℝ => a / (1 + Real.sqrt ε)) (𝓝 0) (𝓝 (a / (1 + Real.sqrt 0))) := by
    apply Tendsto.div tendsto_const_nhds
      (tendsto_const_nhds.add (Real.continuous_sqrt.tendsto 0))
    simp
  rw [Real.sqrt_zero, add_zero, div_one] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem F_cont : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1) := by
  apply Continuous.continuousOn
  unfold F
  exact ((continuous_fst.sub continuous_snd).abs).rpow_const (fun _ => Or.inr (by norm_num))

theorem F_pos {a z : ℝ} (hz : z < a) : 0 < F (a, z) := by
  unfold F
  apply Real.rpow_pos_of_pos
  exact abs_pos.mpr (sub_ne_zero.mpr (ne_of_gt hz))

theorem F_diag (a : ℝ) : F (a, a) = 0 := by
  unfold F
  simp only [sub_self, abs_zero]
  exact Real.zero_rpow (by norm_num)

theorem intF (x b : ℝ) (hx : 0 < x) (hb : b < x) :
    ∫ z in (0 : ℝ)..b, F (x, z) / (x - z) ^ (3 / 2 : ℝ) = b := by
  have h : ∀ z ∈ uIcc (0 : ℝ) b, F (x, z) / (x - z) ^ (3 / 2 : ℝ) = 1 := by
    intro z hz
    have hz' : z < x := by
      rcases Set.mem_uIcc.mp hz with h | h <;> linarith [h.2]
    have hpos : 0 < x - z := by linarith
    unfold F
    simp only
    rw [abs_of_pos hpos]
    exact div_self (Real.rpow_pos_of_pos hpos _).ne'
  rw [intervalIntegral.integral_congr h]
  simp

theorem intG (c y ε : ℝ) (hy : 0 < y) (hε : 0 < ε) :
    ∫ z in (0 : ℝ)..(y - ε), c / (y - z) ^ (3 / 2 : ℝ) =
      c * ((y ^ (-(3 / 2 : ℝ) + 1) - ε ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1)) := by
  have hc : ∀ z : ℝ, c / (y - z) ^ (3 / 2 : ℝ) = c * (1 / (y - z) ^ (3 / 2 : ℝ)) :=
    fun z => by ring
  simp_rw [hc]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => (1 : ℝ) / u ^ (3 / 2 : ℝ)) y]
  simp only [sub_sub_cancel, sub_zero]
  have hcongr : ∀ u ∈ uIcc ε y, (1 : ℝ) / u ^ (3 / 2 : ℝ) = u ^ (-(3 / 2 : ℝ)) := by
    intro u hu
    have hu' : 0 < u := by
      rcases Set.mem_uIcc.mp hu with h | h <;> linarith [h.1]
    rw [Real.rpow_neg hu'.le, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  apply integral_rpow
  right
  refine ⟨by norm_num, ?_⟩
  intro h0
  rcases Set.mem_uIcc.mp h0 with h | h <;> linarith [h.1]

theorem epow {ε : ℝ} (hε : 0 < ε) : ε ^ (-(3 / 2 : ℝ) + 1) = (Real.sqrt ε)⁻¹ := by
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, Real.rpow_neg hε.le, Real.sqrt_eq_rpow]

theorem hyp {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (g : ℝ × ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1 ×ˢ Icc 0 1))
    (hg0 : ∀ z, g (a, z) = 0) : Hyp a (xf a) (xf a) F g := by
  refine ⟨?_, ?_, F_cont, hg, ?_, ?_⟩
  · intro ε hε
    have hm := xf_mem ha.1 hε
    exact ⟨⟨hm.1.le, hm.2⟩, ⟨hm.1.le, hm.2⟩⟩
  · exact (xf_tendsto a).prodMk_nhds (xf_tendsto a)
  · intro z hz
    rw [hg0]
    exact F_pos hz.2
  · rw [hg0, F_diag]

theorem pos_case {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto (I F (fun _ => 0) (xf a) (xf a)) (𝓝[>] 0) (𝓝 a) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hT : Tendsto (fun ε => xf a ε - ε) (𝓝[>] 0) (𝓝 (a - 0)) := (xf_tendsto a).sub hid
  rw [sub_zero] at hT
  refine hT.congr' (eventually_nhdsWithin_of_forall ?_)
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  have hm := xf_mem ha.1 hε'
  simp only [I]
  rw [intF _ _ hm.1 (by linarith)]
  simp

theorem neg_case {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    Tendsto (I F (G a) (xf a) (xf a)) (𝓝[>] 0) (𝓝 (-a)) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hx := xf_tendsto a
  have hxp : Tendsto (fun ε => xf a ε ^ (-(3 / 2 : ℝ) + 1)) (𝓝[>] 0)
      (𝓝 (a ^ (-(3 / 2 : ℝ) + 1))) := hx.rpow_const (Or.inl ha.1.ne')
  have hT : Tendsto (fun ε => (xf a ε - ε) -
      ((a - xf a ε) * xf a ε ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) -
        xf a ε / (-(3 / 2 : ℝ) + 1))) (𝓝[>] 0)
      (𝓝 ((a - 0) - ((a - a) * a ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) -
        a / (-(3 / 2 : ℝ) + 1)))) :=
    (hx.sub hid).sub ((((tendsto_const_nhds.sub hx).mul hxp).div_const _).sub (hx.div_const _))
  have hval : (a - 0) - ((a - a) * a ^ (-(3 / 2 : ℝ) + 1) / (-(3 / 2 : ℝ) + 1) -
      a / (-(3 / 2 : ℝ) + 1)) = -a := by ring
  rw [hval] at hT
  refine hT.congr' (eventually_nhdsWithin_of_forall ?_)
  intro ε hε
  have hε' : (0 : ℝ) < ε := hε
  have hm := xf_mem ha.1 hε'
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε'
  have key : (a - xf a ε) * (Real.sqrt ε)⁻¹ = xf a ε := by
    unfold xf
    field_simp
    ring
  simp only [I, G]
  rw [intF _ _ hm.1 (by linarith), intG _ _ _ hm.1 hε', epow hε']
  linear_combination (-1 / (-(3 / 2 : ℝ) + 1)) * key

end OMA.MO226362Proof

open OMA.MO226362Proof in
theorem OMA.solution : type_of% @OMA.S_mo_226362.main := by
  intro a ha
  refine ⟨⟨xf a, xf a, F, fun _ => 0, a, hyp ha _ continuousOn_const (fun _ => rfl),
    pos_case ha, ha.1⟩, ⟨xf a, xf a, F, G a, -a, hyp ha _ ?_ (fun z => sub_self a),
    neg_case ha, by linarith [ha.1]⟩⟩
  exact (continuous_const.sub continuous_fst).continuousOn
