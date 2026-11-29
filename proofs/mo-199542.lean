import OMAStatements.S_mo_199542

-- Proof of MathOverflow 199542: for decreasing integrable f, (x/2) f(x) ≤ ∫_{x/2}^x f → 0, so x f(x) → 0;
-- at x = f⁻¹(1/t) this reads x/t → 0.

open Filter Topology MeasureTheory

namespace OMA.P199542

theorem key (f : ℝ → ℝ) (hf : StrictAntiOn f (Set.Ioi 0))
    (hint : IntegrableOn f (Set.Ioi 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 0 < X ∧ ∀ x ≥ X, x * f x ≤ ε := by
  intro ε hε
  have hF : Tendsto (fun b => ∫ y in (0:ℝ)..b, f y) atTop (𝓝 (∫ y in Set.Ioi 0, f y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hF2 : Tendsto (fun b => ∫ y in (0:ℝ)..(b / 2), f y) atTop (𝓝 (∫ y in Set.Ioi 0, f y)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint (tendsto_id.atTop_div_const (by norm_num))
  have hD : Tendsto (fun b => (∫ y in (0:ℝ)..b, f y) - ∫ y in (0:ℝ)..(b / 2), f y) atTop (𝓝 0) := by
    simpa using hF.sub hF2
  have hev := (hD.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by linarith)))
  obtain ⟨X, hX⟩ := eventually_atTop.1 hev
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable f volume a b := by
    intro a b ha hb
    refine (intervalIntegrable_iff).2 (hint.mono_set ?_)
    intro y hy
    simp only [Set.mem_Ioi]
    have := hy.1
    have : 0 ≤ min a b := le_min ha hb
    linarith [hy.1]
  refine ⟨max X 1, by positivity, fun x hx => ?_⟩
  have hx1 : (1:ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  have hx0 : (0:ℝ) < x := by linarith
  rw [intervalIntegral.integral_interval_sub_left (hII 0 x le_rfl hx0.le)
    (hII 0 (x / 2) le_rfl (by linarith))] at h1
  have hmono : ∫ _ in (x / 2)..x, f x ≤ ∫ y in (x / 2)..x, f y := by
    refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hII _ _ (by linarith) hx0.le) (fun y hy => ?_)
    exact hf.antitoneOn (show (0:ℝ) < y by linarith [hy.1]) hx0 hy.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  nlinarith

end OMA.P199542

theorem OMA.solution : type_of% @OMA.S_mo_199542.main := by
  intro f hf _ hint ε hε
  obtain ⟨X, hX0, hX⟩ := OMA.P199542.key f hf hint ε hε
  filter_upwards [eventually_ge_atTop (X / ε), eventually_gt_atTop (0:ℝ)] with t ht htpos x hx hfx
  by_cases hxX : X ≤ x
  · have h := hX x hxX
    rw [hfx, mul_one_div, div_le_iff₀ htpos] at h
    linarith
  · replace hxX := not_le.1 hxX
    have : X ≤ ε * t := by rwa [div_le_iff₀' hε] at ht
    linarith
