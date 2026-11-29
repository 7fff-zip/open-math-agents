import OMAStatements.S_mo_186924

open Filter Set OMA.S_mo_186924
open scoped Topology ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186924.main) := by
  intro h
  let x : ℝ → ℝ := fun t => if t < 1 then 0 else 1
  have hx : CadlagOnUnit x := by
    constructor
    · intro t ht
      by_cases ht' : t < 1
      · change Tendsto x _ (𝓝 (x t))
        rw [show x t = 0 by simp [x, ht']]
        apply tendsto_const_nhds.congr'
        filter_upwards [(gt_mem_nhds ht').filter_mono nhdsWithin_le_nhds] with s hs
        simp [x, hs]
      · change Tendsto x _ (𝓝 (x t))
        rw [show x t = 1 by simp [x, ht']]
        apply tendsto_const_nhds.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [x, not_lt.mpr ((not_lt.mp ht').trans hs.1)]
    · intro t ht
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [x, hs.2.trans_le ht.2]
  have hsmall := (h x hx).eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num))
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hone : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1 :=
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε1, hlt⟩ := (hpos.and (hone.and hsmall)).exists
  let t : unitInterval := ⟨1 - ε, by constructor <;> linarith⟩
  have hb : backward ε t = 1 := by
    change 1 - max (1 - (1 - ε) / (1 - ε)) 0 = 1
    simp [ne_of_gt (sub_pos.mpr hε1)]
  have hval : edist (x (backward ε t)) (x t) = 1 := by
    rw [hb]
    have ht : (t : ℝ) < 1 := by change 1 - ε < 1; linarith
    simp [x, ht, edist_dist]
  have hbound : (1 : ℝ≥0∞) ≤ uniformError x (backward ε) := by
    rw [← hval]
    exact le_iSup (fun s : unitInterval => edist (x (backward ε s)) (x s)) t
  exact (not_lt_of_ge (hbound.trans (le_add_self))).elim hlt
