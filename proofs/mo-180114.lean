import OMAStatements.S_mo_180114

-- Problem: separability of R+ x C(R+) for the stopped-path distance (MathOverflow 180114)
-- Credit: @Aryan-Poonacha
-- Proof: Omega is second countable in the product of the usual topology on NNReal and the
-- compact-open topology, so it has a countable dense set. A point of that set close to (t, f)
-- in time and uniformly close to f on [0, t + 1] is d-close, by uniform continuity of f there.

namespace OMA.P180114

open OMA.S_mo_180114 Topology Filter Uniformity

theorem nbhd (f : {f : C(NNReal, ℝ) // f 0 = 0}) (K : Set NNReal) (hK : IsCompact K) (r : ℝ)
    (hr : 0 < r) : {g : {f : C(NNReal, ℝ) // f 0 = 0} | ∀ x ∈ K, |f.1 x - g.1 x| < r} ∈ 𝓝 f := by
  have hV : {fg : C(NNReal, ℝ) × C(NNReal, ℝ) | ∀ x ∈ K, (fg.1 x, fg.2 x) ∈
      {p : ℝ × ℝ | dist p.1 p.2 < r}} ∈ 𝓤 C(NNReal, ℝ) :=
    ContinuousMap.hasBasis_compactConvergenceUniformity.mem_of_mem
      (i := (K, {p : ℝ × ℝ | dist p.1 p.2 < r})) ⟨hK, Metric.dist_mem_uniformity hr⟩
  have hb := UniformSpace.ball_mem_nhds f.1 hV
  have hc := continuous_subtype_val.continuousAt.preimage_mem_nhds (x := f) hb
  refine mem_of_superset hc ?_
  intro g hg x hx
  have := hg x hx
  simpa [Real.dist_eq] using this

end OMA.P180114

open OMA.P180114 OMA.S_mo_180114 Topology Filter Uniformity in
theorem OMA.solution : type_of% @OMA.S_mo_180114.main := by
  have : SecondCountableTopology {f : C(NNReal, ℝ) // f 0 = 0} :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Omega
  refine ⟨D, hDc, ?_⟩
  rintro ⟨t, f⟩ ε hε
  set K : Set NNReal := Set.Icc 0 (t + 1) with hKdef
  have hK : IsCompact K := isCompact_Icc
  have huc := hK.uniformContinuousOn_of_continuous f.1.continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδf⟩ := huc (ε / 4) (by positivity)
  set η : ℝ := min (min δ 1) (ε / 4) with hη
  have hη0 : 0 < η := by positivity
  have hS : Metric.ball t η ×ˢ {g : {f : C(NNReal, ℝ) // f 0 = 0} | ∀ x ∈ K, |f.1 x - g.1 x| < ε / 4}
      ∈ 𝓝 ((t, f) : Omega) :=
    prod_mem_nhds (Metric.ball_mem_nhds t hη0) (nbhd f K hK (ε / 4) (by positivity))
  obtain ⟨⟨q, g⟩, ⟨hq, hg⟩, hqD⟩ :=
    mem_closure_iff_nhds.1 (hDd.closure_eq ▸ Set.mem_univ ((t, f) : Omega)) _ hS
  refine ⟨(q, g), hqD, ?_⟩
  simp only [Metric.mem_ball, NNReal.dist_eq] at hq
  simp only [Set.mem_ofPred_eq] at hg
  have hqt : |(t : ℝ) - q| < η := by rwa [abs_sub_comm]
  have hq1 : (q : ℝ) ≤ t + 1 := by
    have := (abs_lt.1 hq).2; have : η ≤ 1 := (min_le_left _ _).trans (min_le_right _ _); linarith
  have hsup : ⨆ u : NNReal, |f.1 (min t u) - g.1 (min q u)| ≤ ε / 2 := by
    refine ciSup_le fun u => ?_
    have h1 : min t u ∈ K := ⟨zero_le, (min_le_left _ _).trans (by simp)⟩
    have h2 : min q u ∈ K := by
      refine ⟨zero_le, ?_⟩
      have : ((min q u : NNReal) : ℝ) ≤ t + 1 := by
        rw [NNReal.coe_min]; exact (min_le_left _ _).trans hq1
      exact_mod_cast this
    have hd : dist (min t u) (min q u) < δ := by
      rw [NNReal.dist_eq, NNReal.coe_min, NNReal.coe_min]
      calc |min (t : ℝ) u - min (q : ℝ) u| ≤ |(t : ℝ) - q| := abs_min_sub_min_le_max _ _ _ _ |>.trans
              (by simp)
        _ < η := hqt
        _ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have e1 := hδf _ h1 _ h2 hd
    rw [Real.dist_eq] at e1
    have e2 := hg _ h2
    calc |f.1 (min t u) - g.1 (min q u)|
        ≤ |f.1 (min t u) - f.1 (min q u)| + |f.1 (min q u) - g.1 (min q u)| := abs_sub_le _ _ _
      _ ≤ ε / 2 := by linarith
  have hη4 : η ≤ ε / 4 := min_le_right _ _
  show |(t : ℝ) - q| + ⨆ u : NNReal, |f.1 (min t u) - g.1 (min q u)| < ε
  linarith
