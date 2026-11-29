import OMAStatements.S_mo_337473
import Mathlib

-- Problem: MO 337473 (continuity of t ↦ E_{Q_Y}[X_t] for some non-null Y).
-- Upstream: statements/mo-337473.lean (declaration OMA.S_mo_337473.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `S` be a measurable full-measure set of continuous paths and `Y_M` the set of `ω ∈ S` with
`|X_q ω| ≤ M` at all grid points `q = k/(n+1) ∈ [0,1]`. By continuity, `|X_t ω| ≤ M` for all
`t ∈ [0,1]` on `Y_M`; paths in `S` are bounded on the compact interval, so the `Y_M` cover `S` and
some `Y_M` is non-null. On `Y_M` the paths are continuous and uniformly bounded by `M`, so dominated
convergence makes `t ↦ ∫ X_t dP[|Y_M]` continuous within `[0,1]` at every `t ∈ [0,1]`. -/

namespace MO337473Aux

open MeasureTheory ProbabilityTheory Filter Topology

theorem gmem (p : ℕ × ℕ) (hp : p.2 ≤ p.1 + 1) :
    ((p.2 : ℝ) / ((p.1 : ℝ) + 1)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_one hn]
  exact_mod_cast hp

theorem grid_mem (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ⌊x * ((n : ℝ) + 1)⌋₊ ≤ n + 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h0 : 0 ≤ x * ((n : ℝ) + 1) := mul_nonneg hx.1 hn.le
  have h1 : (⌊x * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ x * ((n : ℝ) + 1) := Nat.floor_le h0
  have h2 : x * ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by nlinarith [hx.2]
  have : (⌊x * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem grid_tendsto (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => ((⌊x * ((n : ℝ) + 1)⌋₊ : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 x) := by
  have hlow : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    have := (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_)
    (fun n => ?_)
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : x * ((n : ℝ) + 1) < (⌊x * ((n : ℝ) + 1)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    show x - 1 / ((n : ℝ) + 1) ≤ ((⌊x * ((n : ℝ) + 1)⌋₊ : ℕ) : ℝ) / ((n : ℝ) + 1)
    rw [le_div_iff₀ hn]
    have e : (x - 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = x * ((n : ℝ) + 1) - 1 := by
      rw [sub_mul, one_div_mul_cancel hn.ne']
    linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h0 : 0 ≤ x * ((n : ℝ) + 1) := mul_nonneg hx.1 hn.le
    have h1 : (⌊x * ((n : ℝ) + 1)⌋₊ : ℝ) ≤ x * ((n : ℝ) + 1) := Nat.floor_le h0
    show ((⌊x * ((n : ℝ) + 1)⌋₊ : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ x
    rw [div_le_iff₀ hn]
    linarith

theorem bound_all (X : ℝ → Ω → ℝ) (ω : Ω) (M : ℝ)
    (hc : ContinuousOn (fun t => X t ω) (Set.Icc 0 1))
    (hg : ∀ p : ℕ × ℕ, p.2 ≤ p.1 + 1 → |X ((p.2 : ℝ) / ((p.1 : ℝ) + 1)) ω| ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |X x ω| ≤ M := by
  intro x hx
  have hq := grid_tendsto x hx
  have hqw : Tendsto (fun n : ℕ => ((⌊x * ((n : ℝ) + 1)⌋₊ : ℕ) : ℝ) / ((n : ℝ) + 1)) atTop
      (𝓝[Set.Icc 0 1] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq, Eventually.of_forall (fun n => gmem (n, _) (grid_mem x hx n))⟩
  have hcx := (hc x hx).tendsto.comp hqw
  have habs := (continuous_abs.tendsto _).comp hcx
  exact le_of_tendsto' habs (fun n => hg (n, _) (grid_mem x hx n))

theorem solve : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ),
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Measurable (X t)) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Integrable (X t) P) →
    (∀ᵐ ω ∂P, ContinuousOn (fun t => X t ω) (Set.Icc 0 1)) →
    ∃ Y : Set Ω, MeasurableSet Y ∧ P Y ≠ 0 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ContinuousWithinAt (fun s => ∫ ω, X s ω ∂(P[|Y])) (Set.Icc 0 1) t := by
  intro Ω _ P _ X hmeas _ hcont
  obtain ⟨S, hSsub, hSmeas, hSfull⟩ : ∃ S : Set Ω,
      S ⊆ {ω | ContinuousOn (fun t => X t ω) (Set.Icc 0 1)} ∧ MeasurableSet S ∧ P Sᶜ = 0 := by
    rw [ae_iff] at hcont
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_measurable_superset_of_null hcont
    refine ⟨Tᶜ, ?_, hT2.compl, by simpa using hT3⟩
    intro ω hω
    by_contra hc
    exact hω (hT1 hc)
  let G : Set (ℕ × ℕ) := {p | p.2 ≤ p.1 + 1}
  let Yset : ℕ → Set Ω := fun M =>
    S ∩ ⋂ p ∈ G, {ω | |X ((p.2 : ℝ) / ((p.1 : ℝ) + 1)) ω| ≤ (M : ℝ)}
  have hYmeas : ∀ M, MeasurableSet (Yset M) := by
    intro M
    refine hSmeas.inter (MeasurableSet.biInter (Set.to_countable _) (fun p hp => ?_))
    exact measurableSet_le (continuous_abs.measurable.comp (hmeas _ (gmem p hp)))
      measurable_const
  have hYbound : ∀ M, ∀ ω ∈ Yset M, ∀ x ∈ Set.Icc (0 : ℝ) 1, |X x ω| ≤ (M : ℝ) := by
    intro M ω hω
    have hω2 := hω.2
    simp only [Set.mem_iInter₂, Set.mem_setOf_eq] at hω2
    exact bound_all X ω M (hSsub hω.1) (fun p hp => hω2 p hp)
  obtain ⟨M, hM⟩ : ∃ M, P (Yset M) ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hU : P (⋃ M, Yset M) = 0 := measure_iUnion_null hall
    have hS_sub : S ⊆ ⋃ M, Yset M := by
      intro ω hω
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hSsub hω)
      refine Set.mem_iUnion.mpr ⟨⌈C⌉₊, hω, ?_⟩
      simp only [Set.mem_iInter₂, Set.mem_setOf_eq]
      intro p hp
      have h1 := hC _ (gmem p hp)
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (Nat.le_ceil C)
    have hPS : P S = 0 := measure_mono_null hS_sub hU
    have h2 : P Set.univ ≤ P S + P Sᶜ := by
      rw [← Set.union_compl_self S]
      exact measure_union_le _ _
    rw [hPS, hSfull, measure_univ] at h2
    norm_num at h2
  have : IsProbabilityMeasure (P[|Yset M]) := cond_isProbabilityMeasure hM
  refine ⟨Yset M, hYmeas M, hM, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply continuousWithinAt_of_dominated (bound := fun _ => (M : ℝ))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hmeas x hx).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_cond_mem (hYmeas M)] with ω hω
    rw [Real.norm_eq_abs]
    exact hYbound M ω hω x hx
  · exact integrable_const _
  · filter_upwards [ae_cond_mem (hYmeas M)] with ω hω
    exact hSsub hω.1 t ht

end MO337473Aux

theorem OMA.solution : type_of% @OMA.S_mo_337473.main := MO337473Aux.solve
