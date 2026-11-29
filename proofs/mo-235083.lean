import OMAStatements.S_mo_235083

open Filter MeasureTheory Set Topology OMA.S_mo_235083

namespace SingularSetProof

private noncomputable def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

private def good {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Ω → ℝ)
    (k m : ℕ) (x : Ω) (p : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ y : Ω, dist y x < step m →
    f y ≤ f x + inner ℝ p (y.val - x.val) + step k * dist y x

private def patch {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Ω → ℝ)
    (R k m : ℕ) : Set Ω :=
  {x | ∃ p ∈ Metric.closedBall 0 (R : ℝ), good f k m x p}

private theorem closed_patch {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (f : Ω → ℝ)
    (hf : UpperSemicontinuous f) (R k m : ℕ) : IsClosed (patch f R k m) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (R : ℝ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let G : Set (Ω × K) := {z | good f k m z.1 z.2}
  have hG : IsClosed G := by
    change IsClosed {z : Ω × K | ∀ y : Ω, dist y z.1 < step m →
      f y ≤ f z.1 + inner ℝ z.2.val (y.val - z.1.val) + step k * dist y z.1}
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro y
    simp only [imp_iff_not_or, not_lt]
    apply IsClosed.union
    · exact isClosed_le continuous_const (continuous_const.dist continuous_fst)
    · have hi : Continuous (fun z : Ω × K => inner ℝ z.2.val (y.val - z.1.val)) := by fun_prop
      have hd : Continuous (fun z : Ω × K => step k * dist y z.1) := by fun_prop
      exact (((hf.comp continuous_fst).add hi.upperSemicontinuous).add
        hd.upperSemicontinuous).isClosed_preimage (f y)
  have heq : patch f R k m = Prod.fst '' G := by
    ext x
    constructor
    · rintro ⟨p, hp, hg⟩
      exact ⟨(x, ⟨p, hp⟩), hg, rfl⟩
    · rintro ⟨⟨x, p⟩, hg, rfl⟩
      exact ⟨p, p.property, hg⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace G hG

private theorem nonempty_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (f : Ω → ℝ) (x : Ω) :
    (superdifferential f x).Nonempty ↔ ∃ R : ℕ, ∀ k : ℕ, ∃ m : ℕ, x ∈ patch f R k m := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨R, hR⟩ := exists_nat_ge ‖p‖
    refine ⟨R, fun k => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hp (step k) (by unfold step; positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
    exact ⟨m, p, by simpa using hR, fun y hy => h y (hy.trans hm)⟩
  · rintro ⟨R, h⟩
    choose m hm using h
    choose p hp hg using hm
    obtain ⟨q, _, σ, hσ, hq⟩ := (isCompact_closedBall _ _).tendsto_subseq hp
    refine ⟨q, fun ε hε => ?_⟩
    have hs : Tendsto (fun i => step (σ i)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    have hd := ((tendsto_iff_dist_tendsto_zero.mp hq).add hs).eventually_lt_const
      (show (0 : ℝ) + 0 < ε by linarith)
    obtain ⟨i, hi⟩ := hd.exists
    refine ⟨step (m (σ i)), by unfold step; positivity, fun y hy => ?_⟩
    have hbase := hg (σ i) y hy
    have hinner := real_inner_le_norm (p (σ i) - q) (y.val - x.val)
    rw [inner_sub_left] at hinner
    change dist (p (σ i)) q + step (σ i) < ε at hi
    rw [dist_eq_norm] at hi
    have hdist : dist y x = ‖y.val - x.val‖ := dist_eq_norm y.val x.val
    rw [hdist] at hbase ⊢
    nlinarith [mul_le_mul_of_nonneg_right hi.le (norm_nonneg (y.val - x.val))]

end SingularSetProof

theorem OMA.solution : type_of% @OMA.S_mo_235083.main := by
  intro d Ω ho hc hb f hf
  have hu := hf.elim Continuous.upperSemicontinuous id
  have hm : MeasurableSet {x : Ω | (superdifferential f x).Nonempty} := by
    simp_rw [SingularSetProof.nonempty_iff, Set.ofPred_exists, Set.ofPred_forall]
    refine MeasurableSet.iUnion fun R => MeasurableSet.iInter fun k => ?_
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun m => (SingularSetProof.closed_patch f hu R k m).measurableSet
  apply MeasurableSet.nullMeasurableSet
  apply ho.measurableSet.subtype_image
  simpa only [Set.compl_ofPred, Set.not_nonempty_iff_eq_empty] using hm.compl
