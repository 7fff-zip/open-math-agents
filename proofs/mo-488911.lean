import OMAStatements.S_mo_488911

open Function Set MeasureTheory
open scoped ENNReal
open OMA.S_mo_488911

theorem OMA.solution : type_of% @OMA.S_mo_488911.main := by
  intro G _ _ _ _ _ _ μ _ _ f hc hsurj
  have hp : MeasurePreserving f μ μ := f.measurePreserving hc hsurj rfl
  constructor
  · intro he U V hU hUne hV hVne
    by_contra! hmiss
    let W : Set G := ⋃ n : ℕ, (f^[n]) ⁻¹' V
    have hW : IsOpen W := isOpen_iUnion fun n => hV.preimage (hc.iterate n)
    have hVW : V ⊆ W := fun x hx => mem_iUnion.mpr ⟨0, hx⟩
    have hpre : f ⁻¹' W ⊆ W := by
      intro x hx
      rcases mem_iUnion.mp hx with ⟨n, hn⟩
      exact mem_iUnion.mpr ⟨n + 1, hn⟩
    rcases he.ae_empty_or_univ_of_preimage_ae_le hW.measurableSet.nullMeasurableSet
        (Filter.Eventually.of_forall hpre) with hnull | hfull
    · exact (hV.measure_pos (μ := μ) hVne).ne' <|
        measure_mono_null hVW (by simpa using measure_congr hnull)
    · have hUW : U ⊆ Wᶜ := by
        intro x hx hxW
        obtain ⟨n, hn⟩ := mem_iUnion.mp hxW
        exact hmiss n x hx hn
      exact (hU.measure_pos (μ := μ) hUne).ne' <|
        measure_mono_null hUW (by simpa using hfull)
  · intro ht
    refine ⟨hp, ⟨?_⟩⟩
    intro s hs hfs
    let v : Lp ℝ 1 μ := indicatorConstLp 1 hs (measure_ne_top μ s) 1
    let L : G → C(G, G) := fun g => ⟨(g * ·), continuous_const.mul continuous_id⟩
    have hL : Continuous L := ContinuousMap.continuous_of_continuous_uncurry L
      (continuous_fst.mul continuous_snd)
    have hmp : ∀ g, MeasurePreserving (L g) μ μ := measurePreserving_mul_left μ
    let P := Lp.compMeasurePreserving (E := ℝ) (p := 1) f hp
    let T : G → Lp ℝ 1 μ := fun g => Lp.compMeasurePreserving (L g) (hmp g) v
    have hT : Continuous T := continuous_const.compMeasurePreservingLp hL hmp (by simp)
    have hPv : P v = v := by
      change Lp.compMeasurePreserving f hp (indicatorConstLp 1 hs _ (1 : ℝ)) = _
      rw [Lp.indicatorConstLp_compMeasurePreserving]
      exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mpr (Filter.EventuallyEq.of_eq hfs)
    have hPT (g : G) : P (T (f g)) = T g := by
      have hcomp : (L (f g) : G → G) ∘ f = f ∘ L g :=
        funext fun x => (f.map_mul g x).symm
      change Lp.compMeasurePreserving f hp
          (Lp.compMeasurePreserving (L (f g)) (hmp (f g)) v) = _
      rw [← Lp.compMeasurePreserving_comp_apply v (hmp (f g)) hp]
      simp only [hcomp]
      exact congrArg (Lp.compMeasurePreserving (L g) (hmp g)) hPv
    let d : G → ℝ := fun g => dist (T g) v
    have hd : Continuous d := hT.dist continuous_const
    have hdf (g : G) : d (f g) = d g := by
      change dist (T (f g)) v = dist (T g) v
      calc
        _ = dist (P (T (f g))) (P v) :=
          ((Lp.isometry_compMeasurePreserving (E := ℝ) (p := 1) hp).dist_eq _ _).symm
        _ = _ := by rw [hPT, hPv]
    have hdone : d 1 = 0 := by
      have hOne : (L 1 : G → G) = id := funext one_mul
      have hT1 : T 1 = v := by
        change Lp.compMeasurePreserving (L 1) (hmp 1) v = v
        simp only [hOne, Lp.compMeasurePreserving_id_apply]
      simp [d, hT1]
    have hdz (g : G) : d g = 0 := by
      by_contra h
      have hg : 0 < d g := lt_of_le_of_ne dist_nonneg (Ne.symm h)
      let r := d g / 2
      have hre : 0 < r := by dsimp [r]; positivity
      have hrg : r < d g := by dsimp [r]; linarith
      let U : Set G := {x | d x < r}
      let V : Set G := {x | r < d x}
      obtain ⟨n, x, hx, hn⟩ :=
        ht U V (isOpen_lt hd continuous_const) ⟨1, by change d 1 < r; rwa [hdone]⟩
          (isOpen_lt continuous_const hd) ⟨g, hrg⟩
      have hiter : d (f^[n] x) = d x := by
        clear hn
        induction n with
        | zero => rfl
        | succ n ih =>
          simpa only [Function.iterate_succ_apply', hdf] using ih
      change d x < r at hx
      change r < d (f^[n] x) at hn
      rw [hiter] at hn
      exact (not_lt_of_ge hn.le) hx
    apply aeconst_of_forall_preimage_smul_ae_eq G hs.nullMeasurableSet
    intro g
    have heq : T g = v := dist_eq_zero.mp (hdz g)
    change Lp.compMeasurePreserving (g * ·) (hmp g)
        (indicatorConstLp 1 hs _ (1 : ℝ)) = indicatorConstLp 1 hs _ 1 at heq
    rw [Lp.indicatorConstLp_compMeasurePreserving] at heq
    exact (indicatorConstLp_inj _ _ _ _ one_ne_zero).mp heq
