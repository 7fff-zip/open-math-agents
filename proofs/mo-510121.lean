import OMAStatements.S_mo_510121

open Set Filter OMA.S_mo_510121
open scoped BigOperators ENNReal NNReal

private abbrev Profile := lp (fun _ : ℕ => ℝ) 1

private structure Allowed (h : ℝ) (p : Profile) : Prop where
  height_nonneg : 0 ≤ h
  entries_nonneg : ∀ n, 0 ≤ p n
  mass : ∑' n, p n = 1
  finite_support : ∃ N, ∀ n ≥ N, p n = 0
  vanishes_below : ∀ n : ℕ, (n : ℝ) < h → p n = 0

private abbrev Model := {v : WithLp 1 (ℝ × Profile) // Allowed v.fst v.snd}

private abbrev height (x : Model) : ℝ := x.1.fst
private abbrev profile (x : Model) : Profile := x.1.snd

private def point (h : ℝ) (p : Profile) (hp : Allowed h p) : Model :=
  ⟨WithLp.toLp 1 (h, p), hp⟩

private lemma dist_model (x y : Model) :
    dist x y = |height x - height y| + ‖profile x - profile y‖ := by
  change dist x.1 y.1 = _
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp [Real.dist_eq, dist_eq_norm]

private lemma norm_profile (p : Profile) : ‖p‖ = ∑' n, |p n| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [Real.norm_eq_abs]

private lemma summable_profile (p : Profile) : Summable fun n => p n :=
  Summable.of_norm (by simpa using (lp.memℓp p).summable (by simp))

private lemma norm_one (x : Model) : ‖profile x‖ = 1 := by
  rw [norm_profile]
  simpa only [abs_of_nonneg (x.2.entries_nonneg _)] using x.2.mass

private lemma horizontal_bound (x y : Model) : ‖profile x - profile y‖ ≤ 2 := by
  calc
    _ ≤ ‖profile x‖ + ‖profile y‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_one, norm_one]; norm_num

private lemma horizontal_disjoint (x y : Model)
    (h : ∀ n, profile x n = 0 ∨ profile y n = 0) : ‖profile x - profile y‖ = 2 := by
  rw [norm_profile]
  have he (n : ℕ) : |(profile x - profile y) n| = profile x n + profile y n := by
    simp only [lp.coeFn_sub, Pi.sub_apply]
    rcases h n with h₁ | h₂
    · simp [h₁, abs_of_nonneg (y.2.entries_nonneg n)]
    · simp [h₂, abs_of_nonneg (x.2.entries_nonneg n)]
  simp_rw [he]
  rw [(summable_profile _).tsum_add (summable_profile _), x.2.mass, y.2.mass]
  norm_num

private def vertex (t : ℝ) (ht : 0 ≤ t) (n : ℕ) (hn : t ≤ n) : Model :=
  point t (lp.single 1 n 1) (by
    refine ⟨ht, ?_, ?_, ⟨n+1, ?_⟩, ?_⟩
    · intro k
      by_cases hk : k = n <;> simp [lp.single_apply, Pi.single_apply, hk]
    · rw [tsum_eq_single n (fun k hk => lp.single_apply_ne 1 n 1 hk)]
      exact lp.single_apply_self _ _ _
    · intro k hk
      apply lp.single_apply_ne
      omega
    · intro k hk
      apply lp.single_apply_ne
      intro he
      subst k
      linarith)

private lemma at_height (x : Model) {h : ℝ} (h₀ : 0 ≤ h) (hh : h ≤ height x) :
    Allowed h (profile x) :=
  ⟨h₀, x.2.entries_nonneg, x.2.mass, x.2.finite_support,
    fun n hn => x.2.vanishes_below n (hn.trans_le hh)⟩

private noncomputable def mix (p q : Profile) (r : ℝ) : Profile := (1-r) • p + r • q

private lemma mix_allowed (x y : Model) (hxy : height x ≤ height y)
    (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : Allowed (height x) (mix (profile x) (profile y) r) := by
  have entry (n : ℕ) : (mix (profile x) (profile y) r) n =
      (1-r) * profile x n + r * profile y n := by
    simp only [mix, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨x.2.height_nonneg, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [entry]
    exact add_nonneg (mul_nonneg (by linarith) (x.2.entries_nonneg n))
      (mul_nonneg h0 (y.2.entries_nonneg n))
  · simp_rw [entry]
    rw [((summable_profile (profile x)).mul_left _).tsum_add
      ((summable_profile (profile y)).mul_left _), tsum_mul_left, tsum_mul_left, x.2.mass, y.2.mass]
    ring
  · obtain ⟨N, hN⟩ := x.2.finite_support
    obtain ⟨M, hM⟩ := y.2.finite_support
    exact ⟨max N M, fun n hn => by rw [entry, hN n (by omega), hM n (by omega)]; ring⟩
  · intro n hn
    rw [entry, x.2.vanishes_below n hn, y.2.vanishes_below n (hn.trans_le hxy)]
    ring

private lemma mix_sub (p q : Profile) (s t : ℝ) :
    mix p q s - mix p q t = (s-t) • (q-p) := by
  simp only [mix, sub_smul, smul_sub]
  abel

private lemma segments : HasSegments Model := by
  intro x y
  wlog hxy : height x ≤ height y generalizing x y
  · obtain ⟨γ, hγ, h0, h1⟩ := this y x (le_of_not_ge hxy)
    let rev (u : Icc (0 : ℝ) (dist x y)) : Icc (0 : ℝ) (dist y x) :=
      ⟨dist y x - u, by
        rw [dist_comm y x]
        exact ⟨sub_nonneg.mpr u.2.2, sub_le_self _ u.2.1⟩⟩
    refine ⟨γ ∘ rev, hγ.comp (Isometry.of_dist_eq fun u v => ?_), ?_, ?_⟩
    · change dist (dist y x - (u : ℝ)) (dist y x - (v : ℝ)) = dist (u : ℝ) (v : ℝ)
      rw [Real.dist_eq, Real.dist_eq, ← abs_neg]
      congr 1
      ring
    · have he : rev ⟨0, le_rfl, dist_nonneg⟩ = ⟨dist y x, dist_nonneg, le_rfl⟩ :=
        Subtype.ext (sub_zero _)
      simpa only [Function.comp_apply, he] using h1
    · have he : rev ⟨dist x y, dist_nonneg, le_rfl⟩ = ⟨0, le_rfl, dist_nonneg⟩ := by
        apply Subtype.ext
        simp [rev, dist_comm]
      simpa only [Function.comp_apply, he] using h0
  let a := ‖profile y - profile x‖
  have ha : 0 ≤ a := norm_nonneg _
  have hd : dist x y = height y - height x + a := by
    rw [dist_model, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), norm_sub_rev]
  have haD : a ≤ dist x y := by linarith
  let m (t : ℝ) := min t a
  let r (t : ℝ) := m t / a
  have hm (t : ℝ) (ht : 0 ≤ t) : 0 ≤ m t := le_min ht ha
  have hr (t : ℝ) (ht : 0 ≤ t) : 0 ≤ r t ∧ r t ≤ 1 := by
    by_cases hz : a = 0
    · simp [r, hz]
    · exact ⟨div_nonneg (hm t ht) ha, (div_le_one (lt_of_le_of_ne ha (Ne.symm hz))).mpr (min_le_right _ _)⟩
  have hfull (t : ℝ) (ht : a ≤ t) : mix (profile x) (profile y) (r t) = profile y := by
    by_cases hz : a = 0
    · have he : profile y = profile x := sub_eq_zero.mp (norm_eq_zero.mp hz)
      simp [r, hz, mix, he]
    · simp [r, m, min_eq_right ht, hz, mix]
  let γ (t : Icc (0 : ℝ) (dist x y)) : Model :=
    point (height x + ((t : ℝ) - m t)) (mix (profile x) (profile y) (r t)) (by
      rcases le_total (t : ℝ) a with ht | ht
      · rw [show m t = (t : ℝ) from min_eq_left ht, sub_self, add_zero]
        exact mix_allowed x y hxy _ (hr _ t.2.1).1 (hr _ t.2.1).2
      · rw [hfull _ ht, show m t = a from min_eq_right ht]
        exact at_height y (by linarith [x.2.height_nonneg]) (by linarith [t.2.2]))
  refine ⟨γ, Isometry.of_dist_eq fun s t => ?_, ?_, ?_⟩
  · rw [dist_model]
    change |height x + ((s : ℝ) - m s) - (height x + ((t : ℝ) - m t))| +
      ‖mix (profile x) (profile y) (r s) - mix (profile x) (profile y) (r t)‖ = |(s : ℝ) - (t : ℝ)|
    rw [mix_sub, norm_smul, Real.norm_eq_abs]
    change _ + |r s - r t| * a = _
    have hmabs : |r s - r t| * a = |m s - m t| := by
      by_cases hz : a = 0
      · simp [m, hz, min_eq_right s.2.1, min_eq_right t.2.1]
      · dsimp [r]
        rw [← sub_div, abs_div, abs_of_nonneg ha, div_mul_cancel₀ _ hz]
    rw [hmabs]
    have hm_mono : Monotone m := fun u v huv => min_le_min_right _ huv
    have hv_mono : Monotone (fun u : ℝ => u - m u) := by
      intro u v huv
      rcases le_total v a with hv | hv
      · simp [m, min_eq_left (huv.trans hv), min_eq_left hv]
      · rcases le_total u a with hu | hu
        · simpa [m, min_eq_left hu, min_eq_right hv] using sub_nonneg.mpr hv
        · simpa [m, min_eq_right hu, min_eq_right hv] using huv
    rcases le_total (s : ℝ) (t : ℝ) with hst | hts
    · rw [abs_of_nonpos (by linarith [hv_mono hst]), abs_of_nonpos (sub_nonpos.mpr (hm_mono hst)),
        abs_of_nonpos (sub_nonpos.mpr hst)]
      ring
    · rw [abs_of_nonneg (by linarith [hv_mono hts]), abs_of_nonneg (sub_nonneg.mpr (hm_mono hts)),
        abs_of_nonneg (sub_nonneg.mpr hts)]
      ring
  · apply Subtype.ext
    apply WithLp.ofLp_injective
    change (height x + (0 - m 0), mix (profile x) (profile y) (r 0)) = _
    simp [m, r, mix, min_eq_left ha] <;> rfl
  · apply Subtype.ext
    apply WithLp.ofLp_injective
    change (height x + (dist x y - m (dist x y)), mix (profile x) (profile y) (r (dist x y))) = _
    rw [hfull _ haD, show m (dist x y) = a from min_eq_right haD]
    apply Prod.ext
    · change height x + (dist x y - a) = height y
      linarith
    · rfl

private lemma line_four_point (a b c d : ℝ) :
    |a-b| + |c-d| ≤ max (|a-c| + |b-d|) (|a-d| + |b-c|) := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
    exact le_trans (by linarith [neg_le_abs (a-d), le_abs_self (b-c)]) (le_max_right _ _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    exact le_trans (by linarith [neg_le_abs (a-c), le_abs_self (b-d)]) (le_max_left _ _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hcd)]
    exact le_trans (by linarith [le_abs_self (a-c), neg_le_abs (b-d)]) (le_max_left _ _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    exact le_trans (by linarith [le_abs_self (a-d), neg_le_abs (b-c)]) (le_max_right _ _)

private lemma hyperbolic : FourPointHyperbolic Model := by
  refine ⟨4, by norm_num, fun a b c d => ?_⟩
  have below (x y : Model) : |height x - height y| ≤ dist x y := by
    rw [dist_model]
    linarith [norm_nonneg (profile x - profile y)]
  have above (x y : Model) : dist x y ≤ |height x - height y| + 2 := by
    rw [dist_model]
    linarith [horizontal_bound x y]
  have hmax := max_le_max (add_le_add (below a c) (below b d)) (add_le_add (below a d) (below b c))
  linarith [above a b, above c d,
    (line_four_point (height a) (height b) (height c) (height d)).trans hmax]

private lemma no_ray (g : ℝ≥0 → Model) (hg : Isometry g) : False := by
  let x := g 0
  have h0 : 0 ≤ height x := x.2.height_nonneg
  obtain ⟨N, hN⟩ := x.2.finite_support
  let T₀ : ℝ := height x + 2 + N + 1
  have hheight (t : ℝ≥0) (ht : T₀ ≤ t) : height (g t) = (t : ℝ) + height x - 2 := by
    dsimp [T₀] at ht
    have hdist : dist x (g t) = (t : ℝ) := by
      change dist (g 0) (g t) = _
      rw [hg.dist_eq]
      simp [NNReal.dist_eq]
    rw [dist_model] at hdist
    have hn : height x ≤ height (g t) := by
      by_contra! hn
      rw [abs_of_nonneg (sub_nonneg.mpr hn.le)] at hdist
      linarith [horizontal_bound x (g t), (g t).2.height_nonneg, Nat.cast_nonneg (α := ℝ) N]
    rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hdist
    have hbig : (N : ℝ) < height (g t) := by
      linarith [horizontal_bound x (g t), ht]
    have hdis := horizontal_disjoint x (g t) fun n => by
      by_cases hn : N ≤ n
      · exact Or.inl (hN n hn)
      · exact Or.inr ((g t).2.vanishes_below n
          ((Nat.cast_lt.mpr (Nat.lt_of_not_ge hn)).trans hbig))
    linarith
  let t₁ : ℝ≥0 := ⟨T₀, by dsimp [T₀]; positivity⟩
  obtain ⟨M, hM⟩ := (g t₁).2.finite_support
  let t₂ : ℝ≥0 := t₁ + M + 1
  have ht₁ : T₀ ≤ (t₁ : ℝ) := le_rfl
  have ht₂ : T₀ ≤ (t₂ : ℝ) := by
    change T₀ ≤ T₀ + (M : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hh₁ := hheight t₁ ht₁
  have hh₂ := hheight t₂ ht₂
  have hbig : (M : ℝ) < height (g t₂) := by
    rw [hh₂]
    change (M : ℝ) < T₀ + (M : ℝ) + 1 + height x - 2
    dsimp [T₀]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hdis := horizontal_disjoint (g t₁) (g t₂) fun n => by
    by_cases hn : M ≤ n
    · exact Or.inl (hM n hn)
    · exact Or.inr ((g t₂).2.vanishes_below n
        ((Nat.cast_lt.mpr (Nat.lt_of_not_ge hn)).trans hbig))
  have hd := hg.dist_eq t₁ t₂
  rw [dist_model, hdis, hh₁, hh₂, NNReal.dist_eq] at hd
  rw [show (t₁ : ℝ) + height x - 2 - ((t₂ : ℝ) + height x - 2) = (t₁ : ℝ) - t₂ by ring] at hd
  linarith

private lemma nonproper : ¬ ProperSpace Model := by
  intro hp
  letI := hp
  let v (n : ℕ) := vertex 0 le_rfl n (Nat.cast_nonneg n)
  have heq (n m : ℕ) (hn : n ≠ m) : dist (v n) (v m) = 2 := by
    rw [dist_model, horizontal_disjoint]
    · change |(0 : ℝ) - 0| + 2 = 2
      norm_num
    · intro k
      by_cases hk : k = n
      · exact Or.inr (lp.single_apply_ne 1 m 1 (hk.trans_ne hn))
      · exact Or.inl (lp.single_apply_ne 1 n 1 hk)
  have hmem (n : ℕ) : v n ∈ Metric.closedBall (v 0) 2 := by
    rw [Metric.mem_closedBall]
    by_cases hn : n = 0
    · simp [hn]
    · exact (heq n 0 hn).le
  obtain ⟨_, _, φ, hφ, hlim⟩ := (isCompact_closedBall (v 0) 2).tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 one_pos
  have hd := hN N le_rfl (N+1) (by omega)
  change dist (v (φ N)) (v (φ (N+1))) < 1 at hd
  rw [heq _ _ (hφ.injective.ne (by omega))] at hd
  norm_num at hd

theorem OMA.solution : type_of% @OMA.S_mo_510121.main := by
  refine ⟨Model, inferInstance, segments, hyperbolic, nonproper, ?_, fun g hg => no_ray g hg⟩
  let f (t : ℝ≥0) : Model := vertex t t.2 ⌈(t : ℝ)⌉₊ (Nat.le_ceil _)
  refine ⟨f, fun s t => ?_⟩
  rw [dist_model, NNReal.dist_eq]
  change abs (abs ((s : ℝ) - t) + ‖profile (f s) - profile (f t)‖ - abs ((s : ℝ) - t)) ≤ 2
  rw [add_sub_cancel_left, abs_of_nonneg (norm_nonneg _)]
  exact horizontal_bound (f s) (f t)
