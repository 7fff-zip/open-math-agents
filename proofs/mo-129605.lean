import OMAStatements.S_mo_129605

/-!
# The Sorgenfrey plane is a counterexample

The answer to the question is no (math.stackexchange answer to question 380022). Let `X` be the
Sorgenfrey plane: `ℝ × ℝ` where a set is open when it contains, around each of its points `p`,
a half-open box `[p.1, p.1 + ε) × [p.2, p.2 + ε)`. It is Hausdorff (finer than the usual plane)
and separable (rational points are dense), hence every family of pairwise disjoint nonempty open
sets is countable. The antidiagonal `S = {p | p.1 + p.2 = 0}` is uncountable and closed, and
each half-open box is clopen; a suitable box around any point meets `S` in at most that point.
-/

namespace Mo129605Proof

open Set

/-- The half-open box `[p.1, p.1 + ε) × [p.2, p.2 + ε)`. -/
def box (p : ℝ × ℝ) (ε : ℝ) : Set (ℝ × ℝ) := Ico p.1 (p.1 + ε) ×ˢ Ico p.2 (p.2 + ε)

lemma mem_box_self {p : ℝ × ℝ} {ε : ℝ} (h : 0 < ε) : p ∈ box p ε :=
  ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩

/-- Openness in the Sorgenfrey plane. -/
def sOpen (U : Set (ℝ × ℝ)) : Prop := ∀ p ∈ U, ∃ ε > 0, box p ε ⊆ U

lemma sOpen_univ : sOpen univ := fun _ _ => ⟨1, one_pos, subset_univ _⟩

lemma sOpen_inter {U V : Set (ℝ × ℝ)} (hU : sOpen U) (hV : sOpen V) : sOpen (U ∩ V) := by
  rintro p ⟨hpU, hpV⟩
  obtain ⟨ε, hε, hU'⟩ := hU p hpU
  obtain ⟨δ, hδ, hV'⟩ := hV p hpV
  have h1 := min_le_left ε δ
  have h2 := min_le_right ε δ
  refine ⟨min ε δ, lt_min hε hδ, fun r hr => ⟨hU' ?_, hV' ?_⟩⟩ <;>
  · obtain ⟨⟨h3, h4⟩, h5, h6⟩ := hr
    exact ⟨⟨h3, by linarith⟩, h5, by linarith⟩

lemma sOpen_sUnion {F : Set (Set (ℝ × ℝ))} (hF : ∀ U ∈ F, sOpen U) : sOpen (⋃₀ F) := by
  rintro p ⟨U, hUF, hpU⟩
  obtain ⟨ε, hε, h⟩ := hF U hUF p hpU
  exact ⟨ε, hε, h.trans (subset_sUnion_of_mem hUF)⟩

lemma sOpen_rect (a b c d : ℝ) : sOpen (Ico a b ×ˢ Ico c d) := by
  rintro p ⟨⟨h1, h2⟩, h3, h4⟩
  have h5 := min_le_left (b - p.1) (d - p.2)
  have h6 := min_le_right (b - p.1) (d - p.2)
  refine ⟨min (b - p.1) (d - p.2), lt_min (by linarith) (by linarith), ?_⟩
  rintro r ⟨⟨h7, h8⟩, h9, h10⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma sOpen_compl_rect (a b c d : ℝ) : sOpen (Ico a b ×ˢ Ico c d)ᶜ := by
  intro p hp
  have key : (p.1 < a ∨ b ≤ p.1) ∨ (p.2 < c ∨ d ≤ p.2) := by
    by_contra hne
    simp only [not_or, not_lt, not_le] at hne
    exact hp ⟨⟨hne.1.1, hne.1.2⟩, hne.2.1, hne.2.2⟩
  rcases key with (h | h) | (h | h)
  · refine ⟨a - p.1, by linarith, ?_⟩
    rintro r ⟨⟨h5, h6⟩, h7, h8⟩ ⟨⟨h9, h10⟩, h11, h12⟩
    linarith
  · refine ⟨1, one_pos, ?_⟩
    rintro r ⟨⟨h5, h6⟩, h7, h8⟩ ⟨⟨h9, h10⟩, h11, h12⟩
    linarith
  · refine ⟨c - p.2, by linarith, ?_⟩
    rintro r ⟨⟨h5, h6⟩, h7, h8⟩ ⟨⟨h9, h10⟩, h11, h12⟩
    linarith
  · refine ⟨1, one_pos, ?_⟩
    rintro r ⟨⟨h5, h6⟩, h7, h8⟩ ⟨⟨h9, h10⟩, h11, h12⟩
    linarith

/-- The Sorgenfrey plane. -/
def SP : Type := ℝ × ℝ

instance sorg : TopologicalSpace SP where
  IsOpen := sOpen
  isOpen_univ := sOpen_univ
  isOpen_inter := fun _ _ => sOpen_inter
  isOpen_sUnion := fun _ => sOpen_sUnion

lemma isOpen_iff {U : Set SP} : IsOpen U ↔ sOpen U := Iff.rfl

/-- The identity map to the usual plane. -/
def toR : SP → ℝ × ℝ := fun p => p

lemma continuous_toR : Continuous toR := by
  refine continuous_def.mpr fun U hU => isOpen_iff.mpr fun p hp => ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  refine ⟨ε, hε, fun r hr => hball ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hr
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (abs_lt.mpr ⟨by linarith, by linarith⟩)

instance : T2Space SP := T2Space.of_injective_continuous (f := toR) (fun _ _ h => h) continuous_toR

lemma exists_rat_mem (p : ℝ × ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ × ℚ, ((q.1 : ℝ), (q.2 : ℝ)) ∈ box p ε := by
  obtain ⟨r1, h1, h2⟩ := exists_rat_btwn (show p.1 < p.1 + ε by linarith)
  obtain ⟨r2, h3, h4⟩ := exists_rat_btwn (show p.2 < p.2 + ε by linarith)
  exact ⟨(r1, r2), ⟨h1.le, h2⟩, h3.le, h4⟩

instance : TopologicalSpace.SeparableSpace SP := by
  refine ⟨⟨range (fun q : ℚ × ℚ => ((((q.1 : ℝ), (q.2 : ℝ)) : ℝ × ℝ) : SP)), countable_range _,
    dense_iff_inter_open.mpr fun U hU hne => ?_⟩⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨ε, hε, hsub⟩ := isOpen_iff.mp hU p hp
  obtain ⟨q, hq⟩ := exists_rat_mem p hε
  exact ⟨_, hsub hq, q, rfl⟩

/-- The antidiagonal. -/
def anti : Set (ℝ × ℝ) := {p | p.1 + p.2 = 0}

lemma sOpen_compl_anti : sOpen antiᶜ := by
  intro p hp
  have hp' : p.1 + p.2 ≠ 0 := hp
  rcases lt_or_gt_of_ne hp' with h | h
  · refine ⟨-(p.1 + p.2) / 2, by linarith, ?_⟩
    rintro r ⟨⟨h1, h2⟩, h3, h4⟩ (hr : r.1 + r.2 = 0)
    linarith
  · refine ⟨1, one_pos, ?_⟩
    rintro r ⟨⟨h1, h2⟩, h3, h4⟩ (hr : r.1 + r.2 = 0)
    linarith

lemma box_inter_anti (p : ℝ × ℝ) : ∃ ε > 0, box p ε ∩ anti ⊆ {p} := by
  rcases le_or_gt 0 (p.1 + p.2) with h | h
  · refine ⟨1, one_pos, ?_⟩
    rintro r ⟨⟨⟨h1, h2⟩, h3, h4⟩, (hr : r.1 + r.2 = 0)⟩
    exact mem_singleton_iff.mpr (Prod.ext (by linarith) (by linarith))
  · refine ⟨-(p.1 + p.2) / 2, by linarith, ?_⟩
    rintro r ⟨⟨⟨h1, h2⟩, h3, h4⟩, (hr : r.1 + r.2 = 0)⟩
    exfalso
    linarith

lemma not_countable_anti : ¬ anti.Countable := by
  intro hc
  have hinj : Function.Injective (fun t : ℝ => (t, -t)) := fun a b h => congrArg Prod.fst h
  have huniv : (fun t : ℝ => (t, -t)) ⁻¹' anti = univ := by
    ext t
    simp [anti]
  have := hc.preimage hinj
  rw [huniv] at this
  exact Cardinal.not_countable_real this

/-- Half-open boxes and the antidiagonal as subsets of the Sorgenfrey plane. -/
def boxS (p : SP) (ε : ℝ) : Set SP := box p ε

/-- The antidiagonal in the Sorgenfrey plane. -/
def antiS : Set SP := anti

lemma isOpen_boxS (p : SP) (ε : ℝ) : IsOpen (boxS p ε) := isOpen_iff.mpr (sOpen_rect _ _ _ _)

lemma isClosed_boxS (p : SP) (ε : ℝ) : IsClosed (boxS p ε) :=
  ⟨isOpen_iff.mpr (sOpen_compl_rect _ _ _ _)⟩

lemma discrete_anti : DiscreteTopology antiS := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  obtain ⟨ε, hε, hsub⟩ := box_inter_anti x.1
  have heq : ({x} : Set antiS) = Subtype.val ⁻¹' (boxS x.1 ε) := by
    ext y
    simp only [mem_singleton_iff, mem_preimage]
    constructor
    · rintro rfl
      exact mem_box_self hε
    · intro hy
      exact Subtype.ext (mem_singleton_iff.mp (hsub ⟨hy, y.2⟩))
  rw [heq]
  exact (isOpen_boxS _ _).preimage continuous_subtype_val

lemma nbhd (x : SP) : ∃ U : Set SP, IsOpen U ∧ x ∈ U ∧ (closure U ∩ antiS).Subsingleton := by
  obtain ⟨ε, hε, hsub⟩ := box_inter_anti x
  refine ⟨boxS x ε, isOpen_boxS x ε, mem_box_self hε, ?_⟩
  rw [(isClosed_boxS x ε).closure_eq]
  exact fun a ha b hb => (mem_singleton_iff.mp (hsub ha)).trans (mem_singleton_iff.mp (hsub hb)).symm

end Mo129605Proof

open Mo129605Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_129605.main) := by
  intro h
  obtain ⟨F, hFc, hFo, hFd⟩ :=
    h SP antiS not_countable_anti ⟨isOpen_iff.mpr sOpen_compl_anti⟩ discrete_anti nbhd
  exact hFc (hFd.countable_of_isOpen (fun U hU => (hFo U hU).1) (fun U hU => (hFo U hU).2))
