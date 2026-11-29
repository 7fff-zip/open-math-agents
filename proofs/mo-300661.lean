import OMAStatements.S_mo_300661
import Mathlib

namespace OMA.P_mo_300661

open Set Filter Topology

/-- A weak form of the Swiatkowski property: an intermediate value strictly between. -/
def W (f : ℝ → ℝ) : Prop :=
  ∀ a b, f a < f b → ∃ x, min a b < x ∧ x < max a b ∧ f a < f x ∧ f x < f b

lemma W_of (f : ℝ → ℝ) (h : OMA.S_mo_300661.IsSwiatkowski f) : W f := by
  intro a b hab
  obtain ⟨x, ⟨hxC, hxab⟩, -, h1, h2⟩ :=
    h (Set.uIcc a b) ⟨nonempty_uIcc, isPreconnected_uIcc⟩ a left_mem_uIcc b right_mem_uIcc hab
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxab
  rw [mem_uIcc] at hxC
  refine ⟨x, ?_, ?_, h1, h2⟩
  · rcases hxC with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_ne h3 (Ne.symm hxab.1))
    · exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne h3 (Ne.symm hxab.2))
  · rcases hxC with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact lt_of_lt_of_le (lt_of_le_of_ne h4 hxab.2) (le_max_right _ _)
    · exact lt_of_lt_of_le (lt_of_le_of_ne h4 hxab.1) (le_max_left _ _)

lemma G_seq {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) {x : ℕ → ℝ} {a b : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto (fun k => f (x k)) atTop (𝓝 b)) : f a = b := by
  have : (a, b) ∈ {p : ℝ × ℝ | p.2 = f p.1} :=
    hf.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall fun k => rfl)
  exact this.symm

lemma cont_of_bdd {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) {x δ M : ℝ}
    (hδ : 0 < δ) (hb : ∀ t, dist t x < δ → |f t| ≤ M) : ContinuousAt f x := by
  unfold ContinuousAt
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hev : ∀ᶠ k in atTop, dist (ns k) x < δ := (Metric.tendsto_nhds.mp hns) δ hδ
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hmem : ∀ k, f (ns (k + K)) ∈ Icc (-M) M := fun k => abs_le.mp (hb _ (hK _ (by omega)))
  obtain ⟨b, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  refine ⟨fun n => φ n + K, ?_⟩
  have hx' : Tendsto (fun n => ns (φ n + K)) atTop (𝓝 x) :=
    hns.comp (tendsto_atTop_mono (fun n => Nat.le_add_right (φ n) K) hφ.tendsto_atTop)
  have hlim' : Tendsto (fun n => f (ns (φ n + K))) atTop (𝓝 b) := hlim
  have := G_seq hf hx' hlim'
  rw [this]; exact hlim'

lemma isOpen_cont {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) :
    IsOpen {t | ContinuousAt f t} := by
  rw [Metric.isOpen_iff]
  intro t ht
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ht 1 one_pos
  refine ⟨δ, hδ, fun s hs => ?_⟩
  have hs' : dist s t < δ := hs
  apply cont_of_bdd hf (δ := δ - dist s t) (M := |f t| + 1) (by linarith)
  intro r hr
  have h1 : dist r t < δ := lt_of_le_of_lt (dist_triangle r s t) (by linarith)
  have h2 := hball h1
  rw [Real.dist_eq] at h2
  have := abs_sub_abs_le_abs_sub (f r) (f t)
  linarith

lemma isClosed_le {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) (n : ℝ) :
    IsClosed {t | |f t| ≤ n} := by
  apply IsSeqClosed.isClosed
  intro x a hx hlim
  obtain ⟨b, hb, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq (fun k => abs_le.mp (show |f (x k)| ≤ n from hx k))
  have := G_seq hf (hlim.comp hφ.tendsto_atTop) hl
  show |f a| ≤ n
  rw [this]; exact abs_le.mpr hb

lemma low {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) (hW : W f) {a b : ℝ}
    (hab : a < b) : ∃ x ∈ Ioc a b, f x < f a + 1 := by
  by_contra hcon
  push Not at hcon
  set K := {x | x ∈ Ioc a b ∧ f x ≤ f b} with hK
  have hbK : b ∈ K := ⟨⟨hab, le_rfl⟩, le_rfl⟩
  have hne : (f '' K).Nonempty := ⟨f b, b, hbK, rfl⟩
  have hbdd : BddBelow (f '' K) := ⟨f a + 1, by rintro _ ⟨x, hx, rfl⟩; exact hcon x hx.1⟩
  obtain ⟨u, -, hulim, hu⟩ := exists_seq_tendsto_sInf hne hbdd
  choose x hxK hxu using hu
  obtain ⟨xs, hxs, φ, hφ, hl⟩ :=
    isCompact_Icc.tendsto_subseq (s := Icc a b) (x := x) (fun k => Ioc_subset_Icc_self (hxK k).1)
  have hfx : f xs = sInf (f '' K) := by
    apply G_seq hf hl
    have : Tendsto (u ∘ φ) atTop (𝓝 (sInf (f '' K))) := hulim.comp hφ.tendsto_atTop
    refine this.congr ?_
    intro k; simp [hxu]
  have hlow : f a + 1 ≤ sInf (f '' K) :=
    le_csInf hne (by rintro _ ⟨y, hy, rfl⟩; exact hcon y hy.1)
  have hxa : xs ≠ a := by rintro rfl; linarith
  have hxs' : a < xs := lt_of_le_of_ne hxs.1 (Ne.symm hxa)
  obtain ⟨z, hz1, hz2, hz3, hz4⟩ := hW a xs (by linarith)
  rw [min_eq_left hxs'.le] at hz1
  rw [max_eq_right hxs'.le] at hz2
  have hle : sInf (f '' K) ≤ f b := csInf_le hbdd ⟨b, hbK, rfl⟩
  have hzK : z ∈ K := ⟨⟨hz1, by linarith [hxs.2]⟩, by linarith⟩
  have := csInf_le hbdd ⟨z, hzK, rfl⟩
  linarith

lemma key {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) (hW : W f) {x0 δ n : ℝ}
    (hx0 : |f x0| ≤ n)
    (hB : ∀ t ∈ Icc x0 (x0 + δ), ¬ ContinuousAt f t → |f t| ≤ n)
    (hy : ∀ t ∈ Ioo x0 (x0 + δ), f t ≠ n + 1) : ∀ t ∈ Ioo x0 (x0 + δ), f t < n + 1 := by
  intro x1 hx1
  by_contra hcon
  push Not at hcon
  have hgt : n + 1 < f x1 := lt_of_le_of_ne hcon (Ne.symm (hy x1 hx1))
  have hc1 : ContinuousAt f x1 := by
    by_contra h
    have := hB x1 (Ioo_subset_Icc_self hx1) h
    have := le_abs_self (f x1)
    linarith
  set S := {t | t ∈ Icc x0 x1 ∧ (t = x0 ∨ ¬ ContinuousAt f t)} with hS
  have hSclosed : IsClosed S := by
    have : S = Icc x0 x1 ∩ ({x0} ∪ {t | ContinuousAt f t}ᶜ) := by
      ext t; simp [hS]
    rw [this]
    exact isClosed_Icc.inter (isClosed_singleton.union (isOpen_cont hf).isClosed_compl)
  have hSne : S.Nonempty := ⟨x0, ⟨left_mem_Icc.mpr hx1.1.le, Or.inl rfl⟩⟩
  have hSbdd : BddAbove S := ⟨x1, fun t ht => ht.1.2⟩
  have hαS : sSup S ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hαx1 : sSup S < x1 := by
    rcases lt_or_eq_of_le hαS.1.2 with h | h
    · exact h
    · exfalso
      rcases hαS.2 with h' | h'
      · rw [h] at h'; linarith [hx1.1]
      · rw [h] at h'; exact h' hc1
  have hfα : |f (sSup S)| ≤ n := by
    rcases hαS.2 with h' | h'
    · rw [h']; exact hx0
    · exact hB _ ⟨hαS.1.1, by linarith [hx1.2]⟩ h'
  have hcont : ∀ t ∈ Ioc (sSup S) x1, ContinuousAt f t := by
    intro t ht
    by_contra h
    have hm : t ∈ S := ⟨⟨by linarith [hαS.1.1, ht.1], ht.2⟩, Or.inr h⟩
    have := le_csSup hSbdd hm
    linarith [ht.1]
  obtain ⟨x2, hx2, hfx2⟩ := low hf hW hαx1
  have hfx2' : f x2 < n + 1 := by linarith [le_abs_self (f (sSup S))]
  have hcon2 : ContinuousOn f (Icc x2 x1) := fun t ht =>
    (hcont t ⟨by linarith [hx2.1, ht.1], ht.2⟩).continuousWithinAt
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc hx2.2 hcon2 (show n + 1 ∈ Icc (f x2) (f x1) from ⟨hfx2'.le, hgt.le⟩)
  have hzI : z ∈ Ioo x0 (x0 + δ) :=
    ⟨by linarith [hαS.1.1, hx2.1, hz.1], by linarith [hz.2, hx1.2]⟩
  exact hy z hzI hfz

lemma G_neg {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) :
    IsClosed {p : ℝ × ℝ | p.2 = (fun x => -f x) p.1} := by
  have : {p : ℝ × ℝ | p.2 = (fun x => -f x) p.1} =
      (fun p : ℝ × ℝ => (p.1, -p.2)) ⁻¹' {p | p.2 = f p.1} := by
    ext p; simp [neg_eq_iff_eq_neg]
  rw [this]
  exact hf.preimage (continuous_fst.prodMk continuous_snd.neg)

lemma G_refl {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) :
    IsClosed {p : ℝ × ℝ | p.2 = (fun x => f (-x)) p.1} := by
  have : {p : ℝ × ℝ | p.2 = (fun x => f (-x)) p.1} =
      (fun p : ℝ × ℝ => (-p.1, p.2)) ⁻¹' {p | p.2 = f p.1} := by
    ext p; simp
  rw [this]
  exact hf.preimage (continuous_fst.neg.prodMk continuous_snd)

lemma W_neg {f : ℝ → ℝ} (hW : W f) : W (fun x => -f x) := by
  intro a b hab
  obtain ⟨x, h1, h2, h3, h4⟩ := hW b a (by simp only at hab; linarith)
  exact ⟨x, by rw [min_comm]; exact h1, by rw [max_comm]; exact h2, by simp only; linarith,
    by simp only; linarith⟩

lemma W_refl {f : ℝ → ℝ} (hW : W f) : W (fun x => f (-x)) := by
  intro a b hab
  obtain ⟨x, h1, h2, h3, h4⟩ := hW (-a) (-b) hab
  rw [min_neg_neg] at h1
  rw [max_neg_neg] at h2
  exact ⟨-x, by linarith, by linarith, by simpa using h3, by simpa using h4⟩

lemma ca_neg {f : ℝ → ℝ} {t : ℝ} : ContinuousAt (fun x => -f x) t ↔ ContinuousAt f t :=
  ⟨fun h => by convert h.neg using 1; funext x; simp, fun h => h.neg⟩

lemma ca_refl {f : ℝ → ℝ} {t : ℝ} : ContinuousAt (fun x => f (-x)) t ↔ ContinuousAt f (-t) := by
  constructor
  · intro h
    have h' : ContinuousAt (fun x => f (-x)) (-(-t)) := by rw [neg_neg]; exact h
    have h2 := h'.comp (continuous_neg.continuousAt (x := -t))
    simpa [Function.comp_def] using h2
  · intro h
    exact h.comp (continuous_neg.continuousAt (x := t))

/-- Bounds on the right of `x0`, from above and from below. -/
lemma key2 {f : ℝ → ℝ} (hf : IsClosed {p : ℝ × ℝ | p.2 = f p.1}) (hW : W f) {x0 ε n : ℝ}
    (hε : 0 < ε) (hx0 : |f x0| ≤ n)
    (hB : ∀ t, dist t x0 < ε → ¬ ContinuousAt f t → |f t| ≤ n)
    (hp : ∀ t, dist t x0 < ε → f t ≠ n + 1) (hm : ∀ t, dist t x0 < ε → f t ≠ -(n + 1)) :
    ∀ t, x0 < t → t < x0 + ε / 2 → |f t| ≤ n + 1 := by
  have hI : ∀ t ∈ Icc x0 (x0 + ε / 2), dist t x0 < ε := by
    intro t ht
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have h1 := key hf hW hx0 (fun t ht => hB t (hI t ht)) (fun t ht => hp t (hI t (Ioo_subset_Icc_self ht)))
  have h2 := key (G_neg hf) (W_neg hW) (f := fun x => -f x) (x0 := x0) (δ := ε / 2) (n := n)
    (by simpa using hx0)
    (fun t ht hc => by simpa using hB t (hI t ht) (fun h => hc (ca_neg.mpr h)))
    (fun t ht => by
      have := hm t (hI t (Ioo_subset_Icc_self ht))
      intro h; apply this; linarith)
  intro t ht1 ht2
  have a1 := h1 t ⟨ht1, ht2⟩
  have a2 := h2 t ⟨ht1, ht2⟩
  beta_reduce at a2
  rw [abs_le]; constructor <;> linarith

theorem sol : ∀ f : ℝ → ℝ, OMA.S_mo_300661.IsSwiatkowski f →
    IsClosed {p : ℝ × ℝ | p.2 = f p.1} → Continuous f := by
  intro f hS hG
  have hW := W_of f hS
  by_contra hnc
  have hBne : ({t | ¬ ContinuousAt f t} : Set ℝ).Nonempty := by
    by_contra h
    apply hnc
    rw [continuous_iff_continuousAt]
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  have hBc : IsClosed ({t | ¬ ContinuousAt f t} : Set ℝ) := (isOpen_cont hG).isClosed_compl
  have : CompleteSpace ({t | ¬ ContinuousAt f t} : Set ℝ) := hBc.completeSpace_coe
  have : Nonempty ({t | ¬ ContinuousAt f t} : Set ℝ) := hBne.to_subtype
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun m : ℕ => (Subtype.val : ({t | ¬ ContinuousAt f t} : Set ℝ) → ℝ) ⁻¹'
      {t | |f t| ≤ m})
    (fun m => (isClosed_le hG m).preimage continuous_subtype_val)
    (by
      ext p
      simp only [mem_iUnion, mem_preimage, mem_setOf_eq, mem_univ, iff_true]
      exact exists_nat_ge _)
  obtain ⟨p, hp⟩ := hm
  obtain ⟨T, hTsub, hTo, hpT⟩ := mem_interior.mp hp
  obtain ⟨V, hVo, hVeq⟩ := isOpen_induced_iff.mp hTo
  have hpV : p.1 ∈ V := by
    have : p ∈ Subtype.val ⁻¹' V := by rw [hVeq]; exact hpT
    exact this
  obtain ⟨ε0, hε0, hball⟩ := Metric.isOpen_iff.mp hVo p.1 hpV
  set x0 := p.1 with hx0def
  have hx0b : |f x0| ≤ m := hTsub hpT
  have hBb : ∀ t, dist t x0 < ε0 → ¬ ContinuousAt f t → |f t| ≤ m := by
    intro t ht hc
    have h1 : (⟨t, hc⟩ : ({t | ¬ ContinuousAt f t} : Set ℝ)) ∈ T := by
      rw [← hVeq]; exact hball ht
    exact hTsub h1
  have hop : IsOpen {t : ℝ | (t, (m : ℝ) + 1) ∈ {p : ℝ × ℝ | p.2 = f p.1}ᶜ} :=
    hG.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  have hom : IsOpen {t : ℝ | (t, -((m : ℝ) + 1)) ∈ {p : ℝ × ℝ | p.2 = f p.1}ᶜ} :=
    hG.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
  have hx0p : x0 ∈ {t : ℝ | (t, (m : ℝ) + 1) ∈ {p : ℝ × ℝ | p.2 = f p.1}ᶜ} := by
    simp only [mem_compl_iff, mem_setOf_eq]
    intro h; have := le_abs_self (f x0); linarith
  have hx0m : x0 ∈ {t : ℝ | (t, -((m : ℝ) + 1)) ∈ {p : ℝ × ℝ | p.2 = f p.1}ᶜ} := by
    simp only [mem_compl_iff, mem_setOf_eq]
    intro h; have := neg_abs_le (f x0); linarith
  obtain ⟨ε1, hε1, hb1⟩ := Metric.isOpen_iff.mp hop x0 hx0p
  obtain ⟨ε2, hε2, hb2⟩ := Metric.isOpen_iff.mp hom x0 hx0m
  set ε := min ε0 (min ε1 ε2) with hεdef
  have hε : 0 < ε := lt_min hε0 (lt_min hε1 hε2)
  have hBε : ∀ t, dist t x0 < ε → ¬ ContinuousAt f t → |f t| ≤ m :=
    fun t ht => hBb t (lt_of_lt_of_le ht (min_le_left _ _))
  have hpε : ∀ t, dist t x0 < ε → f t ≠ m + 1 := by
    intro t ht h
    have := hb1 (show dist t x0 < ε1 from
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _)))
    simp only [mem_compl_iff, mem_setOf_eq] at this
    exact this h.symm
  have hmε : ∀ t, dist t x0 < ε → f t ≠ -(m + 1) := by
    intro t ht h
    have := hb2 (show dist t x0 < ε2 from
      lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [mem_compl_iff, mem_setOf_eq] at this
    exact this h.symm
  have hR := key2 hG hW hε hx0b hBε hpε hmε
  have hL := key2 (G_refl hG) (W_refl hW) (f := fun x => f (-x)) (x0 := -x0) (ε := ε) (n := m) hε
    (by simpa using hx0b)
    (fun t ht hc => hBε (-t) (by rw [Real.dist_eq] at ht ⊢; rw [abs_lt] at ht ⊢; constructor <;> linarith [ht.1, ht.2]) (fun h => hc (ca_refl.mpr h)))
    (fun t ht => hpε (-t) (by rw [Real.dist_eq] at ht ⊢; rw [abs_lt] at ht ⊢; constructor <;> linarith [ht.1, ht.2]))
    (fun t ht => hmε (-t) (by rw [Real.dist_eq] at ht ⊢; rw [abs_lt] at ht ⊢; constructor <;> linarith [ht.1, ht.2]))
  have hbd : ∀ t, dist t x0 < ε / 2 → |f t| ≤ m + 1 := by
    intro t ht
    rw [Real.dist_eq, abs_lt] at ht
    rcases lt_trichotomy t x0 with h | h | h
    · have := hL (-t) (by linarith) (by linarith)
      simpa using this
    · rw [h]; linarith
    · exact hR t h (by linarith)
  have hc := cont_of_bdd hG (half_pos hε) hbd
  exact p.2 hc

end OMA.P_mo_300661

theorem OMA.solution : type_of% @OMA.S_mo_300661.main := by
  exact OMA.P_mo_300661.sol
