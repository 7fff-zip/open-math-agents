import OMAStatements.S_mo_210316

-- Answer: yes, with G = ℚ. The set B = A + ℚ is invariant under rational translations, so its
-- image in the circle ℝ/ℤ is invariant under a dense set of rotations, hence null or conull
-- (ergodicity of rotations). It is not null since it contains A.

namespace OMA.P210316

open MeasureTheory Set

def B (A : Set ℝ) : Set ℝ := {t | ∃ q : ℚ, t + q ∈ A}

theorem B_add (A : Set ℝ) (t : ℝ) (r : ℚ) : t + r ∈ B A ↔ t ∈ B A := by
  constructor
  · rintro ⟨q, h⟩
    exact ⟨r + q, by push_cast; rwa [← add_assoc]⟩
  · rintro ⟨q, h⟩
    exact ⟨q - r, by push_cast; convert h using 1; ring⟩

theorem B_meas {A : Set ℝ} (hA : MeasurableSet A) : MeasurableSet (B A) := by
  have : B A = ⋃ q : ℚ, (fun t : ℝ => t + (q : ℝ)) ⁻¹' A := by ext; simp [B]
  rw [this]
  exact MeasurableSet.iUnion fun q => measurable_add_const (q : ℝ) hA

theorem A_sub_B (A : Set ℝ) : A ⊆ B A := fun t ht => ⟨0, by simpa using ht⟩

noncomputable def S (A : Set ℝ) : Set (AddCircle (1 : ℝ)) := ((↑) : ℝ → AddCircle (1 : ℝ)) '' B A

theorem pre_S (A : Set ℝ) : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S A = B A := by
  ext t
  constructor
  · rintro ⟨s, hs, hst⟩
    have h0 : (((t - s : ℝ)) : AddCircle (1 : ℝ)) = 0 := by
      rw [QuotientAddGroup.mk_sub, ← hst, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
    have : t = s + ((n : ℚ) : ℝ) := by
      simp only [zsmul_eq_mul, mul_one] at hn; push_cast; linarith
    rw [this, B_add]; exact hs
  · intro ht; exact ⟨t, ht, rfl⟩

theorem mem_S (A : Set ℝ) (x : ℝ) : ((x : AddCircle (1 : ℝ))) ∈ S A ↔ x ∈ B A := by
  rw [← pre_S A]; rfl

theorem main_true : ∀ A : Set ℝ, A ⊆ Set.Icc 0 1 → MeasurableSet A → 0 < volume A →
      ∃ G : AddSubgroup ℝ, (G : Set ℝ).Countable ∧
        volume {t ∈ Set.Icc (0 : ℝ) 1 | ∃ g ∈ G, t + g ∈ A} = 1 := by
  intro A hA hAm hApos
  let G : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  refine ⟨G, ?_, ?_⟩
  · rw [AddMonoidHom.coe_range]; exact Set.countable_range _
  have hset : {t ∈ Set.Icc (0 : ℝ) 1 | ∃ g ∈ G, t + g ∈ A} = Icc 0 1 ∩ B A := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, B, G, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨h1, g, ⟨q, rfl⟩, h⟩; exact ⟨h1, q, h⟩
    · rintro ⟨h1, q, h⟩; exact ⟨h1, q, ⟨q, rfl⟩, h⟩
  rw [hset]
  have hSm : MeasurableSet (S A) := by
    show MeasurableSet (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S A)
    rw [pre_S]; exact B_meas hAm
  have hinv : ∀ q : ℚ, ((((q : ℝ)) : AddCircle (1 : ℝ)) +ᵥ ·) ⁻¹' S A = S A := by
    intro q
    ext z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [mem_preimage, vadd_eq_add]
    rw [← QuotientAddGroup.mk_add]
    erw [mem_S, mem_S]
    rw [add_comm, B_add]
  have hdense : Dense {g : AddCircle (1 : ℝ) | (g +ᵥ ·) ⁻¹' S A = S A} := by
    have hd : DenseRange (fun q : ℚ => (((q : ℝ)) : AddCircle (1 : ℝ))) :=
      (QuotientAddGroup.mk_surjective.denseRange).comp Rat.denseRange_cast
        (AddCircle.continuous_mk' 1)
    exact hd.mono (by rintro _ ⟨q, rfl⟩; exact hinv q)
  have hconst := aeconst_of_dense_setOfPred_preimage_vadd_eq (μ := volume) hSm.nullMeasurableSet hdense
  rw [Filter.eventuallyConst_set] at hconst
  rcases hconst with h | h
  · -- S is conull
    have h0 : volume (S A)ᶜ = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; simpa using h
    rw [AddCircle.add_projection_respects_measure 1 0 hSm.compl] at h0
    rw [preimage_compl, pre_S] at h0
    apply le_antisymm
    · calc volume (Icc (0 : ℝ) 1 ∩ B A) ≤ volume (Icc (0 : ℝ) 1) := measure_mono inter_subset_left
        _ = 1 := by simp
    · have hsub : Ioc (0 : ℝ) (0 + 1) ⊆ (Icc 0 1 ∩ B A) ∪ ((B A)ᶜ ∩ Ioc 0 (0 + 1)) := by
        intro t ht
        by_cases hb : t ∈ B A
        · left; exact ⟨⟨ht.1.le, by simpa using ht.2⟩, hb⟩
        · right; exact ⟨hb, ht⟩
      calc (1 : ENNReal) = volume (Ioc (0 : ℝ) (0 + 1)) := by simp
        _ ≤ volume ((Icc 0 1 ∩ B A) ∪ ((B A)ᶜ ∩ Ioc 0 (0 + 1))) := measure_mono hsub
        _ ≤ volume (Icc 0 1 ∩ B A) + volume ((B A)ᶜ ∩ Ioc 0 (0 + 1)) := measure_union_le _ _
        _ = volume (Icc 0 1 ∩ B A) := by rw [h0, add_zero]
  · -- S is null: impossible
    exfalso
    have h0 : volume (S A) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]; exact h
    rw [AddCircle.add_projection_respects_measure 1 0 hSm, pre_S] at h0
    have hsub : A ⊆ (B A ∩ Ioc 0 (0 + 1)) ∪ {0} := by
      intro t ht
      by_cases h0' : t = 0
      · right; exact h0'
      · left
        refine ⟨A_sub_B A ht, lt_of_le_of_ne (hA ht).1 (Ne.symm h0'), by simpa using (hA ht).2⟩
    have : volume A ≤ 0 := by
      calc volume A ≤ volume ((B A ∩ Ioc 0 (0 + 1)) ∪ {0}) := measure_mono hsub
        _ ≤ volume (B A ∩ Ioc 0 (0 + 1)) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = 0 := by rw [h0, Real.volume_singleton, add_zero]
    exact absurd hApos (not_lt.mpr this)

end OMA.P210316

theorem OMA.solution : type_of% @OMA.S_mo_210316.main := OMA.P210316.main_true
