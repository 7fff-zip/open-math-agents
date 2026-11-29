import OMAReductions.R_Erdos448_erdos_448_variants_hall_tenenbaum_distribution_R1

/-! The distribution function of a positive normalized functional on `C([0, 1])`:
`F z` is the infimum of `Λ g` over continuous majorants `g` of the indicator of `x ≤ z`. -/

namespace OMA.E448H2

open Filter Topology

variable (Λ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ)

/-- Values of `Λ` on continuous majorants of the indicator of `x ≤ z`. -/
def S (z : ℝ) : Set ℝ :=
  {t | ∃ g : C(Set.Icc (0 : ℝ) 1, ℝ),
    (∀ x : Set.Icc (0 : ℝ) 1, (if (x : ℝ) ≤ z then (1 : ℝ) else 0) ≤ g x) ∧ Λ g = t}

lemma one_mem (h1 : Λ 1 = 1) (z : ℝ) : (1 : ℝ) ∈ S Λ z := by
  refine ⟨1, fun x => ?_, h1⟩
  split_ifs <;> simp

lemma nonneg_of_mem (hpos : ∀ g, (∀ x, 0 ≤ g x) → 0 ≤ Λ g) (z t : ℝ) (ht : t ∈ S Λ z) :
    0 ≤ t := by
  obtain ⟨g, hg, rfl⟩ := ht
  apply hpos
  intro x
  have := hg x
  split_ifs at this <;> linarith

lemma bdd (hpos : ∀ g, (∀ x, 0 ≤ g x) → 0 ≤ Λ g) (z : ℝ) : BddBelow (S Λ z) :=
  ⟨0, fun t ht => nonneg_of_mem Λ hpos z t ht⟩

lemma mono_Λ (hadd : ∀ g h, Λ (g + h) = Λ g + Λ h)
    (hpos : ∀ g, (∀ x, 0 ≤ g x) → 0 ≤ Λ g) (g h : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hgh : ∀ x, g x ≤ h x) : Λ g ≤ Λ h := by
  have e : h = g + (h - g) := by ext x; simp
  have hp : 0 ≤ Λ (h - g) := hpos _ (fun x => by simp [hgh x])
  rw [e, hadd]
  linarith

theorem solution : OMA.R_Erdos448_erdos_448_variants_hall_tenenbaum_distribution_R1.H2 := by
  intro Λ hadd hsmul hpos h1
  let F : ℝ → ℝ := fun z => sInf (S Λ z)
  have hne : ∀ z, (S Λ z).Nonempty := fun z => ⟨1, one_mem Λ h1 z⟩
  have hsub : ∀ z z', z ≤ z' → S Λ z' ⊆ S Λ z := by
    intro z z' hzz t ⟨g, hg, hgt⟩
    refine ⟨g, fun x => le_trans ?_ (hg x), hgt⟩
    split_ifs with ha hb
    · exact le_rfl
    · exact absurd (ha.trans hzz) hb
    · norm_num
    · exact le_rfl
  have hmono : Monotone F := fun z z' hzz =>
    csInf_le_csInf (bdd Λ hpos z) (hne z') (hsub z z' hzz)
  have hlow : ∀ z, z < 0 → F z = 0 := by
    intro z hz
    apply le_antisymm
    · apply csInf_le (bdd Λ hpos z)
      refine ⟨0, fun x => ?_, ?_⟩
      · have : ¬ ((x : ℝ) ≤ z) := by have := x.2.1; linarith
        simp [this]
      · have := hsmul 0 0
        simpa using this
    · exact le_csInf (hne z) (fun t ht => nonneg_of_mem Λ hpos z t ht)
  have hhigh : ∀ z, 1 ≤ z → F z = 1 := by
    intro z hz
    apply le_antisymm
    · exact csInf_le (bdd Λ hpos z) (one_mem Λ h1 z)
    · apply le_csInf (hne z)
      rintro t ⟨g, hg, rfl⟩
      rw [← h1]
      apply mono_Λ Λ hadd hpos
      intro x
      have hx : (x : ℝ) ≤ z := le_trans x.2.2 hz
      simpa [hx] using hg x
  refine ⟨F, hmono, ?_, ?_, ?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with z hz
    exact (hlow z hz).symm
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz
    exact (hhigh z hz).symm
  · intro z hcont ε hε
    obtain ⟨δ, hδ, hδF⟩ := Metric.continuousAt_iff.mp hcont ε hε
    set η := δ / 2 with hη
    have hηpos : 0 < η := by positivity
    have hFη : F z - ε ≤ F (z - η) := by
      have := hδF (x := z - η) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at this
      linarith
    obtain ⟨t, ⟨g₂, hg₂, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (hne z) (show F z < F z + ε by linarith)
    let g₁ : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun x => min 1 (max 0 ((z - (x : ℝ)) / η)), by fun_prop⟩
    refine ⟨g₁, g₂, ?_, hg₂, ?_, ht.le⟩
    · intro x
      show min 1 (max 0 ((z - (x : ℝ)) / η)) ≤ _
      split_ifs with hx
      · exact min_le_left _ _
      · have : (z - (x : ℝ)) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hηpos.le
        rw [max_eq_left this, min_eq_right (by norm_num)]
    · refine le_trans hFη (csInf_le (bdd Λ hpos _) ⟨g₁, fun x => ?_, rfl⟩)
      show _ ≤ min 1 (max 0 ((z - (x : ℝ)) / η))
      split_ifs with hx
      · have : 1 ≤ (z - (x : ℝ)) / η := by rw [le_div_iff₀ hηpos]; linarith
        rw [max_eq_right (by linarith), min_eq_left this]
      · exact le_min (by norm_num) (le_max_left _ _)

end OMA.E448H2

theorem OMA.solution : OMA.R_Erdos448_erdos_448_variants_hall_tenenbaum_distribution_R1.H2 :=
  OMA.E448H2.solution
