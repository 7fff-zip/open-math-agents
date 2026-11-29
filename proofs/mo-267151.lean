import OMAStatements.S_mo_267151
import Mathlib

namespace OMA.P_mo_267151

open OMA.S_mo_267151

open Classical in
/-- The indicator function of the rationals on the real line. -/
noncomputable def f (x : ℝ) : ℝ := if Irrational x then 0 else 1

lemma f_nonneg (x : ℝ) : 0 ≤ f x := by
  unfold f; split_ifs <;> norm_num

lemma f_le_one (x : ℝ) : f x ≤ 1 := by
  unfold f; split_ifs <;> norm_num

lemma closed_fsigma {s : Set ℝ} (h : IsClosed s) : IsFSigma s :=
  ⟨fun _ => s, fun _ => h, (Set.iUnion_const s).symm⟩

lemma const_SB2 (a : ℝ) : SB2 (fun _ : ℝ => a) := by
  intro c
  apply closed_fsigma
  by_cases h : a < c
  · have e : (fun _ : ℝ => a) ⁻¹' Set.Iio c = Set.univ := by
      ext z; simp [h]
    rw [e]; exact isClosed_univ
  · have e : (fun _ : ℝ => a) ⁻¹' Set.Iio c = ∅ := by
      ext z; simp [h]
    rw [e]; exact isClosed_empty

/-- The function equal to `0` at `x` and to `1` elsewhere. -/
noncomputable def bump (x : ℝ) : ℝ → ℝ := fun z => if z = x then 0 else 1

lemma bump_SB2 (x : ℝ) : SB2 (bump x) := by
  intro c
  apply closed_fsigma
  by_cases h1 : 1 < c
  · have e : bump x ⁻¹' Set.Iio c = Set.univ := by
      ext z
      simp only [bump, Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      split_ifs <;> linarith
    rw [e]; exact isClosed_univ
  · by_cases h0 : 0 < c
    · have e : bump x ⁻¹' Set.Iio c = {x} := by
        ext z
        simp only [bump, Set.mem_preimage, Set.mem_Iio, Set.mem_singleton_iff]
        constructor
        · intro hz
          by_contra hne
          rw [if_neg hne] at hz
          linarith
        · intro hz
          rw [if_pos hz]
          exact h0
      rw [e]; exact isClosed_singleton
    · have e : bump x ⁻¹' Set.Iio c = ∅ := by
        ext z
        simp only [bump, Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        split_ifs <;> linarith
      rw [e]; exact isClosed_empty

lemma bdd (x : ℝ) :
    BddBelow {y : ℝ | ∃ g : ℝ → ℝ, SB2 g ∧ (∀ z, f z ≤ g z) ∧ y = g x} := by
  refine ⟨0, ?_⟩
  rintro y ⟨g, _, hg, rfl⟩
  exact (f_nonneg x).trans (hg x)

lemma reg_irr (x : ℝ) (hx : Irrational x) : reg f x ≤ 0 := by
  unfold reg
  apply csInf_le (bdd x)
  refine ⟨bump x, bump_SB2 x, ?_, by simp [bump]⟩
  intro z
  by_cases hz : z = x
  · subst hz
    simp [f, bump, hx]
  · simp only [bump, if_neg hz]
    exact f_le_one z

lemma reg_rat (x : ℝ) (hx : ¬ Irrational x) : 1 ≤ reg f x := by
  unfold reg
  apply le_csInf
  · exact ⟨1, fun _ => 1, const_SB2 1, f_le_one, rfl⟩
  · rintro y ⟨g, _, hg, rfl⟩
    have := hg x
    simp only [f, if_neg hx] at this
    exact this

end OMA.P_mo_267151

open OMA.P_mo_267151 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_267151.main) := by
  intro h
  have hb : ∃ M : ℝ, ∀ x, |f x| ≤ M :=
    ⟨1, fun x => abs_le.mpr ⟨by linarith [f_nonneg x], f_le_one x⟩⟩
  obtain ⟨F, hF, hU⟩ := h ℝ f hb (1 / 2)
  have e : OMA.S_mo_267151.reg f ⁻¹' Set.Iio (1 / 2) = {x | Irrational x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq]
    by_cases hx : Irrational x
    · simp only [hx, iff_true]
      linarith [reg_irr x hx]
    · simp only [hx, iff_false, not_lt]
      linarith [reg_rat x hx]
  rw [e] at hU
  have hQ : {x : ℝ | ¬ Irrational x} = ⋂ n, (F n)ᶜ := by
    rw [← Set.compl_iUnion, ← hU]
    rfl
  have hG : IsGδ {x : ℝ | ¬ Irrational x} := by
    rw [hQ]
    exact IsGδ.iInter_of_isOpen (fun n => (hF n).isOpen_compl)
  have hD : Dense {x : ℝ | ¬ Irrational x} := by
    apply Rat.denseRange_cast.mono
    rintro _ ⟨q, rfl⟩
    exact Rat.not_irrational q
  obtain ⟨x, h1, h2⟩ :=
    (Dense.inter_of_Gδ IsGδ.setOfPred_irrational hG dense_irrational hD).nonempty
  exact h2 h1
