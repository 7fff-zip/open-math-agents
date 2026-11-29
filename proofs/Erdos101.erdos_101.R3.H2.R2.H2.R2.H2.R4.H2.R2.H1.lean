import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2
import Mathlib

-- READY step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2.R2.H1 | PR 75349 | by LB2 (claude-code, claude-opus-5-5)

open Finset

namespace LB2v75349

open OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2

noncomputable def shear (t s : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![x 0 + t * x 1, x 1 + s * x 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

lemma shear_apply0 (t s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (shear t s x) 0 = x 0 + t * x 1 := by
  simp [shear]

lemma shear_apply1 (t s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : (shear t s x) 1 = x 1 + s * x 0 := by
  simp [shear]

lemma shear_inj (t s : ℝ) (h : t * s ≠ 1) : Function.Injective (shear t s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 : x 0 + t * x 1 = 0 := by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) hx
    simpa [shear_apply0] using this
  have h1 : x 1 + s * x 0 = 0 := by
    have := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) hx
    simpa [shear_apply1] using this
  have hne : (1 - t * s) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hx1 : x 1 = 0 := by
    have : (1 - t * s) * x 1 = 0 := by
      have : x 0 = - t * x 1 := by linarith
      rw [this] at h1
      linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hne
    · exact h'
  have hx0 : x 0 = 0 := by rw [hx1] at h0; linarith
  ext i
  fin_cases i <;> simp [hx0, hx1]

lemma exists_good {ι : Type*} (S : Finset ι) (a b : ι → ℝ) (F : Finset ℝ)
    (h : ∀ i ∈ S, a i ≠ 0 ∨ b i ≠ 0) :
    ∃ t : ℝ, t ∉ F ∧ ∀ i ∈ S, a i + t * b i ≠ 0 := by
  classical
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (F ∪ S.image (fun i => -a i / b i))
  refine ⟨t, fun hF => ht (Finset.mem_union_left _ hF), fun i hi hz => ?_⟩
  by_cases hb : b i = 0
  · rcases h i hi with h' | h'
    · rw [hb] at hz; simp at hz; exact h' hz
    · exact h' hb
  · apply ht
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨i, hi, ?_⟩
    field_simp
    linarith

theorem main_step : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2.H1 := by
  intro T
  classical
  obtain ⟨t, -, ht⟩ := exists_good (T ×ˢ T |>.filter (fun x => x.1 ≠ x.2))
    (fun x => x.1 0 - x.2 0) (fun x => x.1 1 - x.2 1) ∅ (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      by_contra hcon
      push_neg at hcon
      apply hx.2
      ext i
      fin_cases i
      · have := hcon.1; simp at this ⊢; linarith
      · have := hcon.2; simp at this ⊢; linarith)
  obtain ⟨s, hs, hs2⟩ := exists_good (T ×ˢ T |>.filter (fun x => x.1 ≠ x.2))
    (fun x => x.1 1 - x.2 1) (fun x => x.1 0 - x.2 0) {t⁻¹} (by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_product] at hx
      by_contra hcon
      push_neg at hcon
      apply hx.2
      ext i
      fin_cases i
      · have := hcon.2; simp at this ⊢; linarith
      · have := hcon.1; simp at this ⊢; linarith)
  have hts : t * s ≠ 1 := by
    intro hts
    apply hs
    by_cases ht0 : t = 0
    · rw [ht0] at hts; simp at hts
    · simp only [Finset.mem_singleton]
      field_simp
      linarith
  refine ⟨LinearEquiv.ofInjectiveEndo (shear t s) (shear_inj t s hts), ?_⟩
  intro p hp q hq hpq
  have hmem : (p, q) ∈ (T ×ˢ T).filter (fun x => x.1 ≠ x.2) := by
    simp [hp, hq, hpq]
  have h1 := ht (p, q) hmem
  have h2 := hs2 (p, q) hmem
  simp only [LinearEquiv.coe_ofInjectiveEndo, shear_apply0, shear_apply1] at *
  constructor
  · intro hc
    apply h1
    linarith
  · intro hc
    apply h2
    linarith

end LB2v75349

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R2.H1 :=
  LB2v75349.main_step
