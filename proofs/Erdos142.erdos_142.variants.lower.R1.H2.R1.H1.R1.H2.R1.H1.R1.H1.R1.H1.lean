import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @weed1231
-- Reuses weed1231's one-based count proof from PR 66464 on a distinct parent.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro S a q M hq
  let f : ℕ → ℕ := fun i => a + (i - 1) * q
  have hinj : Set.InjOn f (Finset.Icc 1 M : Set ℕ) := by
    intro i hi j hj hij
    have hi1 := (Finset.mem_Icc.mp hi).1
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hm : (i - 1) * q = (j - 1) * q := Nat.add_left_cancel hij
    have hm' : q * (i - 1) = q * (j - 1) := by simpa [mul_comm] using hm
    have hs := Nat.eq_of_mul_eq_mul_left hq hm'
    omega
  have heq : ((Finset.Icc 1 M).filter (fun i => f i ∈ S)).image f =
      ((Finset.Icc 1 M).image f) ∩ S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
    constructor
    · rintro ⟨i, ⟨hi, hS⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, hS⟩
    · rintro ⟨⟨i, hi, rfl⟩, hS⟩
      exact ⟨i, ⟨hi, hS⟩, rfl⟩
  change ((Finset.Icc 1 M).filter (fun i => f i ∈ S)).card =
    (((Finset.Icc 1 M).image f) ∩ S).card
  rw [← heq, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
