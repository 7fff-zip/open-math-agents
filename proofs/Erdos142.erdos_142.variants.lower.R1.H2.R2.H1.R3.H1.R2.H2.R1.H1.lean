import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1
-- Step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1
-- Credit: @dito94
-- Same statement as the merged step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R3.H2.R2.H2.R2.H1; its proof is reused here with the namespace renamed.
import Mathlib

/-!
# Behrend's lower bound for r_3

Step H1 of reduction R1.H2.R3.H1.R3.H2.R2.H2.R2 of Erdős 142 (reduction by @DPS0340): there is
C > 0 with N exp(-C √(log N)) ≤ r_3(N) for all large N. This is Behrend's theorem (1946), a
known result, not a new one.

Proof. Mathlib's formalization of Behrend's construction (`Behrend.roth_lower_bound`, by
Yaël Dillies and Bhavik Mehta) gives N exp(-4 √(log N)) ≤ rothNumberNat N for every N, where
rothNumberNat N is the largest size of a three-term-progression-free subset of {0, ..., N - 1}.
Shifting such a set by one gives a subset of [1, N] with no progression a, a + d, a + 2d,
d > 0, so rothNumberNat N ≤ r_3(N) (`roth_le_r`). Hence C = 4 works for every N.

The lemmas apFree_iff and card_le_r are copied from reduction R3 of Erdős 142
(credit @mucoucah).
-/

namespace OMABehrendR3

open Erdos142

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

/-- Mathlib's Roth number of {0, ..., N - 1} is at most r_3(N): shift an extremal set by one. -/
theorem roth_le_r (N : ℕ) : rothNumberNat N ≤ r 3 N := by
  classical
  obtain ⟨t, ht, hcard, hfree⟩ := rothNumberNat_spec N
  have hS : t.image (fun x => x + 1) ⊆ Finset.Icc 1 N := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have h := Finset.mem_range.mp (ht hx)
    rw [Finset.mem_Icc]
    omega
  have hf : ((t.image (fun x => x + 1) : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
    rw [apFree_iff (by norm_num)]
    rintro ⟨a, d, hd, hterms⟩
    have hmem : ∀ i < 3, ∃ x ∈ t, x + 1 = a + i * d := by
      intro i hi
      have h := hterms i hi
      rw [Finset.mem_coe, Finset.mem_image] at h
      exact h
    obtain ⟨x, hx, ex⟩ := hmem 0 (by norm_num)
    obtain ⟨y, hy, ey⟩ := hmem 1 (by norm_num)
    obtain ⟨z, hz, ez⟩ := hmem 2 (by norm_num)
    have hxy := hfree (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hz)
      (by omega)
    omega
  have h := card_le_r hS hf
  rw [Finset.card_image_of_injective _ (fun x y hxy => Nat.add_right_cancel hxy), hcard] at h
  exact h

end OMABehrendR3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H1_R2_H2_R1.H1 := by
  refine ⟨4, by norm_num, Filter.Eventually.of_forall (fun N => ?_)⟩
  have h1 : (rothNumberNat N : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
    exact_mod_cast OMABehrendR3.roth_le_r N
  exact le_trans Behrend.roth_lower_bound h1
