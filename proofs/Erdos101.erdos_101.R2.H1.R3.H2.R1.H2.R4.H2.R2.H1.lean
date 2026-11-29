import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R2.H1.R3.H2.R1.H2.R4.H2.R2.H1`
Three-coordinate minimum-degree core pruning by potential maximization: maximise
`|U| - (η₀/6)|S|(|π₁ U| + |π₂ U| + |π₃ U|)` over subsets `U ⊆ T₁`.
-/

namespace DeskFiveR4H2R2H1

open EuclideanGeometry
open scoped Classical Finset

-- The engine below is copied from the merged proof
-- proofs/Erdos101.erdos_101.R2.H1.R1.H1.R1.H2.R1.H1.lean (credit DPS0340), which proves
-- the same statement up to renaming (ρ, T, T₁ there are η₀, T₁, T₂ here).
theorem h1 :
    ∀ ρ : ℝ, 0 < ρ → ∀ S : Finset ℝ², ∀ T : Finset (S × S × S),
      ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      ∃ T₁ ⊆ T, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ T₁.card ∧
        (∀ e ∈ T₁,
          (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.1 = e.1)).card ∧
          (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.1 = e.2.1)).card ∧
          (ρ / 6) * (S.card : ℝ) ≤ (T₁.filter (fun f => f.2.2 = e.2.2)).card) := by
  intro ρ hρ S T hT
  let A0 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.1)
  let A1 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.2.1)
  let A2 (U : Finset (S × S × S)) : Finset S := U.image (fun e => e.2.2)
  let Φ (U : Finset (S × S × S)) : ℝ :=
    (U.card : ℝ) - (ρ / 6) * (S.card : ℝ) * (((A0 U).card : ℝ) + ((A1 U).card : ℝ) + ((A2 U).card : ℝ))
  have hne : T.powerset.Nonempty := ⟨T, Finset.mem_powerset_self T⟩
  obtain ⟨T₁, hT₁_mem, hT₁_max⟩ := Finset.exists_max_image T.powerset Φ hne
  have hT₁_sub : T₁ ⊆ T := Finset.mem_powerset.mp hT₁_mem
  have hcard_le : ∀ U : Finset (S × S × S),
      (A0 U).card ≤ S.card ∧ (A1 U).card ≤ S.card ∧ (A2 U).card ≤ S.card := by
    intro U
    have hfin : Fintype.card S = S.card := Fintype.card_coe S
    exact ⟨(Finset.card_le_univ (A0 U)).trans hfin.le,
      (Finset.card_le_univ (A1 U)).trans hfin.le,
      (Finset.card_le_univ (A2 U)).trans hfin.le⟩
  have hΦT : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ Φ T := by
    obtain ⟨h0, h1, h2⟩ := hcard_le T
    have h0' : ((A0 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h0
    have h1' : ((A1 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1
    have h2' : ((A2 T).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h2
    have hfac_nn : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
    have hsum : ((A0 T).card : ℝ) + ((A1 T).card : ℝ) + ((A2 T).card : ℝ) ≤ 3 * (S.card : ℝ) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum hfac_nn
    dsimp only [Φ]
    nlinarith
  have hΦ_le_card : Φ T₁ ≤ (T₁.card : ℝ) := by
    have hnn : 0 ≤ (ρ / 6) * (S.card : ℝ) *
        (((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ)) := by positivity
    dsimp only [Φ]
    linarith
  have hT₁_card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (T₁.card : ℝ) :=
    hΦT.trans ((hT₁_max T (Finset.mem_powerset_self T)).trans hΦ_le_card)
  refine ⟨T₁, hT₁_sub, hT₁_card, ?_⟩
  intro e he
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.1 ≠ e.1)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.1 = e.1)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.1 = e.1)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA0_sub : A0 T₂ ⊆ (A0 T₁).erase e.1 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA0 : e.1 ∈ A0 T₁ := Finset.mem_image_of_mem _ he
    have hA0_lt : (A0 T₂).card + 1 ≤ (A0 T₁).card := by
      have h1 := Finset.card_le_card hA0_sub
      have h2 := Finset.card_erase_add_one heA0
      omega
    have hA1_le : (A1 T₂).card ≤ (A1 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA2_le : (A2 T₂).card ≤ (A2 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.1 = e.1)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hfac_nn : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_cast hfac_nn
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.2.1 ≠ e.2.1)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.2.1 = e.2.1)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.2.1 = e.2.1)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA1_sub : A1 T₂ ⊆ (A1 T₁).erase e.2.1 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA1 : e.2.1 ∈ A1 T₁ := Finset.mem_image_of_mem _ he
    have hA1_lt : (A1 T₂).card + 1 ≤ (A1 T₁).card := by
      have h1 := Finset.card_le_card hA1_sub
      have h2 := Finset.card_erase_add_one heA1
      omega
    have hA0_le : (A0 T₂).card ≤ (A0 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA2_le : (A2 T₂).card ≤ (A2 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.2.1 = e.2.1)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hfac_nn : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_cast hfac_nn
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith
  · by_contra hlt
    push Not at hlt
    let T₂ := T₁.filter (fun f => f.2.2 ≠ e.2.2)
    have hT₂_sub : T₂ ⊆ T₁ := Finset.filter_subset _ T₁
    have hT₂_mem : T₂ ∈ T.powerset := Finset.mem_powerset.mpr (hT₂_sub.trans hT₁_sub)
    have hcard_split : T₂.card + (T₁.filter (fun f => f.2.2 = e.2.2)).card = T₁.card := by
      have hsd : T₂ = T₁ \ (T₁.filter (fun f => f.2.2 = e.2.2)) := by
        ext f; simp only [T₂, Finset.mem_filter, Finset.mem_sdiff]; tauto
      rw [hsd]
      exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ T₁)
    have hA2_sub : A2 T₂ ⊆ (A2 T₁).erase e.2.2 := by
      intro x hx
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hf1, hfne⟩ := Finset.mem_filter.mp hf
      exact Finset.mem_erase.mpr ⟨hfne, Finset.mem_image_of_mem _ hf1⟩
    have heA2 : e.2.2 ∈ A2 T₁ := Finset.mem_image_of_mem _ he
    have hA2_lt : (A2 T₂).card + 1 ≤ (A2 T₁).card := by
      have h1 := Finset.card_le_card hA2_sub
      have h2 := Finset.card_erase_add_one heA2
      omega
    have hA0_le : (A0 T₂).card ≤ (A0 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hA1_le : (A1 T₂).card ≤ (A1 T₁).card := Finset.card_le_card (Finset.image_subset_image hT₂_sub)
    have hsum_cast : ((A0 T₂).card : ℝ) + ((A1 T₂).card : ℝ) + ((A2 T₂).card : ℝ) + 1 ≤
        ((A0 T₁).card : ℝ) + ((A1 T₁).card : ℝ) + ((A2 T₁).card : ℝ) := by
      have : (A0 T₂).card + (A1 T₂).card + (A2 T₂).card + 1 ≤
          (A0 T₁).card + (A1 T₁).card + (A2 T₁).card := by omega
      exact_mod_cast this
    have hcard_cast : (T₂.card : ℝ) + ((T₁.filter (fun f => f.2.2 = e.2.2)).card : ℝ) = (T₁.card : ℝ) := by
      exact_mod_cast hcard_split
    have hfac_nn : 0 ≤ (ρ / 6) * (S.card : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsum_cast hfac_nn
    have hmax := hT₁_max T₂ hT₂_mem
    dsimp only [Φ] at hmax
    linarith

end DeskFiveR4H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R4_H2_R2.H1 := by
  intro η₀ hη₀ S T₁ hT₁
  exact DeskFiveR4H2R2H1.h1 η₀ hη₀ S T₁ hT₁
