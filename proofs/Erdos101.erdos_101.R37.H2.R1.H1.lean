import OMAReductions.R_Erdos101_erdos_101_R37_H2_R1
import Mathlib
namespace OMAProof75812H1
open EuclideanGeometry
open scoped Classical
lemma prune2 {α β : Type*} [DecidableEq α] [DecidableEq β] (I : β → α → Prop)
    [∀ u s, Decidable (I u s)] (P : Finset α) (V : Finset β) (t : ℝ) :
    ∀ m : ℕ, ∀ P' ⊆ P, P'.card = m → ∀ V' ⊆ V, (∀ u ∈ V', ∀ s ∈ P, I u s → s ∈ P') →
      (V.card : ℝ) ≤ V'.card + t * ((P.card : ℝ) - P'.card) →
      ∃ P'' ⊆ P', ∃ V'' ⊆ V', (∀ u ∈ V'', ∀ s ∈ P, I u s → s ∈ P'') ∧
        (V.card : ℝ) ≤ V''.card + t * ((P.card : ℝ) - P''.card) ∧
        ∀ s ∈ P'', t ≤ ((V''.filter (fun u => I u s)).card : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro P' _ hm V' _ hinv hcnt
    refine ⟨P', subset_refl _, V', subset_refl _, hinv, hcnt, ?_⟩
    intro s hs
    rw [Finset.card_eq_zero.mp hm] at hs
    simp at hs
  | succ m ih =>
    intro P' hP' hm V' hV' hinv hcnt
    by_cases hall : ∀ s ∈ P', t ≤ ((V'.filter (fun u => I u s)).card : ℝ)
    · exact ⟨P', subset_refl _, V', subset_refl _, hinv, hcnt, hall⟩
    push Not at hall
    obtain ⟨s, hs, hsd⟩ := hall
    have hm1 : (P'.erase s).card = m := by rw [Finset.card_erase_of_mem hs, hm]; rfl
    have hinv1 : ∀ u ∈ V'.filter (fun u => ¬ I u s), ∀ s' ∈ P, I u s' → s' ∈ P'.erase s := by
      intro u hu s' hs' hI
      obtain ⟨huV, hun⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_erase.mpr ⟨?_, hinv u huV s' hs' hI⟩
      rintro rfl
      exact hun hI
    have hsplit := Finset.card_filter_add_card_filter_not (s := V') (fun u => I u s)
    have hsplitR : (V'.card : ℝ) = ((V'.filter (fun u => I u s)).card : ℝ) +
        ((V'.filter (fun u => ¬ I u s)).card : ℝ) := by exact_mod_cast hsplit.symm
    have hcR : ((P'.erase s).card : ℝ) = (P'.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hs]
      have : 1 ≤ P'.card := Finset.card_pos.mpr ⟨s, hs⟩
      rw [Nat.cast_sub this, Nat.cast_one]
    have hid : t * ((P.card : ℝ) - ((P'.card : ℝ) - 1)) = t * ((P.card : ℝ) - P'.card) + t := by ring
    have hcnt1 : (V.card : ℝ) ≤ ((V'.filter (fun u => ¬ I u s)).card : ℝ) +
        t * ((P.card : ℝ) - (P'.erase s).card) := by
      rw [hcR, hid]
      linarith
    obtain ⟨P'', hP'', V'', hV'', h1, h2, h3⟩ :=
      ih (P'.erase s) ((Finset.erase_subset _ _).trans hP') hm1 _
        ((Finset.filter_subset _ _).trans hV') hinv1 hcnt1
    exact ⟨P'', hP''.trans (Finset.erase_subset _ _), V'', hV''.trans (Finset.filter_subset _ _),
      h1, h2, h3⟩

lemma split_count {α : Type*} [DecidableEq α] (S F : Finset α) (hF : F ⊆ S) (h4 : F.card = 4) :
    6 * 2 ^ (S.card - 4) ≤ (S.powerset.filter (fun X => (F ∩ X).card = 2)).card := by
  have hsd := Finset.card_sdiff_add_card_eq_card hF
  have hprod : ((Finset.powersetCard 2 F) ×ˢ (S \ F).powerset).card = 6 * 2 ^ (S.card - 4) := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powerset, h4]
    congr 2
    omega
  rw [← hprod]
  apply Finset.card_le_card_of_injOn (fun YZ => YZ.1 ∪ YZ.2)
  · intro YZ hYZ
    obtain ⟨hY, hZ⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hYZ)
    obtain ⟨hYF, hY2⟩ := Finset.mem_powersetCard.mp hY
    have hZS := Finset.mem_powerset.mp hZ
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (hYF.trans hF) (hZS.trans Finset.sdiff_subset), ?_⟩
    have : F ∩ (YZ.1 ∪ YZ.2) = YZ.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxF, hx | hx⟩
        · exact hx
        · exact absurd hxF (Finset.mem_sdiff.mp (hZS hx)).2
      · intro hx; exact ⟨hYF hx, Or.inl hx⟩
    rw [this, hY2]
  · intro YZ hYZ YZ' hYZ' he
    obtain ⟨hY, hZ⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hYZ)
    obtain ⟨hY', hZ'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hYZ')
    have hYF := (Finset.mem_powersetCard.mp hY).1
    have hYF' := (Finset.mem_powersetCard.mp hY').1
    have hZS := Finset.mem_powerset.mp hZ
    have hZS' := Finset.mem_powerset.mp hZ'
    have key : ∀ Y Z : Finset α, Y ⊆ F → Z ⊆ S \ F → F ∩ (Y ∪ Z) = Y ∧ (Y ∪ Z) \ F = Z := by
      intro Y Z hY hZ
      constructor
      · ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hxF, hx | hx⟩
          · exact hx
          · exact absurd hxF (Finset.mem_sdiff.mp (hZ hx)).2
        · intro hx; exact ⟨hY hx, Or.inl hx⟩
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxF⟩
          · exact absurd (hY hx) hxF
          · exact hx
        · intro hx; exact ⟨Or.inr hx, (Finset.mem_sdiff.mp (hZ hx)).2⟩
    have h1 := key _ _ hYF hZS
    have h2 := key _ _ hYF' hZS'
    simp only at he
    apply Prod.ext
    · rw [← h1.1, ← h2.1, he]
    · rw [← h1.2, ← h2.2, he]

theorem main : OMA.R_Erdos101_erdos_101_R37_H2_R1.H1 := by
  intro S B η hη hB4 hdense
  rcases B.eq_empty_or_nonempty with hBe | ⟨L0, hL0⟩
  · have hn : (S.card : ℝ) ^ 2 ≤ 0 := by
      rw [hBe, Finset.card_empty, Nat.cast_zero] at hdense
      by_contra h; push Not at h
      have := mul_pos hη h
      linarith
    have hn0 : (S.card : ℝ) = 0 := by nlinarith [sq_nonneg (S.card : ℝ)]
    refine ⟨∅, ∅, ∅, Finset.empty_subset _, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.empty_subset _, ?_, ?_, ?_⟩
    · rw [hn0]; simp
    · simp
    · simp
  have hn4 : 4 ≤ S.card := by
    rw [← hB4 L0 hL0]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hnR : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  -- averaging over colourings
  have hswap : ∑ X ∈ S.powerset, (B.filter (fun L => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2)).card
      = ∑ L ∈ B, (S.powerset.filter (fun X => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : ∑ L ∈ B, 6 * 2 ^ (S.card - 4) ≤
      ∑ L ∈ B, (S.powerset.filter (fun X => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2)).card :=
    Finset.sum_le_sum (fun L hL => split_count S _ (Finset.filter_subset _ _) (hB4 L hL))
  rw [Finset.sum_const, smul_eq_mul, ← hswap] at hlow
  have hX : ∃ X ∈ S.powerset, 6 * B.card ≤
      16 * (B.filter (fun L => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ X ∈ S.powerset, 16 * (B.filter (fun L => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2)).card
        < ∑ _X ∈ S.powerset, 6 * B.card :=
      Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset _⟩ hcon
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_powerset, smul_eq_mul] at h1
    have h2 : 2 ^ S.card = 16 * 2 ^ (S.card - 4) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
    rw [h2] at h1
    nlinarith
  obtain ⟨X, -, hXc⟩ := hX
  set B0 := B.filter (fun L => ((S.filter (fun p => p ∈ L)) ∩ X).card = 2) with hB0
  set t : ℝ := 3 * η / 16 * S.card with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  obtain ⟨P'', hP'', V'', hV'', h1, h2, h3⟩ := prune2 (fun u q => q ∈ u) S B0 t S.card S
    (subset_refl _) rfl B0 (subset_refl _) (fun u _ s hs _ => hs) (by simp)
  refine ⟨P''.filter (fun p => p ∈ X), P''.filter (fun p => p ∉ X), V'',
    (Finset.filter_subset _ _).trans hP'', (Finset.filter_subset _ _).trans hP'',
    Finset.disjoint_filter_filter_not _ _ _, hV''.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · have hc : (6 * B.card : ℝ) ≤ 16 * B0.card := by exact_mod_cast hXc
    have hP0 : (0 : ℝ) ≤ P''.card := Nat.cast_nonneg _
    have h4 : t * ((S.card : ℝ) - P''.card) ≤ t * S.card :=
      mul_le_mul_of_nonneg_left (by linarith) ht0
    have e : t * S.card = 3 * η / 16 * (S.card : ℝ) ^ 2 := by rw [ht]; ring
    linarith
  · intro L hL
    have hLB0 := hV'' hL
    obtain ⟨hLB, hL2⟩ := Finset.mem_filter.mp hLB0
    have hsubP : S.filter (fun p => p ∈ L) ⊆ P'' := by
      intro s hs
      obtain ⟨hsS, hsL⟩ := Finset.mem_filter.mp hs
      exact h1 L hL s hsS hsL
    have eL : (P''.filter (fun p => p ∈ X)).filter (fun p => p ∈ L) =
        (S.filter (fun p => p ∈ L)) ∩ X := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hp, hpX⟩, hpL⟩; exact ⟨⟨hP'' hp, hpL⟩, hpX⟩
      · rintro ⟨⟨hpS, hpL⟩, hpX⟩; exact ⟨⟨hsubP (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpX⟩, hpL⟩
    have eR : (P''.filter (fun p => p ∉ X)).filter (fun p => p ∈ L) =
        (S.filter (fun p => p ∈ L)) \ X := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp, hpX⟩, hpL⟩; exact ⟨⟨hP'' hp, hpL⟩, hpX⟩
      · rintro ⟨⟨hpS, hpL⟩, hpX⟩; exact ⟨⟨hsubP (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpX⟩, hpL⟩
    refine ⟨by rw [eL]; exact hL2, ?_⟩
    rw [eR]
    have := Finset.card_sdiff_add_card_inter (S.filter (fun p => p ∈ L)) X
    have h4 := hB4 L hLB
    omega
  · intro p hp
    have hpP : p ∈ P'' := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
    exact h3 p hpP

end OMAProof75812H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R37_H2_R1.H1 := OMAProof75812H1.main
