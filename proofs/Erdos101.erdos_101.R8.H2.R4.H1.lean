import OMAReductions.R_Erdos101_erdos_101_R8_H2_R4
import Mathlib
namespace OMAProof71465H1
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

theorem main : OMA.R_Erdos101_erdos_101_R8_H2_R4.H1 := by
  intro ε hε
  refine ⟨ε / 32, div_pos hε (by norm_num), ?_⟩
  intro S U hU hdense
  have hcnt : ∀ u ∈ U, 2 ^ S.card ≤ 16 * (S.powerset.filter (fun X =>
      (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card := by
    intro u hu
    set F := S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) with hF
    have hF4 : F.card = 4 := (hU u hu).2
    obtain ⟨Y0, hY0F, hY0c⟩ := Finset.exists_subset_card_eq (show 2 ≤ F.card by omega)
    have hmaps : ∀ Z ∈ (S \ F).powerset, Y0 ∪ Z ∈ S.powerset.filter (fun X =>
        (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2) := by
      intro Z hZ
      have hZS := Finset.mem_powerset.mp hZ
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
        (hY0F.trans (Finset.filter_subset _ _)) (hZS.trans Finset.sdiff_subset)), ?_⟩
      have e : (Y0 ∪ Z).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) = Y0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hc⟩
          · exact hx
          · exfalso
            have h1 := hZS hx
            rw [Finset.mem_sdiff] at h1
            exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, hc⟩)
        · intro hx
          exact ⟨Or.inl hx, (Finset.mem_filter.mp (hY0F hx)).2⟩
      rw [e, hY0c]
    have hdis : ∀ Z ∈ (S \ F).powerset, Disjoint Y0 Z := by
      intro Z hZ
      rw [Finset.disjoint_left]
      intro x hxY hxZ
      have h1 := Finset.mem_powerset.mp hZ hxZ
      rw [Finset.mem_sdiff] at h1
      exact h1.2 (hY0F hxY)
    have hio : Set.InjOn (fun Z => Y0 ∪ Z) ((S \ F).powerset : Set (Finset ℝ²)) := by
      intro Z1 h1 Z2 h2 he
      have h3 := congrArg (fun T => T \ Y0) he
      simp only at h3
      rwa [Finset.union_sdiff_cancel_left (hdis Z1 h1),
        Finset.union_sdiff_cancel_left (hdis Z2 h2)] at h3
    have hc := Finset.card_le_card_of_injOn (fun Z => Y0 ∪ Z) hmaps hio
    rw [Finset.card_powerset] at hc
    have hRc : S.card ≤ (S \ F).card + 4 := by
      have := Finset.card_le_card_sdiff_add_card (s := S) (t := F)
      omega
    calc 2 ^ S.card ≤ 2 ^ ((S \ F).card + 4) := Nat.pow_le_pow_right (by norm_num) hRc
      _ = 16 * 2 ^ (S \ F).card := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hsum : U.card * 2 ^ S.card ≤ 16 * ∑ X ∈ S.powerset, (U.filter (fun u =>
      (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card := by
    have hswap : ∑ X ∈ S.powerset, (U.filter (fun u =>
        (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card =
        ∑ u ∈ U, (S.powerset.filter (fun X =>
          (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc U.card * 2 ^ S.card = ∑ _u ∈ U, 2 ^ S.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hcnt
  have hex : ∃ X ∈ S.powerset, U.card ≤ 16 * (U.filter (fun u =>
      (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : 16 * ∑ X ∈ S.powerset, (U.filter (fun u =>
        (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card <
        ∑ _X ∈ S.powerset, U.card := by
      rw [Finset.mul_sum]
      exact Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset S⟩ hcon
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul] at h1
    have h2 := lt_of_le_of_lt hsum h1
    rw [mul_comm] at h2
    exact lt_irrefl _ h2
  obtain ⟨X, hX, hXc⟩ := hex
  have hXS := Finset.mem_powerset.mp hX
  obtain ⟨P, hPS, V, hVU, hinv, hVc, hdeg⟩ :=
    prune2 (fun u q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) S
      (U.filter (fun u => (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2))
      (ε / 32 * S.card) S.card S (subset_refl _) rfl _ (subset_refl _)
      (fun u _ s hs _ => hs) (by simp)
  refine ⟨X ∩ P, (S \ X) ∩ P, V, Finset.inter_subset_left.trans hXS,
    Finset.inter_subset_left.trans Finset.sdiff_subset,
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left Finset.disjoint_sdiff),
    hVU.trans (Finset.filter_subset _ _), ?_, ?_, ?_⟩
  · have hXcR : (U.card : ℝ) ≤ 16 * ((U.filter (fun u =>
        (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 2)).card : ℝ) := by
      exact_mod_cast hXc
    have hP0 : 0 ≤ ε / 32 * (S.card : ℝ) * P.card :=
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  · intro u hu
    obtain ⟨huU, hX2⟩ := Finset.mem_filter.mp (hVU hu)
    have hS4 := (hU u huU).2
    have eA : (X ∩ P).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) =
        X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hinv u hu q (hXS h1) h2⟩, h2⟩
    have eB : ((S \ X) ∩ P).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) =
        (S \ X).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, hinv u hu q (Finset.sdiff_subset h1) h2⟩, h2⟩
    have hd : Disjoint (X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1))
        ((S \ X).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)) :=
      Finset.disjoint_filter_filter Finset.disjoint_sdiff
    have hc1 : S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ⊆
        X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ∪
        (S \ X).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
      intro q hq
      obtain ⟨hqS, hqc⟩ := Finset.mem_filter.mp hq
      by_cases hqX : q ∈ X
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqX, hqc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hqS, hqX⟩, hqc⟩)
    have hc3 : X.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ∪
        (S \ X).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) ⊆
        S.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) :=
      Finset.union_subset (Finset.filter_subset_filter _ hXS)
        (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have k1 := Finset.card_le_card hc1
    have k3 := Finset.card_le_card hc3
    rw [Finset.card_union_of_disjoint hd] at k1 k3
    refine ⟨by rw [eA]; exact hX2, by rw [eB]; omega⟩
  · intro q hq
    have hqP : q ∈ P := by
      rcases Finset.mem_union.mp hq with h | h
      · exact (Finset.mem_inter.mp h).2
      · exact (Finset.mem_inter.mp h).2
    exact hdeg q hqP

end OMAProof71465H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R8_H2_R4.H1 := OMAProof71465H1.main
