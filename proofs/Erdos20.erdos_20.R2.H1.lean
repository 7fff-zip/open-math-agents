import OMAReductions.R_Erdos20_erdos_20_R2

-- Step Erdos20.erdos_20.R2.H1: hypothesis H1 of reduction Erdos20.erdos_20.R2
-- Take S of maximal size with |{A in F : S ⊆ A}| > r^(n-|S|) (S = ∅ qualifies); the link family G = {A \ S} is then r-spread by maximality.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2.H1 := by
  intro α n r F hn hr hF hbig
  set U := F.biUnion id with hU
  set C := U.powerset.filter
    (fun S : Finset α => r ^ (n - S.card) < (F.filter (fun A => S ⊆ A)).card) with hCdef
  have hC : C.Nonempty := ⟨∅, by
    rw [hCdef, Finset.mem_filter]
    refine ⟨Finset.empty_mem_powerset _, ?_⟩
    simpa using hbig⟩
  obtain ⟨S, hSC, hmax⟩ := Finset.exists_max_image C Finset.card hC
  have hgood : r ^ (n - S.card) < (F.filter (fun A => S ⊆ A)).card := (Finset.mem_filter.mp hSC).2
  have hinj : Set.InjOn (fun A => A \ S) ((F.filter (fun A => S ⊆ A) : Finset (Finset α)) : Set (Finset α)) := by
    intro A hA A' hA' h
    have h1 : S ⊆ A := (Finset.mem_filter.mp hA).2
    have h2 : S ⊆ A' := (Finset.mem_filter.mp hA').2
    simp only at h
    rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, h]
  have hGcard : ((F.filter (fun A => S ⊆ A)).image (fun A => A \ S)).card =
      (F.filter (fun A => S ⊆ A)).card := Finset.card_image_of_injOn hinj
  have hSn : S.card < n := by
    by_contra hc
    push_neg at hc
    have hsub : F.filter (fun A => S ⊆ A) ⊆ {S} := by
      intro A hA
      obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_singleton]
      exact (Finset.eq_of_subset_of_card_le hSA (by rw [hF A hAF]; exact hc)).symm
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton, show n - S.card = 0 by omega, pow_zero] at *
    omega
  refine ⟨S, hSn, ?_⟩
  intro G
  refine ⟨by rw [hGcard]; exact hgood, ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
    exact ⟨by rw [Finset.card_sdiff_of_subset hSA, hF A hAF], Finset.disjoint_sdiff⟩
  · intro T hT
    by_cases hE : G.filter (fun B => T ⊆ B) = ∅
    · rw [hE, Finset.card_empty, mul_zero]
      exact lt_of_le_of_lt (Nat.zero_le _) (by rw [hGcard]; exact hgood)
    obtain ⟨B0, hB0⟩ := Finset.nonempty_iff_ne_empty.mpr hE
    obtain ⟨hB0G, hTB0⟩ := Finset.mem_filter.mp hB0
    obtain ⟨A0, hA0, hA0B⟩ := Finset.mem_image.mp hB0G
    obtain ⟨hA0F, hSA0⟩ := Finset.mem_filter.mp hA0
    have hTd : Disjoint T S := by
      rw [← hA0B] at hTB0
      exact Finset.disjoint_of_subset_left hTB0 Finset.sdiff_disjoint
    have hTle : T.card ≤ n - S.card := by
      have := Finset.card_le_card hTB0
      rw [← hA0B, Finset.card_sdiff_of_subset hSA0, hF A0 hA0F] at this
      exact this
    have hsub : G.filter (fun B => T ⊆ B) ⊆
        (F.filter (fun A => S ∪ T ⊆ A)).image (fun A => A \ S) := by
      intro B hB
      obtain ⟨hBG, hTB⟩ := Finset.mem_filter.mp hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hBG
      obtain ⟨hAF, hSA⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF,
        Finset.union_subset hSA (hTB.trans Finset.sdiff_subset)⟩, rfl⟩
    have hc1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    have hnotC : S ∪ T ∉ C := by
      intro hm
      have := hmax _ hm
      rw [Finset.card_union_of_disjoint hTd.symm] at this
      have : 0 < T.card := Finset.card_pos.mpr hT
      omega
    have hUsub : S ∪ T ∈ U.powerset := by
      rw [Finset.mem_powerset]
      have hST : S ∪ T ⊆ A0 := Finset.union_subset hSA0 (by rw [← hA0B] at hTB0; exact hTB0.trans Finset.sdiff_subset)
      exact hST.trans (Finset.subset_biUnion_of_mem id hA0F)
    have hbad : (F.filter (fun A => S ∪ T ⊆ A)).card ≤ r ^ (n - (S ∪ T).card) := by
      by_contra hc
      exact hnotC (Finset.mem_filter.mpr ⟨hUsub, by push_neg at hc; exact hc⟩)
    rw [Finset.card_union_of_disjoint hTd.symm] at hbad
    calc r ^ T.card * (G.filter (fun B => T ⊆ B)).card
        ≤ r ^ T.card * r ^ (n - (S.card + T.card)) := Nat.mul_le_mul_left _ (hc1.trans hbad)
      _ = r ^ (n - S.card) := by rw [← pow_add]; congr 1; omega
      _ < G.card := by rw [hGcard]; exact hgood
