import FormalConjectures.Wikipedia.VizingConjecture

-- Problem: The Suen–Tarr inequality (2012).
-- Upstream: formal-conjectures FormalConjectures/Wikipedia/VizingConjecture.lean:81 (declaration VizingConjecture.vizing_conjecture.variants.suen_tarr)
-- Credit: @senamakel (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open SimpleGraph Finset

private lemma fiberBound {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (D : Finset (α × β)) (U : Finset α) (hUc : U.card = G.dominationNumber)
    (π : α → α) (hπU : ∀ u, π u ∈ U) (hπadj : ∀ u, π u = u ∨ G.Adj u (π u)) (C : α → Finset β)
    (v : β) (hCd : ∀ u, v ∈ C (π u) → ∃ u', (u', v) ∈ D ∧ (u' = u ∨ G.Adj u u'))
    (hCD : ∀ x ∈ U, (x, v) ∈ D → v ∉ C x) :
    (U.filter fun x => v ∈ C x).card +
      ((D.filter fun p => p.1 ∈ U).filter fun p => p.2 = v).card ≤
      (D.filter fun p => p.2 = v).card := by
  classical
  set S := U.filter fun x => v ∈ C x
  set Dv := (D.filter fun p => p.2 = v).image Prod.fst
  have hX : G.IsDominating ((Dv ∪ U \ S : Finset α) : Set α) := fun u => by
    by_cases hS : π u ∈ S
    · obtain ⟨w, hw, rfl | ha⟩ := hCd u (mem_filter.1 hS).2
      · exact .inl (by simp [Dv, hw])
      · exact .inr ⟨w, by simp [Dv, hw], ha⟩
    · have hm : π u ∈ Dv ∪ (U \ S) := by simp [hπU u, hS]
      rcases hπadj u with he | ha
      · exact .inl (he ▸ hm)
      · exact .inr ⟨π u, hm, ha⟩
  have hsub : ((D.filter fun p => p.1 ∈ U).filter fun p => p.2 = v) ⊆
      (Dv ∩ (U \ S)).image fun x => (x, v) := by
    rintro ⟨x, v'⟩ hp
    simp only [mem_filter] at hp
    obtain ⟨⟨hxD, hxU⟩, hv⟩ := hp
    change v' = v at hv
    subst v'
    refine mem_image_of_mem (fun x => (x, v)) (mem_inter.2 ⟨?_, mem_sdiff.2 ⟨hxU, ?_⟩⟩)
    · exact mem_image.2 ⟨(x, v), mem_filter.2 ⟨hxD, rfl⟩, rfl⟩
    · exact fun hs => hCD x hxU hxD (mem_filter.1 hs).2
  have := dominationNumber_le_of_isDominating G _ hX
  have := card_union_add_card_inter Dv (U \ S)
  have := (card_le_card hsub).trans card_image_le
  have : Dv.card ≤ (D.filter fun p => p.2 = v).card := card_image_le
  have : (U \ S).card = U.card - S.card := by rw [card_sdiff, inter_eq_left.2 (filter_subset _ _)]
  have : S.card ≤ U.card := card_filter_le U _
  change S.card + _ ≤ _; omega

private lemma clarkSuen {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating (D : Set (α × β))) (U : Finset α)
    (hU : G.IsDominating (U : Set α)) (hUc : U.card = G.dominationNumber) :
    ∃ W : α → Finset β, (∀ x ∈ U, H.IsDominating (W x : Set β) ∧ W x ⊆ D.image Prod.snd) ∧
      G.dominationNumber * H.dominationNumber +
        (U.filter fun x => H.dominationNumber < (W x).card).card +
        (D.filter fun p => p.1 ∈ U).card ≤ 2 * D.card := by
  classical
  have hπ (u : α) : ∃ x ∈ U, (u ∈ U → x = u) ∧ (x = u ∨ G.Adj u x) :=
    if hu : u ∈ U then ⟨u, hu, fun _ => rfl, .inl rfl⟩
    else (hU u).elim (absurd · hu) fun ⟨w, hw, ha⟩ => ⟨w, mem_coe.1 hw, fun h => absurd h hu, .inr ha⟩
  choose π hπU hπfix hπadj using hπ
  let P x := (D.filter fun p => π p.1 = x).image Prod.snd
  let C x := univ.filter fun v => v ∉ P x ∧ ∀ w ∈ P x, ¬H.Adj v w
  have hCd (u : α) {v : β} (hv : v ∈ C (π u)) : ∃ u', (u', v) ∈ D ∧ (u' = u ∨ G.Adj u u') := by
    rcases hD (u, v) with h | ⟨⟨u', v'⟩, hq, hadj⟩
    · exact ⟨u, mem_coe.1 h, .inl rfl⟩
    · rw [boxProd_adj] at hadj
      rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h2
      · exact ⟨u', mem_coe.1 hq, .inr h1⟩
      · exact absurd h1 ((mem_filter.1 hv).2.2 v'
          (mem_image.2 ⟨(u, v'), mem_filter.2 ⟨mem_coe.1 hq, rfl⟩, rfl⟩))
  have hdom (x : α) : H.IsDominating ((P x ∪ C x : Finset β) : Set β) := fun v =>
    if hv : v ∈ P x then .inl (by simp [hv])
    else if ha : ∃ w ∈ P x, H.Adj v w then
      let ⟨w, hw, h⟩ := ha; .inr ⟨w, by simp [hw], h⟩
    else .inl (by
      simp [C, hv]
      exact fun w hw h => ha ⟨w, hw, h⟩)
  let W x := P x ∪ C x
  refine ⟨W, fun x hx => ⟨hdom x, fun v hv => ?_⟩, ?_⟩
  · rcases mem_union.1 hv with hP | hC
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hP; exact mem_image_of_mem Prod.snd (mem_filter.1 hp).1
    · obtain ⟨u', hu', -⟩ := hCd x (by rwa [hπfix x hx]); exact mem_image_of_mem Prod.snd hu'
  · have eC : ∑ x ∈ U, (C x).card = ∑ v : β, (U.filter fun x => v ∈ C x).card := by
      simp only [card_eq_sum_ones, sum_filter]; rw [sum_comm]; simp [C]
    have fs (X : Finset (α × β)) : X.card = ∑ v : β, (X.filter fun p => p.2 = v).card := by
      simpa using card_eq_sum_card_fiberwise (f := Prod.snd) (s := X) (t := univ) (fun _ _ => mem_univ _)
    have hP : ∑ x ∈ U, (P x).card ≤ D.card := by
      rw [card_eq_sum_card_fiberwise (f := fun p : α × β => π p.1) (s := D) (t := U)
        (fun p _ => hπU p.1)]
      exact sum_le_sum fun _ _ => card_image_le
    have hCS := sum_le_sum fun v (_ : v ∈ univ) =>
      fiberBound G D U hUc π hπU hπadj C v (fun u => hCd u)
        (fun x hx hDx hv => (mem_filter.1 hv).2.1
          (mem_image.2 ⟨(x, v), mem_filter.2 ⟨hDx, hπfix x hx⟩, rfl⟩))
    rw [sum_add_distrib, ← eC, ← fs (D.filter _), ← fs D] at hCS
    have hlow : ∑ x ∈ U, (H.dominationNumber +
          if H.dominationNumber < (W x).card then 1 else 0) ≤
        ∑ x ∈ U, (P x).card + ∑ x ∈ U, (C x).card := by
      rw [← sum_add_distrib]; refine sum_le_sum fun x _ => ?_
      have := dominationNumber_le_of_isDominating H _ (hdom x)
      have := card_union_le (P x) (C x)
      dsimp only [W]; split_ifs <;> omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, hUc, ← sum_filter, ← card_eq_sum_ones] at hlow
    omega

theorem OMA.solution : type_of% @VizingConjecture.vizing_conjecture.variants.suen_tarr := by
  intro α β _ _ _ _ G H
  classical
  obtain ⟨D, hD, hDc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U, hU, hUc⟩ := exists_isNDominatingSet_dominationNumber G
  obtain ⟨W, hW, hWb⟩ := clarkSuen G H D hD U hU hUc
  have := min_le_left G.dominationNumber H.dominationNumber
  have := min_le_right G.dominationNumber H.dominationNumber
  by_cases ht : ∃ x ∈ U, (W x).card ≤ H.dominationNumber
  · obtain ⟨x, hx, hle⟩ := ht
    have hWx := le_antisymm hle (dominationNumber_le_of_isDominating H _ (hW x hx).1)
    have hD' : (H □ G).IsDominating ((D.image Prod.swap : Finset (β × α)) : Set (β × α)) := by
      rintro ⟨v, u⟩
      rcases hD (u, v) with h | ⟨⟨u', v'⟩, hq, hadj⟩
      · exact .inl (by simpa using mem_image_of_mem Prod.swap (mem_coe.1 h))
      · refine .inr ⟨(v', u'), by simpa using mem_image_of_mem Prod.swap (mem_coe.1 hq), ?_⟩
        rw [boxProd_adj] at hadj ⊢; exact hadj.symm
    have hD'c : (D.image Prod.swap).card = D.card := card_image_of_injective _ Prod.swap_injective
    obtain ⟨_, -, hW'b⟩ := clarkSuen H G (D.image Prod.swap) hD' (W x) (hW x hx).1 hWx
    rw [Nat.mul_comm] at hW'b
    have hcount : (W x).card ≤ ((D.image Prod.swap).filter fun p => p.1 ∈ W x).card := by
      apply card_le_card_of_surjOn Prod.fst
      rintro w hw
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ((hW x hx).2 hw)
      exact ⟨Prod.swap p, mem_filter.2 ⟨mem_image_of_mem Prod.swap hp, hw⟩, rfl⟩
    omega
  · have hfilt : (U.filter fun x => H.dominationNumber < (W x).card) = U :=
      filter_eq_self.2 fun x hx => not_le.1 fun h => ht ⟨x, hx, h⟩
    rw [hfilt, hUc] at hWb; omega
