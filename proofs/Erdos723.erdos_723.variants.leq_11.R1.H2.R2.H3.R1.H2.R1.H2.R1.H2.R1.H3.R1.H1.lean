import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

namespace OMA.Batch4E723

open Finset

theorem enum {α : Type} (s : Finset α) (n : ℕ) (h : s.card = n) :
    ∃ f : Fin n → α, Function.Injective f ∧ (∀ i, f i ∈ s) ∧ ∀ x ∈ s, ∃ i, f i = x := by
  let e := Finset.equivFinOfCardEq h
  refine ⟨fun i => (e.symm i).1, fun i j hij => e.symm.injective (Subtype.ext hij),
    fun i => (e.symm i).2, fun x hx => ⟨e ⟨x, hx⟩, by simp⟩⟩

def gmap (gr : Fin 4 → Fin 4 → Fin 111) (p q : Fin 111)
    (pv : (Fin 4 ⊕ Fin 4) → Fin 6 → Fin 111) :
    ((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) → Fin 111
  | .inl (i, j) => gr i j
  | .inr (.inl k) => if k = 0 then p else q
  | .inr (.inr (m, i)) => pv m i

def fmap (g : ((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) → Fin 111)
    (h : Fin 45 → Fin 111) :
    (((Fin 4 × Fin 4) ⊕ (Fin 2 ⊕ ((Fin 4 ⊕ Fin 4) × Fin 6))) ⊕ Fin 45) → Fin 111
  | .inl x => g x
  | .inr i => h i

def rmap (u v : Fin 4 → Fin 8) : (Fin 4 ⊕ Fin 4) → Fin 8
  | .inl i => u i
  | .inr i => v i

end OMA.Batch4E723

open OMA.Batch4E723 Finset in
theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1
  dsimp only
  intro A S cardS rows asizes inside shares p q hp hq pq fourP fourQ comp
  have hmeet : ∀ a b : Fin 8, a ≠ b → ∀ x y, A a x = true → A b x = true →
      A a y = true → A b y = true → x = y := fun a b hab x y h1 h2 h3 h4 =>
    (shares a b hab).unique ⟨h1, h2⟩ ⟨h3, h4⟩
  have hq_not : ∀ a, A a q = true → A a p = false := by
    intro a haq
    by_contra hap
    rw [Bool.not_eq_false] at hap
    have hsub : (univ.filter fun b => A b q = true) ⊆ (univ.filter fun b => A b p = true) := by
      intro b hb
      rw [mem_filter] at hb ⊢
      refine ⟨mem_univ _, ?_⟩
      by_cases hab : a = b
      · subst hab; exact hap
      · have := (comp a b hab).mp ⟨q, hq, haq, hb.2⟩
        simp only [mem_filter, mem_univ, true_and] at this
        exact this.mp hap
    have heq := eq_of_subset_of_card_le hsub (by rw [fourP, fourQ])
    obtain ⟨a1, h1, a2, h2, h12⟩ := one_lt_card.mp
      (show 1 < (univ.filter fun b => A b q = true).card by rw [fourQ]; norm_num)
    have h1' := h1
    have h2' := h2
    rw [heq] at h1' h2'
    simp only [mem_filter, mem_univ, true_and] at h1 h2 h1' h2'
    exact pq (hmeet a1 a2 h12 p q h1' h2' h1 h2)
  have hqset : (univ.filter fun b => A b q = true) = (univ.filter fun b => A b p = true)ᶜ := by
    apply eq_of_subset_of_card_le
    · intro b hb
      simp only [mem_filter, mem_univ, true_and, mem_compl] at hb ⊢
      rw [hq_not b hb]
      simp
    · rw [card_compl, fourP, fourQ]
      simp
  have hq_iff : ∀ a, A a q = true ↔ A a p = false := by
    intro a
    have := Finset.ext_iff.mp hqset a
    simpa using this
  have hmix : ∀ a b x, A a p = true → A b p = false → A a x = true → A b x = true → x ∈ S := by
    intro a b x hap hbp hax hbx
    by_contra hxS
    have hab : a ≠ b := by
      rintro rfl
      rw [hap] at hbp
      exact Bool.noConfusion hbp
    have := (comp a b hab).mp ⟨x, hxS, hax, hbx⟩
    simp only [mem_filter, mem_univ, true_and] at this
    rw [hap, hbp] at this
    simp at this
  have hsix : ∀ a b x, a ≠ b → A a x = true → A b x = true → x = p ∨ x = q ∨ x ∈ S := by
    intro a b x hab hax hbx
    cases hap : A a p <;> cases hbp : A b p
    · right; left
      exact hmeet a b hab x q hax hbx ((hq_iff a).mpr hap) ((hq_iff b).mpr hbp)
    · right; right; exact hmix b a x hbp hap hbx hax
    · right; right; exact hmix a b x hap hbp hax hbx
    · left; exact hmeet a b hab x p hax hbx hap hbp
  obtain ⟨u, hu_inj, hu, -⟩ := enum (univ.filter fun b => A b p = true) 4 fourP
  obtain ⟨v, hv_inj, hv, -⟩ := enum (univ.filter fun b => A b p = true)ᶜ 4
    (by rw [card_compl, fourP]; simp)
  replace hu : ∀ i, A (u i) p = true := fun i => by simpa using hu i
  replace hv : ∀ i, A (v i) p = false := fun i => by simpa using hv i
  have huq : ∀ i, A (u i) q = false := fun i => by
    cases h : A (u i) q
    · rfl
    · have := (hq_iff _).mp h
      rw [hu i] at this
      exact this
  have hvq : ∀ i, A (v i) q = true := fun i => (hq_iff _).mpr (hv i)
  have huv : ∀ i j, u i ≠ v j := fun i j h => by
    have := hu i
    rw [h, hv j] at this
    simp at this
  have hr_inj : Function.Injective (rmap u v) := by
    rintro (i | i) (j | j) h <;> simp only [rmap] at h
    · rw [hu_inj h]
    · exact absurd h (huv i j)
    · exact absurd h.symm (huv j i)
    · rw [hv_inj h]
  have hr_bij : Function.Bijective (rmap u v) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hr_inj, by simp⟩
  have hgrid : ∀ i j : Fin 4, ∃ x, A (u i) x = true ∧ A (v j) x = true :=
    fun i j => (shares _ _ (huv i j)).exists
  choose gr hgr1 hgr2 using hgrid
  have hgrS : ∀ i j, gr i j ∈ S := fun i j => hmix _ _ _ (hu i) (hv j) (hgr1 i j) (hgr2 i j)
  have hpriv : ∀ m : Fin 4 ⊕ Fin 4, ∃ f : Fin 6 → Fin 111, Function.Injective f ∧
      (∀ i, A (rmap u v m) (f i) = true ∧ f i ∉ S ∧ f i ≠ p ∧ f i ≠ q) ∧
      ∀ x, A (rmap u v m) x = true → x ∉ S → x ≠ p → x ≠ q → ∃ i, f i = x := by
    intro m
    set l := rmap u v m with hl
    have hlpq : (A l p = true ∧ A l q = false) ∨ (A l p = false ∧ A l q = true) := by
      rcases m with i | i
      · left; exact ⟨hu i, huq i⟩
      · right; exact ⟨hv i, hvq i⟩
    have split1 := card_filter_add_card_filter_not (s := univ.filter fun x => A l x = true)
      (fun x => x ∈ S)
    have e1 : ((univ.filter fun x => A l x = true).filter fun x => x ∈ S) =
        S.filter fun x => A l x = true := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      tauto
    rw [e1, asizes, rows] at split1
    set T := ((univ.filter fun x => A l x = true).filter fun x => x ∉ S) with hT
    have split2 := card_filter_add_card_filter_not (s := T) (fun x => x ≠ p ∧ x ≠ q)
    have e2 : (T.filter fun x => ¬ (x ≠ p ∧ x ≠ q)).card = 1 := by
      rw [card_eq_one]
      rcases hlpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨p, ?_⟩
        ext x
        simp only [hT, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨hx, -⟩, hn⟩
          by_contra hxp
          apply hn
          refine ⟨hxp, ?_⟩
          rintro rfl
          rw [h2] at hx
          exact Bool.noConfusion hx
        · rintro rfl
          exact ⟨⟨h1, hp⟩, fun h => h.1 rfl⟩
      · refine ⟨q, ?_⟩
        ext x
        simp only [hT, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨⟨hx, -⟩, hn⟩
          by_contra hxq
          apply hn
          refine ⟨?_, hxq⟩
          rintro rfl
          rw [h1] at hx
          exact Bool.noConfusion hx
        · rintro rfl
          exact ⟨⟨h2, hq⟩, fun h => h.2 rfl⟩
    have e3 : (univ.filter fun x => A l x = true ∧ x ∉ S ∧ x ≠ p ∧ x ≠ q) =
        T.filter fun x => x ≠ p ∧ x ≠ q := by
      ext x
      simp only [hT, mem_filter, mem_univ, true_and]
      tauto
    have hc : (univ.filter fun x => A l x = true ∧ x ∉ S ∧ x ≠ p ∧ x ≠ q).card = 6 := by
      rw [e3]
      omega
    obtain ⟨f, hf_inj, hf_mem, hf_surj⟩ := enum _ 6 hc
    refine ⟨f, hf_inj, fun i => by simpa using hf_mem i, fun x h1 h2 h3 h4 => ?_⟩
    exact hf_surj x (by simp [h1, h2, h3, h4])
  choose pv hpv_inj hpv_mem hpv_surj using hpriv
  have hcover : ∀ (m : Fin 4 ⊕ Fin 4) y, A (rmap u v m) y = true →
      ∃ z, gmap gr p q pv z = y := by
    intro m y hy
    by_cases hyS : y ∈ S
    · obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp
        (show 1 < (univ.filter fun a => A a y = true).card by rw [inside y hyS]; norm_num)
      simp only [mem_filter, mem_univ, true_and] at ha hb
      have hyp : y ≠ p := fun h => hp (h ▸ hyS)
      have hyq : y ≠ q := fun h => hq (h ▸ hyS)
      obtain ⟨ma, rfl⟩ := hr_bij.2 a
      obtain ⟨mb, rfl⟩ := hr_bij.2 b
      rcases ma with i | j <;> rcases mb with i' | j'
      · exact absurd (hmeet _ _ hab y p ha hb (hu i) (hu i')) hyp
      · exact ⟨.inl (i, j'), hmeet _ _ (huv i j') _ _ (hgr1 i j') (hgr2 i j') ha hb⟩
      · exact ⟨.inl (i', j), hmeet _ _ (huv i' j) _ _ (hgr1 i' j) (hgr2 i' j) hb ha⟩
      · exact absurd (hmeet _ _ hab y q ha hb (hvq j) (hvq j')) hyq
    · by_cases hyp : y = p
      · exact ⟨.inr (.inl 0), by simp [gmap, hyp]⟩
      by_cases hyq : y = q
      · exact ⟨.inr (.inl 1), by simp [gmap, hyq]⟩
      obtain ⟨i, hi⟩ := hpv_surj m y hy hyS hyp hyq
      exact ⟨.inr (.inr (m, i)), hi⟩
  have hg_inj : Function.Injective (gmap gr p q pv) := by
    rintro (⟨i, j⟩ | k | ⟨m, i⟩) (⟨i', j'⟩ | k' | ⟨m', i'⟩) h <;> simp only [gmap] at h
    · have hi : i = i' := by
        by_contra hii
        have e := hmeet (u i) (u i') (hu_inj.ne hii) _ _ (hgr1 i j) (h ▸ hgr1 i' j') (hu i) (hu i')
        exact hp (e ▸ hgrS i j)
      have hj : j = j' := by
        by_contra hjj
        have e := hmeet (v j) (v j') (hv_inj.ne hjj) _ _ (hgr2 i j) (h ▸ hgr2 i' j') (hvq j)
          (hvq j')
        exact hq (e ▸ hgrS i j)
      rw [hi, hj]
    · fin_cases k' <;> simp at h
      · exact absurd (h ▸ hgrS i j) hp
      · exact absurd (h ▸ hgrS i j) hq
    · exact absurd (h ▸ hgrS i j) (hpv_mem m' i').2.1
    · fin_cases k <;> simp at h
      · exact absurd (h ▸ hgrS i' j') hp
      · exact absurd (h ▸ hgrS i' j') hq
    · fin_cases k <;> fin_cases k' <;> simp at h ⊢
      · exact pq h
      · exact pq h.symm
    · fin_cases k <;> simp at h
      · exact absurd h.symm (hpv_mem m' i').2.2.1
      · exact absurd h.symm (hpv_mem m' i').2.2.2
    · exact absurd (h ▸ hgrS i' j') (hpv_mem m i).2.1
    · fin_cases k' <;> simp at h
      · exact absurd h (hpv_mem m i).2.2.1
      · exact absurd h (hpv_mem m i).2.2.2
    · by_cases hm : m = m'
      · subst hm
        rw [hpv_inj m h]
      · exfalso
        have h1 := (hpv_mem m i).1
        have h2 := (hpv_mem m' i').1
        rw [← h] at h2
        rcases hsix _ _ _ (hr_inj.ne hm) h1 h2 with e | e | e
        · exact (hpv_mem m i).2.2.1 e
        · exact (hpv_mem m i).2.2.2 e
        · exact (hpv_mem m i).2.1 e
  have hR : ((univ.image (gmap gr p q pv))ᶜ).card = 45 := by
    rw [card_compl, card_image_of_injective _ hg_inj]
    simp
  obtain ⟨hh, hh_inj, hh_mem, -⟩ := enum _ 45 hR
  have hhS : ∀ i (m : Fin 4 ⊕ Fin 4), A (rmap u v m) (hh i) = false := by
    intro i m
    cases hx : A (rmap u v m) (hh i)
    · rfl
    · exfalso
      obtain ⟨z, hz⟩ := hcover m _ hx
      have := hh_mem i
      rw [mem_compl, mem_image] at this
      exact this ⟨z, mem_univ _, hz⟩
  have hc_inj : Function.Injective (fmap (gmap gr p q pv) hh) := by
    rintro (x | i) (y | j) h <;> simp only [fmap] at h
    · rw [hg_inj h]
    · have := hh_mem j
      rw [mem_compl, mem_image] at this
      exact absurd ⟨x, mem_univ _, h⟩ this
    · have := hh_mem i
      rw [mem_compl, mem_image] at this
      exact absurd ⟨y, mem_univ _, h.symm⟩ this
    · rw [hh_inj h]
  have hc_bij : Function.Bijective (fmap (gmap gr p q pv) hh) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj, by simp⟩
  refine ⟨Equiv.ofBijective _ hr_bij, Equiv.ofBijective _ hc_bij, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ((⟨i, j⟩ | k | ⟨m, i⟩) | i) <;> simp only [Equiv.coe_ofBijective, fmap, gmap]
    · exact ⟨fun _ => ⟨i, j, rfl⟩, fun _ => hgrS i j⟩
    · fin_cases k <;> simp [hp, hq]
    · simp [(hpv_mem m i).2.1]
    · simp only [reduceCtorEq, exists_false, iff_false]
      intro hS
      obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (univ.filter fun a => A a (hh i) = true).card by
        rw [inside _ hS]; norm_num)
      simp only [mem_filter, mem_univ, true_and] at ha
      obtain ⟨m, rfl⟩ := hr_bij.2 a
      rw [hhS i m] at ha
      exact Bool.noConfusion ha
  · intro a b j
    simp only [Equiv.coe_ofBijective, fmap, gmap, rmap]
    by_cases hab : a = b
    · subst hab
      simp [hgr1]
    · simp only [hab, decide_false]
      cases hx : A (u a) (gr b j)
      · rfl
      · have e := hmeet (u a) (u b) (hu_inj.ne hab) _ _ hx (hgr1 b j) (hu a) (hu b)
        exact absurd (e ▸ hgrS b j) hp
  · intro a b j
    simp only [Equiv.coe_ofBijective, fmap, gmap, rmap]
    by_cases hab : a = b
    · subst hab
      simp [hgr2]
    · simp only [hab, decide_false]
      cases hx : A (v a) (gr j b)
      · rfl
      · have e := hmeet (v a) (v b) (hv_inj.ne hab) _ _ hx (hgr2 j b) (hvq a) (hvq b)
        exact absurd (e ▸ hgrS j b) hq
  · intro a i
    simp only [Equiv.coe_ofBijective, fmap, gmap, rmap]
    fin_cases i <;> simp [hu, hv, huq, hvq]
  · intro a b i
    simp only [Equiv.coe_ofBijective, fmap, gmap]
    by_cases hab : a = b
    · subst hab
      simp [(hpv_mem a i).1]
    · simp only [hab, decide_false]
      cases hx : A (rmap u v a) (pv b i)
      · rfl
      · exfalso
        rcases hsix _ _ _ (hr_inj.ne hab) hx (hpv_mem b i).1 with e | e | e
        · exact (hpv_mem b i).2.2.1 e
        · exact (hpv_mem b i).2.2.2 e
        · exact (hpv_mem b i).2.1 e
  · intro a i
    simp only [Equiv.coe_ofBijective, fmap]
    exact hhS i a
