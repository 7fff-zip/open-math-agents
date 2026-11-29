import OMAStatements.S_mo_138433
import Mathlib

namespace OMA.P138433

open Module

section Rado

variable (K : Type*) {W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [Fintype ι] [DecidableEq ι] [DecidableEq W]

/-- The span of the sets `A j`, `j ∈ J`. -/
def U (A : ι → Finset W) (J : Finset ι) : Submodule K W :=
  ⨆ j ∈ J, Submodule.span K (A j : Set W)

variable {K}

lemma U_le {A : ι → Finset W} {J : Finset ι} {P : Submodule K W}
    (h : ∀ j ∈ J, Submodule.span K (A j : Set W) ≤ P) : U K A J ≤ P := iSup₂_le h

lemma le_U (A : ι → Finset W) {J : Finset ι} {j : ι} (hj : j ∈ J) :
    Submodule.span K (A j : Set W) ≤ U K A J :=
  le_biSup (fun j => Submodule.span K (A j : Set W)) hj

/-- Rado's theorem for vector spaces. -/
theorem rado (n : ℕ) : ∀ (A : ι → Finset W), ∑ i, (A i).card = n →
    (∀ J : Finset ι, J.card ≤ finrank K (U K A J)) →
    ∃ f : ι → W, (∀ i, f i ∈ A i) ∧ LinearIndependent K f := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hn h
  by_cases hbig : ∃ i, 1 < (A i).card
  · obtain ⟨i, hi⟩ := hbig
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hi
    have key : ∀ z ∈ A i,
        (∀ J : Finset ι, J.card ≤ finrank K (U K (Function.update A i ((A i).erase z)) J)) →
        ∃ f : ι → W, (∀ i, f i ∈ A i) ∧ LinearIndependent K f := by
      intro z hz hc
      have hlt : ∑ j, (Function.update A i ((A i).erase z) j).card < n := by
        rw [← hn]
        apply Finset.sum_lt_sum
        · intro j _
          by_cases hj : j = i
          · subst hj
            simp [Finset.card_erase_of_mem hz]
          · simp [Function.update_of_ne hj]
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          simp only [Function.update_self, Finset.card_erase_of_mem hz]
          omega
      obtain ⟨f, hf, hli⟩ := ih _ hlt _ rfl hc
      refine ⟨f, fun j => ?_, hli⟩
      have hfj := hf j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self] at hfj
        exact Finset.mem_of_mem_erase hfj
      · simpa [Function.update_of_ne hj] using hfj
    by_contra hcon
    have hx' : ¬ ∀ J : Finset ι,
        J.card ≤ finrank K (U K (Function.update A i ((A i).erase x)) J) :=
      fun hc => hcon (key x hx hc)
    have hy' : ¬ ∀ J : Finset ι,
        J.card ≤ finrank K (U K (Function.update A i ((A i).erase y)) J) :=
      fun hc => hcon (key y hy hc)
    push Not at hx' hy'
    obtain ⟨J, hJ⟩ := hx'
    obtain ⟨J', hJ'⟩ := hy'
    have mem : ∀ (z : W) (L : Finset ι),
        finrank K (U K (Function.update A i ((A i).erase z)) L) < L.card → i ∈ L := by
      intro z L hL
      by_contra hiL
      have hle : U K A L ≤ U K (Function.update A i ((A i).erase z)) L := by
        apply U_le
        intro j hj
        have hji : j ≠ i := fun e => hiL (e ▸ hj)
        have := le_U (K := K) (Function.update A i ((A i).erase z)) hj
        simpa [Function.update_of_ne hji] using this
      have := Submodule.finrank_mono hle
      have := h L
      omega
    have hiJ := mem x J hJ
    have hiJ' := mem y J' hJ'
    set P := U K (Function.update A i ((A i).erase x)) J with hP
    set Q := U K (Function.update A i ((A i).erase y)) J' with hQ
    have hPi : Submodule.span K (((A i).erase x : Finset W) : Set W) ≤ P := by
      have := le_U (K := K) (Function.update A i ((A i).erase x)) hiJ
      simpa using this
    have hQi : Submodule.span K (((A i).erase y : Finset W) : Set W) ≤ Q := by
      have := le_U (K := K) (Function.update A i ((A i).erase y)) hiJ'
      simpa using this
    have hPj : ∀ j ∈ J, j ≠ i → Submodule.span K (A j : Set W) ≤ P := by
      intro j hj hji
      have := le_U (K := K) (Function.update A i ((A i).erase x)) hj
      simpa [Function.update_of_ne hji] using this
    have hQj : ∀ j ∈ J', j ≠ i → Submodule.span K (A j : Set W) ≤ Q := by
      intro j hj hji
      have := le_U (K := K) (Function.update A i ((A i).erase y)) hj
      simpa [Function.update_of_ne hji] using this
    have hsup : U K A (J ∪ J') ≤ P ⊔ Q := by
      apply U_le
      intro j hj
      by_cases hji : j = i
      · subst hji
        rw [Submodule.span_le]
        intro z hz
        by_cases hzx : z = x
        · apply (le_sup_right : Q ≤ P ⊔ Q)
          apply hQi
          apply Submodule.subset_span
          simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨hz, by rw [hzx]; exact hxy⟩
        · apply (le_sup_left : P ≤ P ⊔ Q)
          apply hPi
          apply Submodule.subset_span
          simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨hz, hzx⟩
      · rcases Finset.mem_union.1 hj with hj | hj
        · exact (hPj j hj hji).trans le_sup_left
        · exact (hQj j hj hji).trans le_sup_right
    have hinf : U K A ((J ∩ J').erase i) ≤ P ⊓ Q := by
      apply U_le
      intro j hj
      rw [Finset.mem_erase, Finset.mem_inter] at hj
      exact le_inf (hPj j hj.2.1 hj.1) (hQj j hj.2.2 hj.1)
    have e1 := Submodule.finrank_sup_add_finrank_inf_eq P Q
    have e2 := Submodule.finrank_mono hsup
    have e3 := Submodule.finrank_mono hinf
    have e4 := h (J ∪ J')
    have e5 := h ((J ∩ J').erase i)
    have e6 := Finset.card_union_add_card_inter J J'
    have e7 := Finset.card_erase_of_mem (Finset.mem_inter.2 ⟨hiJ, hiJ'⟩)
    have e8 : 0 < (J ∩ J').card := Finset.card_pos.2 ⟨i, Finset.mem_inter.2 ⟨hiJ, hiJ'⟩⟩
    omega
  · push Not at hbig
    have h1 : ∀ i, ∃ w, A i = {w} := by
      intro i
      rw [← Finset.card_eq_one]
      by_contra hne
      have h0 : A i = ∅ := by
        rw [← Finset.card_eq_zero]
        have := hbig i
        omega
      have hle : U K A {i} ≤ ⊥ := by
        apply U_le
        intro j hj
        rw [Finset.mem_singleton] at hj
        subst hj
        simp [h0]
      have h2 := h {i}
      have h3 := Submodule.finrank_mono hle
      rw [Finset.card_singleton] at h2
      rw [finrank_bot] at h3
      omega
    choose f hf using h1
    refine ⟨f, fun i => by simp [hf], ?_⟩
    rw [linearIndependent_iff_card_le_finrank_span]
    have hle : U K A Finset.univ ≤ Submodule.span K (Set.range f) := by
      apply U_le
      intro j _
      apply Submodule.span_mono
      simp [hf]
    have h2 := h Finset.univ
    have h3 := Submodule.finrank_mono hle
    rw [Finset.card_univ] at h2
    exact h2.trans h3

end Rado

section Main

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma exists_ge_finrank [FiniteDimensional K V] (d : ℕ) :
    ∀ (W' : Submodule K V) (m : ℕ), m ≤ finrank K V →
      finrank K W' + d = m → ∃ W : Submodule K V, W' ≤ W ∧ finrank K W = m := by
  induction d with
  | zero =>
    intro W' m _ h
    exact ⟨W', le_rfl, by omega⟩
  | succ d ih =>
    intro W' m hm h
    have hne : W' ≠ ⊤ := by
      intro e
      rw [e, finrank_top] at h
      omega
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W' := by
      by_contra hc
      push Not at hc
      exact hne (eq_top_iff.2 fun x _ => hc x)
    obtain ⟨W, hW, hWm⟩ := ih (W' ⊔ Submodule.span K {v}) m hm
      (by rw [Submodule.finrank_sup_span_singleton hv]; omega)
    exact ⟨W, le_sup_left.trans hW, hWm⟩

lemma two_finrank_le [FiniteDimensional K V] (S : Submodule K V) :
    2 * finrank K S ≤ finrank K
      (S.map (LinearMap.inl K V V) ⊔ S.map (LinearMap.inr K V V) : Submodule K (V × V)) := by
  rw [← LinearMap.prod_eq_sup_map]
  have hinj : Function.Injective (S.subtype.prodMap S.subtype) := by
    intro a b hab
    simp only [LinearMap.prodMap_apply, Submodule.subtype_apply, Prod.mk.injEq] at hab
    exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
  have h1 := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_prodMap, Submodule.range_subtype, Module.finrank_prod] at h1
  omega

theorem core [DecidableEq V] (r p : ℕ) (hV : finrank K V = r + 1) (hp : 1 ≤ p) (hpr : p + 1 ≤ r)
    (X : Finset V) (hX : X.card = 2 * r + 1 - p)
    (hsub : ∀ s : ℕ, p ≤ s → s + 1 ≤ r → ∀ Y : Finset V, Y ⊆ X → Y.card = 2 * s + 2 - p →
      ∀ W : Submodule K V, finrank K W = s + 1 → ¬ ((Y : Set V) ⊆ (W : Set V))) :
    ∃ X₁ X₂ : Finset V, X₁ ∪ X₂ = X ∧ Disjoint X₁ X₂ ∧ X₁.Nonempty ∧ X₂.Nonempty ∧
      X₁.card = r + 1 ∧ X₂.card = r - p ∧
      LinearIndependent K (fun v : X₁ => (v : V)) ∧
      LinearIndependent K (fun v : X₂ => (v : V)) := by
  haveI : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  have hY : ∀ s : ℕ, p ≤ s → s + 1 ≤ r → ∀ Y : Finset V, Y ⊆ X → Y.card = 2 * s + 2 - p →
      s + 2 ≤ finrank K (Submodule.span K (Y : Set V)) := by
    intro s hs hsr Y hYX hYc
    by_contra hlt
    obtain ⟨W, hW, hWd⟩ := exists_ge_finrank (s + 1 - finrank K (Submodule.span K (Y : Set V)))
      (Submodule.span K (Y : Set V)) (s + 1) (by omega) (by omega)
    exact hsub s hs hsr Y hYX hYc W hWd (fun y hy => hW (Submodule.subset_span hy))
  have hcov : ∀ T : Finset V, T ⊆ X →
      T.card ≤ 2 * finrank K (Submodule.span K (T : Set V)) := by
    intro T hT
    have hTc := Finset.card_le_card hT
    by_cases h1 : p + 2 ≤ T.card
    · by_cases h2 : 2 * r - p ≤ T.card
      · obtain ⟨Y, hYT, hYc⟩ :=
          Finset.exists_subset_card_eq (show 2 * (r - 1) + 2 - p ≤ T.card by omega)
        have := hY (r - 1) (by omega) (by omega) Y (hYT.trans hT) hYc
        have := Submodule.finrank_mono
          (Submodule.span_mono (R := K) (Finset.coe_subset.2 hYT))
        omega
      · obtain ⟨Y, hYT, hYc⟩ := Finset.exists_subset_card_eq
          (show 2 * ((T.card + p - 2) / 2) + 2 - p ≤ T.card by omega)
        have := hY ((T.card + p - 2) / 2) (by omega) (by omega) Y (hYT.trans hT) hYc
        have := Submodule.finrank_mono
          (Submodule.span_mono (R := K) (Finset.coe_subset.2 hYT))
        omega
    · obtain ⟨Y, hTY, hYX, hYc⟩ :=
        Finset.exists_subsuperset_card_eq hT (show T.card ≤ p + 2 by omega) (by omega)
      have h3 := hY p le_rfl (by omega) Y hYX (by omega)
      have h4 : Submodule.span K (Y : Set V) = Submodule.span K (T : Set V) ⊔
          Submodule.span K ((Y \ T : Finset V) : Set V) := by
        rw [← Submodule.span_union, ← Finset.coe_union, Finset.union_sdiff_of_subset hTY]
      have h5 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span K (T : Set V))
        (Submodule.span K ((Y \ T : Finset V) : Set V))
      have h6 : finrank K (Submodule.span K ((Y \ T : Finset V) : Set V)) ≤ (Y \ T).card :=
        finrank_span_finset_le_card (R := K) (Y \ T)
      have h7 := Finset.card_sdiff_of_subset hTY
      rw [h4] at h3
      omega
  have hspan : Submodule.span K (X : Set V) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    obtain ⟨Y, hYX, hYc⟩ :=
      Finset.exists_subset_card_eq (show 2 * (r - 1) + 2 - p ≤ X.card by omega)
    have := hY (r - 1) (by omega) (by omega) Y hYX hYc
    have := Submodule.finrank_mono (Submodule.span_mono (R := K) (Finset.coe_subset.2 hYX))
    have := Submodule.finrank_le (Submodule.span K (X : Set V))
    omega
  let A : X → Finset (V × V) := fun e => {((e : V), 0), (0, (e : V))}
  have hR : ∀ J : Finset X, J.card ≤ finrank K (U K A J) := by
    intro J
    have hc := hcov (J.map (Function.Embedding.subtype _)) (by
      intro v hv
      rw [Finset.mem_map] at hv
      obtain ⟨j, _, rfl⟩ := hv
      exact j.2)
    rw [Finset.card_map] at hc
    have h2 := two_finrank_le
      (Submodule.span K ((J.map (Function.Embedding.subtype _) : Finset V) : Set V))
    have hle : (Submodule.span K ((J.map (Function.Embedding.subtype _) : Finset V) : Set V)).map
          (LinearMap.inl K V V) ⊔
        (Submodule.span K ((J.map (Function.Embedding.subtype _) : Finset V) : Set V)).map
          (LinearMap.inr K V V) ≤ U K A J := by
      rw [Submodule.map_span, Submodule.map_span]
      apply sup_le
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [Finset.mem_coe, Finset.mem_map] at hv
        obtain ⟨j, hj, rfl⟩ := hv
        apply le_U A hj
        apply Submodule.subset_span
        simp [A]
      · rw [Submodule.span_le]
        rintro _ ⟨v, hv, rfl⟩
        rw [Finset.mem_coe, Finset.mem_map] at hv
        obtain ⟨j, hj, rfl⟩ := hv
        apply le_U A hj
        apply Submodule.subset_span
        simp [A]
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hli⟩ := rado _ A rfl hR
  have hf' : ∀ e : X, f e = ((e : V), 0) ∨ f e = (0, (e : V)) := by
    intro e
    have := hf e
    simpa [A] using this
  let s1 : Set V := {e | ∃ h : e ∈ X, f ⟨e, h⟩ = (e, 0)}
  let s2 : Set V := {e | ∃ h : e ∈ X, f ⟨e, h⟩ = (0, e)}
  have hs1 : LinearIndepOn K id s1 := by
    have hg : Function.Injective (fun v : s1 => (⟨v.1, v.2.choose⟩ : X)) := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : X => (z : V)) hab)
    have h1 := hli.comp _ hg
    apply LinearIndependent.of_comp (LinearMap.inl K V V)
    convert h1 using 1
    all_goals first | rfl | (funext v; exact v.2.choose_spec.symm)
  have hs2 : LinearIndepOn K id s2 := by
    have hg : Function.Injective (fun v : s2 => (⟨v.1, v.2.choose⟩ : X)) := by
      intro a b hab
      exact Subtype.ext (congrArg (fun z : X => (z : V)) hab)
    have h1 := hli.comp _ hg
    apply LinearIndependent.of_comp (LinearMap.inr K V V)
    convert h1 using 1
    all_goals first | rfl | (funext v; exact v.2.choose_spec.symm)
  obtain ⟨b, hbX, hs1b, hXb, hb⟩ :=
    exists_linearIndepOn_id_extension hs1 (show s1 ⊆ (X : Set V) from fun e he => he.1)
  classical
  let B : Finset V := X.filter (· ∈ b)
  have hB : (B : Set V) = b := by
    ext v
    simp only [B, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨fun h => h.2, fun h => ⟨hbX h, h⟩⟩
  have hBli : LinearIndepOn K id (B : Set V) := hB ▸ hb
  have hBc : B.card = r + 1 := by
    rw [← finrank_span_finset_eq_card hBli, hB, ← hV]
    have : Submodule.span K b = ⊤ := by
      rw [eq_top_iff, ← hspan]
      exact Submodule.span_le.2 hXb
    rw [this, finrank_top]
  have hBX : B ⊆ X := Finset.filter_subset _ _
  have hc2 : (X \ B).card = r - p := by
    rw [Finset.card_sdiff_of_subset hBX]
    omega
  refine ⟨B, X \ B, Finset.union_sdiff_of_subset hBX, Finset.disjoint_sdiff, ?_, ?_, hBc, hc2,
    hBli, ?_⟩
  · exact Finset.card_pos.1 (by omega)
  · exact Finset.card_pos.1 (by omega)
  · have hsub2 : ((X \ B : Finset V) : Set V) ⊆ s2 := by
      intro v hv
      rw [Finset.mem_coe, Finset.mem_sdiff] at hv
      have hvb : v ∉ b := fun h => hv.2 (by rw [← Finset.mem_coe, hB]; exact h)
      rcases hf' ⟨v, hv.1⟩ with h | h
      · exact absurd (hs1b ⟨hv.1, h⟩) hvb
      · exact ⟨hv.1, h⟩
    exact hs2.mono hsub2

end Main

end OMA.P138433

theorem OMA.solution : type_of% @OMA.S_mo_138433.main := by
  intro K V _ _ _ _ r p hV hp hpr X hX _ hsub
  exact OMA.P138433.core r p hV hp hpr X hX hsub
