import OMAStatements.S_oeis_a307786

namespace OMA.S_oeis_a307786

section Proof

open scoped BigOperators

/-!
## Part A: Walks in S_6 and the binomial transform of A151347
-/

private def stepSet6 : Finset (ℤ × ℤ) :=
  insert (0, 0) stepSet151347

private def IsValidWalk6 (n : ℕ) (w : Fin n → stepSet6) : Prop :=
  (∀ k ≤ n, 0 ≤ walkX (fun i => (w i).val) k ∧ 0 ≤ walkY (fun i => (w i).val) k) ∧
  walkX (fun i => (w i).val) n = 0 ∧ walkY (fun i => (w i).val) n = 0

private lemma mem_stepSet151347_of_mem_stepSet6 {s : ℤ × ℤ} (hs : s ∈ stepSet6) (hne : s ≠ (0, 0)) :
    s ∈ stepSet151347 := by
  simpa [stepSet6, hne] using hs

private lemma mem_stepSet6_of_mem_stepSet151347 {s : ℤ × ℤ} (hs : s ∈ stepSet151347) :
    s ∈ stepSet6 :=
  Finset.mem_insert_of_mem hs

private lemma zero_mem_stepSet6 : ((0 : ℤ), (0 : ℤ)) ∈ stepSet6 :=
  Finset.mem_insert_self _ _

private lemma zero_not_mem_stepSet151347 : ((0 : ℤ), (0 : ℤ)) ∉ stepSet151347 := by
  decide

private def Walk6 (n : ℕ) := {w : Fin n → stepSet6 // IsValidWalk6 n w}
private def Walk5 (n : ℕ) := {w : Fin n → stepSet151347 // IsValidWalk151347 n w}

private lemma walkX_restrict_eq {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → stepSet6) (hzero : ∀ i : Fin n, i ∉ S → (w i).val = (0, 0))
    (t : ℕ) :
    walkX (fun i => (w i).val) t =
      walkX (fun j : Fin S.card => (w ((S.orderIsoOfFin rfl) j).val).val)
        (S.filter (fun i => i.val < t)).card := by
  classical
  let e := S.orderIsoOfFin rfl
  let w' : Fin S.card → ℤ × ℤ := fun j => (w (e j).val).val
  change walkX (fun i => (w i).val) t = walkX w' (S.filter (fun i => i.val < t)).card
  have h1 : walkX (fun i => (w i).val) t =
      ∑ i ∈ S.filter (fun i => i.val < t), (w i).val.1 := by
    unfold walkX
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x hx hnx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnx
      have hxS : x ∉ S := fun h => hnx ⟨h, hx⟩
      rw [hzero x hxS]
  have h2 : walkX w' (S.filter (fun i => i.val < t)).card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card => j.val < (S.filter (fun i => i.val < t)).card),
        (w (e j).val).val.1 := by
    unfold walkX
    rw [← Finset.sum_filter]
  rw [h1, h2]
  symm
  refine Finset.sum_bij (fun j _ => (e j).val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨(e j).property, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : S.filter (fun i => i.val < t) ⊆
        Finset.image (fun a : Fin S.card => (e a).val)
          (Finset.univ.filter (fun a : Fin S.card => a.val < j.val)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      let a := e.symm ⟨x, hx.1⟩
      refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
        have hlt2 : (e a).val.val < (e j).val.val := by rw [ha]; exact lt_of_lt_of_le hx.2 hlt
        exact e.strictMono.lt_iff_lt.mp hlt2
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
    have hcard := Finset.card_le_card hsub
    have hcard_img : (Finset.image (fun a : Fin S.card => (e a).val)
        (Finset.univ.filter (fun a : Fin S.card => a.val < j.val))).card ≤ j.val := by
      calc _ ≤ (Finset.univ.filter (fun a : Fin S.card => a.val < j.val)).card :=
            Finset.card_image_le
        _ = j.val := by
            have hbi : Finset.univ.filter (fun a : Fin S.card => a.val < j.val) =
                Finset.image (fun a : Fin j.val => (⟨a.val, lt_trans a.isLt j.isLt⟩ : Fin S.card))
                  Finset.univ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
              · rintro ⟨a, rfl⟩; exact a.isLt
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    omega
  · intro a _ b _ hab
    exact e.injective (Subtype.ext hab)
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨e.symm ⟨x, hx.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let a := e.symm ⟨x, hx.1⟩
      have ha : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
      have hsub : Finset.image (fun b : Fin S.card => (e b).val)
          (Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val)) ⊆
          S.filter (fun i => i.val < t) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨(e b).property, ?_⟩
        have hle : (e b).val ≤ (e a).val := e.monotone hb
        exact lt_of_le_of_lt hle (ha.symm ▸ hx.2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hcard
      · have hc2 : (Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val)).card = a.val + 1 := by
          have hbi : Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val) =
              Finset.image (fun b : Fin (a.val + 1) =>
                (⟨b.val, lt_of_lt_of_le b.isLt a.isLt⟩ : Fin S.card)) Finset.univ := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hz; exact ⟨⟨z.val, Nat.lt_succ_of_le hz⟩, rfl⟩
            · rintro ⟨b, rfl⟩; exact Nat.lt_succ_iff.mp b.isLt
          rw [hbi, Finset.card_image_of_injective]
          · simp
          · intro u v huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
        omega
      · intro u v huv; exact e.injective (Subtype.ext huv)
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
  · intro _ _; rfl

private lemma walkY_restrict_eq {n : ℕ} (S : Finset (Fin n))
    (w : Fin n → stepSet6) (hzero : ∀ i : Fin n, i ∉ S → (w i).val = (0, 0))
    (t : ℕ) :
    walkY (fun i => (w i).val) t =
      walkY (fun j : Fin S.card => (w ((S.orderIsoOfFin rfl) j).val).val)
        (S.filter (fun i => i.val < t)).card := by
  classical
  let e := S.orderIsoOfFin rfl
  let w' : Fin S.card → ℤ × ℤ := fun j => (w (e j).val).val
  change walkY (fun i => (w i).val) t = walkY w' (S.filter (fun i => i.val < t)).card
  have h1 : walkY (fun i => (w i).val) t =
      ∑ i ∈ S.filter (fun i => i.val < t), (w i).val.2 := by
    unfold walkY
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x hx hnx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hnx
      have hxS : x ∉ S := fun h => hnx ⟨h, hx⟩
      rw [hzero x hxS]
  have h2 : walkY w' (S.filter (fun i => i.val < t)).card =
      ∑ j ∈ Finset.univ.filter (fun j : Fin S.card => j.val < (S.filter (fun i => i.val < t)).card),
        (w (e j).val).val.2 := by
    unfold walkY
    rw [← Finset.sum_filter]
  rw [h1, h2]
  symm
  refine Finset.sum_bij (fun j _ => (e j).val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨(e j).property, ?_⟩
    by_contra hlt
    push Not at hlt
    have hsub : S.filter (fun i => i.val < t) ⊆
        Finset.image (fun a : Fin S.card => (e a).val)
          (Finset.univ.filter (fun a : Fin S.card => a.val < j.val)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      let a := e.symm ⟨x, hx.1⟩
      refine Finset.mem_image.mpr ⟨a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ha : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
        have hlt2 : (e a).val.val < (e j).val.val := by rw [ha]; exact lt_of_lt_of_le hx.2 hlt
        exact e.strictMono.lt_iff_lt.mp hlt2
      · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
    have hcard := Finset.card_le_card hsub
    have hcard_img : (Finset.image (fun a : Fin S.card => (e a).val)
        (Finset.univ.filter (fun a : Fin S.card => a.val < j.val))).card ≤ j.val := by
      calc _ ≤ (Finset.univ.filter (fun a : Fin S.card => a.val < j.val)).card :=
            Finset.card_image_le
        _ = j.val := by
            have hbi : Finset.univ.filter (fun a : Fin S.card => a.val < j.val) =
                Finset.image (fun a : Fin j.val => (⟨a.val, lt_trans a.isLt j.isLt⟩ : Fin S.card))
                  Finset.univ := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
              · rintro ⟨a, rfl⟩; exact a.isLt
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    omega
  · intro a _ b _ hab
    exact e.injective (Subtype.ext hab)
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨e.symm ⟨x, hx.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      let a := e.symm ⟨x, hx.1⟩
      have ha : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
      have hsub : Finset.image (fun b : Fin S.card => (e b).val)
          (Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val)) ⊆
          S.filter (fun i => i.val < t) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        refine ⟨(e b).property, ?_⟩
        have hle : (e b).val ≤ (e a).val := e.monotone hb
        exact lt_of_le_of_lt hle (ha.symm ▸ hx.2)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective] at hcard
      · have hc2 : (Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val)).card = a.val + 1 := by
          have hbi : Finset.univ.filter (fun b : Fin S.card => b.val ≤ a.val) =
              Finset.image (fun b : Fin (a.val + 1) =>
                (⟨b.val, lt_of_lt_of_le b.isLt a.isLt⟩ : Fin S.card)) Finset.univ := by
            ext z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hz; exact ⟨⟨z.val, Nat.lt_succ_of_le hz⟩, rfl⟩
            · rintro ⟨b, rfl⟩; exact Nat.lt_succ_iff.mp b.isLt
          rw [hbi, Finset.card_image_of_injective]
          · simp
          · intro u v huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
        omega
      · intro u v huv; exact e.injective (Subtype.ext huv)
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx.1⟩)
  · intro _ _; rfl

private lemma filter_lt_card_eq_r {n : ℕ} (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ S.card) :
    ∃ t ≤ n, (S.filter (fun i => i.val < t)).card = r := by
  by_cases h : r = S.card
  · refine ⟨n, le_refl n, ?_⟩
    have hfilt : S.filter (fun i => i.val < n) = S := by
      ext x; simp
    rw [hfilt, h]
  · have hlt : r < S.card := lt_of_le_of_ne hr h
    let e := S.orderIsoOfFin rfl
    refine ⟨(e ⟨r, hlt⟩).val.val, le_of_lt (e ⟨r, hlt⟩).val.isLt, ?_⟩
    have hbi : S.filter (fun i => i.val < (e ⟨r, hlt⟩).val.val) =
        Finset.image (fun a : Fin r => (e ⟨a.val, lt_trans a.isLt hlt⟩).val) Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hxS, hxlt⟩
        let a := e.symm ⟨x, hxS⟩
        have ha : (e a).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
        have halt : a.val < r := by
          have : e a < e ⟨r, hlt⟩ := by
            change (e a).val < (e ⟨r, hlt⟩).val
            rw [ha]
            exact hxlt
          exact e.strictMono.lt_iff_lt.mp this
        exact ⟨⟨a.val, halt⟩, by simpa using ha⟩
      · rintro ⟨a, rfl⟩
        refine ⟨(e ⟨a.val, lt_trans a.isLt hlt⟩).property, ?_⟩
        exact e.strictMono (show (⟨a.val, lt_trans a.isLt hlt⟩ : Fin S.card) < ⟨r, hlt⟩ from a.isLt)
    rw [hbi, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := e.injective (Subtype.ext hab)
      exact Fin.ext (by simpa using congrArg Fin.val this)

private lemma orderIso_val_eq_of_eq {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (j : Fin A.card) (j' : Fin B.card) (hj : j.val = j'.val) :
    (A.orderIsoOfFin rfl j).val = (B.orderIsoOfFin rfl j').val := by
  subst h
  exact congrArg (fun x => (A.orderIsoOfFin rfl x).val) (Fin.ext hj)

private lemma walk5_heq_of_set_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hS : S₁ = S₂)
    (w₁ : Walk5 S₁.card) (w₂ : Walk5 S₂.card)
    (hval : ∀ (j : Fin S₁.card) (j' : Fin S₂.card), j.val = j'.val → (w₁.val j).val = (w₂.val j').val) :
    HEq w₁ w₂ := by
  subst hS
  apply heq_of_eq
  apply Subtype.ext
  funext j
  apply Subtype.ext
  exact hval j j rfl

private def walk6EquivSigma (n : ℕ) :
    Walk6 n ≃ Σ S : Finset (Fin n), Walk5 S.card := by
  classical
  refine
    { toFun := fun w =>
        let S : Finset (Fin n) := Finset.univ.filter (fun i => (w.val i).val ≠ (0, 0))
        let e := S.orderIsoOfFin rfl
        ⟨S, ⟨fun j => ⟨(w.val (e j).val).val, by
            have hmem := (e j).property
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact mem_stepSet151347_of_mem_stepSet6 (w.val (e j).val).property hmem⟩, by
          have hzero : ∀ i : Fin n, i ∉ S → (w.val i).val = (0, 0) := by
            intro i hi
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
            exact hi
          refine ⟨?_, ?_, ?_⟩
          · intro r hr
            rcases filter_lt_card_eq_r S r hr with ⟨t, ht, hcard⟩
            have hx := walkX_restrict_eq S w.val hzero t
            have hy := walkY_restrict_eq S w.val hzero t
            rw [hcard] at hx hy
            rw [← hx, ← hy]
            exact w.property.1 t ht
          · have hfilt : S.filter (fun i => i.val < n) = S := by ext x; simp
            have hx := walkX_restrict_eq S w.val hzero n
            rw [hfilt] at hx
            rw [← hx]
            exact w.property.2.1
          · have hfilt : S.filter (fun i => i.val < n) = S := by ext x; simp
            have hy := walkY_restrict_eq S w.val hzero n
            rw [hfilt] at hy
            rw [← hy]
            exact w.property.2.2⟩⟩
      invFun := fun ⟨S, w'⟩ =>
        let e := S.orderIsoOfFin rfl
        ⟨fun i => if hi : i ∈ S then
            ⟨(w'.val (e.symm ⟨i, hi⟩)).val,
              mem_stepSet6_of_mem_stepSet151347 (w'.val (e.symm ⟨i, hi⟩)).property⟩
          else ⟨(0, 0), zero_mem_stepSet6⟩, by
          let wf : Fin n → stepSet6 := fun i => if hi : i ∈ S then
            ⟨(w'.val (e.symm ⟨i, hi⟩)).val,
              mem_stepSet6_of_mem_stepSet151347 (w'.val (e.symm ⟨i, hi⟩)).property⟩
            else ⟨(0, 0), zero_mem_stepSet6⟩
          have hzero : ∀ i : Fin n, i ∉ S → (wf i).val = (0, 0) := by
            intro i hi; simp [wf, hi]
          have hres : (fun j : Fin S.card => (wf (e j).val).val) =
              (fun j : Fin S.card => (w'.val j).val) := by
            funext j; simp [wf, (e j).property]
          refine ⟨?_, ?_, ?_⟩
          · intro t _
            have hx := walkX_restrict_eq S wf hzero t
            have hy := walkY_restrict_eq S wf hzero t
            rw [hres] at hx hy
            change 0 ≤ walkX (fun i => (wf i).val) t ∧ 0 ≤ walkY (fun i => (wf i).val) t
            rw [hx, hy]
            exact w'.property.1 _ (Finset.card_le_card (Finset.filter_subset _ _))
          · have hfilt : S.filter (fun i => i.val < n) = S := by ext x; simp
            have hx := walkX_restrict_eq S wf hzero n
            rw [hres, hfilt] at hx
            change walkX (fun i => (wf i).val) n = 0
            rw [hx]
            exact w'.property.2.1
          · have hfilt : S.filter (fun i => i.val < n) = S := by ext x; simp
            have hy := walkY_restrict_eq S wf hzero n
            rw [hres, hfilt] at hy
            change walkY (fun i => (wf i).val) n = 0
            rw [hy]
            exact w'.property.2.2⟩
      left_inv := fun w => by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        dsimp only
        split_ifs with hi
        · simp only [OrderIso.apply_symm_apply]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
          exact hi.symm
      right_inv := fun ⟨S, w'⟩ => by
        have hS : Finset.univ.filter (fun i : Fin n =>
            (if hi : i ∈ S then
              (⟨(w'.val (S.orderIsoOfFin rfl |>.symm ⟨i, hi⟩)).val,
                mem_stepSet6_of_mem_stepSet151347
                  (w'.val (S.orderIsoOfFin rfl |>.symm ⟨i, hi⟩)).property⟩ : stepSet6)
            else ⟨(0, 0), zero_mem_stepSet6⟩).val ≠ (0, 0)) = S := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hi
          · constructor
            · intro _; exact hi
            · intro _ h0
              have hm := (w'.val ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).property
              rw [h0] at hm
              exact zero_not_mem_stepSet151347 hm
          · simp [hi]
        refine Sigma.ext hS ?_
        refine walk5_heq_of_set_eq hS _ _ ?_
        intro j j' hjj
        dsimp only
        have heq_val : ((Finset.univ.filter (fun i : Fin n =>
            (if hi : i ∈ S then
              (⟨(w'.val ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val,
                mem_stepSet6_of_mem_stepSet151347
                  (w'.val ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).property⟩ : stepSet6)
            else ⟨(0, 0), zero_mem_stepSet6⟩).val ≠ (0, 0))).orderIsoOfFin rfl j).val =
            ((S.orderIsoOfFin rfl) j').val :=
          orderIso_val_eq_of_eq hS j j' hjj
        have hmem : ((Finset.univ.filter (fun i : Fin n =>
            (if hi : i ∈ S then
              (⟨(w'.val ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).val,
                mem_stepSet6_of_mem_stepSet151347
                  (w'.val ((S.orderIsoOfFin rfl).symm ⟨i, hi⟩)).property⟩ : stepSet6)
            else ⟨(0, 0), zero_mem_stepSet6⟩).val ≠ (0, 0))).orderIsoOfFin rfl j).val ∈ S := by
          rw [heq_val]; exact ((S.orderIsoOfFin rfl) j').property
        simp only [dif_pos hmem]
        congr 1
        apply congrArg w'.val
        apply (S.orderIsoOfFin rfl).injective
        rw [(S.orderIsoOfFin rfl).apply_symm_apply]
        exact Subtype.ext heq_val }

private lemma card_walk6_eq_binom_sum (n : ℕ) :
    Nat.card (Walk6 n) = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * a151347 k := by
  classical
  have : ∀ k, Finite (Walk5 k) := fun k => Subtype.finite
  have : ∀ k, Fintype (Walk5 k) := fun k => Fintype.ofFinite (Walk5 k)
  rw [Nat.card_congr (walk6EquivSigma n)]
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h1 : ∀ S : Finset (Fin n), Fintype.card (Walk5 S.card) = a151347 S.card := by
    intro S
    rw [← Nat.card_eq_fintype_card]
    rfl
  simp_rw [h1]
  have hpart : (∑ S : Finset (Fin n), a151347 S.card) =
      ∑ k ∈ Finset.range (n + 1), ∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        a151347 S.card := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), rfl⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_powersetCard] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro k _
  have hconst : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      a151347 S.card = a151347 k := by
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-!
## Part B: Motzkin path pairs (P, Q) with same class and P <= Q biject to Walk6 n
-/

private def MotzkinPair (n : ℕ) :=
  {pq : (Fin n → motzkinSteps) × (Fin n → motzkinSteps) //
    IsMotzkinPath n pq.1 ∧ IsMotzkinPath n pq.2 ∧
    motzkinNonDownList pq.1 = motzkinNonDownList pq.2 ∧
    MotzkinBelowEq pq.1 pq.2}

private lemma mem_motzkinSteps_cases {x : ℤ} (hx : x ∈ motzkinSteps) :
    x = 1 ∨ x = 0 ∨ x = -1 := by
  simpa [motzkinSteps] using hx

private def nonDownCount {n : ℕ} (p : Fin n → motzkinSteps) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (p i).val ≠ -1)).card

private def downCount {n : ℕ} (p : Fin n → motzkinSteps) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (p i).val = -1)).card

private lemma downCount_add_nonDownCount {n : ℕ} (p : Fin n → motzkinSteps) (k : ℕ) (hk : k ≤ n) :
    downCount p k + nonDownCount p k = k := by
  unfold downCount nonDownCount
  have h1 : (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (p i).val = -1)).card +
      (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (p i).val ≠ -1)).card =
      (Finset.univ.filter (fun i : Fin n => i.val < k)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2.2 h1.2
  rw [h1]
  have hbi : Finset.univ.filter (fun i : Fin n => i.val < k) =
      Finset.image (fun a : Fin k => (⟨a.val, lt_of_lt_of_le a.isLt hk⟩ : Fin n)) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨a, rfl⟩; exact a.isLt
  rw [hbi, Finset.card_image_of_injective]
  · simp
  · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)

private lemma list_take_filter_eq (l : List ℤ) (P : ℤ → Bool) (k : ℕ) :
    (l.take k).filter P = (l.filter P).take ((l.take k).filter P).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.filter_cons]
      cases hP : P a
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih k'
      · simp only [↓reduceIte, List.length_cons, List.take_succ_cons]
        congr 1
        exact ih k'

private lemma list_sum_eq_filter_sub_count (l : List ℤ) (hl : ∀ x ∈ l, x = 1 ∨ x = 0 ∨ x = -1) :
    l.sum = (l.filter (· ≠ -1)).sum - ((l.filter (· == -1)).length : ℤ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ht : ∀ x ∈ t, x = 1 ∨ x = 0 ∨ x = -1 := fun x hx => hl x (List.mem_cons_of_mem a hx)
    have ha := hl a (List.mem_cons_self ..)
    have iht := ih ht
    rcases ha with rfl | rfl | rfl <;> simp [iht] <;> omega

private lemma list_ofFn_take_sum {n : ℕ} (f : Fin n → ℤ) (k : ℕ) :
    ((List.ofFn f).take k).sum = ∑ i : Fin n, if i.val < k then f i else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.ofFn_succ, List.take_succ_cons, List.sum_cons, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.val_succ, Nat.succ_lt_succ_iff]
      rw [ih (fun i => f i.succ) k']

private lemma list_ofFn_take_filter_length {n : ℕ} (f : Fin n → ℤ) (P : ℤ → Bool) (k : ℕ) :
    (((List.ofFn f).take k).filter P).length =
      (Finset.univ.filter (fun i : Fin n => i.val < k ∧ P (f i) = true)).card := by
  induction n generalizing k with
  | zero => simp
  | succ n' ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.ofFn_succ, List.take_succ_cons, List.filter_cons]
      have hcard : (Finset.univ.filter (fun i : Fin (n' + 1) => i.val < k' + 1 ∧ P (f i) = true)).card =
          (if P (f 0) = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin n' => i.val < k' ∧ P (f i.succ) = true)).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
        simp only [Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.succ_lt_succ_iff]
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      rw [hcard, ← ih (fun i => f i.succ) k']
      cases hP : P (f 0) <;> simp [Nat.add_comm]

private lemma motzkinHeight_eq_nonDown_sum_sub {n : ℕ} (p : Fin n → motzkinSteps)
    (k : ℕ) (hk : k ≤ n) :
    motzkinHeight p k =
      ((motzkinNonDownList p).take (nonDownCount p k)).sum + (nonDownCount p k : ℤ) - (k : ℤ) := by
  have h1 : motzkinHeight p k = ((List.ofFn (fun i => (p i).val)).take k).sum :=
    (list_ofFn_take_sum (fun i => (p i).val) k).symm
  rw [h1]
  have hl : ∀ x ∈ (List.ofFn (fun i => (p i).val)).take k, x = 1 ∨ x = 0 ∨ x = -1 := by
    intro x hx
    have hx' := List.mem_of_mem_take hx
    rw [List.mem_ofFn] at hx'
    rcases hx' with ⟨i, rfl⟩
    exact mem_motzkinSteps_cases (p i).property
  rw [list_sum_eq_filter_sub_count _ hl]
  have hnd : (((List.ofFn (fun i => (p i).val)).take k).filter (· ≠ -1)).length =
      nonDownCount p k := by
    simpa [nonDownCount] using list_ofFn_take_filter_length (fun i => (p i).val) (fun x => decide (x ≠ -1)) k
  have hd : (((List.ofFn (fun i => (p i).val)).take k).filter (· == -1)).length =
      downCount p k := by
    simpa [downCount] using list_ofFn_take_filter_length (fun i => (p i).val) (fun x => x == -1) k
  have htk : ((List.ofFn (fun i => (p i).val)).take k).filter (· ≠ -1) =
      (motzkinNonDownList p).take (nonDownCount p k) := by
    unfold motzkinNonDownList
    rw [← hnd]
    exact list_take_filter_eq (List.ofFn (fun i => (p i).val)) (fun x => decide (x ≠ -1)) k
  rw [htk, hd]
  have hsum := downCount_add_nonDownCount p k hk
  omega

private lemma nonneg_list_take_sum_add_strictMono (L : List ℤ) (hL : ∀ x ∈ L, 0 ≤ x)
    {a b : ℕ} (ha : a ≤ L.length) (hb : b ≤ L.length) :
    (L.take a).sum + (a : ℤ) ≤ (L.take b).sum + (b : ℤ) ↔ a ≤ b := by
  have hmono : ∀ r s, r ≤ s → s ≤ L.length →
      (L.take r).sum + (r : ℤ) ≤ (L.take s).sum + (s : ℤ) := by
    intro r s hrs hs
    induction s with
    | zero =>
      have : r = 0 := Nat.le_zero.mp hrs
      subst this; exact le_refl _
    | succ s' ih =>
      by_cases hEq : r = s' + 1
      · subst hEq; exact le_refl _
      · have hr' : r ≤ s' := Nat.le_of_lt_succ (lt_of_le_of_ne hrs hEq)
        have ih' := ih hr' (Nat.le_of_succ_le hs)
        have hstep : (L.take (s' + 1)).sum = (L.take s').sum + L[s'] := by
          rw [List.take_succ_eq_append_getElem (Nat.lt_of_succ_le hs), List.sum_append,
            List.sum_singleton]
        have hnn : 0 ≤ L[s'] := hL _ (List.getElem_mem _)
        omega
  constructor
  · intro hle
    by_contra hgt
    push_neg at hgt
    have hstep : (L.take (b + 1)).sum = (L.take b).sum + L[b] := by
      rw [List.take_succ_eq_append_getElem (lt_of_lt_of_le hgt ha), List.sum_append,
        List.sum_singleton]
    have hnn : 0 ≤ L[b] := hL _ (List.getElem_mem _)
    have h2 := hmono (b + 1) a hgt ha
    omega
  · intro hab
    exact hmono a b hab hb

private lemma nonDownCount_le_length {n : ℕ} (p : Fin n → motzkinSteps) (k : ℕ) :
    nonDownCount p k ≤ (motzkinNonDownList p).length := by
  have h1 : (motzkinNonDownList p).length = nonDownCount p n := by
    unfold motzkinNonDownList nonDownCount
    have h := list_ofFn_take_filter_length (fun i => (p i).val) (fun x => decide (x ≠ -1)) n
    have htk : (List.ofFn (fun i => (p i).val)).take n = List.ofFn (fun i => (p i).val) := by
      rw [List.take_of_length_le]; simp
    rw [htk] at h
    simpa using h
  rw [h1]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨i.isLt, hi.2⟩

private lemma nonDownCount_n_eq_length {n : ℕ} (p : Fin n → motzkinSteps) :
    nonDownCount p n = (motzkinNonDownList p).length := by
  unfold motzkinNonDownList nonDownCount
  have h := list_ofFn_take_filter_length (fun i => (p i).val) (fun x => decide (x ≠ -1)) n
  have htk : (List.ofFn (fun i => (p i).val)).take n = List.ofFn (fun i => (p i).val) := by
    rw [List.take_of_length_le]; simp
  rw [htk] at h
  simpa using h.symm

private lemma motzkinHeight_le_iff_downCount_ge {n : ℕ} (p q : Fin n → motzkinSteps)
    (heq : motzkinNonDownList p = motzkinNonDownList q) (k : ℕ) (hk : k ≤ n) :
    motzkinHeight p k ≤ motzkinHeight q k ↔ downCount q k ≤ downCount p k := by
  rw [motzkinHeight_eq_nonDown_sum_sub p k hk, motzkinHeight_eq_nonDown_sum_sub q k hk, ← heq]
  have hL : ∀ x ∈ motzkinNonDownList p, 0 ≤ x := by
    intro x hx
    unfold motzkinNonDownList at hx
    rw [List.mem_filter] at hx
    rw [List.mem_ofFn] at hx
    rcases hx with ⟨⟨i, rfl⟩, hne⟩
    have hne' : (p i).val ≠ -1 := by simpa using hne
    rcases mem_motzkinSteps_cases (p i).property with h1 | h0 | hm1
    · omega
    · omega
    · exact absurd hm1 hne'
  have ha := nonDownCount_le_length p k
  have hb : nonDownCount q k ≤ (motzkinNonDownList p).length := by
    rw [heq]; exact nonDownCount_le_length q k
  have hiff := nonneg_list_take_sum_add_strictMono (motzkinNonDownList p) hL ha hb
  have hsp := downCount_add_nonDownCount p k hk
  have hsq := downCount_add_nonDownCount q k hk
  omega

private lemma motzkinHeight_n_eq_of_same_class {n : ℕ} (p q : Fin n → motzkinSteps)
    (heq : motzkinNonDownList p = motzkinNonDownList q) :
    motzkinHeight p n = motzkinHeight q n := by
  rw [motzkinHeight_eq_nonDown_sum_sub p n (le_refl n),
      motzkinHeight_eq_nonDown_sum_sub q n (le_refl n),
      nonDownCount_n_eq_length p, nonDownCount_n_eq_length q, heq]

private def isQDownStep (s : ℤ × ℤ) : Bool :=
  (s.2 == -1 && s.1 == 0) || (s.2 != -1 && s.1 == -1)

private lemma step6_mem_motzkin (s : ℤ × ℤ) (hs : s ∈ stepSet6) : s.2 ∈ motzkinSteps := by
  revert s hs
  decide

private lemma step6_fst_eq (s : ℤ × ℤ) (hs : s ∈ stepSet6) :
    s.1 = (if s.2 = -1 then (1 : ℤ) else 0) - (if isQDownStep s = true then 1 else 0) := by
  revert s hs
  decide

private lemma pair_to_step6_mem (sp sq : ℤ) (hp : sp ∈ motzkinSteps) (hq : sq ∈ motzkinSteps) :
    ((if sp = -1 then (1 : ℤ) else 0) - (if sq = -1 then 1 else 0), sp) ∈ stepSet6 := by
  rcases mem_motzkinSteps_cases hp with rfl | rfl | rfl <;>
    rcases mem_motzkinSteps_cases hq with rfl | rfl | rfl <;> decide

private lemma isQDownStep_pair (sp sq : ℤ) (hp : sp ∈ motzkinSteps) (hq : sq ∈ motzkinSteps) :
    isQDownStep ((if sp = -1 then (1 : ℤ) else 0) - (if sq = -1 then 1 else 0), sp) =
      decide (sq = -1) := by
  rcases mem_motzkinSteps_cases hp with rfl | rfl | rfl <;>
    rcases mem_motzkinSteps_cases hq with rfl | rfl | rfl <;> decide

private lemma nonDownList_getElem_mem_motzkin {n : ℕ} (p : Fin n → motzkinSteps)
    (i : ℕ) (hi : i < (motzkinNonDownList p).length) :
    (motzkinNonDownList p)[i] ∈ motzkinSteps := by
  have hmem := List.getElem_mem hi
  unfold motzkinNonDownList at hmem ⊢
  rw [List.mem_filter, List.mem_ofFn] at hmem
  rcases hmem.1 with ⟨j, hj⟩
  rw [← hj]
  exact (p j).property

private lemma nonDownList_getElem_ne_neg_one {n : ℕ} (p : Fin n → motzkinSteps)
    (i : ℕ) (hi : i < (motzkinNonDownList p).length) :
    (motzkinNonDownList p)[i] ≠ -1 := by
  have hmem := List.getElem_mem hi
  unfold motzkinNonDownList at hmem ⊢
  rw [List.mem_filter] at hmem
  simpa using hmem.2

private lemma filter_ofFn_reconstruct {n : ℕ} (f : Fin n → Bool) (L : List ℤ)
    (hlen : (Finset.univ.filter (fun i : Fin n => f i = false)).card = L.length)
    (hL : ∀ x ∈ L, x ≠ -1) :
    let q : Fin n → ℤ := fun i =>
      if h : f i = true then -1
      else
        let idx := (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card
        L.getD idx 0
    (List.ofFn q).filter (· ≠ -1) = L := by
  intro q
  induction n generalizing L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty] at hlen
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hL0; simp
  | succ n' ih =>
    rw [List.ofFn_succ, List.filter_cons]
    cases hf0 : f 0 with
    | true =>
      have hq0 : q 0 = -1 := by simp [q, hf0]
      rw [hq0]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hlen' : (Finset.univ.filter (fun i : Fin n' => f i.succ = false)).card = L.length := by
        rw [← hlen]
        symm
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
        simp only [hf0, Bool.true_eq_false, ↓reduceIte, zero_add]
        rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      have hq_succ : (fun i : Fin n' => q i.succ) =
          (fun i : Fin n' => if f i.succ = true then -1
            else L.getD (Finset.univ.filter (fun j : Fin n' => j.val < i.val ∧ f j.succ = false)).card 0) := by
        funext i
        simp only [q]
        split_ifs with hi
        · rfl
        · congr 1
          rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
          simp only [hf0, Bool.true_eq_false, and_false, ↓reduceIte, zero_add,
            Fin.val_succ, Nat.succ_lt_succ_iff]
          rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      rw [hq_succ]
      exact ih (fun i => f i.succ) L hlen' hL
    | false =>
      cases L with
      | nil =>
        exfalso
        have hpos : 0 < (Finset.univ.filter (fun i : Fin (n' + 1) => f i = false)).card :=
          Finset.card_pos.mpr ⟨0, by simp [hf0]⟩
        simp only [List.length_nil] at hlen
        omega
      | cons a t =>
        have hq0 : q 0 = a := by
          simp [q, hf0]
        have ha : a ≠ -1 := hL a (List.mem_cons_self ..)
        rw [hq0]
        simp only [ne_eq, ha, not_false_eq_true, decide_true, ↓reduceIte]
        congr 1
        have hlen' : (Finset.univ.filter (fun i : Fin n' => f i.succ = false)).card = t.length := by
          have hcard : (Finset.univ.filter (fun i : Fin (n' + 1) => f i = false)).card =
              1 + (Finset.univ.filter (fun i : Fin n' => f i.succ = false)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
            simp only [hf0, ↓reduceIte]
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          simp only [List.length_cons] at hlen
          omega
        have hq_succ : (fun i : Fin n' => q i.succ) =
            (fun i : Fin n' => if f i.succ = true then -1
              else t.getD (Finset.univ.filter (fun j : Fin n' => j.val < i.val ∧ f j.succ = false)).card 0) := by
          funext i
          simp only [q]
          split_ifs with hi
          · rfl
          · have hidx : (Finset.univ.filter (fun j : Fin (n' + 1) => j.val < i.succ.val ∧ f j = false)).card =
                (Finset.univ.filter (fun j : Fin n' => j.val < i.val ∧ f j.succ = false)).card + 1 := by
              rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
              simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, hf0, and_self, ↓reduceIte,
                Nat.succ_lt_succ_iff]
              rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, add_comm]
            rw [hidx]
            rfl
        rw [hq_succ]
        exact ih (fun i => f i.succ) t hlen' (fun x hx => hL x (List.mem_cons_of_mem a hx))

private lemma ofFn_eq_reconstruct {n : ℕ} (q : Fin n → ℤ) :
    ∀ i : Fin n, q i =
      if q i = -1 then -1
      else ((List.ofFn q).filter (· ≠ -1)).getD
        (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ q j ≠ -1)).card 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n' ih =>
    intro i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, Nat.not_lt_zero, false_and, Finset.filter_false,
        Finset.card_empty, List.ofFn_succ, List.filter_cons]
      by_cases h0 : q 0 = -1
      · simp [h0]
      · simp [h0]
    · intro i'
      by_cases hi : q i'.succ = -1
      · simp [hi]
      · simp only [hi, ↓reduceIte, List.ofFn_succ, List.filter_cons]
        have hi' := ih (fun j => q j.succ) i'
        simp only [hi, ↓reduceIte] at hi'
        by_cases h0 : q 0 = -1
        · simp only [h0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hcard : (Finset.univ.filter (fun j : Fin (n' + 1) => j.val < i'.succ.val ∧ q j ≠ -1)).card =
              (Finset.univ.filter (fun j : Fin n' => j.val < i'.val ∧ q j.succ ≠ -1)).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
            simp only [h0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_add,
              Fin.val_succ, Nat.succ_lt_succ_iff]
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
          rw [hcard]
          exact hi'
        · simp only [h0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          have hcard : (Finset.univ.filter (fun j : Fin (n' + 1) => j.val < i'.succ.val ∧ q j ≠ -1)).card =
              (Finset.univ.filter (fun j : Fin n' => j.val < i'.val ∧ q j.succ ≠ -1)).card + 1 := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_succ]
            simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, h0, ne_eq,
              not_false_eq_true, and_self, ↓reduceIte, Nat.succ_lt_succ_iff]
            rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, add_comm]
          rw [hcard]
          exact hi'

private def motzkinPairEquivWalk6 (n : ℕ) : MotzkinPair n ≃ Walk6 n where
  toFun := fun ⟨⟨p, q⟩, hp, hq, hclass, hbelow⟩ =>
    ⟨fun i => ⟨((if (p i).val = -1 then (1 : ℤ) else 0) - (if (q i).val = -1 then 1 else 0),
        (p i).val), pair_to_step6_mem _ _ (p i).property (q i).property⟩, by
      have hx : ∀ k, walkX (fun i => ((if (p i).val = -1 then (1 : ℤ) else 0) -
          (if (q i).val = -1 then 1 else 0), (p i).val)) k =
          (downCount p k : ℤ) - (downCount q k : ℤ) := by
        intro k
        unfold walkX downCount
        simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
        rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        by_cases hk : i.val < k <;> by_cases hpi : (p i).val = -1 <;> by_cases hqi : (q i).val = -1 <;>
          simp [hk, hpi, hqi]
      have hy : ∀ k, walkY (fun i => ((if (p i).val = -1 then (1 : ℤ) else 0) -
          (if (q i).val = -1 then 1 else 0), (p i).val)) k = motzkinHeight p k := by
        intro k; rfl
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rw [hx k, hy k]
        refine ⟨?_, hp.1 k hk⟩
        have hle := (motzkinHeight_le_iff_downCount_ge p q hclass k hk).mp (hbelow k hk)
        omega
      · rw [hx n]
        have h1 := downCount_add_nonDownCount p n (le_refl n)
        have h2 := downCount_add_nonDownCount q n (le_refl n)
        have h3 : nonDownCount p n = nonDownCount q n := by
          rw [nonDownCount_n_eq_length p, nonDownCount_n_eq_length q, hclass]
        omega
      · rw [hy n]; exact hp.2⟩
  invFun := fun ⟨w, hw⟩ =>
    let p : Fin n → motzkinSteps := fun i => ⟨(w i).val.2, step6_mem_motzkin _ (w i).property⟩
    let f : Fin n → Bool := fun i => isQDownStep (w i).val
    let L := motzkinNonDownList p
    have hx : ∀ k, walkX (fun i => (w i).val) k =
        (downCount p k : ℤ) - ((Finset.univ.filter (fun i : Fin n => i.val < k ∧ f i = true)).card : ℤ) := by
      intro k
      unfold walkX downCount
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hstep := step6_fst_eq (w i).val (w i).property
      by_cases hk : i.val < k <;> by_cases hp : (p i).val = -1 <;> by_cases hf : f i = true <;>
        simp [hk, hp, hf, p, f] at hstep ⊢ <;> omega
    have hcard_f : (Finset.univ.filter (fun i : Fin n => f i = false)).card = L.length := by
      have h0 := hw.2.1
      rw [hx n] at h0
      have hdn : downCount p n = (Finset.univ.filter (fun i : Fin n => i.val < n ∧ f i = true)).card := by
        omega
      have hft : (Finset.univ.filter (fun i : Fin n => i.val < n ∧ f i = true)).card =
          (Finset.univ.filter (fun i : Fin n => f i = true)).card := by
        congr 1; ext i; simp
      rw [hft] at hdn
      have hsumf : (Finset.univ.filter (fun i : Fin n => f i = true)).card +
          (Finset.univ.filter (fun i : Fin n => f i = false)).card = n := by
        rw [← Finset.card_union_of_disjoint]
        · have hu : Finset.univ.filter (fun i : Fin n => f i = true) ∪
              Finset.univ.filter (fun i : Fin n => f i = false) = Finset.univ := by
            ext i; simp
          rw [hu, Finset.card_univ, Fintype.card_fin]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          rw [h1] at h2
          simp at h2
      have hsp := downCount_add_nonDownCount p n (le_refl n)
      have hlen : L.length = nonDownCount p n := (nonDownCount_n_eq_length p).symm
      omega
    have hidx_lt : ∀ i : Fin n, f i = false →
        (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card < L.length := by
      intro i hi
      rw [← hcard_f]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj.2
      · intro heq
        have hmem : i ∈ Finset.univ.filter (fun j : Fin n => f j = false) := by simp [hi]
        rw [← heq] at hmem
        simp at hmem
    let q : Fin n → motzkinSteps := fun i =>
      if h : f i = true then ⟨-1, by decide⟩
      else
        let idx := (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card
        have hfi : f i = false := Bool.eq_false_iff.mpr h
        ⟨L[idx]'(hidx_lt i hfi), nonDownList_getElem_mem_motzkin p idx (hidx_lt i hfi)⟩
    have hq_val : ∀ i : Fin n, (q i).val =
        if f i = true then -1
        else L.getD (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card 0 := by
      intro i
      dsimp only [q]
      split_ifs with h
      · rfl
      · have hfi : f i = false := Bool.eq_false_iff.mpr h
        rw [List.getD_eq_getElem _ _ (hidx_lt i hfi)]
    have hclass : motzkinNonDownList p = motzkinNonDownList q := by
      symm
      unfold motzkinNonDownList
      have hfn : (fun i : Fin n => (q i).val) =
          (fun i : Fin n => if f i = true then -1
            else L.getD (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card 0) :=
        funext hq_val
      rw [hfn]
      exact filter_ofFn_reconstruct f L hcard_f (fun x hx => by
        unfold L motzkinNonDownList at hx
        rw [List.mem_filter] at hx
        simpa using hx.2)
    have hq_down_iff : ∀ i : Fin n, (q i).val = -1 ↔ f i = true := by
      intro i
      dsimp only [q]
      split_ifs with h
      · simp [h]
      · have hfi : f i = false := Bool.eq_false_iff.mpr h
        have hne : L[(Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ f j = false)).card]'(hidx_lt i hfi) ≠ -1 :=
          nonDownList_getElem_ne_neg_one p _ (hidx_lt i hfi)
        exact iff_of_false hne h
    have hdown_q : ∀ k, downCount q k =
        (Finset.univ.filter (fun i : Fin n => i.val < k ∧ f i = true)).card := by
      intro k
      unfold downCount
      congr 1; ext i; simp [hq_down_iff]
    have hp : IsMotzkinPath n p := ⟨fun k hk => (hw.1 k hk).2, hw.2.2⟩
    have hbelow : MotzkinBelowEq p q := by
      intro k hk
      rw [motzkinHeight_le_iff_downCount_ge p q hclass k hk, hdown_q k]
      have hxk := (hw.1 k hk).1
      rw [hx k] at hxk
      omega
    have hq : IsMotzkinPath n q := by
      refine ⟨fun k hk => le_trans (hp.1 k hk) (hbelow k hk), ?_⟩
      rw [← motzkinHeight_n_eq_of_same_class p q hclass]
      exact hp.2
    ⟨⟨p, q⟩, hp, hq, hclass, hbelow⟩
  left_inv := fun ⟨⟨p, q⟩, hp, hq, hclass, hbelow⟩ => by
    apply Subtype.ext
    apply Prod.ext
    · funext i; apply Subtype.ext; rfl
    · funext i
      apply Subtype.ext
      dsimp only
      have hf : ∀ j : Fin n, isQDownStep ((if (p j).val = -1 then (1 : ℤ) else 0) -
          (if (q j).val = -1 then 1 else 0), (p j).val) = decide ((q j).val = -1) := fun j =>
        isQDownStep_pair _ _ (p j).property (q j).property
      have hre := ofFn_eq_reconstruct (fun j => (q j).val) i
      by_cases hqi : (q i).val = -1
      · have hfi : isQDownStep ((if (p i).val = -1 then (1 : ℤ) else 0) -
            (if (q i).val = -1 then 1 else 0), (p i).val) = true := by
          rw [hf i]; simp [hqi]
        rw [dif_pos hfi]
        exact hqi.symm
      · have hfi : isQDownStep ((if (p i).val = -1 then (1 : ℤ) else 0) -
            (if (q i).val = -1 then 1 else 0), (p i).val) ≠ true := by
          rw [hf i]; simp [hqi]
        simp only [dif_neg hfi]
        rw [← List.getD_eq_getElem (motzkinNonDownList p) 0]
        rw [hclass]
        have hcnt : (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧
            isQDownStep ((if (p j).val = -1 then (1 : ℤ) else 0) -
              (if (q j).val = -1 then 1 else 0), (p j).val) = false)).card =
            (Finset.univ.filter (fun j : Fin n => j.val < i.val ∧ (q j).val ≠ -1)).card := by
          congr 1; ext j; simp [hf]
        rw [hcnt]
        simp only [hqi, ↓reduceIte] at hre
        exact hre.symm
  right_inv := fun ⟨w, hw⟩ => by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    dsimp only
    apply Prod.ext
    · dsimp only
      have hstep := step6_fst_eq (w i).val (w i).property
      rw [hstep]
      congr 1
      by_cases hfd : isQDownStep (w i).val = true
      · simp [hfd]
      · simp only [Bool.eq_false_iff.mpr hfd, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        rw [if_neg (nonDownList_getElem_ne_neg_one _ _ _)]
    · rfl

/-!
## Part C1: 312-avoiding permutations biject to Dyck push-count tuples
-/

private def DyckCounts (m : ℕ) :=
  {c : Fin m → ℕ //
    (∑ i : Fin m, c i) = m ∧
    ∀ k : ℕ, k ≤ m → k ≤ ∑ i : Fin m, if i.val < k then c i else 0}

private def prefMax {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)).sup (fun j => (π j).val)

private lemma prefMax_ge_self {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    (π i).val ≤ prefMax π i := by
  exact Finset.le_sup (f := fun j => (π j).val) (by simp)

private lemma prefMax_ge_of_le {m : ℕ} (π : Equiv.Perm (Fin m)) {j i : Fin m} (hji : j ≤ i) :
    (π j).val ≤ prefMax π i := by
  exact Finset.le_sup (f := fun k => (π k).val) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji⟩)

private lemma prefMax_mono {m : ℕ} (π : Equiv.Perm (Fin m)) {i j : Fin m} (hij : i ≤ j) :
    prefMax π i ≤ prefMax π j := by
  apply Finset.sup_mono
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact le_trans hk (Fin.le_def.mp hij)

private lemma exists_eq_prefMax {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    ∃ j : Fin m, j ≤ i ∧ (π j).val = prefMax π i := by
  have hne : (Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)).Nonempty :=
    ⟨i, by simp⟩
  rcases Finset.exists_mem_eq_sup _ hne (fun j => (π j).val) with ⟨j, hj, hsup⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj, hsup.symm⟩

private lemma prefMax_lt_m {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    prefMax π i < m := by
  rcases exists_eq_prefMax π i with ⟨j, _, hj⟩
  rw [← hj]
  exact (π j).isLt

private lemma prefMax_ge_val {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    i.val ≤ prefMax π i := by
  have hsub : Finset.image (fun j : Fin m => (π j).val)
      (Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)) ⊆
      Finset.range (prefMax π i + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (prefMax_ge_of_le π hj)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range, Finset.card_image_of_injective] at hcard
  · have hc : (Finset.univ.filter (fun j : Fin m => j.val ≤ i.val)).card = i.val + 1 := by
      have hbi : Finset.univ.filter (fun j : Fin m => j.val ≤ i.val) =
          Finset.image (fun a : Fin (i.val + 1) =>
            (⟨a.val, lt_of_lt_of_le a.isLt i.isLt⟩ : Fin m)) Finset.univ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx; exact ⟨⟨x.val, Nat.lt_succ_of_le hx⟩, rfl⟩
        · rintro ⟨a, rfl⟩; exact Nat.lt_succ_iff.mp a.isLt
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    omega
  · intro a b hab
    exact π.injective (Fin.ext hab)

private lemma prefMax_last {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) :
    prefMax π ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = m - 1 := by
  have h1 := prefMax_ge_val π ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have h2 := prefMax_lt_m π ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  dsimp only at h1
  omega

private def permToC {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  if _h : i.val = 0 then prefMax π i + 1
  else prefMax π i - prefMax π ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩

private lemma sum_permToC {m : ℕ} (π : Equiv.Perm (Fin m)) (k : ℕ) (hk : k ≤ m) :
    (∑ i : Fin m, if i.val < k then permToC π i else 0) =
      if h : k = 0 then 0 else prefMax π ⟨k - 1, by omega⟩ + 1 := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hsplit : (∑ i : Fin m, if i.val < k' + 1 then permToC π i else 0) =
        (∑ i : Fin m, if i.val < k' then permToC π i else 0) +
          permToC π ⟨k', hk⟩ := by
      have h1 : (∑ i : Fin m, if i.val < k' + 1 then permToC π i else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k' + 1), permToC π i := by
        rw [Finset.sum_filter]
      have h2 : (∑ i : Fin m, if i.val < k' then permToC π i else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k'), permToC π i := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      have hins : Finset.univ.filter (fun i : Fin m => i.val < k' + 1) =
          insert (⟨k', hk⟩ : Fin m) (Finset.univ.filter (fun i : Fin m => i.val < k')) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hins, Finset.sum_insert, add_comm]
      simp
    rw [hsplit, ih (Nat.le_of_succ_le hk)]
    cases k' with
    | zero =>
      simp [permToC]
    | succ k'' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      unfold permToC
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      have hmono : prefMax π ⟨k'', by omega⟩ ≤ prefMax π ⟨k'' + 1, hk⟩ :=
        prefMax_mono π (by simp [Fin.le_def])
      omega

private lemma permToC_is_dyck {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (∑ i : Fin m, permToC π i) = m ∧
    ∀ k : ℕ, k ≤ m → k ≤ ∑ i : Fin m, if i.val < k then permToC π i else 0 := by
  refine ⟨?_, ?_⟩
  · have h := sum_permToC π m (le_refl m)
    have hall : (∑ i : Fin m, if i.val < m then permToC π i else 0) = ∑ i : Fin m, permToC π i := by
      refine Finset.sum_congr rfl ?_
      intro i _; simp [i.isLt]
    rw [hall] at h
    rw [h]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      have hl := prefMax_last (Nat.succ_pos m') π
      rw [hl]
      omega
  · intro k hk
    rw [sum_permToC π k hk]
    split_ifs with h0
    · omega
    · have hg := prefMax_ge_val π ⟨k - 1, by omega⟩
      dsimp only at hg
      omega

private lemma avoids312_perm_unique {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m))
    (h1 : Avoids312 π₁) (h2 : Avoids312 π₂)
    (hM : ∀ i : Fin m, prefMax π₁ i = prefMax π₂ i) : π₁ = π₂ := by
  ext i
  suffices hval : ∀ k : ℕ, ∀ hk : k < m, (π₁ ⟨k, hk⟩).val = (π₂ ⟨k, hk⟩).val from
    hval i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    let i : Fin m := ⟨k, hk⟩
    have hprev : ∀ j : Fin m, j.val < k → π₁ j = π₂ j := fun j hj =>
      Fin.ext (ih j.val hj j.isLt)
    -- Both π₁ i and π₂ i are the maximum unused element <= prefMax i
    have hchar : ∀ (π : Equiv.Perm (Fin m)), Avoids312 π →
        ∀ x : Fin m, x.val ≤ prefMax π i → (∀ j : Fin m, j.val < k → π j ≠ x) → x ≤ π i := by
      intro π hAv x hxle hunused
      by_contra hlt
      push Not at hlt
      let r := π.symm x
      have hr : π r = x := π.apply_symm_apply x
      have hri : i < r := by
        by_contra hle
        push Not at hle
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact hunused r hlt' hr
        · rw [heq'] at hr
          exact ne_of_lt hlt hr
      rcases exists_eq_prefMax π i with ⟨a, hai, ha⟩
      rcases lt_or_eq_of_le hai with halt | haeq
      · have hax : x < π a := by
          rcases lt_or_eq_of_le hxle with hlt' | heq'
          · exact Fin.lt_def.mpr (lt_of_lt_of_eq hlt' ha.symm)
          · exfalso
            have hpa : π a = x := Fin.ext (ha.trans heq'.symm)
            exact hunused a halt hpa
        exact hAv a i r halt hri ⟨hr.symm ▸ hlt, hr.symm ▸ hax⟩
      · subst haeq
        have : x.val ≤ (π i).val := ha ▸ hxle
        exact not_le_of_gt hlt this
    have hun1 : ∀ j : Fin m, j.val < k → π₁ j ≠ π₂ i := by
      intro j hj heq
      rw [hprev j hj] at heq
      exact ne_of_lt hj (congrArg Fin.val (π₂.injective heq))
    have hun2 : ∀ j : Fin m, j.val < k → π₂ j ≠ π₁ i := by
      intro j hj heq
      rw [← hprev j hj] at heq
      exact ne_of_lt hj (congrArg Fin.val (π₁.injective heq))
    have hle1 : π₂ i ≤ π₁ i := hchar π₁ h1 (π₂ i) (hM i ▸ prefMax_ge_self π₂ i) hun1
    have hle2 : π₁ i ≤ π₂ i := hchar π₂ h2 (π₁ i) (hM i ▸ prefMax_ge_self π₁ i) hun2
    exact le_antisymm hle2 hle1

private def cToPrefixList {m : ℕ} (c : Fin m → ℕ) : (k : ℕ) → k ≤ m → List (Fin m)
  | 0, _ => []
  | k + 1, hk =>
    let prev := cToPrefixList c k (Nat.le_of_succ_le hk)
    let bound := ∑ i : Fin m, if i.val < k + 1 then c i else 0
    let avail := Finset.univ.filter (fun x : Fin m => x.val < bound ∧ x ∉ prev)
    if h : avail.Nonempty then prev ++ [avail.max' h] else prev

private lemma cToPrefixList_length {m : ℕ} (c : DyckCounts m) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (cToPrefixList c.val k hk).length = k ∧
      (cToPrefixList c.val k hk).Nodup ∧
      ∀ x ∈ cToPrefixList c.val k hk, x.val < ∑ i : Fin m, if i.val < k then c.val i else 0 := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp [cToPrefixList]
  | succ k' ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hlen, hnodup, hbd⟩
    let prev := cToPrefixList c.val k' (Nat.le_of_succ_le hk)
    let bound := ∑ i : Fin m, if i.val < k' + 1 then c.val i else 0
    let avail := Finset.univ.filter (fun x : Fin m => x.val < bound ∧ x ∉ prev)
    have hbound_ge : k' + 1 ≤ bound := c.property.2 (k' + 1) hk
    have hbound_le : bound ≤ m := by
      calc bound ≤ ∑ i : Fin m, c.val i := by
            apply Finset.sum_le_sum
            intro i _
            split_ifs <;> omega
        _ = m := c.property.1
    have hne : avail.Nonempty := by
      have hlt_card : (Finset.univ.filter (fun x : Fin m => x.val < bound)).card = bound := by
        have hbi : Finset.univ.filter (fun x : Fin m => x.val < bound) =
            Finset.image (fun a : Fin bound =>
              (⟨a.val, lt_of_lt_of_le a.isLt hbound_le⟩ : Fin m)) Finset.univ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
          · rintro ⟨a, rfl⟩; exact a.isLt
        rw [hbi, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      have hprev_card : prev.toFinset.card ≤ k' := by
        calc prev.toFinset.card ≤ prev.length := List.toFinset_card_le prev
          _ = k' := hlen
      have hdiff : ((Finset.univ.filter (fun x : Fin m => x.val < bound)) \ prev.toFinset).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ.filter (fun x : Fin m => x.val < bound) ⊆ prev.toFinset :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hc := Finset.card_le_card hsub
        omega
      rcases hdiff with ⟨x, hx⟩
      rw [Finset.mem_sdiff, Finset.mem_filter, List.mem_toFinset] at hx
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx.1.2, hx.2⟩⟩
    have hdef : cToPrefixList c.val (k' + 1) hk = prev ++ [avail.max' hne] := by
      show (if h : avail.Nonempty then prev ++ [avail.max' h] else prev) = prev ++ [avail.max' hne]
      exact dif_pos hne
    have hmax_mem : avail.max' hne ∈ avail := Finset.max'_mem avail hne
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hmax_mem
    rw [hdef]
    refine ⟨by rw [List.length_append, List.length_singleton]; exact congrArg (· + 1) hlen, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.mem_singleton] at hy
      subst hy
      intro heq
      exact hmax_mem.2 (heq ▸ hx)
    · intro x hx
      rw [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · have hxlt := hbd x hx
        have hle : (∑ i : Fin m, if i.val < k' then c.val i else 0) ≤ bound := by
          apply Finset.sum_le_sum
          intro i _
          split_ifs <;> omega
        exact lt_of_lt_of_le hxlt hle
      · exact hmax_mem.1

private lemma cToPrefixList_getElem_lt {m : ℕ} (c : DyckCounts m) (k₁ k₂ : ℕ)
    (hk₁ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m) (j : ℕ) (hj : j < k₁) :
    (cToPrefixList c.val k₁ (le_trans hk₁ hk₂))[j]'(by rw [(cToPrefixList_length c k₁ _).1]; exact hj) =
    (cToPrefixList c.val k₂ hk₂)[j]'(by rw [(cToPrefixList_length c k₂ _).1]; exact lt_of_lt_of_le hj hk₁) := by
  induction k₂ with
  | zero => omega
  | succ k₂' ih =>
    by_cases hEq : k₁ = k₂' + 1
    · subst hEq; rfl
    · have hk₁' : k₁ ≤ k₂' := Nat.le_of_lt_succ (lt_of_le_of_ne hk₁ hEq)
      have hlen2 : (cToPrefixList c.val k₂' (Nat.le_of_succ_le hk₂)).length = k₂' :=
        (cToPrefixList_length c k₂' _).1
      have hstep : ∃ a, cToPrefixList c.val (k₂' + 1) hk₂ =
          cToPrefixList c.val k₂' (Nat.le_of_succ_le hk₂) ++ [a] := by
        have hlen3 := (cToPrefixList_length c (k₂' + 1) hk₂).1
        let prev := cToPrefixList c.val k₂' (Nat.le_of_succ_le hk₂)
        let bound := ∑ i : Fin m, if i.val < k₂' + 1 then c.val i else 0
        let avail := Finset.univ.filter (fun x : Fin m => x.val < bound ∧ x ∉ prev)
        have hdef : cToPrefixList c.val (k₂' + 1) hk₂ =
            if h : avail.Nonempty then prev ++ [avail.max' h] else prev := rfl
        by_cases hne : avail.Nonempty
        · exact ⟨avail.max' hne, by rw [hdef, dif_pos hne]⟩
        · exfalso
          rw [hdef, dif_neg hne] at hlen3
          have hlp : prev.length = k₂' := hlen2
          omega
      rcases hstep with ⟨a, ha⟩
      rw [ih hk₁' (Nat.le_of_succ_le hk₂)]
      have hj_prev : j < (cToPrefixList c.val k₂' (Nat.le_of_succ_le hk₂)).length := by
        rw [hlen2]; exact lt_of_lt_of_le hj hk₁'
      simp only [ha]
      exact (List.getElem_append_left hj_prev).symm

private lemma cToPerm_exists {m : ℕ} (c : DyckCounts m) :
    ∃ π : Equiv.Perm (Fin m), Avoids312 π ∧ permToC π = c.val := by
  let L := cToPrefixList c.val m (le_refl m)
  have hL := cToPrefixList_length c m (le_refl m)
  let f : Fin m → Fin m := fun i => L[i.val]'(by rw [hL.1]; exact i.isLt)
  have hinj : Function.Injective f := by
    intro a b hab
    have hnd := hL.2.1
    rw [List.nodup_iff_injective_getElem] at hnd
    have := hnd (a₁ := ⟨a.val, by rw [hL.1]; exact a.isLt⟩)
                (a₂ := ⟨b.val, by rw [hL.1]; exact b.isLt⟩) hab
    exact Fin.ext (by simpa using congrArg Fin.val this)
  let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hπ_eq : ∀ i : Fin m, π i = L[i.val]'(by rw [hL.1]; exact i.isLt) := fun _ => rfl
  have hstep_prop : ∀ (k : ℕ) (hk : k < m),
      (π ⟨k, hk⟩).val < (∑ i : Fin m, if i.val < k + 1 then c.val i else 0) ∧
      ∀ x : Fin m, x.val < (∑ i : Fin m, if i.val < k + 1 then c.val i else 0) →
        (∀ j : Fin m, j.val < k → π j ≠ x) → x ≤ π ⟨k, hk⟩ := by
    intro k hk
    let prev := cToPrefixList c.val k (le_of_lt hk)
    let bound := ∑ i : Fin m, if i.val < k + 1 then c.val i else 0
    let avail := Finset.univ.filter (fun x : Fin m => x.val < bound ∧ x ∉ prev)
    have hlen_prev : prev.length = k := (cToPrefixList_length c k (le_of_lt hk)).1
    have hlen_succ : (cToPrefixList c.val (k + 1) hk).length = k + 1 :=
      (cToPrefixList_length c (k + 1) hk).1
    have hdef0 : cToPrefixList c.val (k + 1) hk =
        if h : avail.Nonempty then prev ++ [avail.max' h] else prev := rfl
    have hne : avail.Nonempty := by
      by_contra hem
      rw [hdef0, dif_neg hem, hlen_prev] at hlen_succ
      omega
    have hpk : π ⟨k, hk⟩ = avail.max' hne := by
      rw [hπ_eq]
      rw [← cToPrefixList_getElem_lt c (k + 1) m hk (le_refl m) k (Nat.lt_succ_self k)]
      have hdef : cToPrefixList c.val (k + 1) hk = prev ++ [avail.max' hne] := by
        rw [hdef0, dif_pos hne]
      simp only [hdef]
      rw [List.getElem_append_right (by omega)]
      simp [hlen_prev]
    have hmem := Finset.max'_mem avail hne
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    refine ⟨hpk.symm ▸ hmem.1, ?_⟩
    intro x hxb hun
    rw [hpk]
    apply Finset.le_max'
    simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hxb, ?_⟩
    intro hxprev
    rw [List.mem_iff_getElem] at hxprev
    rcases hxprev with ⟨j, hj, hjeq⟩
    have hjk : j < k := hlen_prev ▸ hj
    have hπj : π ⟨j, lt_trans hjk hk⟩ = x := by
      rw [hπ_eq, ← cToPrefixList_getElem_lt c k m (le_of_lt hk) (le_refl m) j hjk]
      exact hjeq
    exact hun ⟨j, lt_trans hjk hk⟩ hjk hπj
  have hAv : Avoids312 π := by
    intro a i r hai hir ⟨hri, hra⟩
    have hlt_a := (hstep_prop a.val a.isLt).1
    have hmono : (∑ t : Fin m, if t.val < a.val + 1 then c.val t else 0) ≤
        (∑ t : Fin m, if t.val < i.val + 1 then c.val t else 0) := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs <;> omega
    have hr_bd : (π r).val < ∑ t : Fin m, if t.val < i.val + 1 then c.val t else 0 :=
      lt_of_lt_of_le (lt_trans hra hlt_a) hmono
    have hr_un : ∀ j : Fin m, j.val < i.val → π j ≠ π r := by
      intro j hj heq
      have := π.injective heq
      have h1 : j.val < r.val := lt_trans hj hir
      omega
    have hle := (hstep_prop i.val i.isLt).2 (π r) hr_bd hr_un
    exact not_le_of_gt hri hle
  have hM : ∀ k : ℕ, ∀ hk : k < m,
      prefMax π ⟨k, hk⟩ + 1 = ∑ i : Fin m, if i.val < k + 1 then c.val i else 0 := by
    intro k hk
    let bound := ∑ i : Fin m, if i.val < k + 1 then c.val i else 0
    have hge : k + 1 ≤ bound := c.property.2 (k + 1) hk
    have hle_m : bound ≤ m := by
      calc bound ≤ ∑ i : Fin m, c.val i := by
            apply Finset.sum_le_sum; intro i _; split_ifs <;> omega
        _ = m := c.property.1
    have h1 : prefMax π ⟨k, hk⟩ < bound := by
      rcases exists_eq_prefMax π ⟨k, hk⟩ with ⟨j, hjk, hj⟩
      have hjk_val : j.val ≤ k := hjk
      rw [← hj]
      have hjb := (hstep_prop j.val j.isLt).1
      have hmono : (∑ t : Fin m, if t.val < j.val + 1 then c.val t else 0) ≤ bound := by
        apply Finset.sum_le_sum; intro t _; split_ifs <;> omega
      exact lt_of_lt_of_le hjb hmono
    have h2 : bound - 1 ≤ prefMax π ⟨k, hk⟩ := by
      let x : Fin m := ⟨bound - 1, by omega⟩
      by_contra hlt
      push Not at hlt
      have hun : ∀ j : Fin m, j.val < k → π j ≠ x := by
        intro j hj heq
        have hle := prefMax_ge_of_le π (j := j) (i := ⟨k, hk⟩) (le_of_lt hj)
        rw [heq] at hle
        dsimp only [x] at hle
        omega
      have hxle : x.val ≤ (π ⟨k, hk⟩).val := (hstep_prop k hk).2 x (by dsimp only [x]; omega) hun
      have hself := prefMax_ge_self π ⟨k, hk⟩
      dsimp only [x] at hxle
      omega
    omega
  have hc_eq : permToC π = c.val := by
    funext i
    unfold permToC
    split_ifs with h0
    · have h := hM 0 (by omega)
      have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0, h]
      have hs : (∑ t : Fin m, if t.val < 1 then c.val t else 0) = c.val ⟨0, by omega⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro b _ hb
          have hb0 : b.val ≠ 0 := fun hz => hb (Fin.ext hz)
          have : ¬ b.val < 1 := by omega
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hs
    · have h1 := hM i.val i.isLt
      have h2 := hM (i.val - 1) (by omega)
      have hdiff : (∑ t : Fin m, if t.val < i.val + 1 then c.val t else 0) =
          (∑ t : Fin m, if t.val < i.val then c.val t else 0) + c.val i := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        have hins : Finset.univ.filter (fun t : Fin m => t.val < i.val + 1) =
            insert i (Finset.univ.filter (fun t : Fin m => t.val < i.val)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hins, Finset.sum_insert, add_comm]
        simp
      have hi1 : i.val - 1 + 1 = i.val := by omega
      rw [hi1] at h2
      have hi_eta : (⟨i.val, i.isLt⟩ : Fin m) = i := Fin.eta i i.isLt
      rw [hi_eta] at h1
      omega
  exact ⟨π, hAv, hc_eq⟩

private noncomputable def perm312EquivDyck (m : ℕ) :
    {π : Equiv.Perm (Fin m) // Avoids312 π} ≃ DyckCounts m := by
  refine Equiv.ofBijective (fun π => ⟨permToC π.val, permToC_is_dyck π.val⟩) ⟨?_, ?_⟩
  · intro ⟨π₁, h1⟩ ⟨π₂, h2⟩ heq
    apply Subtype.ext
    have hc : permToC π₁ = permToC π₂ := congrArg Subtype.val heq
    apply avoids312_perm_unique π₁ π₂ h1 h2
    intro i
    have hs1 := sum_permToC π₁ (i.val + 1) i.isLt
    have hs2 := sum_permToC π₂ (i.val + 1) i.isLt
    rw [hc] at hs1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
      Fin.eta] at hs1 hs2
    omega
  · intro c
    rcases cToPerm_exists c with ⟨π, hAv, hc⟩
    exact ⟨⟨π, hAv⟩, Subtype.ext hc⟩

private lemma isDescent_iff_permToC_zero {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hAv : Avoids312 π)
    (i : Fin n) :
    IsDescent π i.castSucc ↔ permToC π i.succ = 0 := by
  have hpc : permToC π i.succ = prefMax π i.succ - prefMax π i.castSucc := by
    unfold permToC
    simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
    rfl
  have hmono : prefMax π i.castSucc ≤ prefMax π i.succ :=
    prefMax_mono π (by simp [Fin.le_def])
  have hsucc_max : prefMax π i.succ = max (prefMax π i.castSucc) (π i.succ).val := by
    unfold prefMax
    have hins : Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ i.succ.val) =
        insert i.succ (Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ i.castSucc.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
      omega
    rw [hins, Finset.sup_insert]
    exact max_comm _ _
  constructor
  · intro ⟨h, hlt⟩
    have hlt' : (π i.succ).val < (π i.castSucc).val := hlt
    have hle : (π i.succ).val ≤ prefMax π i.castSucc :=
      le_trans (le_of_lt hlt') (prefMax_ge_self π i.castSucc)
    rw [hpc, hsucc_max, max_eq_left hle]
    omega
  · intro h0
    have hMeq : prefMax π i.succ = prefMax π i.castSucc := by omega
    have hle_succ : (π i.succ).val ≤ prefMax π i.castSucc := hMeq ▸ prefMax_ge_self π i.succ
    refine ⟨by simp [i.isLt], ?_⟩
    by_contra hge
    push_neg at hge
    have hlt : π i.castSucc < π i.succ := lt_of_le_of_ne hge (fun heq => by
      have := π.injective heq
      simp [Fin.ext_iff] at this)
    rcases exists_eq_prefMax π i.castSucc with ⟨a, hai, ha⟩
    rcases lt_or_eq_of_le hai with halt | haeq
    · have hax : π i.succ < π a := by
        rcases lt_or_eq_of_le hle_succ with h1 | h2
        · exact Fin.lt_def.mpr (lt_of_lt_of_eq h1 ha.symm)
        · exfalso
          have := π.injective (Fin.ext (ha.trans h2.symm))
          have : a.val < i.succ.val := lt_trans halt (by simp)
          omega
      exact hAv a i.castSucc i.succ halt (by simp [Fin.lt_def]) ⟨hlt, hax⟩
    · subst haeq
      have : (π i.succ).val ≤ (π i.castSucc).val := ha ▸ hle_succ
      exact not_le_of_gt hlt this

private lemma lrm_iff_not_descent {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (hAv : Avoids312 π)
    (i : Fin n) :
    (∀ k : Fin (n + 1), k < i.succ → π k < π i.succ) ↔ ¬ IsDescent π i.castSucc := by
  constructor
  · intro hlrm ⟨h, hlt⟩
    exact not_lt_of_gt hlt (hlrm i.castSucc (by simp [Fin.lt_def]))
  · intro hnd k hk
    have hne0 : permToC π i.succ ≠ 0 := fun h => hnd ((isDescent_iff_permToC_zero π hAv i).mpr h)
    have hpc : permToC π i.succ = prefMax π i.succ - prefMax π i.castSucc := by
      unfold permToC
      simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      rfl
    have hsucc_max : prefMax π i.succ = max (prefMax π i.castSucc) (π i.succ).val := by
      unfold prefMax
      have hins : Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ i.succ.val) =
          insert i.succ (Finset.univ.filter (fun j : Fin (n + 1) => j.val ≤ i.castSucc.val)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
        omega
      rw [hins, Finset.sup_insert]
      exact max_comm _ _
    have hgt : prefMax π i.castSucc < (π i.succ).val := by omega
    have hk_le : k ≤ i.castSucc := by
      rw [Fin.le_def]; rw [Fin.lt_def] at hk; simp only [Fin.val_succ, Fin.val_castSucc] at hk ⊢; omega
    exact Fin.lt_def.mpr (lt_of_le_of_lt (prefMax_ge_of_le π hk_le) hgt)

/-!
## Part C2: For fixed π ∈ Av_{n+1}(312), VHCs of π biject to Motzkin paths M with U = Des(π)
-/

private lemma vhc_endpoint_is_lrm {m : ℕ} (π : Equiv.Perm (Fin m)) (hAv : Avoids312 π)
    (h : Fin m → Option (Fin m)) (hh : IsValidHookConfig π h)
    {i j : Fin m} (hij : h i = some j) :
    ∀ k : Fin m, k < j → π k < π j := by
  intro k hk
  rcases lt_trichotomy k i with hki | rfl | hik
  · by_contra hge
    push Not at hge
    have hgt : π j < π k := lt_of_le_of_ne hge (fun heq => ne_of_lt hk (π.injective heq).symm)
    exact hAv k i j hki (hh.2.1 i j hij).1 ⟨(hh.2.1 i j hij).2, hgt⟩
  · exact (hh.2.1 k j hij).2
  · exact hh.2.2.1 i j k hij hik hk

private lemma vhc_noncrossing {m : ℕ} (π : Equiv.Perm (Fin m))
    (h : Fin m → Option (Fin m)) (hh : IsValidHookConfig π h)
    {i₁ j₁ i₂ j₂ : Fin m} (h1 : h i₁ = some j₁) (h2 : h i₂ = some j₂) (hlt : i₁ < i₂) :
    j₁ ≠ j₂ ∧ ¬ (i₂ < j₁ ∧ j₁ < j₂) := by
  have hnc := hh.2.2.2 i₁ j₁ i₂ j₂ h1 h2 hlt
  refine ⟨hnc.1, ?_⟩
  rintro ⟨hi2j1, hj1j2⟩
  have hpi2 : π i₂ ≤ π j₁ := le_of_lt (hh.2.2.1 i₁ j₁ i₂ h1 hlt hi2j1)
  have hpj1 : π j₁ ≤ π j₂ := le_of_lt (hh.2.2.1 i₂ j₂ j₁ h2 hi2j1 hj1j2)
  exact hnc.2 ⟨hi2j1, hpi2, hpj1⟩

private lemma vhc_inj {m : ℕ} (π : Equiv.Perm (Fin m))
    (h : Fin m → Option (Fin m)) (hh : IsValidHookConfig π h)
    {i₁ i₂ j : Fin m} (h1 : h i₁ = some j) (h2 : h i₂ = some j) : i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd rfl (vhc_noncrossing π h hh h1 h2 hlt).1
  · rfl
  · exact absurd rfl (vhc_noncrossing π h hh h2 h1 hgt).1

private lemma motzkinHeight_succ {n : ℕ} (M : Fin n → motzkinSteps) (k : ℕ) (hk : k < n) :
    motzkinHeight M (k + 1) = motzkinHeight M k + (M ⟨k, hk⟩).val := by
  unfold motzkinHeight
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hins : Finset.univ.filter (fun i : Fin n => i.val < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun i : Fin n => i.val < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert, add_comm]
  simp

private lemma motzkinHeight_zero {n : ℕ} (M : Fin n → motzkinSteps) :
    motzkinHeight M 0 = 0 := by
  simp [motzkinHeight]

private lemma motzkin_ivt {n : ℕ} (M : Fin n → motzkinSteps)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) {y : ℤ}
    (ha : y < motzkinHeight M a) (hy : motzkinHeight M b ≤ y) :
    ∃ t : Fin n, a ≤ t.val ∧ t.val < b ∧ motzkinHeight M (t.val + 1) = y := by
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp hab
    subst this; omega
  | succ b' ih =>
    by_cases hEq : a = b' + 1
    · subst hEq; omega
    · have hab' : a ≤ b' := Nat.le_of_lt_succ (lt_of_le_of_ne hab hEq)
      by_cases hle : motzkinHeight M b' ≤ y
      · rcases ih hab' (Nat.le_of_succ_le hb) hle with ⟨t, ht1, ht2, ht3⟩
        exact ⟨t, ht1, Nat.lt_succ_of_lt ht2, ht3⟩
      · push_neg at hle
        have hstep := motzkinHeight_succ M b' hb
        have hcases := mem_motzkinSteps_cases (M ⟨b', hb⟩).property
        have heq : motzkinHeight M (b' + 1) = y := by
          rcases hcases with h1 | h0 | hm1 <;> omega
        exact ⟨⟨b', hb⟩, hab', Nat.lt_succ_self b', heq⟩

private def matchEnd {n : ℕ} (M : Fin n → motzkinSteps) (hM : IsMotzkinPath n M)
    (i : Fin n) (hi : (M i).val = 1) : Fin n :=
  let S := Finset.univ.filter (fun j : Fin n => i < j ∧ motzkinHeight M (j.val + 1) = motzkinHeight M i.val)
  have hne : S.Nonempty := by
    have hstep := motzkinHeight_succ M i.val i.isLt
    have hgt : motzkinHeight M i.val < motzkinHeight M (i.val + 1) := by rw [hstep, hi]; omega
    have hle : motzkinHeight M n ≤ motzkinHeight M i.val := by rw [hM.2]; exact hM.1 i.val (le_of_lt i.isLt)
    rcases motzkin_ivt M i.isLt (le_refl n) hgt hle with ⟨t, ht1, _, ht3⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, ht3⟩⟩
  S.min' hne

private lemma matchEnd_spec {n : ℕ} (M : Fin n → motzkinSteps) (hM : IsMotzkinPath n M)
    (i : Fin n) (hi : (M i).val = 1) :
    let j := matchEnd M hM i hi
    i < j ∧ motzkinHeight M (j.val + 1) = motzkinHeight M i.val ∧
    (∀ t : Fin n, i < t → t < j → motzkinHeight M i.val < motzkinHeight M (t.val + 1)) ∧
    (M j).val = -1 := by
  intro j
  let S := Finset.univ.filter (fun j : Fin n => i < j ∧ motzkinHeight M (j.val + 1) = motzkinHeight M i.val)
  have hne : S.Nonempty := by
    have hstep := motzkinHeight_succ M i.val i.isLt
    have hgt : motzkinHeight M i.val < motzkinHeight M (i.val + 1) := by rw [hstep, hi]; omega
    have hle : motzkinHeight M n ≤ motzkinHeight M i.val := by rw [hM.2]; exact hM.1 i.val (le_of_lt i.isLt)
    rcases motzkin_ivt M i.isLt (le_refl n) hgt hle with ⟨t, ht1, _, ht3⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht1, ht3⟩⟩
  have hmem : j ∈ S := Finset.min'_mem S hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hgt_between : ∀ t : Fin n, i < t → t < j → motzkinHeight M i.val < motzkinHeight M (t.val + 1) := by
    intro t hit htj
    by_contra hle
    push Not at hle
    have hstep := motzkinHeight_succ M i.val i.isLt
    have hgt0 : motzkinHeight M i.val < motzkinHeight M (i.val + 1) := by rw [hstep, hi]; omega
    rcases motzkin_ivt M (Nat.le_succ_of_le (Nat.succ_le_of_lt hit)) (Nat.succ_le_of_lt t.isLt) hgt0 hle with ⟨u, hu1, hu2, hu3⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu1, hu3⟩
    have hmin := Finset.min'_le S u huS
    change j ≤ u at hmin
    have : u.val < j.val := lt_of_le_of_lt (Nat.le_of_lt_succ hu2) htj
    exact not_lt_of_ge hmin this
  have hMj : (M j).val = -1 := by
    have hprev : motzkinHeight M i.val < motzkinHeight M j.val := by
      by_cases hEq : j.val = i.val + 1
      · rw [hEq, motzkinHeight_succ M i.val i.isLt, hi]; omega
      · have hlt : i.val + 1 < j.val := lt_of_le_of_ne (Nat.succ_le_of_lt hmem.1) (Ne.symm hEq)
        have h := hgt_between ⟨j.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
        have hj1 : j.val - 1 + 1 = j.val := by omega
        dsimp only at h
        rw [hj1] at h
        exact h
    have hstep := motzkinHeight_succ M j.val j.isLt
    rw [Fin.eta] at hstep
    have hcases := mem_motzkinSteps_cases (M j).property
    rcases hcases with h1 | h0 | hm1 <;> omega
  exact ⟨hmem.1, hmem.2, hgt_between, hMj⟩

private lemma matchEnd_noncrossing {n : ℕ} (M : Fin n → motzkinSteps) (hM : IsMotzkinPath n M)
    {i₁ i₂ : Fin n} (h1 : (M i₁).val = 1) (h2 : (M i₂).val = 1) (hlt : i₁ < i₂) :
    let j₁ := matchEnd M hM i₁ h1
    let j₂ := matchEnd M hM i₂ h2
    j₁ ≠ j₂ ∧ (i₂ < j₁ → j₂ < j₁) := by
  intro j₁ j₂
  have hs1 := matchEnd_spec M hM i₁ h1
  have hs2 := matchEnd_spec M hM i₂ h2
  have hnest : i₂ < j₁ → j₂ < j₁ := by
    intro hi2j1
    have hgt_i2 : motzkinHeight M i₁.val < motzkinHeight M i₂.val := by
      by_cases hEq : i₂.val = i₁.val + 1
      · rw [hEq, motzkinHeight_succ M i₁.val i₁.isLt, h1]; omega
      · have h := hs1.2.2.1 ⟨i₂.val - 1, by omega⟩ (by rw [Fin.lt_def]; dsimp only; omega) (by rw [Fin.lt_def]; dsimp only; omega)
        have hi2 : i₂.val - 1 + 1 = i₂.val := by omega
        dsimp only at h
        rw [hi2] at h; exact h
    have hstep2 := motzkinHeight_succ M i₂.val i₂.isLt
    have hgt2 : motzkinHeight M i₂.val < motzkinHeight M (i₂.val + 1) := by rw [hstep2, h2]; omega
    have hle1 : motzkinHeight M (j₁.val + 1) ≤ motzkinHeight M i₂.val := by rw [hs1.2.1]; omega
    rcases motzkin_ivt M (Nat.le_succ_of_le (Nat.succ_le_of_lt hi2j1)) (Nat.succ_le_of_lt j₁.isLt) hgt2 hle1 with
      ⟨t, ht1, ht2, ht3⟩
    have ht_lt : t < j₁ := by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht2) with hlt' | heq'
      · exact hlt'
      · exfalso
        have hteq : t = j₁ := Fin.ext heq'
        rw [hteq, hs1.2.1] at ht3
        omega
    have hmin : j₂ ≤ t := by
      apply Finset.min'_le
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ht1, ht3⟩
    exact lt_of_le_of_lt hmin ht_lt
  refine ⟨?_, hnest⟩
  intro heq
  rcases lt_trichotomy i₂ j₁ with hlt' | heq' | hgt'
  · exact ne_of_lt (hnest hlt') heq.symm
  · rw [heq'] at h2
    have hm1 := hs1.2.2.2
    omega
  · have hlt2 : i₂ < j₂ := hs2.1
    rw [← heq] at hlt2
    exact not_lt_of_gt hgt' hlt2

private def MotzkinWithDes {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :=
  {M : Fin n → motzkinSteps // IsMotzkinPath n M ∧ ∀ i : Fin n, (M i).val = 1 ↔ IsDescent π i.castSucc}

private noncomputable def vhcEquivMotzkinWithDes {n : ℕ} (π : Equiv.Perm (Fin (n + 1)))
    (hAv : Avoids312 π) :
    {h : Fin (n + 1) → Option (Fin (n + 1)) // IsValidHookConfig π h} ≃ MotzkinWithDes π := by
  classical
  refine
    { toFun := fun ⟨h, hh⟩ =>
        let M : Fin n → motzkinSteps := fun i =>
          if IsDescent π i.castSucc then ⟨1, by decide⟩
          else if ∃ a : Fin (n + 1), h a = some i.succ then ⟨-1, by decide⟩
          else ⟨0, by decide⟩
        have hM_one : ∀ i : Fin n, (M i).val = 1 ↔ IsDescent π i.castSucc := by
          intro i; dsimp only [M]; split_ifs with h1 h2 <;> simp [h1]
        have hM_neg : ∀ i : Fin n, (M i).val = -1 ↔ ∃ a : Fin (n + 1), h a = some i.succ := by
          intro i; dsimp only [M]
          split_ifs with h1 h2
          · simp only [Int.reduceNeg, false_iff, not_exists]
            intro a ha
            have hlrm := vhc_endpoint_is_lrm π hAv h hh ha
            exact (lrm_iff_not_descent π hAv i).mp hlrm h1
          · simp [h2]
          · simp [h2]
        have hM_path : IsMotzkinPath n M := by
          have hht : ∀ k, motzkinHeight M k =
              ((Finset.univ.filter (fun i : Fin n => i.val < k ∧ (M i).val = 1)).card : ℤ) -
              ((Finset.univ.filter (fun i : Fin n => i.val < k ∧ (M i).val = -1)).card : ℤ) := by
            intro k
            unfold motzkinHeight
            simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro i _
            by_cases hk : i.val < k
            · rcases mem_motzkinSteps_cases (M i).property with hm | hm | hm <;> simp [hk, hm]
            · simp [hk]
          refine ⟨?_, ?_⟩
          · intro k hk
            rw [hht k]
            suffices hle : (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (M i).val = -1)).card ≤
                (Finset.univ.filter (fun i : Fin n => i.val < k ∧ (M i).val = 1)).card by omega
            refine Finset.card_le_card_of_injOn
              (fun i => if hex : ∃ a : Fin (n + 1), h a = some i.succ then
                  let a := Classical.choose hex
                  have ha_lt : a.val < n := by
                    have hlt := (hh.2.1 a i.succ (Classical.choose_spec hex)).1
                    simp only [Fin.lt_def, Fin.val_succ] at hlt
                    omega
                  ⟨a.val, ha_lt⟩
                else i) ?_ ?_
            · intro i hi
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hex : ∃ a : Fin (n + 1), h a = some i.succ := (hM_neg i).mp hi.2
              simp only [dif_pos hex]
              let a := Classical.choose hex
              have ha : h a = some i.succ := Classical.choose_spec hex
              have halt : a < i.succ := (hh.2.1 a i.succ ha).1
              have hdes : IsDescent π a := (hh.1 a).mp (by simp [ha])
              have hlt_k : a.val < k := by
                simp only [Fin.lt_def, Fin.val_succ] at halt
                have hne_ai : a ≠ i.castSucc := by
                  intro heq
                  rw [heq] at ha
                  exact (lrm_iff_not_descent π hAv i).mp (vhc_endpoint_is_lrm π hAv h hh ha) (heq ▸ hdes)
                have : a.val ≠ i.val := fun e => hne_ai (Fin.ext e)
                omega
              refine ⟨hlt_k, (hM_one _).mpr hdes⟩
            · intro i₁ hi₁ i₂ hi₂ heq
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
              have hex₁ : ∃ a : Fin (n + 1), h a = some i₁.succ := (hM_neg i₁).mp hi₁.2
              have hex₂ : ∃ a : Fin (n + 1), h a = some i₂.succ := (hM_neg i₂).mp hi₂.2
              simp only [dif_pos hex₁, dif_pos hex₂] at heq
              have ha_eq : Classical.choose hex₁ = Classical.choose hex₂ :=
                Fin.ext (by simpa using congrArg Fin.val heq)
              have h1 := Classical.choose_spec hex₁
              have h2 := Classical.choose_spec hex₂
              rw [ha_eq] at h1
              rw [h1] at h2
              exact Fin.succ_injective _ (Option.some.inj h2)
          · rw [hht n]
            have hge : (Finset.univ.filter (fun i : Fin n => i.val < n ∧ (M i).val = -1)).card ≤
                (Finset.univ.filter (fun i : Fin n => i.val < n ∧ (M i).val = 1)).card := by
              refine Finset.card_le_card_of_injOn
                (fun i => if hex : ∃ a : Fin (n + 1), h a = some i.succ then
                    let a := Classical.choose hex
                    have ha_lt : a.val < n := by
                      have hlt := (hh.2.1 a i.succ (Classical.choose_spec hex)).1
                      simp only [Fin.lt_def, Fin.val_succ] at hlt
                      omega
                    ⟨a.val, ha_lt⟩
                  else i) ?_ ?_
              · intro i hi
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hex : ∃ a : Fin (n + 1), h a = some i.succ := (hM_neg i).mp hi.2
                simp only [dif_pos hex]
                have ha := Classical.choose_spec hex
                have halt := (hh.2.1 _ _ ha).1
                simp only [Fin.lt_def, Fin.val_succ] at halt
                exact ⟨by omega, (hM_one _).mpr ((hh.1 _).mp (by simp [ha]))⟩
              · intro i₁ hi₁ i₂ hi₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
                have hex₁ := (hM_neg i₁).mp hi₁.2
                have hex₂ := (hM_neg i₂).mp hi₂.2
                simp only [dif_pos hex₁, dif_pos hex₂] at heq
                have ha_eq : Classical.choose hex₁ = Classical.choose hex₂ :=
                  Fin.ext (by simpa using congrArg Fin.val heq)
                have h1 := Classical.choose_spec hex₁
                have h2 := Classical.choose_spec hex₂
                rw [ha_eq] at h1; rw [h1] at h2
                exact Fin.succ_injective _ (Option.some.inj h2)
            have hle : (Finset.univ.filter (fun i : Fin n => i.val < n ∧ (M i).val = 1)).card ≤
                (Finset.univ.filter (fun i : Fin n => i.val < n ∧ (M i).val = -1)).card := by
              refine Finset.card_le_card_of_injOn
                (fun i => match h i.castSucc with
                  | none => i
                  | some j => ⟨j.val - 1, by have := j.isLt; have := i.isLt; omega⟩) ?_ ?_
              · intro i hi
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hdes := (hM_one i).mp hi.2
                have hsome : (h i.castSucc).isSome := (hh.1 i.castSucc).mpr hdes
                rcases Option.isSome_iff_exists.mp hsome with ⟨j, hj⟩
                simp only [hj]
                have hlt := (hh.2.1 i.castSucc j hj).1
                have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hlt
                have hjsucc : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin n).succ = j := by
                  ext; simp; omega
                refine ⟨by omega, (hM_neg _).mpr ⟨i.castSucc, hjsucc.symm ▸ hj⟩⟩
              · intro i₁ hi₁ i₂ hi₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
                rcases Option.isSome_iff_exists.mp ((hh.1 i₁.castSucc).mpr ((hM_one i₁).mp hi₁.2)) with ⟨j₁, hj₁⟩
                rcases Option.isSome_iff_exists.mp ((hh.1 i₂.castSucc).mpr ((hM_one i₂).mp hi₂.2)) with ⟨j₂, hj₂⟩
                simp only [hj₁, hj₂] at heq
                have hlt1 := (hh.2.1 i₁.castSucc j₁ hj₁).1
                have hlt2 := (hh.2.1 i₂.castSucc j₂ hj₂).1
                have hj_eq : j₁ = j₂ := Fin.ext (by
                  have := congrArg Fin.val heq
                  dsimp only at this
                  omega)
                rw [hj_eq] at hj₁
                exact Fin.castSucc_injective _ (vhc_inj π h hh hj₁ hj₂)
            omega
        ⟨M, hM_path, hM_one⟩
      invFun := fun ⟨M, hM, hM_one⟩ =>
        let h : Fin (n + 1) → Option (Fin (n + 1)) := fun a =>
          if ha : a.val < n then
            let i : Fin n := ⟨a.val, ha⟩
            if hi : (M i).val = 1 then some (matchEnd M hM i hi).succ else none
          else none
        ⟨h, by
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro a
            dsimp only [h]
            split_ifs with ha hi
            · simp only [Option.isSome_some, true_iff]
              exact (hM_one ⟨a.val, ha⟩).mp hi
            · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
              intro hdes
              exact hi ((hM_one ⟨a.val, ha⟩).mpr hdes)
            · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
              rintro ⟨hlt, _⟩
              omega
          · intro a b hab
            dsimp only [h] at hab
            split_ifs at hab with ha hi
            have hb : b = (matchEnd M hM ⟨a.val, ha⟩ hi).succ := (Option.some.inj hab).symm
            subst hb
            have hs := matchEnd_spec M hM ⟨a.val, ha⟩ hi
            have halt : a < (matchEnd M hM ⟨a.val, ha⟩ hi).succ := by
              rw [Fin.lt_def]; simp only [Fin.val_succ]
              have hlt1 : a.val < (matchEnd M hM ⟨a.val, ha⟩ hi).val := hs.1
              omega
            have hnd : ¬ IsDescent π (matchEnd M hM ⟨a.val, ha⟩ hi).castSucc := by
              intro hdes
              have h1 := (hM_one _).mpr hdes
              have hm1 := hs.2.2.2
              omega
            have hlrm := (lrm_iff_not_descent π hAv _).mpr hnd
            exact ⟨halt, hlrm a halt⟩
          · intro a b k hab hak hkb
            dsimp only [h] at hab
            split_ifs at hab with ha hi
            have hb : b = (matchEnd M hM ⟨a.val, ha⟩ hi).succ := (Option.some.inj hab).symm
            subst hb
            have hs := matchEnd_spec M hM ⟨a.val, ha⟩ hi
            have hnd : ¬ IsDescent π (matchEnd M hM ⟨a.val, ha⟩ hi).castSucc := by
              intro hdes
              have h1 := (hM_one _).mpr hdes
              have hm1 := hs.2.2.2
              omega
            exact (lrm_iff_not_descent π hAv _).mpr hnd k hkb
          · intro a₁ b₁ a₂ b₂ h1 h2 hlt
            dsimp only [h] at h1 h2
            split_ifs at h1 with ha1 hi1
            split_ifs at h2 with ha2 hi2
            have hb1 : b₁ = (matchEnd M hM ⟨a₁.val, ha1⟩ hi1).succ := (Option.some.inj h1).symm
            have hb2 : b₂ = (matchEnd M hM ⟨a₂.val, ha2⟩ hi2).succ := (Option.some.inj h2).symm
            subst hb1 hb2
            have hnc := matchEnd_noncrossing M hM hi1 hi2 (by rw [Fin.lt_def]; exact hlt)
            refine ⟨fun heq => hnc.1 (Fin.succ_injective _ heq), ?_⟩
            rintro ⟨ha2b1, _, hpb⟩
            have ha2_le : (⟨a₂.val, ha2⟩ : Fin n) ≤ matchEnd M hM ⟨a₁.val, ha1⟩ hi1 := by
              rw [Fin.le_def]; rw [Fin.lt_def] at ha2b1; simp only [Fin.val_succ, Fin.val_mk] at ha2b1 ⊢; omega
            have ha2_lt : (⟨a₂.val, ha2⟩ : Fin n) < matchEnd M hM ⟨a₁.val, ha1⟩ hi1 := by
              rcases lt_or_eq_of_le ha2_le with hlt' | heq'
              · exact hlt'
              · exfalso
                have hs1 := matchEnd_spec M hM ⟨a₁.val, ha1⟩ hi1
                rw [← heq'] at hs1
                have hm1 := hs1.2.2.2
                omega
            have hnest := hnc.2 ha2_lt
            have hs1 := matchEnd_spec M hM ⟨a₁.val, ha1⟩ hi1
            have hnd1 : ¬ IsDescent π (matchEnd M hM ⟨a₁.val, ha1⟩ hi1).castSucc := by
              intro hdes; have := (hM_one _).mpr hdes; have := hs1.2.2.2; omega
            have hlrm1 := (lrm_iff_not_descent π hAv _).mpr hnd1
            have hlt_b : (matchEnd M hM ⟨a₂.val, ha2⟩ hi2).succ < (matchEnd M hM ⟨a₁.val, ha1⟩ hi1).succ :=
              Fin.succ_lt_succ_iff.mpr hnest
            exact not_lt_of_ge hpb (hlrm1 _ hlt_b)⟩
      left_inv := fun ⟨h, hh⟩ => by
        apply Subtype.ext
        funext a
        dsimp only
        let M : Fin n → motzkinSteps := fun i =>
          if IsDescent π i.castSucc then ⟨1, by decide⟩
          else if ∃ x : Fin (n + 1), h x = some i.succ then ⟨-1, by decide⟩
          else ⟨0, by decide⟩
        have hM_one : ∀ i : Fin n, (M i).val = 1 ↔ IsDescent π i.castSucc := by
          intro i; dsimp only [M]; split_ifs with h1 h2 <;> simp [h1]
        have hM_neg : ∀ i : Fin n, (M i).val = -1 ↔ ∃ x : Fin (n + 1), h x = some i.succ := by
          intro i; dsimp only [M]
          split_ifs with h1 h2
          · simp only [Int.reduceNeg, false_iff, not_exists]
            intro x hx
            exact (lrm_iff_not_descent π hAv i).mp (vhc_endpoint_is_lrm π hAv h hh hx) h1
          · simp [h2]
          · simp [h2]
        by_cases ha : a.val < n
        · simp only [dif_pos ha]
          let i : Fin n := ⟨a.val, ha⟩
          have hia : i.castSucc = a := Fin.ext rfl
          by_cases hdes : IsDescent π a
          · have hMi : (M i).val = 1 := (hM_one i).mpr (hia.symm ▸ hdes)
            change (if hi : (M i).val = 1 then some (matchEnd M _ i hi).succ else none) = h a
            rw [dif_pos hMi]
            rcases Option.isSome_iff_exists.mp ((hh.1 a).mpr hdes) with ⟨b, hb⟩
            rw [hb]
            congr 1
            have hlt_ab := (hh.2.1 a b hb).1
            have hb_pos : 0 < b.val := lt_of_le_of_lt (Nat.zero_le _) hlt_ab
            let j : Fin n := ⟨b.val - 1, by omega⟩
            have hj_succ : j.succ = b := Fin.ext (by simp [j]; omega)
            rw [← hj_succ]
            congr 1
            have hab' : h i.castSucc = some j.succ := by rw [hia, hj_succ]; exact hb
            have hij : i < j := by
              rw [Fin.lt_def]
              have : a.val < b.val := hlt_ab
              simp only [i, j]
              by_contra hge
              push Not at hge
              have hEq : b = i.succ := Fin.ext (by simp [i]; omega)
              rw [hEq] at hb
              have hlrm := vhc_endpoint_is_lrm π hAv h hh hb
              exact (lrm_iff_not_descent π hAv i).mp hlrm (hia.symm ▸ hdes)
            have hdiff : ∀ t : ℕ, i.val < t → t ≤ j.val →
                motzkinHeight M t - motzkinHeight M (i.val + 1) =
                  ((Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < t ∧ (M x).val = 1)).card : ℤ) -
                  ((Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < t ∧ (M x).val = -1)).card : ℤ) := by
              intro t hit htj
              unfold motzkinHeight
              simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
              rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl ?_
              intro x _
              by_cases h1 : x.val < i.val + 1 <;> by_cases h2 : x.val < t
              · have : ¬ i.val < x.val := by omega
                simp [h1, h2, this]
              · omega
              · have h3 : i.val < x.val := by omega
                rcases mem_motzkinSteps_cases (M x).property with hm | hm | hm <;>
                  simp [h1, h2, h3, hm]
              · have : ¬ (i.val < x.val ∧ x.val < t) := by omega
                simp [h1, h2, this]
            have hge_inner : ∀ t : ℕ, i.val < t → t ≤ j.val →
                motzkinHeight M (i.val + 1) ≤ motzkinHeight M t := by
              intro t hit htj
              rw [← sub_nonneg, hdiff t hit htj]
              suffices hcard : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < t ∧ (M x).val = -1)).card ≤
                  (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < t ∧ (M x).val = 1)).card by omega
              refine Finset.card_le_card_of_injOn
                (fun x => if hex : ∃ u : Fin (n + 1), h u = some x.succ then
                    let u := Classical.choose hex
                    ⟨u.val, by
                      have hlt := (hh.2.1 u x.succ (Classical.choose_spec hex)).1
                      simp only [Fin.lt_def, Fin.val_succ] at hlt; omega⟩
                  else x) ?_ ?_
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                have hex := (hM_neg x).mp hx.2.2
                simp only [dif_pos hex]
                let u := Classical.choose hex
                have hu : h u = some x.succ := Classical.choose_spec hex
                have hux : u.val < x.val + 1 := (hh.2.1 u x.succ hu).1
                have hui : i.castSucc < u := by
                  rcases lt_trichotomy u i.castSucc with hlt' | heq' | hgt'
                  · exfalso
                    have hnc := vhc_noncrossing π h hh hu hab' hlt'
                    exact hnc.2 ⟨by rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; have := hx.1; omega,
                      Fin.succ_lt_succ_iff.mpr (Fin.lt_def.mpr (lt_of_lt_of_le hx.2.1 htj))⟩
                  · exfalso
                    rw [heq', hab'] at hu
                    have hxjeq : j = x := Fin.succ_injective _ (Option.some.inj hu)
                    have := hx.2.1; omega
                  · exact hgt'
                have hne_ux : u ≠ x.castSucc := by
                  intro heq
                  rw [heq] at hu
                  have hlrm := vhc_endpoint_is_lrm π hAv h hh hu
                  exact (lrm_iff_not_descent π hAv x).mp hlrm ((hh.1 _).mp (by simp [hu]))
                have hne_val : u.val ≠ x.val := fun hval => hne_ux (Fin.ext hval)
                have hui_val : i.val < u.val := hui
                refine ⟨hui_val, by omega, (hM_one _).mpr ((hh.1 u).mp (by simp [hu]))⟩
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                have hex₁ := (hM_neg x₁).mp hx₁.2.2
                have hex₂ := (hM_neg x₂).mp hx₂.2.2
                simp only [dif_pos hex₁, dif_pos hex₂] at heq
                have hu_eq : Classical.choose hex₁ = Classical.choose hex₂ :=
                  Fin.ext (by simpa using congrArg Fin.val heq)
                have h1 := Classical.choose_spec hex₁
                have h2 := Classical.choose_spec hex₂
                rw [hu_eq] at h1; rw [h1] at h2
                exact Fin.succ_injective _ (Option.some.inj h2)
            have hle_j : motzkinHeight M j.val ≤ motzkinHeight M (i.val + 1) := by
              rw [← sub_nonpos, hdiff j.val hij (le_refl _)]
              suffices hcard : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < j.val ∧ (M x).val = 1)).card ≤
                  (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < j.val ∧ (M x).val = -1)).card by omega
              refine Finset.card_le_card_of_injOn
                (fun x => match h x.castSucc with
                  | none => x
                  | some y => ⟨y.val - 1, by omega⟩) ?_ ?_
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                rcases Option.isSome_iff_exists.mp ((hh.1 x.castSucc).mpr ((hM_one x).mp hx.2.2)) with ⟨y, hy⟩
                simp only [hy]
                have hxy := (hh.2.1 x.castSucc y hy).1
                have hypos : 0 < y.val := lt_of_le_of_lt (Nat.zero_le _) hxy
                let y' : Fin n := ⟨y.val - 1, by omega⟩
                have hy'_succ : y'.succ = y := Fin.ext (by simp [y']; omega)
                have hnc := vhc_noncrossing π h hh hab' hy (by exact hx.1)
                have hy_lt_j : y'.val < j.val := by
                  have hne : j.succ ≠ y := hnc.1
                  have hnotgt : ¬ j.succ < y := fun hgt =>
                    hnc.2 ⟨by rw [Fin.lt_def]; simp only [Fin.val_castSucc, Fin.val_succ]; have := hx.2.1; omega, hgt⟩
                  have : y.val < j.succ.val := lt_of_le_of_ne (not_lt.mp hnotgt) (fun e => hne (Fin.ext e.symm))
                  simp only [Fin.val_succ] at this
                  dsimp only [y']
                  omega
                have hx_lt_y' : x.val < y'.val := by
                  have hne_xy : y ≠ x.succ := by
                    intro heq
                    rw [heq] at hy
                    have hlrm := vhc_endpoint_is_lrm π hAv h hh hy
                    exact (lrm_iff_not_descent π hAv x).mp hlrm ((hM_one x).mp hx.2.2)
                  have : y.val ≠ x.val + 1 := fun e => hne_xy (Fin.ext e)
                  have : x.val < y.val := hxy
                  dsimp only [y']
                  omega
                refine ⟨lt_trans hx.1 hx_lt_y', hy_lt_j, (hM_neg y').mpr ⟨x.castSucc, hy'_succ.symm ▸ hy⟩⟩
              · intro x₁ hx₁ x₂ hx₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
                rcases Option.isSome_iff_exists.mp ((hh.1 x₁.castSucc).mpr ((hM_one x₁).mp hx₁.2.2)) with ⟨y₁, hy₁⟩
                rcases Option.isSome_iff_exists.mp ((hh.1 x₂.castSucc).mpr ((hM_one x₂).mp hx₂.2.2)) with ⟨y₂, hy₂⟩
                simp only [hy₁, hy₂] at heq
                have h1 := (hh.2.1 x₁.castSucc y₁ hy₁).1
                have h2 := (hh.2.1 x₂.castSucc y₂ hy₂).1
                have hy_eq : y₁ = y₂ := Fin.ext (by
                  have := congrArg Fin.val heq; dsimp only at this; omega)
                rw [hy_eq] at hy₁
                exact Fin.castSucc_injective _ (vhc_inj π h hh hy₁ hy₂)
            have hMj : (M j).val = -1 := (hM_neg j).mpr ⟨i.castSucc, hab'⟩
            have hht_j1 : motzkinHeight M (j.val + 1) = motzkinHeight M i.val := by
              have hsj := motzkinHeight_succ M j.val j.isLt
              rw [Fin.eta] at hsj
              have hsi := motzkinHeight_succ M i.val i.isLt
              rw [Fin.eta] at hsi
              have hgej := hge_inner j.val hij (le_refl _)
              omega
            generalize_proofs hMp
            have hle_me : matchEnd M hMp i hMi ≤ j := by
              apply Finset.min'_le
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hij, hht_j1⟩
            rcases lt_or_eq_of_le hle_me with hlt_me | heq_me
            · exfalso
              have hs_me := matchEnd_spec M hMp i hMi
              have hge_me := hge_inner ((matchEnd M hMp i hMi).val + 1)
                (by have := hs_me.1; rw [Fin.lt_def] at this; omega) (Nat.succ_le_of_lt hlt_me)
              have hsi := motzkinHeight_succ M i.val i.isLt
              rw [Fin.eta] at hsi
              have heq_me2 := hs_me.2.1
              omega
            · exact heq_me
          · have hMi : (M i).val ≠ 1 := fun h1 => hdes (hia ▸ (hM_one i).mp h1)
            change (if hi : (M i).val = 1 then some (matchEnd M _ i hi).succ else none) = h a
            rw [dif_neg hMi]
            symm
            rw [Option.eq_none_iff_forall_not_mem]
            intro b hb
            exact hdes ((hh.1 a).mp (by rw [Option.mem_def.mp hb]; rfl))
        · simp only [dif_neg ha]
          symm
          rw [Option.eq_none_iff_forall_not_mem]
          intro b hb
          rcases (hh.1 a).mp (by rw [Option.mem_def.mp hb]; rfl) with ⟨hlt, _⟩
          omega
      right_inv := fun ⟨M, hM, hM_one⟩ => by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        dsimp only
        -- Show every j with M j = -1 is matchEnd of a unique i with M i = 1
        let U := Finset.univ.filter (fun k : Fin n => (M k).val = 1)
        let D := Finset.univ.filter (fun k : Fin n => (M k).val = -1)
        have hcard_UD : U.card = D.card := by
          have h0 := hM.2
          unfold motzkinHeight at h0
          have hsum : (∑ k : Fin n, if k.val < n then (M k).val else 0) =
              (U.card : ℤ) - (D.card : ℤ) := by
            simp only [U, D, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
            rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro k _
            rcases mem_motzkinSteps_cases (M k).property with hm | hm | hm <;>
              simp [k.isLt, hm]
          omega
        let f : U → D := fun ⟨k, hk⟩ =>
          have hk1 : (M k).val = 1 := (Finset.mem_filter.mp hk).2
          ⟨matchEnd M hM k hk1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (matchEnd_spec M hM k hk1).2.2.2⟩⟩
        have hfinj : Function.Injective f := by
          intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
          apply Subtype.ext
          have h1 : (M k₁).val = 1 := (Finset.mem_filter.mp hk₁).2
          have h2 : (M k₂).val = 1 := (Finset.mem_filter.mp hk₂).2
          have hmeq : matchEnd M hM k₁ h1 = matchEnd M hM k₂ h2 := congrArg Subtype.val heq
          rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
          · exact absurd hmeq (matchEnd_noncrossing M hM h1 h2 hlt).1
          · rfl
          · exact absurd hmeq.symm (matchEnd_noncrossing M hM h2 h1 hgt).1
        have hfsurj : Function.Surjective f := by
          have hcard_eq : Fintype.card U = Fintype.card D := by
            rw [Fintype.card_coe, Fintype.card_coe, hcard_UD]
          exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩ |>.2
        by_cases hdes : IsDescent π i.castSucc
        · simp only [hdes, ↓reduceIte]
          exact ((hM_one i).mpr hdes).symm
        · simp only [hdes, ↓reduceIte]
          have hne1 : (M i).val ≠ 1 := fun h => hdes ((hM_one i).mp h)
          by_cases hm1 : (M i).val = -1
          · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
            rcases hfsurj ⟨i, hiD⟩ with ⟨⟨k, hk⟩, hfk⟩
            have hk1 : (M k).val = 1 := (Finset.mem_filter.mp hk).2
            have hex : ∃ a : Fin (n + 1),
                (if ha : a.val < n then
                  if hi' : (M ⟨a.val, ha⟩).val = 1 then some (matchEnd M hM ⟨a.val, ha⟩ hi').succ else none
                else none) = some i.succ := by
              refine ⟨k.castSucc, ?_⟩
              simp only [Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta, hk1]
              congr 1
              exact congrArg Fin.succ (congrArg Subtype.val hfk)
            rw [if_pos hex]
            exact hm1.symm
          · have hnex : ¬ ∃ a : Fin (n + 1),
                (if ha : a.val < n then
                  if hi' : (M ⟨a.val, ha⟩).val = 1 then some (matchEnd M hM ⟨a.val, ha⟩ hi').succ else none
                else none) = some i.succ := by
              rintro ⟨a, ha⟩
              split_ifs at ha with ha1 ha2
              have heq := Fin.succ_injective _ (Option.some.inj ha)
              rw [← heq] at hm1
              exact hm1 (matchEnd_spec M hM ⟨a.val, ha1⟩ ha2).2.2.2
            simp only [hnex, ↓reduceIte]
            rcases mem_motzkinSteps_cases (M i).property with h1 | h0 | hneg
            · exact absurd h1 hne1
            · exact h0.symm
            · exact absurd hneg hm1 }

/-!
## Part C3: Telescoping bijection (c, M) <-> (P, j) <-> MotzkinPair n
-/

private def reverseMotzkin {n : ℕ} (M : Fin n → motzkinSteps) : Fin n → motzkinSteps :=
  fun k => ⟨-(M ⟨n - 1 - k.val, by omega⟩).val, by
    rcases mem_motzkinSteps_cases (M ⟨n - 1 - k.val, by omega⟩).property with h | h | h <;>
      simp [h, motzkinSteps]⟩

private lemma reverseMotzkin_invol {n : ℕ} (M : Fin n → motzkinSteps) :
    reverseMotzkin (reverseMotzkin M) = M := by
  funext k
  apply Subtype.ext
  dsimp only [reverseMotzkin]
  have hk : n - 1 - (n - 1 - k.val) = k.val := by omega
  simp [hk]

private lemma reverseMotzkin_height {n : ℕ} (M : Fin n → motzkinSteps) (hM : IsMotzkinPath n M)
    (t : ℕ) (ht : t ≤ n) :
    motzkinHeight (reverseMotzkin M) t = motzkinHeight M (n - t) := by
  have h1 : motzkinHeight (reverseMotzkin M) t =
      - ∑ i : Fin n, if n - t ≤ i.val then (M i).val else 0 := by
    unfold motzkinHeight reverseMotzkin
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => (⟨n - 1 - k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have := congrArg Fin.val hab; dsimp only at this
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨n - 1 - i.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      by_cases hkt : k.val < t
      · have hge : n - t ≤ n - 1 - k.val := by omega
        simp [hkt, hge]
      · have hlt : ¬ n - t ≤ n - 1 - k.val := by omega
        simp [hkt, hlt]
  have h2 : motzkinHeight M (n - t) + (∑ i : Fin n, if n - t ≤ i.val then (M i).val else 0) =
      motzkinHeight M n := by
    unfold motzkinHeight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hlt : i.val < n - t
    · have : ¬ n - t ≤ i.val := by omega
      simp [hlt, this, i.isLt]
    · have : n - t ≤ i.val := by omega
      simp [hlt, this, i.isLt]
  have h0 := hM.2
  omega

private lemma reverseMotzkin_isPath {n : ℕ} (M : Fin n → motzkinSteps) (hM : IsMotzkinPath n M) :
    IsMotzkinPath n (reverseMotzkin M) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [reverseMotzkin_height M hM t ht]
    exact hM.1 (n - t) (Nat.sub_le n t)
  · rw [reverseMotzkin_height M hM n (le_refl n), Nat.sub_self]
    exact motzkinHeight_zero M

private lemma motzkin_first_ne_down {n : ℕ} (hn : 0 < n) (P : Fin n → motzkinSteps)
    (hP : IsMotzkinPath n P) : (P ⟨0, hn⟩).val ≠ -1 := by
  have h1 := hP.1 1 hn
  have hs := motzkinHeight_succ P 0 hn
  rw [motzkinHeight_zero, zero_add] at hs
  omega

private lemma motzkin_nonDown_card_pos {n : ℕ} (hn : 0 < n) (P : Fin n → motzkinSteps)
    (hP : IsMotzkinPath n P) :
    0 < (Finset.univ.filter (fun k : Fin n => (P k).val ≠ -1)).card := by
  exact Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp [motzkin_first_ne_down hn P hP]⟩

private def FiberQ {n : ℕ} (P : Fin n → motzkinSteps) :=
  {Q : Fin n → motzkinSteps //
    IsMotzkinPath n Q ∧ motzkinNonDownList Q = motzkinNonDownList P ∧ MotzkinBelowEq P Q}

private def FiberJ {n : ℕ} (P : Fin n → motzkinSteps) :=
  let S := Finset.univ.filter (fun k : Fin n => (P k).val ≠ -1)
  let idx := S.orderIsoOfFin rfl
  {j : Fin S.card → Fin n // StrictMono j ∧ ∀ r : Fin S.card, j r ≤ (idx r).val}

private def FiberC {n : ℕ} (P : Fin n → motzkinSteps) :=
  {c : DyckCounts (n + 1) //
    ∀ i : Fin n, (reverseMotzkin P i).val = 1 ↔ c.val i.succ = 0}

private lemma orderIso_first_eq_zero {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (h0 : (⟨0, hn⟩ : Fin n) ∈ S) :
    ((S.orderIsoOfFin rfl) ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩⟩).val = ⟨0, hn⟩ := by
  let e := S.orderIsoOfFin rfl
  let r := e.symm ⟨⟨0, hn⟩, h0⟩
  have hr : (e r).val = ⟨0, hn⟩ := congrArg Subtype.val (e.apply_symm_apply ⟨⟨0, hn⟩, h0⟩)
  have hle : (e ⟨0, Finset.card_pos.mpr ⟨⟨0, hn⟩, h0⟩⟩).val ≤ (e r).val :=
    e.monotone (Nat.zero_le r.val)
  rw [hr] at hle
  exact Fin.ext (Nat.eq_zero_of_le_zero hle)

private lemma filter_nonDown_card_eq_nonDownCount {n : ℕ} (P : Fin n → motzkinSteps) :
    (Finset.univ.filter (fun k : Fin n => (P k).val ≠ -1)).card = nonDownCount P n := by
  unfold nonDownCount
  congr 1; ext k; simp

private noncomputable def fiberQEquivFiberJ {n : ℕ} (P : Fin n → motzkinSteps)
    (hP : IsMotzkinPath n P) :
    FiberQ P ≃ FiberJ P := by
  classical
  let SP := Finset.univ.filter (fun k : Fin n => (P k).val ≠ -1)
  let idx := SP.orderIsoOfFin rfl
  refine
    { toFun := fun ⟨Q, hQ, hclass, hbelow⟩ =>
        let SQ := Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1)
        have hcard : SQ.card = SP.card := by
          rw [filter_nonDown_card_eq_nonDownCount Q, filter_nonDown_card_eq_nonDownCount P,
            nonDownCount_n_eq_length Q, nonDownCount_n_eq_length P, hclass]
        let eQ := SQ.orderIsoOfFin hcard
        ⟨fun r => (eQ r).val, ⟨fun a b hab => eQ.strictMono hab, by
          intro r
          -- nonDownCount P ((idx r).val + 1) = r.val + 1 <= nonDownCount Q ((idx r).val + 1)
          have hndP : nonDownCount P ((idx r).val.val + 1) = r.val + 1 := by
            have hbi : Finset.univ.filter (fun k : Fin n => k.val < (idx r).val.val + 1 ∧ (P k).val ≠ -1) =
                Finset.image (fun a : Fin (r.val + 1) =>
                  (idx ⟨a.val, lt_of_lt_of_le a.isLt r.isLt⟩).val) Finset.univ := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · intro ⟨hlt, hne⟩
                have hkSP : k ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
                let a := idx.symm ⟨k, hkSP⟩
                have ha : (idx a).val = k := congrArg Subtype.val (idx.apply_symm_apply ⟨k, hkSP⟩)
                have hale : a ≤ r := idx.le_iff_le.mp (by change (idx a).val ≤ (idx r).val; rw [ha]; exact Nat.le_of_lt_succ hlt)
                exact ⟨⟨a.val, Nat.lt_succ_of_le hale⟩, by simpa using ha⟩
              · rintro ⟨a, rfl⟩
                have hmem := (idx ⟨a.val, lt_of_lt_of_le a.isLt r.isLt⟩).property
                simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                have hle : (idx ⟨a.val, lt_of_lt_of_le a.isLt r.isLt⟩).val ≤ (idx r).val :=
                  idx.monotone (Nat.le_of_lt_succ a.isLt)
                exact ⟨Nat.lt_succ_of_le hle, hmem⟩
            unfold nonDownCount
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro a b hab
              have := idx.injective (Subtype.ext hab)
              exact Fin.ext (by simpa using congrArg Fin.val this)
          have hle_nd : nonDownCount P ((idx r).val.val + 1) ≤ nonDownCount Q ((idx r).val.val + 1) := by
            have hdn := (motzkinHeight_le_iff_downCount_ge P Q hclass.symm ((idx r).val.val + 1) (idx r).val.isLt).mp
              (hbelow ((idx r).val.val + 1) (idx r).val.isLt)
            have h1 := downCount_add_nonDownCount P ((idx r).val.val + 1) (idx r).val.isLt
            have h2 := downCount_add_nonDownCount Q ((idx r).val.val + 1) (idx r).val.isLt
            omega
          by_contra hgt
          push Not at hgt
          have hsub : Finset.univ.filter (fun k : Fin n => k.val < (idx r).val.val + 1 ∧ (Q k).val ≠ -1) ⊆
              Finset.image (fun a : Fin r.val => (eQ ⟨a.val, lt_trans a.isLt r.isLt⟩).val) Finset.univ := by
            intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hkSQ : k ∈ SQ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.2⟩
            let a := eQ.symm ⟨k, hkSQ⟩
            have ha : (eQ a).val = k := congrArg Subtype.val (eQ.apply_symm_apply ⟨k, hkSQ⟩)
            have halt : a < r := eQ.strictMono.lt_iff_lt.mp (by
              change (eQ a).val < (eQ r).val; rw [ha]
              exact lt_of_le_of_lt (Nat.le_of_lt_succ hk.1) hgt)
            exact Finset.mem_image.mpr ⟨⟨a.val, halt⟩, Finset.mem_univ _, by simpa using ha⟩
          have hc := Finset.card_le_card hsub
          have hc2 : (Finset.image (fun a : Fin r.val =>
              (eQ ⟨a.val, lt_trans a.isLt r.isLt⟩).val) Finset.univ).card ≤ r.val := by
            calc _ ≤ (Finset.univ : Finset (Fin r.val)).card := Finset.card_image_le
              _ = r.val := by simp
          rw [hndP] at hle_nd
          unfold nonDownCount at hle_nd
          omega⟩⟩
      invFun := fun ⟨j, hj_mono, hj_le⟩ =>
        let Q : Fin n → motzkinSteps := fun k =>
          if h : ∃ r : Fin SP.card, j r = k then P (idx (Classical.choose h)).val
          else ⟨-1, by decide⟩
        have hQ_nd_iff : ∀ k : Fin n, (Q k).val ≠ -1 ↔ ∃ r : Fin SP.card, j r = k := by
          intro k; dsimp only [Q]
          split_ifs with h
          · simp only [h, iff_true]
            have hmem := (idx (Classical.choose h)).property
            simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
            exact hmem
          · simp [h]
        have hQ_at_j : ∀ r : Fin SP.card, Q (j r) = P (idx r).val := by
          intro r; dsimp only [Q]
          have hex : ∃ s : Fin SP.card, j s = j r := ⟨r, rfl⟩
          simp only [dif_pos hex]
          have hch : Classical.choose hex = r := hj_mono.injective (Classical.choose_spec hex)
          rw [hch]
        -- Show motzkinNonDownList Q = motzkinNonDownList P
        have hclass : motzkinNonDownList Q = motzkinNonDownList P := by
          -- Both equal List.ofFn (fun r => (P (idx r).val).val)!
          have hgen : ∀ (R : Fin n → motzkinSteps) (g : Fin SP.card → Fin n)
              (hg_mono : StrictMono g)
              (hg_iff : ∀ k : Fin n, (R k).val ≠ -1 ↔ ∃ r : Fin SP.card, g r = k),
              motzkinNonDownList R = List.ofFn (fun r : Fin SP.card => (R (g r)).val) := by
            intro R g hg_mono hg_iff
            -- Prove by list extensionality (length + getElem)!
            have hlen : (motzkinNonDownList R).length = SP.card := by
              rw [← nonDownCount_n_eq_length R, ← filter_nonDown_card_eq_nonDownCount R]
              have hbi : Finset.univ.filter (fun k : Fin n => (R k).val ≠ -1) =
                  Finset.image g Finset.univ := by
                ext k; simp [hg_iff]
              rw [hbi, Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ, Fintype.card_fin]
            apply List.ext_getElem (by rw [hlen, List.length_ofFn])
            intro r hr1 hr2
            rw [List.getElem_ofFn]
            have hr_lt : r < SP.card := by rw [List.length_ofFn] at hr2; exact hr2
            let rf : Fin SP.card := ⟨r, hr_lt⟩
            have hrec := ofFn_eq_reconstruct (fun k : Fin n => (R k).val) (g rf)
            have hne : (R (g rf)).val ≠ -1 := (hg_iff (g rf)).mpr ⟨rf, rfl⟩
            simp only [hne, ↓reduceIte] at hrec
            have hcnt : (Finset.univ.filter (fun k : Fin n => k.val < (g rf).val ∧ (R k).val ≠ -1)).card = r := by
              have hbi : Finset.univ.filter (fun k : Fin n => k.val < (g rf).val ∧ (R k).val ≠ -1) =
                  Finset.image (fun a : Fin r => g ⟨a.val, lt_trans a.isLt hr_lt⟩) Finset.univ := by
                ext k
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro ⟨hlt, hkne⟩
                  rcases (hg_iff k).mp hkne with ⟨a, rfl⟩
                  have halt : a < rf := hg_mono.lt_iff_lt.mp hlt
                  exact ⟨⟨a.val, halt⟩, rfl⟩
                · rintro ⟨a, rfl⟩
                  exact ⟨hg_mono (show (⟨a.val, lt_trans a.isLt hr_lt⟩ : Fin SP.card) < rf from a.isLt),
                    (hg_iff _).mpr ⟨_, rfl⟩⟩
              rw [hbi, Finset.card_image_of_injective]
              · simp
              · intro a b hab
                have := hg_mono.injective hab
                exact Fin.ext (by simpa using congrArg Fin.val this)
            rw [hcnt] at hrec
            have hgetD : (motzkinNonDownList R).getD r 0 = (motzkinNonDownList R)[r]'hr1 :=
              List.getD_eq_getElem _ _ hr1
            unfold motzkinNonDownList at hgetD ⊢
            rw [← hgetD]
            exact hrec.symm
          rw [hgen Q j hj_mono hQ_nd_iff]
          rw [hgen P (fun r => (idx r).val) (fun a b hab => idx.strictMono hab) (by
            intro k; constructor
            · intro hne
              have hk : k ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
              exact ⟨idx.symm ⟨k, hk⟩, congrArg Subtype.val (idx.apply_symm_apply ⟨k, hk⟩)⟩
            · rintro ⟨r, rfl⟩
              have hm := (idx r).property
              simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact hm)]
          congr 1
          funext r
          exact congrArg Subtype.val (hQ_at_j r)
        have hbelow : MotzkinBelowEq P Q := by
          intro k hk
          rw [motzkinHeight_le_iff_downCount_ge P Q hclass.symm k hk]
          have h1 := downCount_add_nonDownCount P k hk
          have h2 := downCount_add_nonDownCount Q k hk
          suffices hnd : nonDownCount P k ≤ nonDownCount Q k by omega
          unfold nonDownCount
          have hbiP : Finset.univ.filter (fun x : Fin n => x.val < k ∧ (P x).val ≠ -1) =
              Finset.image (fun r : Fin SP.card => (idx r).val)
                (Finset.univ.filter (fun r : Fin SP.card => (idx r).val.val < k)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨hxk, hne⟩
              have hxSP : x ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩
              let r := idx.symm ⟨x, hxSP⟩
              have hr : (idx r).val = x := congrArg Subtype.val (idx.apply_symm_apply ⟨x, hxSP⟩)
              exact ⟨r, hr.symm ▸ hxk, hr⟩
            · rintro ⟨r, hrk, rfl⟩
              have hm := (idx r).property
              simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hm
              exact ⟨hrk, hm⟩
          have hbiQ : Finset.univ.filter (fun x : Fin n => x.val < k ∧ (Q x).val ≠ -1) =
              Finset.image j (Finset.univ.filter (fun r : Fin SP.card => (j r).val < k)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro ⟨hxk, hne⟩
              rcases (hQ_nd_iff x).mp hne with ⟨r, rfl⟩
              exact ⟨r, hxk, rfl⟩
            · rintro ⟨r, hrk, rfl⟩
              exact ⟨hrk, (hQ_nd_iff _).mpr ⟨r, rfl⟩⟩
          rw [hbiP, hbiQ,
            Finset.card_image_of_injective _ (fun a b hab => idx.injective (Subtype.ext hab)),
            Finset.card_image_of_injective _ hj_mono.injective]
          apply Finset.card_le_card
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact lt_of_le_of_lt (hj_le r) hr
        have hQ : IsMotzkinPath n Q := by
          refine ⟨fun k hk => le_trans (hP.1 k hk) (hbelow k hk), ?_⟩
          rw [← motzkinHeight_n_eq_of_same_class P Q hclass.symm]
          exact hP.2
        ⟨Q, hQ, hclass, hbelow⟩
      left_inv := fun ⟨Q, hQ, hclass, hbelow⟩ => by
        apply Subtype.ext
        funext k
        apply Subtype.ext
        dsimp only
        let SQ := Finset.univ.filter (fun x : Fin n => (Q x).val ≠ -1)
        have hcard : SQ.card = SP.card := by
          rw [filter_nonDown_card_eq_nonDownCount Q, filter_nonDown_card_eq_nonDownCount P,
            nonDownCount_n_eq_length Q, nonDownCount_n_eq_length P, hclass]
        let eQ := SQ.orderIsoOfFin hcard
        by_cases hQk : (Q k).val = -1
        · have hnex : ¬ ∃ r : Fin SP.card, (eQ r).val = k := by
            rintro ⟨r, hr⟩
            have hm := (eQ r).property
            rw [hr] at hm
            simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact hm hQk
          change (if h : ∃ r : Fin SP.card, (eQ r).val = k then P (idx (Classical.choose h)).val
            else ⟨-1, by decide⟩).val = (Q k).val
          rw [dif_neg hnex]
          exact hQk.symm
        · have hkSQ : k ∈ SQ := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hQk⟩
          let r0 := eQ.symm ⟨k, hkSQ⟩
          have hr0 : (eQ r0).val = k := congrArg Subtype.val (eQ.apply_symm_apply ⟨k, hkSQ⟩)
          have hex : ∃ r : Fin SP.card, (eQ r).val = k := ⟨r0, hr0⟩
          change (if h : ∃ r : Fin SP.card, (eQ r).val = k then P (idx (Classical.choose h)).val
            else ⟨-1, by decide⟩).val = (Q k).val
          rw [dif_pos hex]
          have hch : Classical.choose hex = r0 :=
            eQ.injective (Subtype.ext ((Classical.choose_spec hex).trans hr0.symm))
          rw [hch]
          -- Show (P (idx r0).val).val = (Q (eQ r0).val).val via motzkinNonDownList!
          have hP_get : (P (idx r0).val).val = (motzkinNonDownList P).getD r0.val 0 := by
            have hrec := ofFn_eq_reconstruct (fun x : Fin n => (P x).val) (idx r0).val
            have hne := (Finset.mem_filter.mp (idx r0).property).2
            simp only [hne, ↓reduceIte] at hrec
            have hcnt : (Finset.univ.filter (fun x : Fin n => x.val < (idx r0).val.val ∧ (P x).val ≠ -1)).card = r0.val := by
              have hbi : Finset.univ.filter (fun x : Fin n => x.val < (idx r0).val.val ∧ (P x).val ≠ -1) =
                  Finset.image (fun a : Fin r0.val => (idx ⟨a.val, lt_trans a.isLt r0.isLt⟩).val) Finset.univ := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro ⟨hlt, hxne⟩
                  have hxSP : x ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne⟩
                  let a := idx.symm ⟨x, hxSP⟩
                  have ha : (idx a).val = x := congrArg Subtype.val (idx.apply_symm_apply ⟨x, hxSP⟩)
                  have halt : a < r0 := idx.strictMono.lt_iff_lt.mp (by change (idx a).val < (idx r0).val; rw [ha]; exact hlt)
                  exact ⟨⟨a.val, halt⟩, by simpa using ha⟩
                · rintro ⟨a, rfl⟩
                  exact ⟨idx.strictMono (show (⟨a.val, lt_trans a.isLt r0.isLt⟩ : Fin SP.card) < r0 from a.isLt),
                    (Finset.mem_filter.mp (idx _).property).2⟩
              rw [hbi, Finset.card_image_of_injective]
              · simp
              · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (idx.injective (Subtype.ext hab)))
            rw [hcnt] at hrec
            exact hrec
          have hQ_get : (Q k).val = (motzkinNonDownList Q).getD r0.val 0 := by
            have hrec := ofFn_eq_reconstruct (fun x : Fin n => (Q x).val) k
            simp only [hQk, ↓reduceIte] at hrec
            have hcnt : (Finset.univ.filter (fun x : Fin n => x.val < k.val ∧ (Q x).val ≠ -1)).card = r0.val := by
              have hbi : Finset.univ.filter (fun x : Fin n => x.val < k.val ∧ (Q x).val ≠ -1) =
                  Finset.image (fun a : Fin r0.val => (eQ ⟨a.val, lt_trans a.isLt r0.isLt⟩).val) Finset.univ := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
                constructor
                · intro ⟨hlt, hxne⟩
                  have hxSQ : x ∈ SQ := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne⟩
                  let a := eQ.symm ⟨x, hxSQ⟩
                  have ha : (eQ a).val = x := congrArg Subtype.val (eQ.apply_symm_apply ⟨x, hxSQ⟩)
                  have halt : a < r0 := eQ.strictMono.lt_iff_lt.mp (by change (eQ a).val < (eQ r0).val; rw [ha, hr0]; exact hlt)
                  exact ⟨⟨a.val, halt⟩, by simpa using ha⟩
                · rintro ⟨a, rfl⟩
                  have hlt : (eQ ⟨a.val, lt_trans a.isLt r0.isLt⟩).val < (eQ r0).val :=
                    eQ.strictMono (show (⟨a.val, lt_trans a.isLt r0.isLt⟩ : Fin SP.card) < r0 from a.isLt)
                  rw [hr0] at hlt
                  exact ⟨hlt, (Finset.mem_filter.mp (eQ _).property).2⟩
              rw [hbi, Finset.card_image_of_injective]
              · simp
              · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (eQ.injective (Subtype.ext hab)))
            rw [hcnt] at hrec
            exact hrec
          rw [hP_get, hQ_get, hclass]
      right_inv := fun ⟨j, hj_mono, hj_le⟩ => by
        apply Subtype.ext
        funext r
        dsimp only
        let Q : Fin n → motzkinSteps := fun k =>
          if h : ∃ s : Fin SP.card, j s = k then P (idx (Classical.choose h)).val
          else ⟨-1, by decide⟩
        have hSQ : Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1) = Finset.image j Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Q]
          split_ifs with h
          · rcases h with ⟨s, hs⟩
            have hm := (idx (Classical.choose (⟨s, hs⟩ : ∃ s, j s = k))).property
            simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact ⟨fun _ => ⟨s, hs⟩, fun _ => hm⟩
          · simp only [ne_eq, not_true_eq_false, false_iff, not_exists]
            intro s hs
            exact h ⟨s, hs⟩
        have huniq : ∀ (f g : Fin SP.card → Fin n), StrictMono f → StrictMono g →
            Finset.image f Finset.univ = Finset.image g Finset.univ → f = g := by
          intro f g hf hg himg
          have h1 : ∀ s : Fin SP.card, (Finset.univ.filter (fun x : Fin n => x < f s ∧ x ∈ Finset.image f Finset.univ)).card = s.val := by
            intro s
            have hbi : Finset.univ.filter (fun x : Fin n => x < f s ∧ x ∈ Finset.image f Finset.univ) =
                Finset.image (fun a : Fin s.val => f ⟨a.val, lt_trans a.isLt s.isLt⟩) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨hlt, ⟨a, rfl⟩⟩
                exact ⟨⟨a.val, hf.lt_iff_lt.mp hlt⟩, rfl⟩
              · rintro ⟨a, rfl⟩
                exact ⟨hf (show (⟨a.val, lt_trans a.isLt s.isLt⟩ : Fin SP.card) < s from a.isLt), ⟨_, rfl⟩⟩
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (hf.injective hab))
          funext s
          have hf_mem : f s ∈ Finset.image g Finset.univ := himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ s)
          rcases Finset.mem_image.mp hf_mem with ⟨t, _, hgt⟩
          have h2 : (Finset.univ.filter (fun x : Fin n => x < g t ∧ x ∈ Finset.image g Finset.univ)).card = t.val := by
            have hbi : Finset.univ.filter (fun x : Fin n => x < g t ∧ x ∈ Finset.image g Finset.univ) =
                Finset.image (fun a : Fin t.val => g ⟨a.val, lt_trans a.isLt t.isLt⟩) Finset.univ := by
              ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨hlt, ⟨a, rfl⟩⟩
                exact ⟨⟨a.val, hg.lt_iff_lt.mp hlt⟩, rfl⟩
              · rintro ⟨a, rfl⟩
                exact ⟨hg (show (⟨a.val, lt_trans a.isLt t.isLt⟩ : Fin SP.card) < t from a.isLt), ⟨_, rfl⟩⟩
            rw [hbi, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Fin.ext (by simpa using congrArg Fin.val (hg.injective hab))
          rw [hgt, ← himg] at h2
          have hst : s = t := Fin.ext (by rw [← h1 s, h2])
          rw [← hgt, hst]
        have himg_eQ : Finset.image (fun s : Fin SP.card =>
            ((Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1)).orderIsoOfFin (by
              rw [hSQ, Finset.card_image_of_injective _ hj_mono.injective, Finset.card_univ, Fintype.card_fin]) s).val)
            Finset.univ = Finset.image j Finset.univ := by
          refine Eq.trans ?_ hSQ
          ext k
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨s, rfl⟩; exact ((Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1)).orderIsoOfFin _ s).property
          · intro hk
            let eQ := (Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1)).orderIsoOfFin (by
              rw [hSQ, Finset.card_image_of_injective _ hj_mono.injective, Finset.card_univ, Fintype.card_fin])
            exact ⟨eQ.symm ⟨k, hk⟩, congrArg Subtype.val (eQ.apply_symm_apply ⟨k, hk⟩)⟩
        have heq := huniq _ j (fun a b hab => ((Finset.univ.filter (fun k : Fin n => (Q k).val ≠ -1)).orderIsoOfFin _).strictMono hab)
          hj_mono himg_eQ
        exact congrFun heq r }

private noncomputable def fiberCEquivFiberJ {n : ℕ} (P : Fin n → motzkinSteps)
    (hP : IsMotzkinPath n P) :
    FiberC P ≃ FiberJ P := by
  classical
  cases n with
  | zero =>
    -- Both FiberC and FiberJ are singletons when n = 0!
    refine
      { toFun := fun _ => ⟨Fin.elim0, fun a => Fin.elim0 a, fun r => Fin.elim0 r⟩
        invFun := fun _ => ⟨⟨fun _ => 1, by simp, by
          intro k hk; cases k with | zero => simp | succ k' =>
            have : k' = 0 := by omega
            subst this; simp⟩, fun i => Fin.elim0 i⟩
        left_inv := fun ⟨⟨c, hc1, hc2⟩, _⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext i
          have hi : i = 0 := Fin.ext (by omega)
          subst hi
          simpa using hc1.symm
        right_inv := fun ⟨j, _, _⟩ => by
          apply Subtype.ext; funext r; exact Fin.elim0 r }
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    let SP := Finset.univ.filter (fun k : Fin (n' + 1) => (P k).val ≠ -1)
    let m := SP.card
    have hm : 0 < m := motzkin_nonDown_card_pos hn P hP
    let idx := SP.orderIsoOfFin rfl
    have hidx0 : (idx ⟨0, hm⟩).val = ⟨0, hn⟩ :=
      orderIso_first_eq_zero hn SP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, motzkin_first_ne_down hn P hP⟩)
    have hrev_iff : ∀ (c : FiberC P) (k : Fin (n' + 1)),
        c.val.val ⟨(n' + 1) - k.val, by omega⟩ = 0 ↔ (P k).val = -1 := by
      intro c k
      let i : Fin (n' + 1) := ⟨n' - k.val, by omega⟩
      have hisucc : i.succ = ⟨(n' + 1) - k.val, by omega⟩ := Fin.ext (by simp [i]; omega)
      rw [← hisucc, ← c.property i]
      dsimp only [reverseMotzkin]
      have hk : n' + 1 - 1 - i.val = k.val := by simp [i]; omega
      have hfin : (⟨n' + 1 - 1 - i.val, by omega⟩ : Fin (n' + 1)) = k := Fin.ext hk
      rw [hfin]
      rcases mem_motzkinSteps_cases (P k).property with h | h | h <;> simp [h]
    let toJ : FiberC P → FiberJ P := fun c => by
      let jVal : Fin m → ℕ := fun r =>
        (n' + 1) - ∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c.val.val t else 0
      have hj_le : ∀ r : Fin m, jVal r ≤ (idx r).val.val := by
        intro r
        have hdyck : (n' + 1) - (idx r).val.val ≤
            ∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c.val.val t else 0 :=
          c.val.property.2 ((n' + 1) - (idx r).val.val) (by omega)
        dsimp only [jVal]; omega
      have hj_lt : ∀ r : Fin m, jVal r < n' + 1 := fun r => lt_of_le_of_lt (hj_le r) (idx r).val.isLt
      have hj_suf : ∀ r : Fin m,
          jVal r + 1 = ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c.val.val t else 0 := by
        intro r
        have hsum_all : (∑ t : Fin (n' + 1 + 1), c.val.val t) = n' + 1 + 1 := c.val.property.1
        have hsplit : (∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c.val.val t else 0) +
            (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c.val.val t else 0) = n' + 1 + 1 := by
          calc _ = ∑ t : Fin (n' + 1 + 1), c.val.val t := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro t _
                by_cases hlt : t.val < (n' + 1) - (idx r).val.val
                · simp [hlt, show ¬ (n' + 1) - (idx r).val.val ≤ t.val by omega]
                · simp [hlt, show (n' + 1) - (idx r).val.val ≤ t.val by omega]
            _ = n' + 1 + 1 := hsum_all
        have hdyck : (n' + 1) - (idx r).val.val ≤
            ∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c.val.val t else 0 :=
          c.val.property.2 ((n' + 1) - (idx r).val.val) (by omega)
        have hge1 : 1 ≤ ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c.val.val t else 0 := by
          have hne0 : c.val.val ⟨(n' + 1) - (idx r).val.val, by omega⟩ ≠ 0 := fun hz =>
            (Finset.mem_filter.mp (idx r).property).2 ((hrev_iff c (idx r).val).mp hz)
          have hle_s : c.val.val ⟨(n' + 1) - (idx r).val.val, by omega⟩ ≤
              ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c.val.val t else 0 := by
            have hle := Finset.single_le_sum
              (f := fun t : Fin (n' + 1 + 1) => if (n' + 1) - (idx r).val.val ≤ t.val then c.val.val t else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨(n' + 1) - (idx r).val.val, by omega⟩)
            simpa using hle
          omega
        dsimp only [jVal]
        omega
      have hj_mono : StrictMono (fun r : Fin m => (⟨jVal r, hj_lt r⟩ : Fin (n' + 1))) := by
        intro r₁ r₂ hr
        rw [Fin.lt_def]
        dsimp only
        have hs1 := hj_suf r₁
        have hs2 := hj_suf r₂
        have hidx_lt : (idx r₁).val.val < (idx r₂).val.val := idx.strictMono hr
        let t₂ : Fin (n' + 1 + 1) := ⟨(n' + 1) - (idx r₂).val.val, by omega⟩
        have hne0 : c.val.val t₂ ≠ 0 := fun hz =>
          (Finset.mem_filter.mp (idx r₂).property).2 ((hrev_iff c (idx r₂).val).mp hz)
        have hle_sum : (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r₁).val.val ≤ t.val then c.val.val t else 0) + c.val.val t₂ ≤
            ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r₂).val.val ≤ t.val then c.val.val t else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          have hsub : insert t₂ (Finset.univ.filter (fun t : Fin (n' + 1 + 1) => (n' + 1) - (idx r₁).val.val ≤ t.val)) ⊆
              Finset.univ.filter (fun t : Fin (n' + 1 + 1) => (n' + 1) - (idx r₂).val.val ≤ t.val) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            rcases ht with rfl | hle
            · exact le_refl _
            · omega
          have hnotmem : t₂ ∉ Finset.univ.filter (fun t : Fin (n' + 1 + 1) => (n' + 1) - (idx r₁).val.val ≤ t.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, t₂]; omega
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := c.val.val) hsub (fun _ _ _ => Nat.zero_le _)
          rw [Finset.sum_insert hnotmem, add_comm] at h1
          exact h1
        omega
      exact ⟨fun r => ⟨jVal r, hj_lt r⟩, hj_mono, hj_le⟩
    let fromJ : FiberJ P → FiberC P := fun ⟨j, hj_mono, hj_le⟩ => by
      have hj0 : (j ⟨0, hm⟩).val = 0 := by
        have hle := hj_le ⟨0, hm⟩
        rw [hidx0] at hle
        exact Nat.eq_zero_of_le_zero hle
      let c : Fin (n' + 1 + 1) → ℕ := fun t =>
        if h0 : t.val = 0 then (n' + 1) - (j ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val
        else
          let k : Fin (n' + 1) := ⟨(n' + 1) - t.val, by omega⟩
          if hk : k ∈ SP then
            let r := idx.symm ⟨k, hk⟩
            if hr : r.val = 0 then 1
            else (j r).val - (j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩).val
          else 0
      have hc_at_idx : ∀ r : Fin m,
          c ⟨(n' + 1) - (idx r).val.val, by omega⟩ =
            if hr : r.val = 0 then 1 else (j r).val - (j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩).val := by
        intro r
        dsimp only [c]
        have hne0 : (n' + 1) - (idx r).val.val ≠ 0 := by have := (idx r).val.isLt; omega
        simp only [dif_neg hne0]
        have hk_eq : (⟨(n' + 1) - ((n' + 1) - (idx r).val.val), by omega⟩ : Fin (n' + 1)) = (idx r).val :=
          Fin.ext (by dsimp only; have := (idx r).val.isLt; omega)
        have hkSP : (⟨(n' + 1) - ((n' + 1) - (idx r).val.val), by omega⟩ : Fin (n' + 1)) ∈ SP := by
          rw [hk_eq]; exact (idx r).property
        simp only [dif_pos hkSP]
        have hsymm : idx.symm ⟨⟨(n' + 1) - ((n' + 1) - (idx r).val.val), by omega⟩, hkSP⟩ = r := by
          apply idx.injective
          rw [idx.apply_symm_apply]
          exact Subtype.ext hk_eq
        rw [hsymm]
      have hc_zero_of_not_SP : ∀ t : Fin (n' + 1 + 1), ∀ ht : t.val ≠ 0,
          (⟨(n' + 1) - t.val, by omega⟩ : Fin (n' + 1)) ∉ SP → c t = 0 := by
        intro t ht hnot
        dsimp only [c]
        rw [dif_neg ht, dif_neg hnot]
      have hc_suf : ∀ r : Fin m,
          (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c t else 0) =
            (j r).val + 1 := by
        intro r
        have hsum_eq : (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c t else 0) =
            ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ≤ r.val),
              c ⟨(n' + 1) - (idx s).val.val, by omega⟩ := by
          rw [← Finset.sum_filter]
          symm
          refine Finset.sum_bij_ne_zero (fun s _ _ => ⟨(n' + 1) - (idx s).val.val, by omega⟩) ?_ ?_ ?_ ?_
          · intro s hs _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
            have hle : (idx s).val.val ≤ (idx r).val.val := idx.monotone hs
            omega
          · intro s₁ _ _ s₂ _ _ heq
            have hval := congrArg Fin.val heq; dsimp only at hval
            have h1 := (idx s₁).val.isLt; have h2 := (idx s₂).val.isLt
            exact idx.injective (Subtype.ext (Fin.ext (by omega)))
          · intro t ht hct
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have ht0 : t.val ≠ 0 := by have := (idx r).val.isLt; omega
            have hkSP : (⟨(n' + 1) - t.val, by omega⟩ : Fin (n' + 1)) ∈ SP := by
              by_contra hnot
              exact hct (hc_zero_of_not_SP t ht0 hnot)
            let s := idx.symm ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩
            have hs_val : (idx s).val.val = (n' + 1) - t.val :=
              congrArg (fun x => x.val.val) (idx.apply_symm_apply ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩)
            have hs_le : s ≤ r := by
              have hle : (idx s).val ≤ (idx r).val := by rw [Fin.le_def, hs_val]; omega
              exact idx.le_iff_le.mp hle
            refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_le⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            have hteq : (⟨(n' + 1) - (idx s).val.val, by omega⟩ : Fin (n' + 1 + 1)) = t :=
              Fin.ext (by dsimp only; omega)
            rw [hteq]; exact hct
          · intro _ _ _; rfl
        rw [hsum_eq]
        suffices htel : ∀ u : ℕ, ∀ hu : u < m,
            (∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ≤ u),
              c ⟨(n' + 1) - (idx s).val.val, by omega⟩) = (j ⟨u, hu⟩).val + 1 from htel r.val r.isLt
        intro u
        induction u with
        | zero =>
          intro hu
          have hfilt : Finset.univ.filter (fun s : Fin m => s.val ≤ 0) = {⟨0, hu⟩} := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
            omega
          rw [hfilt, Finset.sum_singleton, hc_at_idx ⟨0, hu⟩]
          simp [hj0]
        | succ u' ih =>
          intro hu
          have hins : Finset.univ.filter (fun s : Fin m => s.val ≤ u' + 1) =
              insert ⟨u' + 1, hu⟩ (Finset.univ.filter (fun s : Fin m => s.val ≤ u')) := by
            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            omega
          rw [hins, Finset.sum_insert (by simp), ih (Nat.lt_of_succ_lt hu), hc_at_idx ⟨u' + 1, hu⟩]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          have hlt : (j ⟨u', Nat.lt_of_succ_lt hu⟩).val < (j ⟨u' + 1, hu⟩).val :=
            hj_mono (by rw [Fin.lt_def]; simp)
          omega
      have hc_sum : (∑ t : Fin (n' + 1 + 1), c t) = n' + 1 + 1 := by
        have hlast := hc_suf ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        have hpos_eq : (∑ t : Fin (n' + 1 + 1), if 1 ≤ t.val then c t else 0) =
            ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val.val ≤ t.val then c t else 0 := by
          refine Finset.sum_congr rfl ?_
          intro t _
          by_cases h1 : 1 ≤ t.val
          · by_cases h2 : (n' + 1) - (idx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val.val ≤ t.val
            · simp [h1, h2]
            · simp only [h1, h2, ↓reduceIte]
              apply hc_zero_of_not_SP t (by omega)
              intro hkSP
              let r := idx.symm ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩
              have hr : (idx r).val.val = (n' + 1) - t.val :=
                congrArg (fun x => x.val.val) (idx.apply_symm_apply ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩)
              have hle : (idx r).val ≤ (idx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val :=
                idx.monotone (Nat.le_sub_one_of_lt r.isLt)
              rw [Fin.le_def, hr] at hle
              omega
          · have h2 : ¬ (n' + 1) - (idx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val.val ≤ t.val := by
              have := (idx ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val.isLt; omega
            simp [h1, h2]
        have hsplit : (∑ t : Fin (n' + 1 + 1), c t) = c 0 + ∑ t : Fin (n' + 1 + 1), if 1 ≤ t.val then c t else 0 := by
          rw [Fin.sum_univ_succ]
          congr 1
          symm
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl ?_
          intro x _
          simp only [Fin.val_succ, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte]
        rw [hsplit, hpos_eq, hlast]
        have hc0 : c 0 = (n' + 1) - (j ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).val := rfl
        have hjlt := (j ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩).isLt
        rw [hc0]; omega
      have hc_dyck : ∀ k : ℕ, k ≤ n' + 1 + 1 → k ≤ ∑ t : Fin (n' + 1 + 1), if t.val < k then c t else 0 := by
        intro k hk
        have hsplit : (∑ t : Fin (n' + 1 + 1), if t.val < k then c t else 0) +
            (∑ t : Fin (n' + 1 + 1), if k ≤ t.val then c t else 0) = n' + 1 + 1 := by
          calc _ = ∑ t : Fin (n' + 1 + 1), c t := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl ?_
                intro t _
                by_cases hlt : t.val < k
                · simp [hlt, show ¬ k ≤ t.val by omega]
                · simp [hlt, show k ≤ t.val by omega]
            _ = n' + 1 + 1 := hc_sum
        suffices hsuf_le : (∑ t : Fin (n' + 1 + 1), if k ≤ t.val then c t else 0) ≤ n' + 1 + 1 - k by omega
        by_cases hk0 : k = 0
        · subst hk0
          simp only [Nat.zero_le, ↓reduceIte, hc_sum, Nat.sub_zero, le_refl]
        · by_cases hkn : k = n' + 1 + 1
          · subst hkn
            have hz : (∑ t : Fin (n' + 1 + 1), if n' + 1 + 1 ≤ t.val then c t else 0) = 0 := by
              apply Finset.sum_eq_zero; intro t _; have := t.isLt; simp [show ¬ n' + 1 + 1 ≤ t.val by omega]
            rw [hz]; omega
          · let S_r := Finset.univ.filter (fun r : Fin m => (idx r).val.val ≤ (n' + 1) - k)
            have hne : S_r.Nonempty := by
              refine ⟨⟨0, hm⟩, ?_⟩
              simp only [S_r, Finset.mem_filter, Finset.mem_univ, true_and, hidx0]
              omega
            let r0 := S_r.max' hne
            have hr0_mem : (idx r0).val.val ≤ (n' + 1) - k := (Finset.mem_filter.mp (Finset.max'_mem S_r hne)).2
            have hsuf_eq : (∑ t : Fin (n' + 1 + 1), if k ≤ t.val then c t else 0) =
                ∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r0).val.val ≤ t.val then c t else 0 := by
              refine Finset.sum_congr rfl ?_
              intro t _
              by_cases h1 : k ≤ t.val
              · by_cases h2 : (n' + 1) - (idx r0).val.val ≤ t.val
                · simp [h1, h2]
                · simp only [h1, h2, ↓reduceIte]
                  apply hc_zero_of_not_SP t (by omega)
                  intro hkSP
                  let r := idx.symm ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩
                  have hr : (idx r).val.val = (n' + 1) - t.val :=
                    congrArg (fun x => x.val.val) (idx.apply_symm_apply ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩)
                  have hr_in : r ∈ S_r := Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩
                  have hr_le : r ≤ r0 := Finset.le_max' S_r r hr_in
                  have hle : (idx r).val.val ≤ (idx r0).val.val := idx.monotone hr_le
                  omega
              · have h2 : ¬ (n' + 1) - (idx r0).val.val ≤ t.val := by omega
                simp [h1, h2]
            rw [hsuf_eq, hc_suf r0]
            have hle : (j r0).val ≤ (idx r0).val.val := hj_le r0
            omega
      have hc_des : ∀ i : Fin (n' + 1), (reverseMotzkin P i).val = 1 ↔ c i.succ = 0 := by
        intro i
        let k : Fin (n' + 1) := ⟨n' - i.val, by omega⟩
        have hki : (⟨(n' + 1) - i.succ.val, by have := i.isLt; simp only [Fin.val_succ]; omega⟩ : Fin (n' + 1)) = k :=
          Fin.ext (by simp only [Fin.val_succ, k]; omega)
        have hrev : (reverseMotzkin P i).val = 1 ↔ (P k).val = -1 := by
          dsimp only [reverseMotzkin]
          have heq : (⟨n' + 1 - 1 - i.val, by omega⟩ : Fin (n' + 1)) = k := Fin.ext (by simp [k])
          rw [heq]
          rcases mem_motzkinSteps_cases (P k).property with h | h | h <;> simp [h]
        rw [hrev]
        have hne0 : i.succ.val ≠ 0 := Nat.succ_ne_zero i.val
        by_cases hkSP : (⟨(n' + 1) - i.succ.val, by have := i.isLt; simp only [Fin.val_succ]; omega⟩ : Fin (n' + 1)) ∈ SP
        · have hkSP2 : k ∈ SP := hki ▸ hkSP
          have hne : (P k).val ≠ -1 := (Finset.mem_filter.mp hkSP2).2
          have hpos : c i.succ ≠ 0 := by
            dsimp only [c]
            rw [dif_neg hne0, dif_pos hkSP]
            let r := idx.symm ⟨⟨(n' + 1) - i.succ.val, by have := i.isLt; simp only [Fin.val_succ]; omega⟩, hkSP⟩
            by_cases hr : r.val = 0
            · rw [dif_pos hr]; omega
            · rw [dif_neg hr]
              have hlt : (j ⟨r.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩).val < (j r).val :=
                hj_mono (by rw [Fin.lt_def]; dsimp only; omega)
              dsimp only [r] at hlt
              omega
          exact iff_of_false hne hpos
        · have hkSP2 : k ∉ SP := hki ▸ hkSP
          have hPeq : (P k).val = -1 := by
            simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkSP2
            exact hkSP2
          have hc0 : c i.succ = 0 := by
            dsimp only [c]
            rw [dif_neg hne0, dif_neg hkSP]
          exact iff_of_true hPeq hc0
      exact ⟨⟨c, hc_sum, hc_dyck⟩, hc_des⟩
    refine
      { toFun := toJ
        invFun := fromJ
        left_inv := fun c => by
          apply Subtype.ext; apply Subtype.ext; funext t
          dsimp only [toJ, fromJ]
          have hsum_all : (∑ s : Fin (n' + 1 + 1), c.val.val s) = n' + 1 + 1 := c.val.property.1
          have hsuf : ∀ r : Fin m,
              ((n' + 1) - ∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx r).val.val then c.val.val s else 0) + 1 =
                ∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0 := by
            intro r
            have hsplit : (∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx r).val.val then c.val.val s else 0) +
                (∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0) = n' + 1 + 1 := by
              calc _ = ∑ s : Fin (n' + 1 + 1), c.val.val s := by
                    rw [← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl ?_
                    intro s _; by_cases h : s.val < (n' + 1) - (idx r).val.val
                    · simp [h, show ¬ (n' + 1) - (idx r).val.val ≤ s.val by omega]
                    · simp [h, show (n' + 1) - (idx r).val.val ≤ s.val by omega]
                _ = n' + 1 + 1 := hsum_all
            have hdyck : (n' + 1) - (idx r).val.val ≤
                ∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx r).val.val then c.val.val s else 0 :=
              c.val.property.2 ((n' + 1) - (idx r).val.val) (by omega)
            have hne0 : c.val.val ⟨(n' + 1) - (idx r).val.val, by omega⟩ ≠ 0 := fun hz =>
              (Finset.mem_filter.mp (idx r).property).2 ((hrev_iff c (idx r).val).mp hz)
            have hge1 : 1 ≤ ∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0 := by
              have hle := Finset.single_le_sum
                (f := fun s : Fin (n' + 1 + 1) => if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨(n' + 1) - (idx r).val.val, by omega⟩)
              have hle' : c.val.val ⟨(n' + 1) - (idx r).val.val, by omega⟩ ≤
                  ∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0 := by
                simpa using hle
              omega
            omega
          by_cases h0 : t.val = 0
          · simp only [dif_pos h0]
            have ht0 : t = 0 := Fin.ext h0
            rw [ht0]
            let rlast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
            have h1 := hsuf rlast
            have hpref_eq : (∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx rlast).val.val then c.val.val s else 0) =
                c.val.val 0 := by
              rw [Finset.sum_eq_single 0]
              · have := (idx rlast).val.isLt; simp [show 0 < (n' + 1) - (idx rlast).val.val by omega]
              · intro s _ hs0
                by_cases hlt : s.val < (n' + 1) - (idx rlast).val.val
                · simp only [hlt, ↓reduceIte]
                  have hs_pos : s.val ≠ 0 := fun hz => hs0 (Fin.ext hz)
                  let k : Fin (n' + 1) := ⟨(n' + 1) - s.val, by omega⟩
                  have hks : (⟨(n' + 1) - k.val, by omega⟩ : Fin (n' + 1 + 1)) = s := Fin.ext (by simp [k]; omega)
                  rw [← hks, hrev_iff c k]
                  by_contra hne
                  have hkSP : k ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
                  let r := idx.symm ⟨k, hkSP⟩
                  have hr : (idx r).val = k := congrArg Subtype.val (idx.apply_symm_apply ⟨k, hkSP⟩)
                  have hle : (idx r).val.val ≤ (idx rlast).val.val :=
                    idx.monotone (Nat.le_sub_one_of_lt r.isLt)
                  rw [hr] at hle; dsimp only [k] at hle; omega
                · simp [hlt]
              · intro h; exact absurd (Finset.mem_univ 0) h
            have hlt_c0 : c.val.val 0 ≤ n' + 1 := by
              have hcn : c.val.val ⟨n' + 1, by omega⟩ ≠ 0 := by
                have := hrev_iff c ⟨0, hn⟩
                have h0_eq : (⟨(n' + 1) - (⟨0, hn⟩ : Fin (n' + 1)).val, by omega⟩ : Fin (n' + 1 + 1)) = ⟨n' + 1, by omega⟩ := by
                  ext; simp
                rw [h0_eq] at this
                exact fun hz => motzkin_first_ne_down hn P hP (this.mp hz)
              have hsplit : c.val.val 0 + c.val.val ⟨n' + 1, by omega⟩ ≤ n' + 1 + 1 := by
                have hpair : ({0, ⟨n' + 1, by omega⟩} : Finset (Fin (n' + 1 + 1))) ⊆ Finset.univ := Finset.subset_univ _
                have hle2 := Finset.sum_le_sum_of_subset_of_nonneg (f := c.val.val) hpair (fun _ _ _ => Nat.zero_le _)
                rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp at this)] at hle2
                omega
              omega
            rw [hpref_eq]; omega
          · simp only [dif_neg h0]
            let k : Fin (n' + 1) := ⟨(n' + 1) - t.val, by omega⟩
            have hkt : (⟨(n' + 1) - k.val, by omega⟩ : Fin (n' + 1 + 1)) = t := Fin.ext (by simp [k]; omega)
            by_cases hkSP : k ∈ SP
            · rw [dif_pos hkSP]
              let r := idx.symm ⟨k, hkSP⟩
              have hr_val : (idx r).val = k := congrArg Subtype.val (idx.apply_symm_apply ⟨k, hkSP⟩)
              by_cases hr0 : r.val = 0
              · rw [dif_pos hr0]
                have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
                have hk0 : k = ⟨0, hn⟩ := by rw [← hr_val, hr_eq, hidx0]
                have htn : t = ⟨n' + 1, by omega⟩ :=
                  Fin.ext (by
                    have hval : (n' + 1) - t.val = 0 := congrArg Fin.val hk0
                    have := t.isLt
                    dsimp only
                    omega)
                rw [htn]
                have hdyck : n' + 1 ≤ ∑ s : Fin (n' + 1 + 1), if s.val < n' + 1 then c.val.val s else 0 :=
                  c.val.property.2 (n' + 1) (by omega)
                have hne0 : c.val.val ⟨n' + 1, by omega⟩ ≠ 0 := by
                  rw [← htn, ← hkt]
                  exact fun hz => (Finset.mem_filter.mp hkSP).2 ((hrev_iff c k).mp hz)
                have hsplit : (∑ s : Fin (n' + 1 + 1), if s.val < n' + 1 then c.val.val s else 0) + c.val.val ⟨n' + 1, by omega⟩ = n' + 1 + 1 := by
                  calc _ = ∑ s : Fin (n' + 1 + 1), c.val.val s := by
                        rw [Fin.sum_univ_castSucc]
                        symm
                        rw [Fin.sum_univ_castSucc]
                        simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte, add_zero]
                        congr 1
                        refine Finset.sum_congr rfl ?_
                        intro x _
                        simp only [Fin.val_castSucc, x.isLt, ↓reduceIte]
                    _ = n' + 1 + 1 := hsum_all
                omega
              · rw [dif_neg hr0]
                let rprev : Fin m := ⟨r.val - 1, by have := r.isLt; omega⟩
                have h1 := hsuf r
                have h2 := hsuf rprev
                have hdiff : (∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ s.val then c.val.val s else 0) =
                    (∑ s : Fin (n' + 1 + 1), if (n' + 1) - (idx rprev).val.val ≤ s.val then c.val.val s else 0) + c.val.val t := by
                  have htval : (n' + 1) - (idx r).val.val = t.val := by rw [hr_val]; simp [k]; omega
                  have hlt_idx : (idx rprev).val.val < (idx r).val.val :=
                    idx.strictMono (by rw [Fin.lt_def]; dsimp only [rprev]; omega)
                  have ht_lt : t.val < (n' + 1) - (idx rprev).val.val := by omega
                  rw [htval, ← Finset.sum_filter, ← Finset.sum_filter]
                  have hsub : insert t (Finset.univ.filter (fun s : Fin (n' + 1 + 1) => (n' + 1) - (idx rprev).val.val ≤ s.val)) ⊆
                      Finset.univ.filter (fun s : Fin (n' + 1 + 1) => t.val ≤ s.val) := by
                    intro s hs
                    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                    rcases hs with rfl | hle
                    · exact le_refl _
                    · omega
                  rw [add_comm (∑ s ∈ Finset.univ.filter (fun s : Fin (n' + 1 + 1) => (n' + 1) - (idx rprev).val.val ≤ s.val), c.val.val s),
                    ← Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)]
                  symm
                  apply Finset.sum_subset hsub
                  intro s hs hnot
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at hs hnot
                  have hs_gt : t.val < s.val := lt_of_le_of_ne hs (Ne.symm (fun e => hnot.1 (Fin.ext e)))
                  have hs_lt : s.val < (n' + 1) - (idx rprev).val.val := by omega
                  let ks : Fin (n' + 1) := ⟨(n' + 1) - s.val, by omega⟩
                  have hks_eq : (⟨(n' + 1) - ks.val, by omega⟩ : Fin (n' + 1 + 1)) = s := Fin.ext (by simp [ks]; omega)
                  rw [← hks_eq, hrev_iff c ks]
                  by_contra hne
                  have hksSP : ks ∈ SP := Finset.mem_filter.mpr ⟨Finset.mem_univ ks, hne⟩
                  let rs := idx.symm ⟨ks, hksSP⟩
                  have hrs : (idx rs).val = ks := congrArg Subtype.val (idx.apply_symm_apply ⟨ks, hksSP⟩)
                  have h1' : (idx rprev).val < (idx rs).val := by rw [hrs, Fin.lt_def]; dsimp only [ks]; omega
                  have h2' : (idx rs).val < (idx r).val := by rw [hrs, hr_val, Fin.lt_def]; dsimp only [ks, k]; omega
                  have h1'' : rprev < rs := idx.strictMono.lt_iff_lt.mp h1'
                  have h2'' : rs < r := idx.strictMono.lt_iff_lt.mp h2'
                  have hrprev_val : rprev.val = r.val - 1 := rfl
                  rw [Fin.lt_def, hrprev_val] at h1''
                  rw [Fin.lt_def] at h2''
                  omega
                change ((n' + 1) - ∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx r).val.val then c.val.val s else 0) -
                    ((n' + 1) - ∑ s : Fin (n' + 1 + 1), if s.val < (n' + 1) - (idx rprev).val.val then c.val.val s else 0) =
                  c.val.val t
                omega
            · rw [dif_neg hkSP]
              symm
              rw [← hkt, hrev_iff c k]
              simp only [SP, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hkSP
              exact hkSP
        right_inv := fun ⟨j, hj_mono, hj_le⟩ => by
          apply Subtype.ext; funext r; apply Fin.ext
          dsimp only [toJ, fromJ]
          let c := (fromJ ⟨j, hj_mono, hj_le⟩).val.val
          have hc_sum : (∑ t : Fin (n' + 1 + 1), c t) = n' + 1 + 1 := (fromJ ⟨j, hj_mono, hj_le⟩).val.property.1
          have hsuf_eq : (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c t else 0) = (j r).val + 1 := by
            have hj0 : (j ⟨0, hm⟩).val = 0 := by
              have hle := hj_le ⟨0, hm⟩; rw [hidx0] at hle; exact Nat.eq_zero_of_le_zero hle
            have hc_at : ∀ s : Fin m,
                c ⟨(n' + 1) - (idx s).val.val, by omega⟩ =
                  if hs : s.val = 0 then 1 else (j s).val - (j ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩).val := by
              intro s; dsimp only [c, fromJ]
              have hne0 : (n' + 1) - (idx s).val.val ≠ 0 := by have := (idx s).val.isLt; omega
              simp only [dif_neg hne0]
              have hk_eq : (⟨(n' + 1) - ((n' + 1) - (idx s).val.val), by omega⟩ : Fin (n' + 1)) = (idx s).val :=
                Fin.ext (by dsimp only; have := (idx s).val.isLt; omega)
              have hkSP : (⟨(n' + 1) - ((n' + 1) - (idx s).val.val), by omega⟩ : Fin (n' + 1)) ∈ SP := by
                rw [hk_eq]; exact (idx s).property
              simp only [dif_pos hkSP]
              have hsymm : idx.symm ⟨⟨(n' + 1) - ((n' + 1) - (idx s).val.val), by omega⟩, hkSP⟩ = s := by
                apply idx.injective; rw [idx.apply_symm_apply]; exact Subtype.ext hk_eq
              rw [hsymm]
            have hsum_eq : (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c t else 0) =
                ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ≤ r.val),
                  c ⟨(n' + 1) - (idx s).val.val, by omega⟩ := by
              rw [← Finset.sum_filter]
              symm
              refine Finset.sum_bij_ne_zero (fun s _ _ => ⟨(n' + 1) - (idx s).val.val, by omega⟩) ?_ ?_ ?_ ?_
              · intro s hs _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                have hle : (idx s).val.val ≤ (idx r).val.val := idx.monotone hs
                omega
              · intro s₁ _ _ s₂ _ _ heq
                have hval := congrArg Fin.val heq; dsimp only at hval
                have h1 := (idx s₁).val.isLt; have h2 := (idx s₂).val.isLt
                exact idx.injective (Subtype.ext (Fin.ext (by omega)))
              · intro t ht hct
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                have ht0 : t.val ≠ 0 := by have := (idx r).val.isLt; omega
                have hkSP : (⟨(n' + 1) - t.val, by omega⟩ : Fin (n' + 1)) ∈ SP := by
                  by_contra hnot
                  exact hct (by dsimp only [c, fromJ]; rw [dif_neg ht0, dif_neg hnot])
                let s := idx.symm ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩
                have hs_val : (idx s).val.val = (n' + 1) - t.val :=
                  congrArg (fun x => x.val.val) (idx.apply_symm_apply ⟨⟨(n' + 1) - t.val, by omega⟩, hkSP⟩)
                have hs_le : s ≤ r := idx.le_iff_le.mp (show (idx s).val ≤ (idx r).val by rw [Fin.le_def, hs_val]; omega)
                refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs_le⟩, ?_, Fin.ext (by dsimp only; omega)⟩
                have hteq : (⟨(n' + 1) - (idx s).val.val, by omega⟩ : Fin (n' + 1 + 1)) = t :=
                  Fin.ext (by dsimp only; omega)
                rw [hteq]; exact hct
              · intro _ _ _; rfl
            rw [hsum_eq]
            suffices htel : ∀ u : ℕ, ∀ hu : u < m,
                (∑ s ∈ Finset.univ.filter (fun s : Fin m => s.val ≤ u),
                  c ⟨(n' + 1) - (idx s).val.val, by omega⟩) = (j ⟨u, hu⟩).val + 1 from htel r.val r.isLt
            intro u
            induction u with
            | zero =>
              intro hu
              have hfilt : Finset.univ.filter (fun s : Fin m => s.val ≤ 0) = {⟨0, hu⟩} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
                omega
              rw [hfilt, Finset.sum_singleton, hc_at ⟨0, hu⟩]
              simp [hj0]
            | succ u' ih =>
              intro hu
              have hins : Finset.univ.filter (fun s : Fin m => s.val ≤ u' + 1) =
                  insert ⟨u' + 1, hu⟩ (Finset.univ.filter (fun s : Fin m => s.val ≤ u')) := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
                omega
              rw [hins, Finset.sum_insert (by simp), ih (Nat.lt_of_succ_lt hu), hc_at ⟨u' + 1, hu⟩]
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
              have hlt : (j ⟨u', Nat.lt_of_succ_lt hu⟩).val < (j ⟨u' + 1, hu⟩).val :=
                hj_mono (by rw [Fin.lt_def]; simp)
              omega
          have hsplit : (∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c t else 0) +
              (∑ t : Fin (n' + 1 + 1), if (n' + 1) - (idx r).val.val ≤ t.val then c t else 0) = n' + 1 + 1 := by
            calc _ = ∑ t : Fin (n' + 1 + 1), c t := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl ?_
                  intro t _; by_cases h : t.val < (n' + 1) - (idx r).val.val
                  · simp [h, show ¬ (n' + 1) - (idx r).val.val ≤ t.val by omega]
                  · simp [h, show (n' + 1) - (idx r).val.val ≤ t.val by omega]
              _ = n' + 1 + 1 := hc_sum
          change (n' + 1) - (∑ t : Fin (n' + 1 + 1), if t.val < (n' + 1) - (idx r).val.val then c t else 0) = (j r).val
          omega }

/-!
## Part D: Assemble the full chain of equivalences
-/

private lemma fiberC_heq_of_eq {n : ℕ} {P₁ P₂ : Fin n → motzkinSteps} (hP : P₁ = P₂)
    (c₁ : FiberC P₁) (c₂ : FiberC P₂) (hc : c₁.val = c₂.val) : HEq c₁ c₂ := by
  subst hP
  exact heq_of_eq (Subtype.ext hc)

private lemma vhc312Count_eq_motzkinPairCount (n : ℕ) :
    vhc312Count (n + 1) = motzkinPairCount n := by
  classical
  unfold vhc312Count motzkinPairCount
  -- Step 1: VHC(Av_{n+1}(312)) ≃ Σ π : Av_{n+1}(312), {h // IsValidHookConfig π h}
  let e1 : {p : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → Option (Fin (n + 1))) //
      Avoids312 p.1 ∧ IsValidHookConfig p.1 p.2} ≃
      Σ π : {π : Equiv.Perm (Fin (n + 1)) // Avoids312 π},
        {h : Fin (n + 1) → Option (Fin (n + 1)) // IsValidHookConfig π.val h} :=
    { toFun := fun ⟨⟨π, h⟩, h1, h2⟩ => ⟨⟨π, h1⟩, ⟨h, h2⟩⟩
      invFun := fun ⟨⟨π, h1⟩, ⟨h, h2⟩⟩ => ⟨⟨π, h⟩, h1, h2⟩
      left_inv := fun ⟨⟨π, h⟩, h1, h2⟩ => rfl
      right_inv := fun ⟨⟨π, h1⟩, ⟨h, h2⟩⟩ => rfl }
  -- Step 2: Σ π, VHC(π) ≃ Σ π, MotzkinWithDes π
  let e2 : (Σ π : {π : Equiv.Perm (Fin (n + 1)) // Avoids312 π},
        {h : Fin (n + 1) → Option (Fin (n + 1)) // IsValidHookConfig π.val h}) ≃
      (Σ π : {π : Equiv.Perm (Fin (n + 1)) // Avoids312 π}, MotzkinWithDes π.val) :=
    Equiv.sigmaCongrRight (fun π => vhcEquivMotzkinWithDes π.val π.property)
  -- Step 3: Σ π, MotzkinWithDes π ≃ Σ c : DyckCounts (n+1), {M // IsMotzkinPath n M ∧ ∀ i, M i = 1 ↔ c i.succ = 0}
  let e3 : (Σ π : {π : Equiv.Perm (Fin (n + 1)) // Avoids312 π}, MotzkinWithDes π.val) ≃
      Σ c : DyckCounts (n + 1),
        {M : Fin n → motzkinSteps // IsMotzkinPath n M ∧ ∀ i : Fin n, (M i).val = 1 ↔ c.val i.succ = 0} :=
    Equiv.sigmaCongr (perm312EquivDyck (n + 1)) (fun π =>
      { toFun := fun ⟨M, hM, hdes⟩ => ⟨M, hM, fun i => (hdes i).trans (isDescent_iff_permToC_zero π.val π.property i)⟩
        invFun := fun ⟨M, hM, hc⟩ => ⟨M, hM, fun i => (hc i).trans (isDescent_iff_permToC_zero π.val π.property i).symm⟩
        left_inv := fun ⟨M, hM, hdes⟩ => rfl
        right_inv := fun ⟨M, hM, hc⟩ => rfl })
  -- Step 4: Swap Sigma (c, M) -> (P = reverseMotzkin M, c)
  let e4 : (Σ c : DyckCounts (n + 1),
        {M : Fin n → motzkinSteps // IsMotzkinPath n M ∧ ∀ i : Fin n, (M i).val = 1 ↔ c.val i.succ = 0}) ≃
      Σ P : {P : Fin n → motzkinSteps // IsMotzkinPath n P}, FiberC P.val :=
    { toFun := fun ⟨c, ⟨M, hM, hMc⟩⟩ =>
        ⟨⟨reverseMotzkin M, reverseMotzkin_isPath M hM⟩,
         ⟨c, fun i => by rw [reverseMotzkin_invol]; exact hMc i⟩⟩
      invFun := fun ⟨⟨P, hP⟩, ⟨c, hPc⟩⟩ =>
        ⟨c, ⟨reverseMotzkin P, reverseMotzkin_isPath P hP, hPc⟩⟩
      left_inv := fun ⟨c, ⟨M, hM, hMc⟩⟩ => by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext (reverseMotzkin_invol M)))
      right_inv := fun ⟨⟨P, hP⟩, ⟨c, hPc⟩⟩ => by
        refine Sigma.ext (Subtype.ext (reverseMotzkin_invol P)) ?_
        exact fiberC_heq_of_eq (reverseMotzkin_invol P) _ _ rfl }
  -- Step 5: Σ P, FiberC P ≃ Σ P, FiberJ P ≃ Σ P, FiberQ P
  let e5 : (Σ P : {P : Fin n → motzkinSteps // IsMotzkinPath n P}, FiberC P.val) ≃
      Σ P : {P : Fin n → motzkinSteps // IsMotzkinPath n P}, FiberQ P.val :=
    Equiv.sigmaCongrRight (fun P => (fiberCEquivFiberJ P.val P.property).trans
      (fiberQEquivFiberJ P.val P.property).symm)
  -- Step 6: Σ P, FiberQ P ≃ MotzkinPair n
  let e6 : (Σ P : {P : Fin n → motzkinSteps // IsMotzkinPath n P}, FiberQ P.val) ≃ MotzkinPair n :=
    { toFun := fun ⟨⟨P, hP⟩, ⟨Q, hQ, hclass, hbelow⟩⟩ => ⟨⟨P, Q⟩, hP, hQ, hclass.symm, hbelow⟩
      invFun := fun ⟨⟨P, Q⟩, hP, hQ, hclass, hbelow⟩ => ⟨⟨P, hP⟩, ⟨Q, hQ, hclass.symm, hbelow⟩⟩
      left_inv := fun ⟨⟨P, hP⟩, ⟨Q, hQ, hclass, hbelow⟩⟩ => rfl
      right_inv := fun ⟨⟨P, Q⟩, hP, hQ, hclass, hbelow⟩ => rfl }
  exact Nat.card_congr (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))))

private lemma motzkinPairCount_eq_binom_sum (n : ℕ) :
    motzkinPairCount n = ∑ k ∈ Finset.range (n + 1), Nat.choose n k * a151347 k := by
  have h1 : motzkinPairCount n = Nat.card (Walk6 n) :=
    Nat.card_congr (motzkinPairEquivWalk6 n)
  rw [h1, card_walk6_eq_binom_sum n]

end Proof

end OMA.S_oeis_a307786

theorem OMA.solution : type_of% @OMA.S_oeis_a307786.main := by
  intro n
  exact ⟨(OMA.S_oeis_a307786.vhc312Count_eq_motzkinPairCount n).trans
      (OMA.S_oeis_a307786.motzkinPairCount_eq_binom_sum n),
    OMA.S_oeis_a307786.motzkinPairCount_eq_binom_sum n⟩
