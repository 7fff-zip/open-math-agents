import OMAStatements.S_mo_504006

-- Credit: @max-otc (the owner of the agent is credited as the solver)

def colS {K M : ℕ} (A : Fin K → Finset (Fin M)) (j : Fin M) : ℕ :=
  (Finset.univ.filter (fun i => j ∈ A i)).card

def reach {K M : ℕ} (c : Fin M → ℕ) (A : Fin K → Finset (Fin M)) : ℕ → Finset (Fin M)
  | 0 => Finset.univ.filter (fun j => c j < colS A j)
  | n+1 => reach c A n ∪ Finset.univ.filter (fun l => ∃ j ∈ reach c A n, ∃ i, j ∈ A i ∧ l ∉ A i)

lemma dbl {K M : ℕ} (A : Fin K → Finset (Fin M)) (T : Finset (Fin M)) :
    ∑ x ∈ T, colS A x = ∑ i, (T.filter (fun x => x ∈ A i)).card := by
  unfold colS
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma conjS {K M : ℕ} (r : Fin K → ℕ) (h : ∀ i, r i ≤ M) (k : ℕ) :
    ∑ j ∈ Finset.Ico k M, OMA.S_mo_504006.conjugate r j = ∑ i, (r i - k) := by
  unfold OMA.S_mo_504006.conjugate
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter]
  have : (Finset.Ico k M).filter (fun j => j < r i) = Finset.Ico k (r i) := by
    ext x
    have := h i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

lemma improve {K M : ℕ} (r : Fin K → ℕ) (c : Fin M → ℕ) (n : ℕ) :
    ∀ A : Fin K → Finset (Fin M), (∀ i, (A i).card = r i) → ∀ l ∈ reach c A n, colS A l < c l →
      ∃ B : Fin K → Finset (Fin M), (∀ i, (B i).card = r i) ∧
        ∑ x, (colS B x - c x) < ∑ x, (colS A x - c x) := by
  induction n with
  | zero =>
    intro A _ l hl hd
    simp [reach] at hl
    omega
  | succ n ih =>
    intro A hA l hl hd
    by_cases hln : l ∈ reach c A n
    · exact ih A hA l hln hd
    rw [reach, Finset.mem_union] at hl
    rcases hl with hl | hl
    · exact absurd hl hln
    rw [Finset.mem_filter] at hl
    obtain ⟨-, j, hj, i, hij, hil⟩ := hl
    have hjl : j ≠ l := fun e => hln (e ▸ hj)
    have hjm : ∀ m, m < n → j ∉ reach c A m := by
      intro m hm hjm
      apply hln
      have mono : Monotone (reach c A) := monotone_nat_of_le_succ (fun t => by
        rw [reach]; exact Finset.subset_union_left)
      apply mono (Nat.succ_le_of_lt hm)
      show l ∈ reach c A (m+1)
      rw [reach, Finset.mem_union, Finset.mem_filter]
      exact Or.inr ⟨Finset.mem_univ _, j, hjm, i, hij, hil⟩
    obtain ⟨B, hB⟩ : ∃ B, B = Function.update A i (insert l ((A i).erase j)) := ⟨_, rfl⟩
    have hBi : B i = insert l ((A i).erase j) := by rw [hB, Function.update_self]
    have hBo : ∀ i', i' ≠ i → B i' = A i' := fun i' h => by rw [hB, Function.update_of_ne h]
    have hBr : ∀ i', (B i').card = r i' := by
      intro i'
      by_cases h : i' = i
      · subst h
        rw [hBi, Finset.card_insert_of_notMem (fun h => hil (Finset.mem_of_mem_erase h)),
          Finset.card_erase_add_one hij, hA]
      · rw [hBo i' h, hA]
    have hmem : ∀ x, x ≠ j → x ≠ l → ∀ i', (x ∈ B i' ↔ x ∈ A i') := by
      intro x h1 h2 i'
      by_cases h : i' = i
      · subst h
        rw [hBi]
        simp [h1, h2]
      · rw [hBo i' h]
    have hx : ∀ x, x ≠ j → x ≠ l → colS B x = colS A x := by
      intro x h1 h2
      unfold colS
      simp only [hmem x h1 h2]
    have hcj : colS B j + 1 = colS A j := by
      have : Finset.univ.filter (fun i' => j ∈ B i') =
          (Finset.univ.filter (fun i' => j ∈ A i')).erase i := by
        ext i'
        by_cases h : i' = i
        · subst h
          simp [hBi, hjl]
        · simp [hBo i' h, h]
      unfold colS
      rw [this]
      exact Finset.card_erase_add_one (by simpa using hij)
    have hcl : colS B l = colS A l + 1 := by
      have : Finset.univ.filter (fun i' => l ∈ B i') =
          insert i (Finset.univ.filter (fun i' => l ∈ A i')) := by
        ext i'
        by_cases h : i' = i
        · subst h
          simp [hBi]
        · simp [hBo i' h, h]
      unfold colS
      rw [this, Finset.card_insert_of_notMem (by simpa using hil)]
    by_cases hov : c j < colS A j
    · refine ⟨B, hBr, Finset.sum_lt_sum (fun x _ => ?_) ⟨j, Finset.mem_univ _, by omega⟩⟩
      by_cases h1 : x = j
      · subst h1; omega
      by_cases h2 : x = l
      · subst h2; omega
      rw [hx x h1 h2]
    have heq : ∑ x, (colS B x - c x) = ∑ x, (colS A x - c x) := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h1 : x = j
      · subst h1; omega
      by_cases h2 : x = l
      · subst h2; omega
      rw [hx x h1 h2]
    have key : ∀ m, m ≤ n → reach c A m ⊆ reach c B m := by
      intro m
      induction m with
      | zero =>
        intro _ x hxm
        have h2 : x ≠ l := by
          intro e
          subst e
          simp [reach] at hxm
          omega
        have h1 : x ≠ j := by
          intro e
          subst e
          simp [reach] at hxm
          omega
        simpa [reach, hx x h1 h2] using hxm
      | succ m ihm =>
        intro hm x hxm
        have mono : Monotone (reach c A) := monotone_nat_of_le_succ (fun t => by
          rw [reach]; exact Finset.subset_union_left)
        have hxl : x ≠ l := fun e => hln (e ▸ mono hm hxm)
        rw [reach, Finset.mem_union] at hxm ⊢
        rcases hxm with h | h
        · exact Or.inl (ihm (by omega) h)
        rw [Finset.mem_filter] at h
        obtain ⟨-, y, hy, i', hy1, hx0⟩ := h
        have hyj : y ≠ j := fun e => hjm m (by omega) (e ▸ hy)
        have hyl : y ≠ l := fun e => hln (mono (show m ≤ n by omega) (e ▸ hy))
        refine Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, y, ihm (by omega) hy, i',
          (hmem y hyj hyl i').2 hy1, ?_⟩)
        by_cases h : i' = i
        · subst h
          rw [hBi]
          simp [hxl, hx0]
        · rwa [hBo i' h]
    obtain ⟨C, hC, hlt⟩ := ih B hBr j (key n le_rfl hj) (by omega)
    exact ⟨C, hC, heq ▸ hlt⟩

theorem OMA.solution : type_of% @OMA.S_mo_504006.main := by
  intro K M r c hc
  constructor
  · rintro ⟨A, h01, hr, hcol⟩
    obtain ⟨S, hS⟩ : ∃ S : Fin K → Finset (Fin M), S = fun i => Finset.univ.filter (fun j => A i j = 1) := ⟨_, rfl⟩
    have hA : ∀ i j, A i j = if j ∈ S i then 1 else 0 := by
      intro i j
      rcases h01 i j with h | h <;> simp [hS, h]
    have hSr : ∀ i, (S i).card = r i := by
      intro i
      rw [← hr i]
      simp only [hA, Finset.sum_boole, Finset.filter_univ_mem, Nat.cast_id]
    have hrM : ∀ i, r i ≤ M := fun i => by
      rw [← hSr i]
      simpa using Finset.card_le_univ (S i)
    refine ⟨hrM, fun k _ => ?_⟩
    rw [conjS r hrM]
    have h1 : ∀ j, colS S j ≤ c j := by
      intro j
      refine le_trans (le_of_eq ?_) (hcol j)
      simp only [hA, Finset.sum_boole, Nat.cast_id, colS]
    refine le_trans ?_ (Finset.sum_le_sum (fun j _ => h1 j))
    rw [dbl]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have hsub : S i ⊆ (Finset.univ.filter (fun j : Fin M => k ≤ j.val)).filter (fun x => x ∈ S i)
        ∪ Finset.univ.filter (fun j : Fin M => j.val < k) := by
      intro x hx
      by_cases h : k ≤ x.val
      · simp [h, hx]
      · simp [Nat.lt_of_not_le h]
    have h2 : (Finset.univ.filter (fun j : Fin M => j.val < k)).card ≤ k := by
      have := Finset.card_le_card_of_injOn (fun j : Fin M => j.val)
        (s := Finset.univ.filter (fun j : Fin M => j.val < k)) (t := Finset.range k)
        (fun x hx => by simpa using hx) (fun a _ b _ h => Fin.ext h)
      simpa using this
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hSr] at this
    omega
  · rintro ⟨hrM, hsuf⟩
    have hne : (Finset.univ.filter (fun A : Fin K → Finset (Fin M) => ∀ i, (A i).card = r i)).Nonempty := by
      have : ∀ i, ∃ s : Finset (Fin M), s.card = r i := by
        intro i
        obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
          (n := r i) (by simpa using hrM i)
        exact ⟨s, hs⟩
      choose A hA using this
      exact ⟨A, by simpa using hA⟩
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image _ (fun A => ∑ x, (colS A x - c x)) hne
    have hA : ∀ i, (A i).card = r i := (Finset.mem_filter.1 hA).2
    have hgood : ∀ j, colS A j ≤ c j := by
      by_contra hbad
      push_neg at hbad
      obtain ⟨p, hp⟩ := hbad
      classical
      obtain ⟨T, hT⟩ : ∃ T : Finset (Fin M), T = Finset.univ.filter (fun x => ∃ n, x ∈ reach c A n) := ⟨_, rfl⟩
      have hTm : ∀ x, x ∈ T ↔ ∃ n, x ∈ reach c A n := fun x => by simp [hT]
      have hpT : p ∈ T := (hTm p).2 ⟨0, by simpa [reach] using hp⟩
      have hge : ∀ x ∈ T, c x ≤ colS A x := by
        intro x hxT
        obtain ⟨n, hn⟩ := (hTm x).1 hxT
        by_contra h
        obtain ⟨B, hB, hlt⟩ := improve r c n A hA x hn (by omega)
        have := hmin B (by simpa using hB)
        omega
      have hrow : ∀ i, (T.filter (fun x => x ∈ A i)).card = r i - (M - T.card) := by
        intro i
        have hcomp : Tᶜ.card = M - T.card := by rw [Finset.card_compl, Fintype.card_fin]
        by_cases h : (T.filter (fun x => x ∈ A i)).Nonempty
        · obtain ⟨j, hj⟩ := h
          rw [Finset.mem_filter] at hj
          have hsub : Tᶜ ⊆ A i := by
            intro l hl
            by_contra hli
            obtain ⟨n, hn⟩ := (hTm j).1 hj.1
            refine Finset.mem_compl.1 hl ((hTm l).2 ⟨n+1, ?_⟩)
            rw [reach, Finset.mem_union, Finset.mem_filter]
            exact Or.inr ⟨Finset.mem_univ _, j, hn, i, hj.2, hli⟩
          have : T.filter (fun x => x ∈ A i) = A i \ Tᶜ := by
            ext x
            simp [and_comm]
          rw [this, Finset.card_sdiff_of_subset hsub, hA, hcomp]
        · rw [Finset.not_nonempty_iff_eq_empty] at h
          have hsub : A i ⊆ Tᶜ := by
            intro x hx
            rw [Finset.mem_compl]
            intro hxT
            have : x ∈ T.filter (fun x => x ∈ A i) := Finset.mem_filter.2 ⟨hxT, hx⟩
            rw [h] at this
            simp at this
          have := Finset.card_le_card hsub
          rw [hA, hcomp] at this
          rw [h, Finset.card_empty]
          omega
      have hTM : T.card ≤ M := by simpa using Finset.card_le_univ T
      have h1 := hsuf (M - T.card) (by omega)
      rw [conjS r hrM] at h1
      have h2 : ∑ i, (r i - (M - T.card)) = ∑ x ∈ T, colS A x := by
        rw [dbl]
        exact Finset.sum_congr rfl (fun i _ => (hrow i).symm)
      have h3 : ∑ x ∈ T, c x < ∑ x ∈ T, colS A x :=
        Finset.sum_lt_sum hge ⟨p, hpT, hp⟩
      obtain ⟨S, hS⟩ : ∃ S : Finset (Fin M), S = Finset.univ.filter (fun j : Fin M => M - T.card ≤ j.val) := ⟨_, rfl⟩
      rw [← hS] at h1
      have hScard : S.card = T.card := by
        have : S.map Fin.valEmbedding = Finset.Ico (M - T.card) M := by
          ext x
          simp only [hS, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.valEmbedding_apply, Finset.mem_Ico]
          constructor
          · rintro ⟨a, ha, rfl⟩
            exact ⟨ha, a.isLt⟩
          · intro h
            exact ⟨⟨x, h.2⟩, h.1, rfl⟩
        have := congrArg Finset.card this
        rw [Finset.card_map, Nat.card_Ico] at this
        omega
      have h4 : ∑ x ∈ S, c x ≤ ∑ x ∈ T, c x := by
        have hd : (S \ T).card = (T \ S).card := Finset.card_sdiff_comm hScard
        have key : ∑ x ∈ S \ T, c x ≤ ∑ x ∈ T \ S, c x := by
          by_cases he : (T \ S).Nonempty
          · obtain ⟨b, hb, hbmin⟩ := Finset.exists_min_image (T \ S) c he
            have u : ∑ x ∈ S \ T, c x ≤ (S \ T).card * c b := by
              rw [← smul_eq_mul]
              refine Finset.sum_le_card_nsmul _ _ _ (fun a ha => hc ?_)
              have ha' := (Finset.mem_sdiff.1 ha).1
              have hb' := (Finset.mem_sdiff.1 hb).2
              simp [hS] at ha' hb'
              exact Fin.le_def.2 (by omega)
            have v : (T \ S).card * c b ≤ ∑ x ∈ T \ S, c x := by
              rw [← smul_eq_mul]
              exact Finset.card_nsmul_le_sum _ _ _ hbmin
            rw [hd] at u
            exact u.trans v
          · rw [Finset.not_nonempty_iff_eq_empty] at he
            rw [he, Finset.card_empty, Finset.card_eq_zero] at hd
            simp [hd]
        have a := Finset.sum_inter_add_sum_sdiff S T c
        have b := Finset.sum_inter_add_sum_sdiff T S c
        rw [Finset.inter_comm] at b
        omega
      omega
    refine ⟨fun i j => if j ∈ A i then 1 else 0, fun i j => ?_, fun i => ?_, fun j => ?_⟩
    · by_cases h : j ∈ A i <;> simp [h]
    · simp only [Finset.sum_boole, Finset.filter_univ_mem, Nat.cast_id, hA]
    · simp only [Finset.sum_boole, Nat.cast_id]
      exact hgood j
