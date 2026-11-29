import OMAStatements.S_mo_188431

open OMA.S_mo_188431

private theorem word_add (c : Bool) (p : Profile) :
    word (addColor c p) = c :: word p := by
  cases p with
  | nil => rfl
  | cons h p =>
    obtain ⟨d, n⟩ := h
    by_cases hc : c = d
    · subst d
      simp [addColor, word, List.replicate_succ]
    · simp [addColor, word, hc, List.replicate_succ]

private theorem word_runs (w : List Bool) : word (runs w) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => simpa [runs, word_add] using congrArg (List.cons c) ih

private theorem valid_add (c : Bool) (p : Profile) (hp : valid p) :
    valid (addColor c p) := by
  cases p with
  | nil => simp [addColor, valid]
  | cons h p =>
    obtain ⟨d, n⟩ := h
    by_cases hc : c = d
    · subst d
      simp only [addColor, valid] at hp ⊢
      exact ⟨by omega, hp.2.1, hp.2.2⟩
    · have hcd : d = !c := by cases c <;> cases d <;> simp_all
      simpa [addColor, hc, valid, hcd] using hp

private theorem valid_runs (w : List Bool) : valid (runs w) := by
  induction w with
  | nil => trivial
  | cons c w ih => exact valid_add c (runs w) ih

private theorem runs_word (p : Profile) (hp : valid p) : runs (word p) = p := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    obtain ⟨c, n⟩ := h
    obtain ⟨hn, ha, hp'⟩ := hp
    have aux : ∀ k : ℕ, runs (List.replicate (k + 1) c ++ word p) = (c, k + 1) :: p := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.zero_add, List.replicate_succ, List.replicate_zero,
          List.cons_append, List.nil_append, runs, ih hp']
        cases p with
        | nil => rfl
        | cons h p =>
          obtain ⟨d, m⟩ := h
          have hd : d = !c := ha (d, m) (by simp)
          have hcd : c ≠ d := by cases c <;> simp_all
          simp [addColor, hcd]
      | succ k hk =>
        rw [List.replicate_succ, List.cons_append]
        simp [runs, hk, addColor]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact aux k

private theorem mem_binary (w : List Bool) (n : ℕ) :
    w ∈ binaryWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [binaryWords]
  | succ n ih =>
    cases w with
    | nil => simp [binaryWords]
    | cons c w =>
      cases c <;> simp [binaryWords, Finset.mem_union, Finset.mem_image, ih]

private theorem bool_counts (w : List Bool) :
    w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp <;> omega

private theorem mem_draws (w : List Bool) (r b : ℕ) :
    w ∈ draws r b ↔ w.count true = r ∧ w.count false = b := by
  simp only [draws, Finset.mem_filter, mem_binary]
  constructor
  · exact And.right
  · rintro ⟨hr, hb⟩
    exact ⟨by rw [← hr, ← hb, bool_counts], hr, hb⟩

private theorem mem_profiles (m r b : ℕ) (c : Bool) (p : Profile) :
    p ∈ profiles m r b c ↔ valid p ∧ p.length = m ∧
      (word p).count true = r ∧ (word p).count false = b ∧ (∀ h ∈ p.head?, h.1 = c) := by
  induction m generalizing r b c p with
  | zero =>
    cases p <;> by_cases he : r = 0 ∧ b = 0 <;> simp [profiles, valid, word, he]
    exact fun h₁ h₂ => he ⟨h₁.symm, h₂.symm⟩
  | succ m ih =>
    cases p with
    | nil => simp [profiles, Finset.mem_image]
    | cons head p =>
      obtain ⟨d, n⟩ := head
      simp only [profiles, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
        Prod.mk.injEq, List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff,
        valid, word, List.count_append, List.count_replicate, List.head?_cons, Option.mem_def, Option.some.injEq,
        forall_eq']
      constructor
      · rintro ⟨k, ⟨hpos, hbound⟩, q, hq, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨hv, hm, hr, hb, hc⟩ := (ih _ _ _ q).mp hq
        refine ⟨⟨hpos, hc, hv⟩, hm, ?_, ?_, rfl⟩
        all_goals cases c <;> simp_all
      · rintro ⟨⟨hpos, hc, hv⟩, hm, hr, hb, rfl⟩
        refine ⟨n, ⟨hpos, ?_⟩, p, ?_, ⟨rfl, rfl⟩, rfl⟩
        · cases d <;> simp_all <;> omega
        · apply (ih _ _ _ p).mpr
          refine ⟨hv, hm, ?_, ?_, hc⟩
          all_goals cases d <;> simp_all
          all_goals omega

private theorem images_conditioned (m r b : ℕ) :
    (conditioned m r b).image runs = allProfiles m r b := by
  ext p
  simp only [conditioned, Finset.mem_image, Finset.mem_filter, mem_draws,
    allProfiles, Finset.mem_union, mem_profiles]
  constructor
  · rintro ⟨w, ⟨⟨hr, hb⟩, hm⟩, rfl⟩
    have h₁ : (word (runs w)).count true = r := by rwa [word_runs]
    have h₂ : (word (runs w)).count false = b := by rwa [word_runs]
    have head : ∃ c : Bool, ∀ h ∈ (runs w).head?, h.1 = c := by
      cases hrw : runs w with
      | nil => exact ⟨false, by simp⟩
      | cons q p => exact ⟨q.1, by simp⟩
    obtain ⟨c, hc⟩ := head
    cases c
    · exact Or.inl ⟨valid_runs w, hm, h₁, h₂, hc⟩
    · exact Or.inr ⟨valid_runs w, hm, h₁, h₂, hc⟩
  · rintro (⟨hv, hm, hr, hb, _⟩ | ⟨hv, hm, hr, hb, _⟩) <;>
      exact ⟨word p, ⟨⟨hr, hb⟩,
        (congrArg List.length (runs_word p hv)).trans hm⟩, runs_word p hv⟩

private theorem starts_card (m r b : ℕ) (c : Bool) :
    (profiles m r b c).card = countStart m r b c := by
  induction m generalizing r b c with
  | zero => by_cases h : r = 0 ∧ b = 0 <;> simp [profiles, countStart, h]
  | succ m ih =>
    rw [profiles, countStart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.card_image_of_injective _ List.cons_injective, ih]
    · intro k _ l _ hkl
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
      rintro p ⟨q, _, rfl⟩ ⟨q', _, he⟩
      exact hkl (Prod.mk.inj (List.cons.inj he).1).2.symm

private theorem count_all (m r b : ℕ) :
    (allProfiles m r b).card = countRuns m r b := by
  cases m with
  | zero => by_cases h : r = 0 ∧ b = 0 <;> simp [allProfiles, profiles, countRuns, countStart, h]
  | succ m =>
    have hd : Disjoint (profiles (m + 1) r b false) (profiles (m + 1) r b true) := by
      rw [Finset.disjoint_left]
      intro p hp hp'
      obtain ⟨_, hm, _, _, ha⟩ := (mem_profiles _ _ _ _ _).mp hp
      obtain ⟨_, _, _, _, hb⟩ := (mem_profiles _ _ _ _ _).mp hp'
      cases p with
      | nil => simp at hm
      | cons h p => simpa using (ha h (by simp)).symm.trans (hb h (by simp))
    rw [allProfiles, Finset.card_union_of_disjoint hd, starts_card, starts_card]
    simp [countRuns]

private theorem run_length_le (w : List Bool) : (runs w).length ≤ w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have step (p : Profile) : (addColor c p).length ≤ p.length + 1 := by
      cases p with
      | nil => simp [addColor]
      | cons h p =>
        obtain ⟨d, n⟩ := h
        by_cases hc : c = d <;> simp [addColor, hc]
    exact (step (runs w)).trans (Nat.succ_le_succ ih)

theorem OMA.solution : type_of% @OMA.S_mo_188431.main := by
  intro r b
  have injective : Function.Injective runs := fun _ _ h =>
    by simpa only [word_runs] using congrArg word h
  have card (m : ℕ) : (conditioned m r b).card = countRuns m r b := by
    rw [← count_all, ← images_conditioned, Finset.card_image_of_injective _ injective]
  refine ⟨injective, fun m => ⟨card m, images_conditioned m r b⟩, ?_⟩
  have hm (w : List Bool) (hw : w ∈ draws r b) :
      (runs w).length ∈ Finset.range (r + b + 1) := by
    obtain ⟨hr, hb⟩ := (mem_draws w r b).mp hw
    have hlen : w.length = r + b := by rw [← bool_counts, hr, hb]
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le ((run_length_le w).trans_eq hlen)
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun w => (runs w).length)]
  apply Finset.sum_congr rfl
  intro m _
  change (∑ w ∈ conditioned m r b, (runs w).length) = countRuns m r b * m
  calc
    _ = ∑ _w ∈ conditioned m r b, m := by
      apply Finset.sum_congr rfl
      intro w hw
      exact (Finset.mem_filter.mp hw).2
    _ = _ := by simp [Finset.sum_const, card]
