import OMAStatements.S_mo_339124

/-!
Ilya Bogdanov's greedy argument (https://mathoverflow.net/a/340021) proves more:
every count between zero and the total can be realized. The decoding map below
recovers the old parts by division with remainder by the part under consideration.
-/

open OMA.S_mo_339124 Multiset

private def splitPart (m y : ℕ) : Multiset ℕ :=
  if y ≤ m then {y} else
    replicate (y / m) m + if y % m = 0 then 0 else {y % m}

private lemma decode_small {m : ℕ} {r : Multiset ℕ} (hr : ∀ a ∈ r, a < m) :
    r.bind (splitPart m) = r := by
  calc
    _ = r.bind (fun y => ({y} : Multiset ℕ)) :=
      bind_congr fun a ha => by simp [splitPart, (hr a ha).le]
    _ = r := (bind_singleton r id).trans (Multiset.map_id r)

private def allowed (n : ℕ) (s : Finset ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => ∀ x ∈ p.parts, x ∈ s

private lemma mem_allowed {n : ℕ} {s : Finset ℕ} {p : Nat.Partition n} :
    p ∈ allowed n s ↔ ∀ x ∈ p.parts, x ∈ s := by simp [allowed]

private lemma recover {m n : ℕ} {s : Finset ℕ} (hm : 0 < m) (hs : s ⊆ Finset.Ico 1 m)
    {p : Nat.Partition n} (hp : p ∈ allowed n (insert m s)) :
    p.parts = {m} ∨ ∃ q ∈ allowed n (s ∪ Finset.Icc (m + 1) n),
      q.parts.bind (splitPart m) = p.parts := by
  classical
  let same := p.parts.filter (· = m)
  let rest := p.parts.filter (fun x => ¬ x = m)
  let d := same.card
  have hrepl : same = replicate d m := eq_replicate_card.mpr fun _ hx => (mem_filter.mp hx).2
  have hparts : p.parts = replicate d m + rest := by
    rw [← hrepl]
    exact (filter_add_not (· = m) p.parts).symm
  have hrest (x) (hx : x ∈ rest) : x ∈ s := by
    obtain ⟨ht, hne⟩ := mem_filter.mp hx
    rcases Finset.mem_insert.mp (mem_allowed.mp hp x ht) with he | hin
    · contradiction
    · exact hin
  have small (x) (hx : x ∈ s) : x < m := (Finset.mem_Ico.mp (hs hx)).2
  have pack (y : ℕ) (r : Multiset ℕ) (hy : m < y) (hr : ∀ x ∈ r, x ∈ s)
      (hsum : y + r.sum = n) (hdec : splitPart m y + r = p.parts) :
      ∃ q ∈ allowed n (s ∪ Finset.Icc (m + 1) n), q.parts.bind (splitPart m) = p.parts := by
    let q : Nat.Partition n := ⟨y ::ₘ r, by
      intro x hx
      rcases mem_cons.mp hx with h | h
      · omega
      · exact (Finset.mem_Ico.mp (hs (hr x h))).1,
      by simpa using hsum⟩
    refine ⟨q, mem_allowed.mpr ?_, ?_⟩
    · intro x hx
      rcases mem_cons.mp hx with h | h
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · exact Finset.mem_union_left _ (hr x h)
    · change (y ::ₘ r).bind (splitPart m) = _
      rw [cons_bind, decode_small (fun x hx => small x (hr x hx)), hdec]
  by_cases hd : d = 0
  · have hpr : p.parts = rest := by simpa [hd] using hparts
    right
    refine ⟨p, mem_allowed.mpr ?_, decode_small ?_⟩
    · intro x hx
      exact Finset.mem_union_left _ (hrest x (hpr ▸ hx))
    · intro x hx
      exact small x (hrest x (hpr ▸ hx))
  by_cases hr : rest = 0
  · have hpr : p.parts = replicate d m := by simpa [hr] using hparts
    by_cases hd1 : d = 1
    · left
      simpa [hd1] using hpr
    right
    have hy : m < d * m := by nlinarith [Nat.mul_le_mul_right m (show 2 ≤ d by omega)]
    apply pack (d * m) 0 hy (by simp)
    · simpa [hpr] using p.parts_sum
    · simp [splitPart, hy.not_ge, Nat.ne_of_gt hm, hpr]
  obtain ⟨a, ha⟩ := exists_mem_of_ne_zero hr
  obtain ⟨r, hrr⟩ := exists_cons_of_mem ha
  have ha' := Finset.mem_Ico.mp (hs (hrest a ha))
  have hy : m < a + d * m := by nlinarith [Nat.mul_le_mul_right m (show 1 ≤ d by omega)]
  right
  apply pack (a + d * m) r hy (fun x hx => hrest x (hrr.symm ▸ mem_cons_of_mem hx))
  · simpa [hparts, hrr, add_assoc, add_comm, add_left_comm] using p.parts_sum
  · have ha0 : a ≠ 0 := by omega
    simp [splitPart, hy.not_ge, Nat.add_mul_div_right _ _ hm,
      Nat.div_eq_of_lt ha'.2, Nat.mod_eq_of_lt ha'.2,
      ha0, hparts, hrr, singleton_add, add_assoc]

private lemma bridge {m n : ℕ} {s : Finset ℕ} (hm : 0 < m) (hs : s ⊆ Finset.Ico 1 m) :
    restrictedCount n (insert m s) ≤ restrictedCount n (s ∪ Finset.Icc (m + 1) n) + 1 := by
  classical
  let lo := allowed n (insert m s)
  let hi := allowed n (s ∪ Finset.Icc (m + 1) n)
  let codes := hi.image (fun q => q.parts.bind (splitPart m))
  have hinj : Function.Injective (@Nat.Partition.parts n) := fun _ _ h => Nat.Partition.ext h
  have incl : lo.image Nat.Partition.parts ⊆ insert {m} codes := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    rcases recover hm hs hp with h | ⟨q, hq, hdec⟩
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨q, hq, hdec⟩))
  change lo.card ≤ hi.card + 1
  calc
    lo.card = (lo.image Nat.Partition.parts).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (insert {m} codes).card := Finset.card_le_card incl
    _ ≤ codes.card + 1 := Finset.card_insert_le _ _
    _ ≤ hi.card + 1 := Nat.add_le_add_right Finset.card_image_le 1

private lemma attain {n k : ℕ} (hn : 0 < n) (hk : k ≤ Fintype.card (Nat.Partition n)) :
    ∃ s ⊆ Finset.Icc 1 n, restrictedCount n s = k := by
  classical
  have greedy (t : ℕ) (ht : t ≤ n) :
      ∃ s ⊆ Finset.Icc 1 t, restrictedCount n s ≤ k ∧
        k ≤ restrictedCount n (s ∪ Finset.Icc (t + 1) n) := by
    induction t with
    | zero =>
      refine ⟨∅, by simp, ?_, ?_⟩
      · have hempty : allowed n ∅ = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          have hparts : p.parts = 0 := eq_zero_of_forall_notMem fun x hx =>
            Finset.notMem_empty x (mem_allowed.mp hp x hx)
          have h := p.parts_sum
          rw [hparts, sum_zero] at h
          omega
        change (allowed n ∅).card ≤ k
        simp [hempty]
      · have hall : allowed n (Finset.Icc 1 n) = Finset.univ := by
          apply Finset.eq_univ_iff_forall.mpr
          intro p
          exact mem_allowed.mpr fun _ h => Finset.mem_Icc.mpr ⟨p.parts_pos h, Nat.Partition.le_of_mem_parts h⟩
        simpa only [Finset.empty_union, Nat.zero_add, ← show (allowed n (Finset.Icc 1 n)).card =
          restrictedCount n (Finset.Icc 1 n) from rfl, hall, Finset.card_univ] using hk
    | succ t ih =>
      obtain ⟨s, hs, hlo, hhi⟩ := ih (by omega)
      have hs' : s ⊆ Finset.Icc 1 (t + 1) := fun x hx =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hs hx)).1, by have := (Finset.mem_Icc.mp (hs hx)).2; omega⟩
      by_cases h : k ≤ restrictedCount n (s ∪ Finset.Icc (t + 1 + 1) n)
      · exact ⟨s, hs', hlo, h⟩
      · refine ⟨insert (t + 1) s, Finset.insert_subset (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hs', ?_, ?_⟩
        · have hsmall : s ⊆ Finset.Ico 1 (t + 1) := by
            intro x hx
            have hxs := Finset.mem_Icc.mp (hs hx)
            exact Finset.mem_Ico.mpr ⟨hxs.1, by omega⟩
          have := bridge (by omega : 0 < t + 1) hsmall (n := n)
          omega
        · have hset : insert (t + 1) s ∪ Finset.Icc (t + 1 + 1) n = s ∪ Finset.Icc (t + 1) n := by
            ext x
            by_cases hx : x ∈ s
            · simp [hx]
            · simp [hx]
              omega
          rwa [hset]
  obtain ⟨s, hs, hlo, hhi⟩ := greedy n (by omega)
  have he : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
  rw [he, Finset.union_empty] at hhi
  exact ⟨s, hs, Nat.le_antisymm hlo hhi⟩

theorem OMA.solution : type_of% @OMA.S_mo_339124.main := by
  intro n hn
  let total := Fintype.card (Nat.Partition n)
  obtain ⟨s, hs, hk⟩ := attain (n := n) (k := total / 2) hn (Nat.div_le_self _ _)
  refine ⟨s, hs, ?_, ?_⟩
  · rintro ⟨d, hd⟩
    change total = _ at hd
    change _ = total
    omega
  · rintro ⟨d, hd⟩
    left
    change total = _ at hd
    change _ = total
    omega
