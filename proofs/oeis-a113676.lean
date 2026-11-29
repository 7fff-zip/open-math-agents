import OMAStatements.S_oeis_a113676

open OMA.S_oeis_a113676

private abbrev L (k : Nat) := (levinePrefix k).length

private theorem deploy_length (s : Nat) (xs : List Nat) :
    (deploy s xs).length = xs.sum := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp [deploy, ih]

private theorem deploy_append (s : Nat) (xs ys : List Nat) :
    deploy s (xs ++ ys) = deploy s xs ++ deploy (s + xs.length) ys := by
  induction xs generalizing s with
  | nil => simp [deploy]
  | cons x xs ih => simp [deploy, ih, List.append_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem deploy_pos (s : Nat) (xs : List Nat) (hs : 0 < s) :
    ∀ x ∈ deploy s xs, 0 < x := by
  induction xs generalizing s with
  | nil => simp [deploy]
  | cons a xs ih =>
    intro x hx
    simp only [deploy, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | hx
    · exact hs
    · exact ih (s + 1) (by omega) x hx

private theorem prefix_pos (k : Nat) : ∀ x ∈ levinePrefix k, 0 < x := by
  cases k with
  | zero => simp [levinePrefix]
  | succ k => exact deploy_pos 1 _ (by decide)

private theorem length_succ (k : Nat) : L (k + 1) = (levinePrefix k).sum :=
  deploy_length 1 _

private theorem prefix_step (k : Nat) :
    levinePrefix k <+: levinePrefix (k + 1) ∧ L k < L (k + 1) := by
  induction k with
  | zero => exact ⟨⟨[2], rfl⟩, by decide⟩
  | succ k ih =>
    obtain ⟨⟨ys, he⟩, hlt⟩ := ih
    have hlen : L (k + 1) = L k + ys.length := by
      simpa only [List.length_append] using (congrArg List.length he).symm
    have hsum : 0 < ys.sum := by
      cases ys with
      | nil => simp at hlen; omega
      | cons y ys =>
        apply List.sum_pos_iff_exists_pos_nat.mpr
        refine ⟨y, by simp, prefix_pos (k + 1) y ?_⟩
        rw [← he]
        simp
    have he' : levinePrefix (k + 2) =
        levinePrefix (k + 1) ++ deploy (1 + L k) ys := by
      change deploy 1 (levinePrefix (k + 1)) = _
      conv_lhs => rw [← he, deploy_append]
      rfl
    refine ⟨⟨_, he'.symm⟩, ?_⟩
    have := congrArg List.length he'
    simp only [List.length_append, deploy_length] at this
    change L (k + 1 + 1) = L (k + 1) + ys.sum at this
    omega

private theorem prefix_mono {a b : Nat} (hab : a ≤ b) :
    levinePrefix a <+: levinePrefix b := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨[], List.append_nil _⟩
  | succ b _ ih => exact ih.trans (prefix_step b).1

private theorem index_lt (i : Nat) : i < L i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have := (prefix_step i).2
    omega

private theorem golomb_get (k i : Nat) (hi : i < L k) :
    golomb i = (levinePrefix k)[i] := by
  rcases le_total i k with h | h
  · have hp := List.prefix_iff_getElem?.mp (prefix_mono h) i (index_lt i)
    rw [List.getElem?_eq_getElem hi] at hp
    simpa [golomb, List.getElem?_eq_getElem (index_lt i)] using (Option.some.inj hp).symm
  · simp [golomb, List.prefix_iff_getElem?.mp (prefix_mono h) i hi]

private theorem segment_suffix {k : Nat} {xs ys : List Nat}
    (h : xs ++ ys = levinePrefix k) : OMA.S_oeis_a113676.segment xs.length ys.length = ys := by
  apply List.ext_getElem
  · simp [OMA.S_oeis_a113676.segment]
  · intro i hi hj
    have hb : xs.length + i < L k := by
      change xs.length + i < (levinePrefix k).length
      rw [← h, List.length_append]
      omega
    simp only [OMA.S_oeis_a113676.segment, List.getElem_map, List.getElem_range]
    rw [golomb_get k _ hb]
    simp [← h, List.getElem_append_right]

private theorem state_split (k : Nat) :
    (state k).1 = L k ∧ levinePrefix k ++ (state k).2 = levinePrefix (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hstart, hsplit⟩ := ih
    obtain ⟨ys, hy⟩ := (prefix_step (k + 1)).1
    have hend : L k + (state k).2.length = L (k + 1) := by
      simpa only [List.length_append] using congrArg List.length hsplit
    have hsum : (state k).2.sum = ys.length := by
      have hs := congrArg List.sum hsplit
      have hl := congrArg List.length hy
      simp only [List.sum_append, ← length_succ] at hs
      simp only [List.length_append] at hl
      change L (k + 1) + ys.length = L (k + 1 + 1) at hl
      omega
    have hsegment := segment_suffix hy
    change (state k).1 + (state k).2.length = L (k + 1) ∧
      levinePrefix (k + 1) ++
        OMA.S_oeis_a113676.segment ((state k).1 + (state k).2.length) (state k).2.sum =
          levinePrefix (k + 2)
    rw [hstart, hend, hsum, hsegment, hy]
    exact ⟨rfl, rfl⟩

private theorem deploy_last (s : Nat) (xs : List Nat) (hne : xs ≠ [])
    (hp : ∀ x ∈ xs, 0 < x) :
    (deploy s xs).getLast? = some (s + xs.length - 1) := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hx : x ≠ 0 := Nat.ne_of_gt (hp x (by simp))
      simp [deploy, List.getLast?_replicate, hx]
    | cons y ys =>
      have ht := ih (s + 1) (by simp) (fun a ha => hp a (by simp [ha]))
      change (List.replicate x s ++ deploy (s + 1) (y :: ys)).getLast? = _
      rw [List.getLast?_append, ht]
      change some (s + 1 + (y :: ys).length - 1) = _
      congr 1
      simp only [List.length_cons]
      omega

private theorem levine_length (k : Nat) : levine (k + 3) = L k := by
  change (deploy 1 (levinePrefix k)).getLastD 0 = L k
  have hk := index_lt k
  have hne : levinePrefix k ≠ [] := by
    intro he
    change k < (levinePrefix k).length at hk
    simp [he] at hk
  simp [deploy_last 1 _ hne (prefix_pos k)]

theorem OMA.solution : type_of% @OMA.S_oeis_a113676.main := by
  refine ⟨?_, rfl, ?_⟩
  · intro k
    have hs := congrArg List.length (state_split k).2
    simp only [List.length_append] at hs
    change (state k).2.length + levine (k + 3) = levine (k + 4)
    rw [levine_length k, levine_length (k + 1), Nat.add_comm]
    exact hs
  · intro k
    have hs := (state_split k).2
    have hl := congrArg List.length hs
    simp only [List.length_append] at hl
    change L k + (state k).2.length = L (k + 1) at hl
    have hg := (prefix_step k).2
    have hne : (state k).2 ≠ [] := by
      intro he
      simp [he] at hl
      omega
    change (state k).2.getLastD 0 = (levinePrefix (k + 1)).getLastD 0
    rw [← hs]
    simp [List.getLast?_append_of_ne_nil _ hne]
