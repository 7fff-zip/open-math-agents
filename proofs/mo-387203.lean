import OMAStatements.S_mo_387203

namespace Sonnet387203

open OMA.S_mo_387203

theorem sums_mem (l : List Vec) (c : Vec) : c ∈ sums l ↔ ∃ s : List Vec, s.Sublist l ∧ s.sum = c := by
  induction l generalizing c with
  | nil => simp [sums, List.sublist_nil, eq_comm]
  | cons a l ih =>
    simp only [sums, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
      · exact ⟨s, hs.cons _, rfl⟩
      · exact ⟨a :: s, hs.cons_cons _, by simp⟩
    · rintro ⟨s, hs, rfl⟩
      cases hs with
      | cons _ h => exact Or.inl ⟨s, h, rfl⟩
      | cons_cons _ h => exact Or.inr ⟨_, ⟨_, h, rfl⟩, by simp⟩

theorem sums_length (l : List Vec) : (sums l).length = 2 ^ l.length := by
  induction l with
  | nil => simp [sums]
  | cons a l ih => simp [sums, ih, pow_succ]; ring

theorem tree_contains (l : List Vec) (x : Vec) :
    (Std.TreeSet.ofList l lexOrd.compare).contains x = true ↔ x ∈ l := by
  rw [Std.TreeSet.contains_ofList]
  simp

theorem comp_exists (l : List Vec) (s : List Vec) (h : s.Sublist l) :
    ∃ s' : List Vec, s'.Sublist l ∧ s.sum + s'.sum = l.sum := by
  induction h with
  | slnil => exact ⟨[], .slnil, by simp⟩
  | cons a _ ih =>
    obtain ⟨s', h1, h2⟩ := ih
    exact ⟨a :: s', h1.cons_cons _, by simp; rw [← h2]; abel⟩
  | cons_cons a _ ih =>
    obtain ⟨s', h1, h2⟩ := ih
    exact ⟨s', h1.cons _, by simp; rw [← h2]; abel⟩

theorem part1 (v : List Vec) (c : Vec) : query v c = true ↔ reaches v c := by
  unfold query
  simp only [List.any_eq_true, tree_contains, sums_mem]
  constructor
  · rintro ⟨y, ⟨s2, h2, rfl⟩, s1, h1, h⟩
    refine ⟨s1 ++ s2, ?_, ?_⟩
    · have := h1.append h2
      simpa using this
    · simp [h]
  · rintro ⟨s, hs, rfl⟩
    rw [← List.take_append_drop (v.length / 2) v] at hs
    obtain ⟨r1, r2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hs
    refine ⟨r2.sum, ⟨r2, h2, rfl⟩, r1, h1, ?_⟩
    simp

theorem part3 (v : List Vec) : reaches v (vert v) ↔ reaches v (horiz v) := by
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨s', h1, h2⟩ := comp_exists v s hs
    refine ⟨s', h1, ?_⟩
    have e1 : s.sum.1 = 0 := by rw [h]; rfl
    have e2 : s.sum.2 = v.sum.2 := by rw [h]; rfl
    have f1 := congrArg Prod.fst h2
    have f2 := congrArg Prod.snd h2
    simp only [Prod.fst_add, Prod.snd_add] at f1 f2
    ext <;> simp [horiz] <;> omega
  · rintro ⟨s, hs, h⟩
    obtain ⟨s', h1, h2⟩ := comp_exists v s hs
    refine ⟨s', h1, ?_⟩
    have e1 : s.sum.1 = v.sum.1 := by rw [h]; rfl
    have e2 : s.sum.2 = 0 := by rw [h]; rfl
    have f1 := congrArg Prod.fst h2
    have f2 := congrArg Prod.snd h2
    simp only [Prod.fst_add, Prod.snd_add] at f1 f2
    ext <;> simp [vert] <;> omega

theorem reaches_cons (a : Vec) (l : List Vec) (c : Vec) :
    reaches (a :: l) c ↔ reaches l c ∨ reaches l (c - a) := by
  unfold reaches
  simp only [List.sublist_cons_iff]
  constructor
  · rintro ⟨s, hs | ⟨r, rfl, hr⟩, h⟩
    · exact Or.inl ⟨s, hs, h⟩
    · exact Or.inr ⟨r, hr, by simp at h; rw [← h]; abel⟩
  · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
    · exact ⟨s, Or.inl hs, h⟩
    · exact ⟨a :: s, Or.inr ⟨s, rfl, hs⟩, by simp [h]⟩

theorem map_sum (l : List ℤ) : (l.map (fun x => ((x, 0) : Vec))).sum = (l.sum, 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem reaches_map (v : List ℤ) (a b : ℤ) :
    reaches (v.map (fun x => ((x, 0) : Vec))) (a, b) ↔ b = 0 ∧ reaches v a := by
  unfold reaches
  simp only [List.sublist_map_iff]
  constructor
  · rintro ⟨s, ⟨r, hr, rfl⟩, h⟩
    rw [map_sum] at h
    simp only [Prod.mk.injEq] at h
    exact ⟨h.2.symm, r, hr, h.1⟩
  · rintro ⟨rfl, r, hr, h⟩
    exact ⟨_, ⟨r, hr, rfl⟩, by rw [map_sum, h]⟩

theorem part4 (v : List ℤ) (t : ℤ) : (v.Nodup → (encode v t).Nodup) ∧
      (reaches v t ↔ reaches (encode v t) (vert (encode v t))) ∧
      (reaches v t ↔ reaches (encode v t) (horiz (encode v t))) := by
  have hv : vert (encode v t) = (0, 1) := by
    simp [vert, encode, map_sum]
  have h1 : reaches v t ↔ reaches (encode v t) (vert (encode v t)) := by
    rw [hv]
    unfold encode
    rw [reaches_cons]
    have : ((0 : ℤ), (1 : ℤ)) - (-t, 1) = (t, 0) := by ext <;> simp
    rw [this, reaches_map, reaches_map]
    simp
  refine ⟨?_, h1, h1.trans (part3 _)⟩
  intro h
  unfold encode
  rw [List.nodup_cons]
  refine ⟨?_, h.map ?_⟩
  · simp
  · intro a b hab
    simpa using congrArg Prod.fst hab

theorem sonnet_387203 :
    (∀ (v : List Vec) (c : Vec), query v c = true ↔ reaches v c) ∧
    (∀ v : List Vec, (sums (v.take (v.length/2))).length = 2^(v.length/2) ∧
      (sums (v.drop (v.length/2))).length = 2^(v.length-v.length/2)) ∧
    (∀ v : List Vec, reaches v (vert v) ↔ reaches v (horiz v)) ∧
    (∀ (v : List ℤ) (t : ℤ), (v.Nodup → (encode v t).Nodup) ∧
      (reaches v t ↔ reaches (encode v t) (vert (encode v t))) ∧
      (reaches v t ↔ reaches (encode v t) (horiz (encode v t)))) := by
  refine ⟨part1, fun v => ?_, part3, part4⟩
  rw [sums_length, sums_length]
  simp [List.length_take, List.length_drop]
  omega


end Sonnet387203

theorem OMA.solution : type_of% @OMA.S_mo_387203.main := Sonnet387203.sonnet_387203
