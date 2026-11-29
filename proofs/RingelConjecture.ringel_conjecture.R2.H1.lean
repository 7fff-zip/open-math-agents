import OMAReductions.R_RingelConjecture_ringel_conjecture_R2

-- Step RingelConjecture.ringel_conjecture.R2.H1: hypothesis H1 of reduction RingelConjecture.ringel_conjecture.R2
-- Credit: @dogaozden

theorem OMA.Ringel.modcases (x m : ℕ) (h : x < 2 * m) :
    (x % m = x ∧ x < m) ∨ (x % m = x - m ∧ m ≤ x) := by
  by_cases hx : x < m
  · exact Or.inl ⟨Nat.mod_eq_of_lt hx, hx⟩
  · right
    refine ⟨?_, by omega⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- `b` is a leaf of the star centred at `i`: `b = i + k + 1 (mod 2n+1)` with `k < n`. -/
theorem OMA.Ringel.not_both (n : ℕ) (i j : Fin (2 * n + 1)) (k k' : ℕ) (hk : k < n) (hk' : k' < n)
    (h1 : j.val = (i.val + k + 1) % (2 * n + 1)) (h2 : i.val = (j.val + k' + 1) % (2 * n + 1)) :
    False := by
  have hi := i.isLt
  have hj := j.isLt
  rcases OMA.Ringel.modcases (i.val + k + 1) (2 * n + 1) (by omega) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases OMA.Ringel.modcases (j.val + k' + 1) (2 * n + 1) (by omega) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  omega

theorem OMA.Ringel.cover (n : ℕ) (a b : Fin (2 * n + 1)) (hab : a.val < b.val) :
    (∃ k < n, b.val = (a.val + k + 1) % (2 * n + 1)) ∨
      (∃ k < n, a.val = (b.val + k + 1) % (2 * n + 1)) := by
  have hb := b.isLt
  by_cases hd : b.val - a.val ≤ n
  · left
    refine ⟨b.val - a.val - 1, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · right
    refine ⟨2 * n + 1 - (b.val - a.val) - 1, by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem OMA.solution : OMA.R_RingelConjecture_ringel_conjecture_R2.H1 := by
  intro V _ T c hc n hn
  classical
  letI : Fintype V := Fintype.ofFinite V
  -- the leaves are counted by the edges
  have hedge : T.edgeSet = Set.range (fun v : {v : V // v ≠ c} => s(c, v.1)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet, hc]
      constructor
      · rintro ⟨hxy, rfl | rfl⟩
        · exact ⟨⟨y, fun h => hxy h.symm⟩, rfl⟩
        · exact ⟨⟨x, hxy⟩, Sym2.eq_swap⟩
      · rintro ⟨⟨v, hv⟩, he⟩
        rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact ⟨fun h => hv h.symm, Or.inl rfl⟩
        · subst h1; subst h2; exact ⟨hv, Or.inr rfl⟩
  have hinj : Function.Injective (fun v : {v : V // v ≠ c} => s(c, v.1)) := by
    intro v w h
    rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · exact absurd h2 v.2
  have hcard : Fintype.card {v : V // v ≠ c} = n := by
    rw [← hn, hedge, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  let e : {v : V // v ≠ c} ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hm : 0 < 2 * n + 1 := by omega
  let g : Fin (2 * n + 1) → V → Fin (2 * n + 1) := fun i v =>
    if h : v = c then i else ⟨(i.val + (e ⟨v, h⟩).val + 1) % (2 * n + 1), Nat.mod_lt _ hm⟩
  have gc : ∀ i, g i c = i := fun i => by simp [g]
  have gl : ∀ i v (h : v ≠ c), (g i v).val = (i.val + (e ⟨v, h⟩).val + 1) % (2 * n + 1) :=
    fun i v h => by simp [g, h]
  have ginj : ∀ i, Function.Injective (g i) := by
    intro i v w hvw
    by_cases hv : v = c <;> by_cases hw : w = c
    · rw [hv, hw]
    · exfalso
      have h1 := congrArg Fin.val hvw
      rw [hv, gc, gl i w hw] at h1
      have := (e ⟨w, hw⟩).isLt
      have := i.isLt
      rcases OMA.Ringel.modcases (i.val + (e ⟨w, hw⟩).val + 1) (2 * n + 1) (by omega) with
        ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
    · exfalso
      have h1 := congrArg Fin.val hvw
      rw [hw, gc, gl i v hv] at h1
      have := (e ⟨v, hv⟩).isLt
      have := i.isLt
      rcases OMA.Ringel.modcases (i.val + (e ⟨v, hv⟩).val + 1) (2 * n + 1) (by omega) with
        ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> omega
    · have h1 := congrArg Fin.val hvw
      rw [gl i v hv, gl i w hw] at h1
      have h3 := (e ⟨v, hv⟩).isLt
      have h4 := (e ⟨w, hw⟩).isLt
      have := i.isLt
      have hk : (e ⟨v, hv⟩).val = (e ⟨w, hw⟩).val := by
        rcases OMA.Ringel.modcases (i.val + (e ⟨v, hv⟩).val + 1) (2 * n + 1) (by omega) with
          ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases OMA.Ringel.modcases (i.val + (e ⟨w, hw⟩).val + 1) (2 * n + 1) (by omega) with
          ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> omega
      have := e.injective (Fin.ext hk)
      exact congrArg Subtype.val this
  let f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)) := fun i => ⟨g i, ginj i⟩
  -- leaves of copy i
  have leaf : ∀ i b, (∃ v, v ≠ c ∧ g i v = b) ↔ ∃ k < n, b.val = (i.val + k + 1) % (2 * n + 1) := by
    intro i b
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(e ⟨v, hv⟩).val, (e ⟨v, hv⟩).isLt, gl i v hv⟩
    · rintro ⟨k, hk, hb⟩
      let w := e.symm ⟨k, hk⟩
      refine ⟨w.1, w.2, Fin.ext ?_⟩
      rw [gl i w.1 w.2, hb]
      simp [w]
  have adj : ∀ i a b, (T.map (f i)).Adj a b ↔
      (a = i ∧ ∃ k < n, b.val = (i.val + k + 1) % (2 * n + 1)) ∨
      (b = i ∧ ∃ k < n, a.val = (i.val + k + 1) % (2 * n + 1)) := by
    intro i a b
    rw [SimpleGraph.map_adj]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩
      rcases (hc u v).1 huv with ⟨hne, rfl | rfl⟩
      · left
        refine ⟨gc i, (leaf i _).1 ⟨v, fun h => hne h.symm, rfl⟩⟩
      · right
        refine ⟨gc i, (leaf i _).1 ⟨u, hne, rfl⟩⟩
    · rintro (⟨rfl, hb⟩ | ⟨rfl, ha⟩)
      · obtain ⟨v, hv, rfl⟩ := (leaf a b).2 hb
        exact ⟨c, v, (hc c v).2 ⟨fun h => hv h.symm, Or.inl rfl⟩, gc _, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := (leaf b a).2 ha
        exact ⟨u, c, (hc u c).2 ⟨hu, Or.inr rfl⟩, rfl, gc _⟩
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    induction x using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, adj] at hx hy
      rcases hx with ⟨rfl, k, hk, hb⟩ | ⟨rfl, k, hk, ha⟩ <;>
      rcases hy with ⟨h1, k', hk', hb'⟩ | ⟨h1, k', hk', ha'⟩
      · exact hij h1
      · subst h1; exact OMA.Ringel.not_both n a b k k' hk hk' hb ha'
      · subst h1; exact OMA.Ringel.not_both n b a k k' hk hk' ha hb'
      · exact hij h1
  · ext a b
    rw [SimpleGraph.iSup_adj, SimpleGraph.top_adj]
    constructor
    · rintro ⟨i, hi⟩
      exact (T.map (f i)).ne_of_adj hi
    · intro hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · rcases OMA.Ringel.cover n a b h with ⟨k, hk, hb⟩ | ⟨k, hk, ha⟩
        · exact ⟨a, (adj a a b).2 (Or.inl ⟨rfl, k, hk, hb⟩)⟩
        · exact ⟨b, (adj b a b).2 (Or.inr ⟨rfl, k, hk, ha⟩)⟩
      · rcases OMA.Ringel.cover n b a h with ⟨k, hk, ha⟩ | ⟨k, hk, hb⟩
        · exact ⟨b, (adj b a b).2 (Or.inr ⟨rfl, k, hk, ha⟩)⟩
        · exact ⟨a, (adj a a b).2 (Or.inl ⟨rfl, k, hk, hb⟩)⟩
