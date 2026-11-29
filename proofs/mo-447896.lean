import OMAStatements.S_mo_447896

open Finset Function OMA.S_mo_447896

/-- The unique internal matching of a triangle with even many internal ports.
Port 0 attaches to the input vertex, 1 is the left port, and 2 the right.
An absent partner denotes an edge leaving the triangle. -/
private def gate : Bool → Bool → Fin 3 → Option (Fin 3)
  | false, false => ![none, some 2, some 1]
  | false, true => ![none, none, none]
  | true, false => ![some 1, some 0, none]
  | true, true => ![some 2, none, some 0]

private lemma gate_valid : ∀ b l p q, gate b l p = some q → p ≠ q ∧ gate b l q = some p := by
  decide

private lemma gate_external : ∀ b l,
    (gate b l 0 = none ↔ b = false) ∧
    (gate b l 1 = none ↔ l = true) ∧
    (gate b l 2 = none ↔ Bool.xor b l = true) := by
  decide

private lemma gate_unique : ∀ f : Fin 3 → Option (Fin 3),
    (∀ p q, f p = some q → p ≠ q ∧ f q = some p) →
    ∀ p, f p = gate (decide (f 0 ≠ none)) (decide (f 1 = none)) p := by
  decide

private def state {n : ℕ} (m : Fin n → Fin n) (k : ℕ) : Bool :=
  decide (Odd ((univ.filter fun i : Fin n => i.val < k ∧ m i ≠ i).card))

private lemma state_zero {n : ℕ} (m : Fin n → Fin n) : state m 0 = false := by
  simp [state]

private lemma state_next {n : ℕ} (m : Fin n → Fin n) (i : Fin n) :
    state m (i.val + 1) = Bool.xor (decide (m i ≠ i)) (state m i) := by
  classical
  let S := univ.filter fun j : Fin n => j.val < i.val ∧ m j ≠ j
  have hcard : (univ.filter fun j : Fin n => j.val < i.val + 1 ∧ m j ≠ j).card =
      S.card + if m i ≠ i then 1 else 0 := by
    by_cases hm : m i = i
    · simp only [hm, ne_eq, not_true_eq_false, if_false, add_zero]
      congr 1
      ext j
      simp only [S, mem_filter, mem_univ, true_and]
      by_cases hji : j = i
      · subst j
        simp [hm]
      · have hne : j.val ≠ i.val := fun he => hji (Fin.ext he)
        omega
    · have heq : (univ.filter fun j : Fin n => j.val < i.val + 1 ∧ m j ≠ j) =
          insert i S := by
        ext j
        simp only [S, mem_filter, mem_univ, true_and, mem_insert]
        by_cases hji : j = i
        · subst j
          simp [hm]
        · have hne : j.val ≠ i.val := fun he => hji (Fin.ext he)
          simp only [hji, false_or]
          omega
      have hmem : i ∉ S := by simp [S]
      rw [heq, card_insert_of_notMem hmem, if_pos hm]
  rw [state, hcard]
  by_cases he : m i = i
  · simp [state, S, he]
  · simp only [if_pos he, decide_eq_true he, Bool.true_xor]
    change decide (Odd (S.card + 1)) = !decide (Odd S.card)
    simp only [Nat.odd_add_one, decide_not]

private lemma state_end {n : ℕ} {m : Fin n → Fin n} (hm : Involutive m) :
    state m n = false := by
  classical
  let S := univ.filter fun i : Fin n => i < m i
  let T := univ.filter fun i : Fin n => m i < i
  have hT : S.image m = T := by
    ext x
    simp only [S, T, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      simpa only [hm i] using hi
    · intro hx
      exact ⟨m x, by simpa only [hm x], hm x⟩
  have hdisj : Disjoint S T := by
    apply disjoint_left.mpr
    simp only [S, T, mem_filter, mem_univ, true_and]
    exact fun _ h₁ h₂ => (lt_asymm h₁ h₂)
  have heq : (univ.filter fun i : Fin n => i.val < n ∧ m i ≠ i) = S ∪ T := by
    ext i
    simp only [S, T, mem_filter, mem_union, mem_univ, true_and, i.isLt]
    exact ne_iff_lt_or_gt (a := m i) (b := i) |>.trans or_comm
  have hcard : T.card = S.card := hT ▸ card_image_of_injective S hm.injective
  have heven : Even ((S ∪ T).card) := by
    rw [card_union_of_disjoint hdisj, hcard]
    exact ⟨S.card, rfl⟩
  rw [state, heq]
  exact decide_eq_false (Nat.not_odd_iff_even.mpr heven)

private def prior {n : ℕ} (i : Fin n) : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩

private def next {n : ℕ} (i : Fin n) (h : i.val + 1 < n) : Fin n := ⟨i.val + 1, h⟩

private def outside {n : ℕ} (i : Fin n) (p : Fin 3) : Vertex n :=
  if p = 0 then .original i
  else if p = 1 then .port (prior i) 2
  else if h : i.val + 1 < n then .port (next i h) 1
  else .port i 2

private def contents {n : ℕ} (m : Fin n → Fin n) (i : Fin n) :=
  gate (decide (m i ≠ i)) (state m i.val)

private lemma outside_input {n : ℕ} (i : Fin n) : outside i 0 = .original i := by
  simp [outside]

private lemma outside_left {n : ℕ} (i : Fin n) : outside i 1 = .port (prior i) 2 := by
  simp [outside]

private lemma outside_right {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    outside i 2 = .port (next i h) 1 := by
  simp [outside, h]

private lemma contents_input {n : ℕ} (m : Fin n → Fin n) (i : Fin n) :
    contents m i 0 = none ↔ m i = i := by
  unfold contents
  rw [(gate_external _ _).1]
  simp

private lemma contents_left {n : ℕ} (m : Fin n → Fin n) (i : Fin n) :
    contents m i 1 = none ↔ state m i.val = true := (gate_external _ _).2.1

private lemma contents_right {n : ℕ} (m : Fin n → Fin n) (i : Fin n) :
    contents m i 2 = none ↔ state m (i.val + 1) = true := by
  rw [state_next]
  exact (gate_external _ _).2.2

private lemma left_not_first {n : ℕ} {m : Fin n → Fin n} {i : Fin n}
    (h : contents m i 1 = none) : 0 < i.val := by
  by_contra! hz
  have hz' : i.val = 0 := by omega
  have he := (contents_left m i).mp h
  rw [hz', state_zero] at he
  contradiction

private lemma right_not_last {n : ℕ} {m : Fin n → Fin n} (hm : Involutive m)
    {i : Fin n} (h : contents m i 2 = none) : i.val + 1 < n := by
  by_contra! hz
  have hi := i.isLt
  have hz' : i.val + 1 = n := by omega
  have he := (contents_right m i).mp h
  rw [hz', state_end hm] at he
  contradiction

private def liftMate {n : ℕ} (m : Fin n → Fin n) : Vertex n → Vertex n
  | .original i => if m i = i then .port i 0 else .original (m i)
  | .port i p => match contents m i p with
    | some q => .port i q
    | none => outside i p

private lemma liftMate_adj {n : ℕ} (G : SimpleGraph (Fin n))
    (m : Matching G) (z : Vertex n) : (Expand G).Adj z (liftMate m.1 z) := by
  cases z with
  | original i =>
    by_cases he : m.1 i = i
    · simp [liftMate, Expand, he]
    · simpa [liftMate, Expand, he] using (m.2.2 i).resolve_left he
  | port i p =>
    simp only [liftMate]
    split
    · rename_i q hq
      exact Or.inl ⟨rfl, (gate_valid _ _ _ _ hq).1⟩
    · rename_i hp
      fin_cases p
      · change (Expand G).Adj (.port i 0) (outside i 0)
        rw [outside_input]
        exact ⟨rfl, rfl⟩
      · change contents m.1 i 1 = none at hp
        change (Expand G).Adj (.port i 1) (outside i 1)
        rw [outside_left]
        have hi := left_not_first hp
        exact Or.inr (Or.inr ⟨by simp [prior]; omega, rfl, rfl⟩)
      · change contents m.1 i 2 = none at hp
        change (Expand G).Adj (.port i 2) (outside i 2)
        rw [outside_right _ (right_not_last m.2.1 hp)]
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private lemma liftMate_involutive {n : ℕ} {G : SimpleGraph (Fin n)} (m : Matching G) :
    Involutive (liftMate m.1) := by
  intro z
  cases z with
  | original i =>
    by_cases he : m.1 i = i
    · simp [liftMate, he, (contents_input _ _).2 he, outside_input]
    · simp only [liftMate, if_neg he, m.2.1 i, if_neg (Ne.symm he)]
  | port i p =>
    cases hp : contents m.1 i p with
    | some q =>
      have hq : contents m.1 i q = some p := (gate_valid _ _ _ _ hp).2
      simp [liftMate, hp, hq]
    | none =>
      change liftMate m.1 (match contents m.1 i p with
          | some q => .port i q
          | none => outside i p) = .port i p
      rw [hp]
      fin_cases p
      · simp [outside_input, liftMate, (contents_input _ _).1 hp]
      · change contents m.1 i 1 = none at hp
        change liftMate m.1 (outside i 1) = .port i 1
        rw [outside_left]
        have hi := left_not_first hp
        have hprev : (prior i).val + 1 = i.val := by simp [prior]; omega
        have hp' : contents m.1 (prior i) 2 = none :=
          (contents_right _ _).2 (by rwa [hprev, ← contents_left])
        have hh : (prior i).val + 1 < n := hprev ▸ i.isLt
        have hnext : next (prior i) hh = i := Fin.ext hprev
        simp [liftMate, hp', outside_right _ hh, hnext]
      · change contents m.1 i 2 = none at hp
        change liftMate m.1 (outside i 2) = .port i 2
        have hi := right_not_last m.2.1 hp
        rw [outside_right _ hi]
        have hp' : contents m.1 (next i hi) 1 = none :=
          (contents_left _ _).2 ((contents_right _ _).1 hp)
        have hprior : prior (next i hi) = i := by apply Fin.ext; simp [prior, next]
        simp [liftMate, hp', outside_left, hprior]

private def restrictMate {n : ℕ} (f : Vertex n → Vertex n) (i : Fin n) : Fin n :=
  match f (.original i) with
  | .original j => j
  | .port _ _ => i

private lemma restrictMate_ok {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) : restrictMate f.1 ∈
      {m | Involutive m ∧ ∀ x, m x = x ∨ G.Adj x (m x)} := by
  change Involutive (restrictMate f.1) ∧
    ∀ x, restrictMate f.1 x = x ∨ G.Adj x (restrictMate f.1 x)
  constructor
  · intro i
    cases hi : f.1 (.original i) with
    | original j =>
      have hj : f.1 (.original j) = .original i := hi ▸ f.2.1 (.original i)
      simp [restrictMate, hi, hj]
    | port j q =>
      simp [restrictMate, hi]
  · intro i
    have ha := f.2.2 (.original i)
    cases hi : f.1 (.original i) with
    | original j =>
      rw [hi] at ha
      exact Or.inr (by simpa [restrictMate, hi, Expand] using ha)
    | port j q =>
      exact Or.inl (by simp [restrictMate, hi])

private lemma original_restricted {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) (i : Fin n) :
    f.1 (.original i) = liftMate (restrictMate f.1) (.original i) := by
  have ha := f.2.2 (.original i)
  cases hi : f.1 (.original i) with
  | original j =>
    rw [hi] at ha
    have hij : i ≠ j := G.ne_of_adj ha
    simp [liftMate, restrictMate, hi, Ne.symm hij]
  | port j q =>
    rw [hi] at ha
    rcases show i = j ∧ q = 0 from ha with ⟨rfl, rfl⟩
    simp [liftMate, restrictMate, hi]

private def observe {n : ℕ} (f : Vertex n → Vertex n) (i : Fin n) (p : Fin 3) :
    Option (Fin 3) :=
  match f (.port i p) with
  | .original _ => none
  | .port j q => if i = j then some q else none

private lemma observe_some {n : ℕ} (f : Vertex n → Vertex n) (i : Fin n) (p q : Fin 3) :
    observe f i p = some q ↔ f (.port i p) = .port i q := by
  cases h : f (.port i p) with
  | original j => simp [observe, h]
  | port j r =>
    by_cases he : i = j
    · subst j
      simp [observe, h]
    · simp [observe, h, he, Ne.symm he]

private lemma observe_outside {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) (i : Fin n) (p : Fin 3) (hp : observe f.1 i p = none) :
    f.1 (.port i p) = outside i p ∧
    (p = 1 → 0 < i.val) ∧ (p = 2 → i.val + 1 < n) := by
  have ha := f.2.2 (.port i p)
  cases h : f.1 (.port i p) with
  | original j =>
    rw [h] at ha
    rcases show i = j ∧ p = 0 from ha with ⟨rfl, rfl⟩
    simp [outside_input]
  | port j q =>
    rw [h] at ha
    change (i = j ∧ p ≠ q) ∨
      (j.val = i.val + 1 ∧ p = 2 ∧ q = 1) ∨
      (i.val = j.val + 1 ∧ p = 1 ∧ q = 2) at ha
    rcases ha with ⟨rfl, _⟩ | ⟨hij, rfl, rfl⟩ | ⟨hij, rfl, rfl⟩
    · simp [observe, h] at hp
    · have hi : i.val + 1 < n := hij ▸ j.isLt
      rw [outside_right i hi]
      have he : next i hi = j := Fin.ext hij.symm
      simp [he, hi]
    · have hi : 0 < i.val := by omega
      have he : prior i = j := by apply Fin.ext; simp [prior]; omega
      rw [outside_left]
      simp [he, hi]

private lemma observe_gate {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) (i : Fin n) (p : Fin 3) :
    observe f.1 i p =
      gate (decide (restrictMate f.1 i ≠ i)) (decide (observe f.1 i 1 = none)) p := by
  have hv : ∀ p q, observe f.1 i p = some q →
      p ≠ q ∧ observe f.1 i q = some p := by
    intro p q hp
    have he := (observe_some _ _ _ _).1 hp
    have ha := f.2.2 (.port i p)
    rw [he] at ha
    refine ⟨fun heq => (Expand G).loopless.irrefl _ (heq ▸ ha), ?_⟩
    exact (observe_some _ _ _ _).2 (he ▸ f.2.1 (.port i p))
  rw [gate_unique _ hv p]
  congr 2
  apply propext
  have ho := original_restricted f i
  by_cases hm : restrictMate f.1 i = i
  · simp only [liftMate, if_pos hm] at ho
    have hi : f.1 (.port i 0) = .original i := ho ▸ f.2.1 (.original i)
    simp [observe, hi, hm]
  · simp only [liftMate, if_neg hm] at ho
    suffices observe f.1 i 0 ≠ none by simp [hm, this]
    intro h
    have hi := (observe_outside f i (0 : Fin 3) h).1
    rw [outside_input] at hi
    have hp : f.1 (.original i) = .port i 0 := hi ▸ f.2.1 (.port i 0)
    rw [hp] at ho
    contradiction

private lemma observe_bridge {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) (i j : Fin n) (h : j.val = i.val + 1) :
    observe f.1 j 1 = none ↔ observe f.1 i 2 = none := by
  constructor
  · intro hl
    have he := (observe_outside f j 1 hl).1
    rw [outside_left] at he
    have hprior : prior j = i := by apply Fin.ext; simp [prior, h]
    rw [hprior] at he
    have hf : f.1 (.port i 2) = .port j 1 := he ▸ f.2.1 (.port j 1)
    have hij : i ≠ j := fun hij => by simp [hij] at h
    simp [observe, hf, hij]
  · intro hr
    have he := (observe_outside f i 2 hr).1
    have hi : i.val + 1 < n := h ▸ j.isLt
    rw [outside_right i hi, show next i hi = j from Fin.ext h.symm] at he
    have hf : f.1 (.port j 1) = .port i 2 := he ▸ f.2.1 (.port i 2)
    have hji : j ≠ i := fun hji => by simp [hji] at h
    simp [observe, hf, hji]

private lemma observe_state {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) (i : Fin n) :
    decide (observe f.1 i 1 = none) = state (restrictMate f.1) i.val := by
  have main : ∀ (k : ℕ) (hk : k < n),
      decide (observe f.1 ⟨k, hk⟩ 1 = none) = state (restrictMate f.1) k := by
    intro k
    induction k with
    | zero =>
      intro hz
      rw [state_zero]
      apply decide_eq_false
      intro he
      have hh := (observe_outside f ⟨0, hz⟩ 1 he).2.1 rfl
      exact (Nat.lt_irrefl 0) hh
    | succ k ih =>
      intro hk
      let i : Fin n := ⟨k, by omega⟩
      let j : Fin n := ⟨k + 1, hk⟩
      change decide (observe f.1 j 1 = none) = state (restrictMate f.1) (i.val + 1)
      rw [state_next]
      have h := observe_bridge f i j rfl
      have hi := observe_gate f i (2 : Fin 3)
      rw [ih i.isLt] at hi
      simp only [h, hi, (gate_external _ _).2.2, Bool.decide_eq_true, i]
  exact main i.val i.isLt

private lemma lift_restrict {n : ℕ} {G : SimpleGraph (Fin n)}
    (f : PerfectMatching (Expand G)) :
    liftMate (restrictMate f.1) = f.1 := by
  funext z
  cases z with
  | original i => exact (original_restricted f i).symm
  | port i p =>
    have h := observe_gate f i p
    rw [observe_state f i] at h
    change observe f.1 i p = contents (restrictMate f.1) i p at h
    rw [liftMate, ← h]
    cases hp : observe f.1 i p with
    | some q => exact ((observe_some _ _ _ _).mp hp).symm
    | none => exact (observe_outside f i p hp).1.symm

private def vertexEquiv (n : ℕ) : Vertex n ≃ Fin n ⊕ (Fin n × Fin 3) where
  toFun
    | .original i => .inl i
    | .port i p => .inr (i, p)
  invFun
    | .inl i => .original i
    | .inr (i, p) => .port i p
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_447896.main := by
  intro n G
  refine ⟨?_, ?_⟩
  · rw [Fintype.card_congr (vertexEquiv n)]
    simp
    omega
  · let F : Matching G → PerfectMatching (Expand G) := fun m =>
      ⟨liftMate m.1, liftMate_involutive m, liftMate_adj G m⟩
    let M : PerfectMatching (Expand G) → Matching G := fun f =>
      ⟨restrictMate f.1, restrictMate_ok f⟩
    have hleft : LeftInverse M F := by
      intro m
      apply Subtype.ext
      funext i
      change restrictMate (liftMate m.1) i = m.1 i
      by_cases hm : m.1 i = i <;> simp [restrictMate, liftMate, hm]
    have hright : RightInverse M F := fun f => Subtype.ext (lift_restrict f)
    exact Nat.card_congr ⟨F, M, hleft, hright⟩
