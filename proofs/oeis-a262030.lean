import OMAStatements.S_oeis_a262030

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace RSKProof

section Core

variable {α : Type*} [LinearOrder α]

/-- `RowDom r₁ r₂` means `r₂.length ≤ r₁.length` and `r₁[j] < r₂[j]` for all `j < r₂.length`. -/
def RowDomAux : List α → List α → Prop
  | [], _ => True
  | _ :: _, [] => False
  | b :: bs, a :: as => a < b ∧ RowDomAux bs as

abbrev RowDom (r₁ r₂ : List α) : Prop := RowDomAux r₂ r₁

def IsRow (r : List α) : Prop :=
  r ≠ [] ∧ r.Pairwise (· ≤ ·)

def IsSSYT : List (List α) → Prop
  | [] => True
  | [r] => IsRow r
  | r₁ :: r₂ :: rs => IsRow r₁ ∧ RowDom r₁ r₂ ∧ IsSSYT (r₂ :: rs)

def shape (T : List (List α)) : List ℕ :=
  T.map List.length

def size (T : List (List α)) : ℕ :=
  (shape T).sum

/-! ### RowDom basic lemmas -/

lemma RowDom.length_le : ∀ {r₁ r₂ : List α}, RowDom r₁ r₂ → r₂.length ≤ r₁.length
  | _, [], _ => Nat.zero_le _
  | [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, ⟨_, h⟩ => Nat.succ_le_succ (RowDom.length_le h)

lemma RowDom.append_left : ∀ {r₁ r₂ : List α} (u : α), RowDom r₁ r₂ → RowDom (r₁ ++ [u]) r₂
  | _, [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, _ :: _, u, ⟨hab, h⟩ => ⟨hab, RowDom.append_left u h⟩

lemma RowDom.append_right : ∀ {r₁ r₂ : List α} {u : α},
    RowDom r₁ r₂ → r₂.length < r₁.length → (∀ x ∈ r₁, x < u) → RowDom r₁ (r₂ ++ [u])
  | [], [], _, _, hlen, _ => by simp at hlen
  | a :: _, [], u, _, _, hall => ⟨hall a (by simp), trivial⟩
  | [], _ :: _, _, h, _, _ => False.elim h
  | _ :: _, _ :: _, u, ⟨hab, h⟩, hlen, hall =>
    ⟨hab, RowDom.append_right h (Nat.lt_of_succ_lt_succ hlen) (fun x hx => hall x (by simp [hx]))⟩

lemma RowDom.drop_last_left : ∀ {r₁ r₂ : List α} {y : α},
    RowDom (r₁ ++ [y]) r₂ → r₂.length ≤ r₁.length → RowDom r₁ r₂
  | _, [], _, _, _ => trivial
  | [], _ :: _, _, _, hlen => by simp at hlen
  | _ :: _, _ :: _, _, ⟨hab, h⟩, hlen =>
    ⟨hab, RowDom.drop_last_left h (Nat.le_of_succ_le_succ hlen)⟩

lemma RowDom.exists_lt : ∀ {r₁ r₂ : List α} {y : α},
    RowDom r₁ r₂ → y ∈ r₂ → ∃ w ∈ r₁, w < y
  | _, [], _, _, hy => by simp at hy
  | [], _ :: _, _, h, _ => False.elim h
  | a :: as, b :: bs, y, ⟨hab, h⟩, hy => by
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨w, hw, hwy⟩ := RowDom.exists_lt h hy
      exact ⟨w, by simp [hw], hwy⟩

lemma RowDom.getElem_lt : ∀ {r₁ r₂ : List α} (h : RowDom r₁ r₂) (j : ℕ) (hj : j < r₂.length),
    r₁[j]'(lt_of_lt_of_le hj h.length_le) < r₂[j]
  | _, [], _, _, hj => by simp at hj
  | [], _ :: _, h, _, _ => False.elim h
  | _ :: _, _ :: _, ⟨hab, _⟩, 0, _ => hab
  | _ :: _, _ :: _, ⟨_, h⟩, j + 1, hj => RowDom.getElem_lt h j (Nat.lt_of_succ_lt_succ hj)

lemma RowDom.of_getElem : ∀ {r₁ r₂ : List α},
    (hlen : r₂.length ≤ r₁.length) →
    (∀ j (hj : j < r₂.length), r₁[j]'(lt_of_lt_of_le hj hlen) < r₂[j]) →
    RowDom r₁ r₂
  | _, [], _, _ => trivial
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _ :: _, hlen, hlt =>
    ⟨hlt 0 (Nat.zero_lt_succ _),
      RowDom.of_getElem (Nat.le_of_succ_le_succ hlen) (fun j hj => hlt (j + 1) (Nat.succ_lt_succ hj))⟩

/-! ### Schensted single-row bump -/

def bumpRow : List α → α → List α × Option α
  | [], x => ([x], none)
  | a :: as, x =>
    if x < a then
      (x :: as, some a)
    else
      let res := bumpRow as x
      (a :: res.1, res.2)

lemma bumpRow_nonempty (r : List α) (x : α) : (bumpRow r x).1 ≠ [] := by
  cases r with
  | nil => simp [bumpRow]
  | cons a as =>
    unfold bumpRow
    split_ifs <;> simp

lemma bumpRow_none_iff (r : List α) (x : α) :
    (bumpRow r x).2 = none ↔ ∀ z ∈ r, z ≤ x := by
  induction r with
  | nil => simp [bumpRow]
  | cons a as ih =>
    unfold bumpRow
    split_ifs with h
    · simp only [false_iff, not_forall, List.mem_cons]
      exact ⟨a, Or.inl rfl, not_le.mpr h⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun hn => ⟨not_lt.mp h, ih.mp hn⟩, fun ⟨_, ha⟩ => ih.mpr ha⟩

lemma bumpRow_none_eq {r r' : List α} {x : α} (h : bumpRow r x = (r', none)) :
    r' = r ++ [x] := by
  induction r generalizing r' with
  | nil =>
    simp [bumpRow] at h
    exact h.symm
  | cons a as ih =>
    unfold bumpRow at h
    split_ifs at h with hlt
    · simp at h
    · simp only [Prod.mk.injEq] at h
      rw [← h.1]
      simp [ih (Prod.ext rfl h.2)]

lemma bumpRow_some_length {r r' : List α} {x y : α} (h : bumpRow r x = (r', some y)) :
    r'.length = r.length := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    unfold bumpRow at h
    split_ifs at h with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.1]; simp
    · simp only [Prod.mk.injEq] at h
      rw [← h.1]
      simp [ih (Prod.ext rfl h.2)]

lemma bumpRow_some_lt {r r' : List α} {x y : α} (h : bumpRow r x = (r', some y)) :
    x < y := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    unfold bumpRow at h
    split_ifs at h with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      exact h.2 ▸ hlt
    · simp only [Prod.mk.injEq] at h
      exact ih (Prod.ext rfl h.2)

lemma bumpRow_some_mem {r r' : List α} {x y : α} (h : bumpRow r x = (r', some y)) :
    y ∈ r := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    unfold bumpRow at h
    split_ifs at h with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rw [← h.2]; simp
    · simp only [Prod.mk.injEq] at h
      exact List.mem_cons_of_mem a (ih (Prod.ext rfl h.2))

lemma mem_bumpRow_self (r : List α) (x : α) : x ∈ (bumpRow r x).1 := by
  induction r with
  | nil => simp [bumpRow]
  | cons a as ih =>
    unfold bumpRow
    split_ifs <;> simp [ih]

lemma mem_bumpRow_subset {r : List α} {x z : α} (hz : z ∈ (bumpRow r x).1) :
    z = x ∨ z ∈ r := by
  induction r with
  | nil =>
    simp [bumpRow] at hz
    exact Or.inl hz
  | cons a as ih =>
    unfold bumpRow at hz
    split_ifs at hz with hlt
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hz)
    · simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr (List.mem_cons_self)
      · rcases ih hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hz')

lemma bumpRow_pairwise {r : List α} {x : α} (hr : r.Pairwise (· ≤ ·)) :
    (bumpRow r x).1.Pairwise (· ≤ ·) := by
  induction r with
  | nil => simp [bumpRow]
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    unfold bumpRow
    split_ifs with hlt
    · rw [List.pairwise_cons]
      exact ⟨fun z hz => le_of_lt (lt_of_lt_of_le hlt (hr.1 z hz)), hr.2⟩
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hr.2⟩
      rcases mem_bumpRow_subset hz with rfl | hz'
      · exact not_lt.mp hlt
      · exact hr.1 z hz'

lemma RowDom_bumpRow_left : ∀ {r₁ r₂ : List α} (x : α),
    RowDom r₁ r₂ → RowDom (bumpRow r₁ x).1 r₂
  | [], [], _, _ => trivial
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, _ => trivial
  | a :: as, b :: bs, x, ⟨hab, h⟩ => by
    unfold bumpRow
    split_ifs with hlt
    · exact ⟨lt_trans hlt hab, h⟩
    · exact ⟨hab, RowDom_bumpRow_left x h⟩

lemma RowDom_bumpRow_both : ∀ {r₁ r₁' r₂ : List α} {x y : α},
    RowDom r₁ r₂ → bumpRow r₁ x = (r₁', some y) → RowDom r₁' (bumpRow r₂ y).1
  | [], _, _, _, _, _, hb => by simp [bumpRow] at hb
  | a :: as, r₁', r₂, x, y, hdom, hb => by
    unfold bumpRow at hb
    split_ifs at hb with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at hb
      rcases hb with ⟨rfl, rfl⟩
      cases r₂ with
      | nil => exact ⟨hlt, trivial⟩
      | cons b bs =>
        rcases hdom with ⟨hab, hdom'⟩
        unfold bumpRow
        rw [if_pos hab]
        exact ⟨hlt, hdom'⟩
    · cases hba : bumpRow as x with
      | mk as' out =>
        rw [hba] at hb
        simp only [Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, rfl⟩
        have hxy : x < y := bumpRow_some_lt hba
        have hay : a < y := lt_of_le_of_lt (not_lt.mp hlt) hxy
        cases r₂ with
        | nil => exact ⟨hay, trivial⟩
        | cons b bs =>
          rcases hdom with ⟨hab, hdom'⟩
          unfold bumpRow
          split_ifs with hyb
          · have h1 := RowDom_bumpRow_left x hdom'
            rw [hba] at h1
            exact ⟨hay, h1⟩
          · exact ⟨hab, RowDom_bumpRow_both hdom' hba⟩

lemma bumpRow_mono_le {r r' r'' : List α} {x₁ x₂ y₁ y₂ : α}
    (hr : r.Pairwise (· ≤ ·)) (hx : x₁ ≤ x₂)
    (h1 : bumpRow r x₁ = (r', some y₁)) (h2 : bumpRow r' x₂ = (r'', some y₂)) :
    y₁ ≤ y₂ := by
  induction r generalizing r' r'' with
  | nil => simp [bumpRow] at h1
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    unfold bumpRow at h1
    split_ifs at h1 with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      unfold bumpRow at h2
      rw [if_neg (not_lt.mpr hx)] at h2
      simp only [Prod.mk.injEq] at h2
      exact hr.1 y₂ (bumpRow_some_mem (Prod.ext rfl h2.2))
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, h1'⟩
      unfold bumpRow at h2
      rw [if_neg (not_lt.mpr (le_trans (not_lt.mp hlt) hx))] at h2
      simp only [Prod.mk.injEq] at h2
      exact ih hr.2 (Prod.ext rfl h1') (Prod.ext rfl h2.2)

lemma bumpRow_mono_lt {r r' r'' : List α} {x₁ x₂ y₁ y₂ : α}
    (hx : x₂ < x₁)
    (h1 : bumpRow r x₁ = (r', some y₁)) (h2 : bumpRow r' x₂ = (r'', some y₂)) :
    y₂ < y₁ := by
  induction r generalizing r' r'' with
  | nil => simp [bumpRow] at h1
  | cons a as ih =>
    unfold bumpRow at h1
    split_ifs at h1 with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      unfold bumpRow at h2
      rw [if_pos hx] at h2
      simp only [Prod.mk.injEq, Option.some.injEq] at h2
      exact h2.2 ▸ hlt
    · simp only [Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, h1'⟩
      have hay₁ : a < y₁ := lt_of_le_of_lt (not_lt.mp hlt) (bumpRow_some_lt (Prod.ext rfl h1'))
      unfold bumpRow at h2
      split_ifs at h2 with hlt2
      · simp only [Prod.mk.injEq, Option.some.injEq] at h2
        exact h2.2 ▸ hay₁
      · simp only [Prod.mk.injEq] at h2
        exact ih (Prod.ext rfl h1') (Prod.ext rfl h2.2)

/-! ### Schensted single-row unbump -/

def unbumpRowOpt : List α → α → Option (List α × α)
  | [], _ => none
  | a :: as, y =>
    match unbumpRowOpt as y with
    | some (as', x) => some (a :: as', x)
    | none => if a < y then some (y :: as, a) else none

lemma unbumpRowOpt_none_iff (r : List α) (y : α) :
    unbumpRowOpt r y = none ↔ ∀ z ∈ r, y ≤ z := by
  induction r with
  | nil => simp [unbumpRowOpt]
  | cons a as ih =>
    unfold unbumpRowOpt
    cases h : unbumpRowOpt as y with
    | some p =>
      simp only [reduceCtorEq, false_iff, not_forall, List.mem_cons]
      have hne : unbumpRowOpt as y ≠ none := by simp [h]
      rw [ne_eq, ih] at hne
      push Not at hne
      obtain ⟨z, hz, hzy⟩ := hne
      exact ⟨z, Or.inr hz, not_le.mpr hzy⟩
    | none =>
      have hall := ih.mp h
      split_ifs with hlt
      · simp only [false_iff, not_forall, List.mem_cons]
        exact ⟨a, Or.inl rfl, not_le.mpr hlt⟩
      · simp only [true_iff, List.mem_cons, forall_eq_or_imp]
        exact ⟨not_lt.mp hlt, hall⟩

lemma unbumpRowOpt_some_lt {r r' : List α} {y x : α}
    (h : unbumpRowOpt r y = some (r', x)) : x < y := by
  induction r generalizing r' with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ih hu
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ hlt

lemma unbumpRowOpt_some_mem {r r' : List α} {y x : α}
    (h : unbumpRowOpt r y = some (r', x)) : x ∈ r := by
  induction r generalizing r' with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact List.mem_cons_of_mem a (ih hu)
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]; simp

lemma unbumpRowOpt_some_length {r r' : List α} {y x : α}
    (h : unbumpRowOpt r y = some (r', x)) : r'.length = r.length := by
  induction r generalizing r' with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp [ih hu]
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; simp

lemma unbumpRowOpt_some_nonempty {r r' : List α} {y x : α}
    (h : unbumpRowOpt r y = some (r', x)) : r' ≠ [] := by
  intro hemp
  have hl := unbumpRowOpt_some_length h
  rw [hemp] at hl
  have hmem := unbumpRowOpt_some_mem h
  rw [List.length_eq_zero_iff.mp hl.symm] at hmem
  simp at hmem

lemma mem_unbumpRowOpt_subset {r r' : List α} {y x z : α}
    (h : unbumpRowOpt r y = some (r', x)) (hz : z ∈ r') : z = y ∨ z ∈ r := by
  induction r generalizing r' with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr List.mem_cons_self
      · rcases ih hu hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem a hz')
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1] at hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem a hz)

lemma unbumpRowOpt_pairwise {r r' : List α} {y x : α}
    (hr : r.Pairwise (· ≤ ·)) (h : unbumpRowOpt r y = some (r', x)) :
    r'.Pairwise (· ≤ ·) := by
  induction r generalizing r' with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ih hr.2 hu⟩
      rcases mem_unbumpRowOpt_subset hu hz with rfl | hz'
      · exact le_trans (hr.1 x' (unbumpRowOpt_some_mem hu)) (le_of_lt (unbumpRowOpt_some_lt hu))
      · exact hr.1 z hz'
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, List.pairwise_cons]
      exact ⟨(unbumpRowOpt_none_iff as y).mp hu, hr.2⟩

lemma unbumpRowOpt_bumpRow {r r' : List α} {x y : α}
    (hr : r.Pairwise (· ≤ ·)) (h : bumpRow r x = (r', some y)) :
    unbumpRowOpt r' y = some (r, x) := by
  induction r generalizing r' with
  | nil => simp [bumpRow] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    unfold bumpRow at h
    split_ifs at h with hlt
    · simp only [Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold unbumpRowOpt
      have hnone : unbumpRowOpt as a = none := (unbumpRowOpt_none_iff as a).mpr hr.1
      rw [hnone, if_pos hlt]
    · simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      unfold unbumpRowOpt
      rw [ih hr.2 (Prod.ext rfl h2)]

lemma bumpRow_unbumpRowOpt {r' r : List α} {y x : α}
    (hr : r'.Pairwise (· ≤ ·)) (h : unbumpRowOpt r' y = some (r, x)) :
    bumpRow r x = (r', some y) := by
  induction r' generalizing r with
  | nil => simp [unbumpRowOpt] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as y with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hax : a ≤ x' := hr.1 x' (unbumpRowOpt_some_mem hu)
      unfold bumpRow
      rw [if_neg (not_lt.mpr hax), ih hr.2 hu]
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold bumpRow
      rw [if_pos hlt]

lemma RowDom_unbumpRowOpt_left : ∀ {r₁' r₁ r₂ : List α} {b x : α},
    RowDom r₁' r₂ → (∀ w ∈ r₂, b < w) → unbumpRowOpt r₁' b = some (r₁, x) → RowDom r₁ r₂
  | [], _, _, _, _, _, _, h => by simp [unbumpRowOpt] at h
  | _, _, [], _, _, _, _, _ => trivial
  | a :: as, r₁, c :: cs, b, x, ⟨hac, hdom⟩, hall, h => by
    unfold unbumpRowOpt at h
    cases hu : unbumpRowOpt as b with
    | some p =>
      rcases p with ⟨as', x'⟩
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hac, RowDom_unbumpRowOpt_left hdom (fun w hw => hall w (by simp [hw])) hu⟩
    | none =>
      rw [hu] at h
      split_ifs at h with hlt
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hall c (by simp), hdom⟩

lemma RowDom_unbumpRowOpt_append : ∀ {r₁' r₁ r₂ : List α} {y x : α},
    RowDom r₁' (r₂ ++ [y]) → unbumpRowOpt r₁' y = some (r₁, x) → RowDom r₁ r₂
  | _, _, [], _, _, _, _ => trivial
  | [], _, _ :: _, _, _, hdom, _ => False.elim hdom
  | a :: as, r₁, b :: bs, y, x, ⟨hab, hdom⟩, h => by
    have ⟨w, hw, hwy⟩ := RowDom.exists_lt hdom (by simp : y ∈ bs ++ [y])
    have hne : unbumpRowOpt as y ≠ none := by
      intro hnone
      exact not_le.mpr hwy ((unbumpRowOpt_none_iff as y).mp hnone w hw)
    cases hu : unbumpRowOpt as y with
    | none => exact False.elim (hne hu)
    | some p =>
      rcases p with ⟨as', x'⟩
      unfold unbumpRowOpt at h
      rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hab, RowDom_unbumpRowOpt_append hdom hu⟩

lemma RowDom_unbumpRowOpt_both : ∀ {r₁' r₁ r₂' r₂ : List α} {z y x : α},
    RowDom r₁' r₂' → unbumpRowOpt r₂' z = some (r₂, y) → unbumpRowOpt r₁' y = some (r₁, x) →
    RowDom r₁ r₂
  | [], _, [], _, _, _, _, _, h2, _ => by simp [unbumpRowOpt] at h2
  | [], _, _ :: _, _, _, _, _, hdom, _, _ => False.elim hdom
  | _ :: _, _, [], _, _, _, _, _, h2, _ => by simp [unbumpRowOpt] at h2
  | a :: as, r₁, b :: bs, r₂, z, y, x, ⟨hab, hdom⟩, h2, h1 => by
    unfold unbumpRowOpt at h2
    cases hu2 : unbumpRowOpt bs z with
    | some p2 =>
      rcases p2 with ⟨bs', y'⟩
      rw [hu2] at h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      have ⟨w, hw, hwy⟩ := RowDom.exists_lt hdom (unbumpRowOpt_some_mem hu2)
      have hne : unbumpRowOpt as y' ≠ none := by
        intro hnone
        exact not_le.mpr hwy ((unbumpRowOpt_none_iff as y').mp hnone w hw)
      cases hu1 : unbumpRowOpt as y' with
      | none => exact False.elim (hne hu1)
      | some p1 =>
        rcases p1 with ⟨as', x'⟩
        unfold unbumpRowOpt at h1
        rw [hu1] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨hab, RowDom_unbumpRowOpt_both hdom hu2 hu1⟩
    | none =>
      rw [hu2] at h2
      split_ifs at h2 with hbz
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      have hall : ∀ w ∈ bs, b < w :=
        fun w hw => lt_of_lt_of_le hbz ((unbumpRowOpt_none_iff bs z).mp hu2 w hw)
      unfold unbumpRowOpt at h1
      cases hu1 : unbumpRowOpt as b with
      | some p1 =>
        rcases p1 with ⟨as', x'⟩
        rw [hu1] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨lt_trans hab hbz, RowDom_unbumpRowOpt_left hdom hall hu1⟩
      | none =>
        rw [hu1, if_pos hab] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨hbz, hdom⟩

/-! ### Tableau row insertion, row deletion, appendAtRow, popAtRow -/

def rowInsert : List (List α) → α → List (List α) × ℕ
  | [], x => ([[x]], 0)
  | r :: rs, x =>
    match bumpRow r x with
    | (r', none) => (r' :: rs, 0)
    | (r', some y) =>
      let res := rowInsert rs y
      (r' :: res.1, res.2 + 1)

def popLast : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | a :: b :: rest =>
    match popLast (b :: rest) with
    | some (tl, x) => some (a :: tl, x)
    | none => none

omit [LinearOrder α] in
lemma popLast_append (r : List α) (y : α) : popLast (r ++ [y]) = some (r, y) := by
  induction r with
  | nil => simp [popLast]
  | cons a as ih =>
    cases as with
    | nil => simp [popLast]
    | cons b bs =>
      simp only [List.cons_append, popLast]
      simp only [List.cons_append] at ih
      rw [ih]

omit [LinearOrder α] in
lemma popLast_some_eq {r r' : List α} {y : α} (h : popLast r = some (r', y)) :
    r = r' ++ [y] := by
  induction r generalizing r' with
  | nil => simp [popLast] at h
  | cons a as ih =>
    cases as with
    | nil =>
      simp [popLast] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
    | cons b bs =>
      unfold popLast at h
      cases hp : popLast (b :: bs) with
      | none => rw [hp] at h; simp at h
      | some p =>
        rcases p with ⟨tl, x⟩
        rw [hp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih hp]

omit [LinearOrder α] in
lemma popLast_of_nonempty {r : List α} (hr : r ≠ []) : ∃ r' y, popLast r = some (r', y) := by
  induction r with
  | nil => exact False.elim (hr rfl)
  | cons a as ih =>
    cases as with
    | nil => exact ⟨[], a, rfl⟩
    | cons b bs =>
      obtain ⟨r', y, hp⟩ := ih (by simp)
      exact ⟨a :: r', y, by simp [popLast, hp]⟩

def rowDeleteOpt : List (List α) → ℕ → Option (List (List α) × α)
  | [], _ => none
  | r :: rs, 0 =>
    match popLast r with
    | none => none
    | some (r', y) => some (if r' = [] then rs else r' :: rs, y)
  | r :: rs, k + 1 =>
    match rowDeleteOpt rs k with
    | none => none
    | some (rs', y) =>
      match unbumpRowOpt r y with
      | none => none
      | some (r', x) => some (r' :: rs', x)

def appendAtRow : List (List α) → ℕ → α → List (List α)
  | [], _, u => [[u]]
  | r :: rs, 0, u => (r ++ [u]) :: rs
  | r :: rs, k + 1, u => r :: appendAtRow rs k u

def popAtRowOpt : List (List α) → ℕ → Option (List (List α) × α)
  | [], _ => none
  | r :: rs, 0 =>
    match popLast r with
    | none => none
    | some (r', y) => some (if r' = [] then rs else r' :: rs, y)
  | r :: rs, k + 1 =>
    match popAtRowOpt rs k with
    | none => none
    | some (rs', y) => some (r :: rs', y)

def incAt : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | a :: as, 0 => (a + 1) :: as
  | a :: as, k + 1 => a :: incAt as k

def IsAddableShape : List ℕ → ℕ → Prop
  | [], 0 => True
  | [], _ + 1 => False
  | _ :: _, 0 => True
  | [a], 1 => 0 < a
  | [_], _ + 2 => False
  | a :: b :: _, 1 => b < a
  | _ :: b :: rest, k + 2 => IsAddableShape (b :: rest) (k + 1)

def IsRemovableShape : List ℕ → ℕ → Prop
  | [], _ => False
  | [a], 0 => 0 < a
  | a :: b :: _, 0 => b < a
  | _ :: rest, k + 1 => IsRemovableShape rest k

def AllLtAboveAux : ℕ → List (List α) → α → Prop
  | 0, _, _ => True
  | _ + 1, [], _ => True
  | k + 1, r :: rs, u => (∀ x ∈ r, x < u) ∧ AllLtAboveAux k rs u

abbrev AllLtAbove (Q : List (List α)) (k : ℕ) (u : α) : Prop := AllLtAboveAux k Q u

/-! ### Properties of `rowInsert` -/

lemma rowInsert_head_eq (P : List (List α)) (x : α) :
    ∃ tl, (rowInsert P x).1 = (bumpRow (P.headD []) x).1 :: tl := by
  cases P with
  | nil => exact ⟨[], rfl⟩
  | cons r rs =>
    unfold rowInsert
    cases h : bumpRow r x with
    | mk r' out =>
      cases out with
      | none => exact ⟨rs, by simp [h]⟩
      | some y => exact ⟨(rowInsert rs y).1, by simp [h]⟩

lemma rowInsert_isSSYT {P : List (List α)} (hP : IsSSYT P) (x : α) :
    IsSSYT (rowInsert P x).1 := by
  induction P generalizing x with
  | nil => exact ⟨by simp, by simp⟩
  | cons r rs ih =>
    unfold rowInsert
    cases hb : bumpRow r x with
    | mk r' out =>
      have hr' : IsRow r' := by
        have hr : IsRow r := by cases rs <;> [exact hP; exact hP.1]
        have h1 : r' = (bumpRow r x).1 := by rw [hb]
        rw [h1]
        exact ⟨bumpRow_nonempty r x, bumpRow_pairwise hr.2⟩
      cases out with
      | none =>
        cases rs with
        | nil => exact hr'
        | cons r₂ rs' =>
          refine ⟨hr', ?_, hP.2.2⟩
          have h1 : r' = (bumpRow r x).1 := by rw [hb]
          rw [h1]
          exact RowDom_bumpRow_left x hP.2.1
      | some y =>
        dsimp only
        cases rs with
        | nil =>
          refine ⟨hr', ?_, ⟨by simp, by simp⟩⟩
          exact RowDom_bumpRow_both (r₂ := []) trivial hb
        | cons r₂ rs' =>
          have hrs' : IsSSYT (rowInsert (r₂ :: rs') y).1 := ih hP.2.2 y
          obtain ⟨tl, htl⟩ := rowInsert_head_eq (r₂ :: rs') y
          rw [htl]
          refine ⟨hr', ?_, htl ▸ hrs'⟩
          exact RowDom_bumpRow_both hP.2.1 hb

lemma rowInsert_shape (P : List (List α)) (x : α) :
    shape (rowInsert P x).1 = incAt (shape P) (rowInsert P x).2 := by
  induction P generalizing x with
  | nil => rfl
  | cons r rs ih =>
    unfold rowInsert
    cases hb : bumpRow r x with
    | mk r' out =>
      cases out with
      | none =>
        have heq := bumpRow_none_eq hb
        simp [shape, incAt, heq]
      | some y =>
        have hlen := bumpRow_some_length hb
        simp only [shape, List.map_cons, incAt, List.cons.injEq]
        exact ⟨hlen, ih y⟩

lemma rowInsert_idx_le (P : List (List α)) (x : α) :
    (rowInsert P x).2 ≤ P.length := by
  induction P generalizing x with
  | nil => simp [rowInsert]
  | cons r rs ih =>
    unfold rowInsert
    cases hb : bumpRow r x with
    | mk r' out =>
      cases out with
      | none => simp
      | some y => exact Nat.succ_le_succ (ih y)

lemma rowInsert_isAddable {P : List (List α)} (hP : IsSSYT P) (x : α) :
    IsAddableShape (shape P) (rowInsert P x).2 := by
  induction P generalizing x with
  | nil => trivial
  | cons r rs ih =>
    unfold rowInsert
    cases hb : bumpRow r x with
    | mk r' out =>
      cases out with
      | none =>
        cases rs <;> trivial
      | some y =>
        dsimp only
        cases rs with
        | nil =>
          have hr : r ≠ [] := hP.1
          simp only [rowInsert, shape, List.map_cons, List.map_nil, IsAddableShape]
          exact List.length_pos_iff.mpr hr
        | cons r₂ rs' =>
          have ih' := ih hP.2.2 y
          cases hidx : (rowInsert (r₂ :: rs') y).2 with
          | zero =>
            simp only [shape, List.map_cons, IsAddableShape]
            have hsh := rowInsert_shape (r₂ :: rs') y
            rw [hidx] at hsh
            have hdom : RowDom r' (bumpRow r₂ y).1 := RowDom_bumpRow_both hP.2.1 hb
            obtain ⟨tl, htl⟩ := rowInsert_head_eq (r₂ :: rs') y
            rw [htl] at hsh
            simp only [shape, List.map_cons, incAt, List.headD_cons, List.cons.injEq] at hsh
            have hle := hdom.length_le
            rw [bumpRow_some_length hb, hsh.1] at hle
            exact hle
          | succ k =>
            simp only [shape, List.map_cons, IsAddableShape]
            rw [hidx] at ih'
            exact ih'

omit [LinearOrder α] in
lemma appendAtRow_shape (Q : List (List α)) (k : ℕ) (u : α) :
    shape (appendAtRow Q k u) = incAt (shape Q) k := by
  induction Q generalizing k with
  | nil => rfl
  | cons r rs ih =>
    cases k with
    | zero => simp [appendAtRow, shape, incAt]
    | succ k' =>
      simp only [appendAtRow, shape, List.map_cons, incAt, List.cons.injEq, true_and]
      exact ih k'

lemma incAt_nonempty (sh : List ℕ) (k : ℕ) : incAt sh k ≠ [] := by
  cases sh with
  | nil => simp [incAt]
  | cons a as => cases k <;> simp [incAt]

lemma incAt_inj {s₁ s₂ : List ℕ} {k : ℕ}
    (h1 : ∀ a ∈ s₁, 0 < a) (h2 : ∀ a ∈ s₂, 0 < a)
    (heq : incAt s₁ k = incAt s₂ k) : s₁ = s₂ := by
  induction s₁ generalizing s₂ k with
  | nil =>
    cases s₂ with
    | nil => rfl
    | cons b bs =>
      cases k with
      | zero =>
        simp [incAt] at heq
        have hb := h2 b (by simp)
        omega
      | succ k' =>
        simp [incAt] at heq
        exact False.elim (incAt_nonempty bs k' heq.2)
  | cons a as ih =>
    cases s₂ with
    | nil =>
      cases k with
      | zero =>
        simp [incAt] at heq
        have ha := h1 a (by simp)
        omega
      | succ k' =>
        simp [incAt] at heq
        exact False.elim (incAt_nonempty as k' heq.2)
    | cons b bs =>
      cases k with
      | zero =>
        simp [incAt] at heq
        exact congrArg₂ List.cons heq.1 heq.2
      | succ k' =>
        simp only [incAt, List.cons.injEq] at heq
        exact congrArg₂ List.cons heq.1
          (ih (fun x hx => h1 x (List.mem_cons_of_mem a hx))
              (fun x hx => h2 x (List.mem_cons_of_mem b hx)) heq.2)

lemma isSSYT_shape_pos {P : List (List α)} (hP : IsSSYT P) : ∀ a ∈ shape P, 0 < a := by
  induction P with
  | nil => simp [shape]
  | cons r rs ih =>
    intro a ha
    simp only [shape, List.map_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · have hr : r ≠ [] := by cases rs <;> [exact hP.1; exact hP.1.1]
      exact List.length_pos_iff.mpr hr
    · have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hP.2.2]
      exact ih hrs a ha

lemma incAt_sum (sh : List ℕ) (k : ℕ) : (incAt sh k).sum = sh.sum + 1 := by
  induction sh generalizing k with
  | nil => simp [incAt]
  | cons a as ih =>
    cases k with
    | zero => simp [incAt]; omega
    | succ k' => simp [incAt, ih]; omega

lemma rowInsert_size (P : List (List α)) (x : α) :
    size (rowInsert P x).1 = size P + 1 := by
  simp [size, rowInsert_shape, incAt_sum]

/-! ### Row Bumping Lemma (both halves!) -/

lemma rowInsert_le_of_le {P : List (List α)} (hP : IsSSYT P) {x₁ x₂ : α} (hx : x₁ ≤ x₂) :
    (rowInsert (rowInsert P x₁).1 x₂).2 ≤ (rowInsert P x₁).2 := by
  induction P generalizing x₁ x₂ with
  | nil =>
    simp only [rowInsert, bumpRow, if_neg (not_lt.mpr hx)]
    exact le_refl 0
  | cons r rs ih =>
    have hr : r.Pairwise (· ≤ ·) := by cases rs <;> [exact hP.2; exact hP.1.2]
    cases hb1 : bumpRow r x₁ with
    | mk r' out1 =>
      cases out1 with
      | none =>
        have hr' := bumpRow_none_eq hb1
        have hall1 : ∀ z ∈ r, z ≤ x₁ := (bumpRow_none_iff r x₁).mp (by rw [hb1])
        have hall2 : ∀ z ∈ r', z ≤ x₂ := by
          rw [hr']
          intro z hz
          simp only [List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact le_trans (hall1 z hz) hx
          · exact hx
        have hnone2 : (bumpRow r' x₂).2 = none := (bumpRow_none_iff r' x₂).mpr hall2
        cases hb2 : bumpRow r' x₂ with
        | mk r'' out2 =>
          rw [hb2] at hnone2
          dsimp only at hnone2
          subst hnone2
          simp [rowInsert, hb1, hb2]
      | some y₁ =>
        cases hb2 : bumpRow r' x₂ with
        | mk r'' out2 =>
          cases out2 with
          | none =>
            simp only [rowInsert, hb1, hb2]
            exact Nat.zero_le _
          | some y₂ =>
            have hy : y₁ ≤ y₂ := bumpRow_mono_le hr hx hb1 hb2
            have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hP.2.2]
            simp only [rowInsert, hb1, hb2]
            exact Nat.succ_le_succ (ih hrs hy)

lemma rowInsert_lt_of_lt (P : List (List α)) {x₁ x₂ : α} (hx : x₂ < x₁) :
    (rowInsert P x₁).2 < (rowInsert (rowInsert P x₁).1 x₂).2 := by
  induction P generalizing x₁ x₂ with
  | nil =>
    simp [rowInsert, bumpRow, hx]
  | cons r rs ih =>
    cases hb1 : bumpRow r x₁ with
    | mk r' out1 =>
      have hx₁_mem : x₁ ∈ r' := by
        have h := mem_bumpRow_self r x₁
        rw [hb1] at h
        exact h
      have hne2 : (bumpRow r' x₂).2 ≠ none := by
        intro hnone
        exact not_le.mpr hx ((bumpRow_none_iff r' x₂).mp hnone x₁ hx₁_mem)
      cases out1 with
      | none =>
        cases hb2 : bumpRow r' x₂ with
        | mk r'' out2 =>
          cases out2 with
          | none => rw [hb2] at hne2; exact False.elim (hne2 rfl)
          | some y₂ =>
            simp only [rowInsert, hb1, hb2]
            exact Nat.zero_lt_succ _
      | some y₁ =>
        cases hb2 : bumpRow r' x₂ with
        | mk r'' out2 =>
          cases out2 with
          | none => rw [hb2] at hne2; exact False.elim (hne2 rfl)
          | some y₂ =>
            have hy : y₂ < y₁ := bumpRow_mono_lt hx hb1 hb2
            simp only [rowInsert, hb1, hb2]
            exact Nat.succ_lt_succ (ih hy)

/-! ### Properties of `rowDeleteOpt` and inverses with `rowInsert` -/

lemma rowDeleteOpt_rowInsert {P : List (List α)} (hP : IsSSYT P) (x : α) :
    rowDeleteOpt (rowInsert P x).1 (rowInsert P x).2 = some (P, x) := by
  induction P generalizing x with
  | nil => simp [rowInsert, rowDeleteOpt, popLast]
  | cons r rs ih =>
    have hr : IsRow r := by cases rs <;> [exact hP; exact hP.1]
    unfold rowInsert
    cases hb : bumpRow r x with
    | mk r' out =>
      cases out with
      | none =>
        have hr' := bumpRow_none_eq hb
        dsimp only
        simp [rowDeleteOpt, hr', popLast_append, hr.1]
      | some y =>
        have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hP.2.2]
        dsimp only
        unfold rowDeleteOpt
        rw [ih hrs y]
        dsimp only
        rw [unbumpRowOpt_bumpRow hr.2 hb]

lemma rowInsert_rowDeleteOpt {P' P : List (List α)} {k : ℕ} {x : α}
    (hP' : IsSSYT P') (hrem : IsRemovableShape (shape P') k)
    (hd : rowDeleteOpt P' k = some (P, x)) :
    rowInsert P x = (P', k) := by
  induction P' generalizing P k x with
  | nil => simp [rowDeleteOpt] at hd
  | cons r rs ih =>
    cases k with
    | zero =>
      unfold rowDeleteOpt at hd
      cases hp : popLast r with
      | none => rw [hp] at hd; simp at hd
      | some p =>
        rcases p with ⟨r_init, y⟩
        rw [hp] at hd
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        rcases hd with ⟨rfl, rfl⟩
        have hr_eq : r = r_init ++ [y] := popLast_some_eq hp
        have hr_pw : r.Pairwise (· ≤ ·) := by cases rs <;> [exact hP'.2; exact hP'.1.2]
        rw [hr_eq, List.pairwise_append] at hr_pw
        have hle : ∀ z ∈ r_init, z ≤ y := fun z hz => hr_pw.2.2 z hz y (by simp)
        split_ifs with hnil
        · subst hnil
          cases rs with
          | nil =>
            simp only [List.nil_append] at hr_eq
            simp [rowInsert, hr_eq]
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            have hr₂_ne : r₂ ≠ [] := by cases rs' <;> [exact hP'.2.2.1; exact hP'.2.2.1.1]
            have hpos : 0 < r₂.length := List.length_pos_iff.mpr hr₂_ne
            rw [hr_eq] at hrem
            simp only [List.nil_append, List.length_singleton] at hrem
            omega
        · have hbn : (bumpRow r_init y).2 = none := (bumpRow_none_iff r_init y).mpr hle
          unfold rowInsert
          cases hb : bumpRow r_init y with
          | mk r'' out =>
            rw [hb] at hbn; dsimp only at hbn; subst hbn
            have heq := bumpRow_none_eq hb
            simp [heq, ← hr_eq]
    | succ k' =>
      have hr : IsRow r := by cases rs <;> [exact hP'; exact hP'.1]
      have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hP'.2.2]
      unfold rowDeleteOpt at hd
      cases hd' : rowDeleteOpt rs k' with
      | none => rw [hd'] at hd; simp at hd
      | some p =>
        rcases p with ⟨rs', y⟩
        rw [hd'] at hd
        dsimp only at hd
        cases hu : unbumpRowOpt r y with
        | none => rw [hu] at hd; simp at hd
        | some q =>
          rcases q with ⟨r', x'⟩
          rw [hu] at hd
          simp only [Option.some.injEq, Prod.mk.injEq] at hd
          rcases hd with ⟨rfl, rfl⟩
          simp only [shape, List.map_cons, IsRemovableShape] at hrem
          have hbh : bumpRow r' x' = (r, some y) := bumpRow_unbumpRowOpt hr.2 hu
          have hrec : rowInsert rs' y = (rs, k') := ih hrs hrem hd'
          simp [rowInsert, hbh, hrec]

lemma rowDeleteOpt_exists_and_isSSYT {P' : List (List α)} {k : ℕ}
    (hP' : IsSSYT P') (hrem : IsRemovableShape (shape P') k) :
    ∃ P x, rowDeleteOpt P' k = some (P, x) ∧ IsSSYT P ∧
      (∀ r₁, RowDom r₁ (P'.headD []) → x ∈ P'.headD [] ∧
        ∀ r₁' x₁, unbumpRowOpt r₁ x = some (r₁', x₁) → RowDom r₁' (P.headD [])) := by
  induction P' generalizing k with
  | nil => exact False.elim hrem
  | cons r rs ih =>
    cases k with
    | zero =>
      have hr : IsRow r := by cases rs <;> [exact hP'; exact hP'.1]
      obtain ⟨r', y, hp⟩ := popLast_of_nonempty hr.1
      have hr_eq : r = r' ++ [y] := popLast_some_eq hp
      have hr'_pw : r'.Pairwise (· ≤ ·) := by
        have hpw := hr.2
        rw [hr_eq, List.pairwise_append] at hpw
        exact hpw.1
      refine ⟨if r' = [] then rs else r' :: rs, y, ?_, ?_, ?_⟩
      · simp [rowDeleteOpt, hp]
      · split_ifs with hnil
        · subst hnil
          cases rs with
          | nil => trivial
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            have hr₂_ne : r₂ ≠ [] := by cases rs' <;> [exact hP'.2.2.1; exact hP'.2.2.1.1]
            have hpos := List.length_pos_iff.mpr hr₂_ne
            rw [hr_eq] at hrem; simp only [List.nil_append, List.length_singleton] at hrem; omega
        · cases rs with
          | nil => exact ⟨hnil, hr'_pw⟩
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            rw [hr_eq] at hrem; simp at hrem
            refine ⟨⟨hnil, hr'_pw⟩, ?_, hP'.2.2⟩
            exact RowDom.drop_last_left (hr_eq ▸ hP'.2.1) hrem
      · intro r₁ hdom
        refine ⟨by rw [hr_eq]; simp, fun r₁' x₁ hu => ?_⟩
        split_ifs with hnil
        · subst hnil
          cases rs with
          | nil => trivial
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            have hr₂_ne : r₂ ≠ [] := by cases rs' <;> [exact hP'.2.2.1; exact hP'.2.2.1.1]
            have hpos := List.length_pos_iff.mpr hr₂_ne
            rw [hr_eq] at hrem; simp only [List.nil_append, List.length_singleton] at hrem; omega
        · exact RowDom_unbumpRowOpt_append (hr_eq ▸ hdom) hu
    | succ k' =>
      cases rs with
      | nil => exact False.elim hrem
      | cons r₂ rs' =>
        simp only [shape, List.map_cons, IsRemovableShape] at hrem
        obtain ⟨P_rs, y, hd_rs, hssyt_rs, hdom_rs⟩ := ih hP'.2.2 hrem
        have ⟨hy_mem, hdom_step⟩ := hdom_rs r hP'.2.1
        have ⟨w, hw, hwy⟩ := RowDom.exists_lt hP'.2.1 hy_mem
        have hne : unbumpRowOpt r y ≠ none := by
          intro hnone
          exact not_le.mpr hwy ((unbumpRowOpt_none_iff r y).mp hnone w hw)
        cases hu : unbumpRowOpt r y with
        | none => exact False.elim (hne hu)
        | some q =>
          rcases q with ⟨r', x'⟩
          refine ⟨r' :: P_rs, x', ?_, ?_, ?_⟩
          · simp [rowDeleteOpt, hd_rs, hu]
          · have hq1 : IsRow r' := ⟨unbumpRowOpt_some_nonempty hu, unbumpRowOpt_pairwise hP'.1.2 hu⟩
            cases hP_rs : P_rs with
            | nil => exact hq1
            | cons r₂' rs'' =>
              refine ⟨hq1, ?_, hP_rs ▸ hssyt_rs⟩
              have h := hdom_step r' x' hu
              rw [hP_rs] at h
              exact h
          · intro r₁ hdom
            refine ⟨unbumpRowOpt_some_mem hu, fun r₁' x₁ hu1 => ?_⟩
            exact RowDom_unbumpRowOpt_both hdom hu hu1

/-! ### Properties of `appendAtRow` and `popAtRowOpt` -/

lemma appendAtRow_isSSYT {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hadd : IsAddableShape (shape Q) k)
    (hle : ∀ r ∈ Q, ∀ x ∈ r, x ≤ u) (hlt : AllLtAbove Q k u) :
    IsSSYT (appendAtRow Q k u) := by
  induction Q generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨by simp, by simp⟩
    | succ _ => exact False.elim hadd
  | cons r rs ih =>
    cases k with
    | zero =>
      have hr : IsRow r := by cases rs <;> [exact hQ; exact hQ.1]
      have hr_u : IsRow (r ++ [u]) := by
        refine ⟨by simp, ?_⟩
        rw [List.pairwise_append]
        exact ⟨hr.2, by simp, fun x hx _ hy => by simp at hy; subst hy; exact hle r (by simp) x hx⟩
      cases rs with
      | nil => exact hr_u
      | cons r₂ rs' =>
        exact ⟨hr_u, RowDom.append_left u hQ.2.1, hQ.2.2⟩
    | succ k' =>
      cases rs with
      | nil =>
        cases k' with
        | zero =>
          obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hQ.1
          exact ⟨hQ, ⟨hlt.1 a (by simp), trivial⟩, ⟨by simp, by simp⟩⟩
        | succ _ => exact False.elim hadd
      | cons r₂ rs' =>
        cases k' with
        | zero =>
          simp only [shape, List.map_cons, IsAddableShape] at hadd
          have hih := ih hQ.2.2 (k := 0) (by cases rs' <;> trivial)
            (fun r' hr' => hle r' (List.mem_cons_of_mem r hr')) trivial
          exact ⟨hQ.1, RowDom.append_right hQ.2.1 hadd hlt.1, hih⟩
        | succ k'' =>
          simp only [shape, List.map_cons, IsAddableShape] at hadd
          have hih := ih hQ.2.2 (k := k'' + 1) hadd
            (fun r' hr' => hle r' (List.mem_cons_of_mem r hr')) hlt.2
          exact ⟨hQ.1, hQ.2.1, hih⟩

lemma popAtRowOpt_appendAtRow {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hk : k ≤ Q.length) :
    popAtRowOpt (appendAtRow Q k u) k = some (Q, u) := by
  induction Q generalizing k with
  | nil =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [appendAtRow, popAtRowOpt, popLast]
  | cons r rs ih =>
    cases k with
    | zero =>
      have hr : r ≠ [] := by cases rs <;> [exact hQ.1; exact hQ.1.1]
      simp [appendAtRow, popAtRowOpt, popLast_append, hr]
    | succ k' =>
      have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ.2.2]
      simp [appendAtRow, popAtRowOpt, ih hrs (Nat.le_of_succ_le_succ hk)]

lemma appendAtRow_popAtRowOpt {Q' Q : List (List α)} {k : ℕ} {u : α}
    (hQ' : IsSSYT Q') (hrem : IsRemovableShape (shape Q') k)
    (hp : popAtRowOpt Q' k = some (Q, u)) :
    appendAtRow Q k u = Q' := by
  induction Q' generalizing Q k with
  | nil => simp [popAtRowOpt] at hp
  | cons r rs ih =>
    cases k with
    | zero =>
      unfold popAtRowOpt at hp
      cases hpl : popLast r with
      | none => rw [hpl] at hp; simp at hp
      | some p =>
        rcases p with ⟨r_init, y⟩
        rw [hpl] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hr_eq := popLast_some_eq hpl
        split_ifs with hnil
        · subst hnil
          cases rs with
          | nil => simpa [appendAtRow] using hr_eq.symm
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            have hr₂_ne : r₂ ≠ [] := by cases rs' <;> [exact hQ'.2.2.1; exact hQ'.2.2.1.1]
            have hpos := List.length_pos_iff.mpr hr₂_ne
            rw [hr_eq] at hrem; simp only [List.nil_append, List.length_singleton] at hrem; omega
        · simp [appendAtRow, ← hr_eq]
    | succ k' =>
      have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ'.2.2]
      simp only [shape, List.map_cons, IsRemovableShape] at hrem
      unfold popAtRowOpt at hp
      cases hp' : popAtRowOpt rs k' with
      | none => rw [hp'] at hp; simp at hp
      | some p =>
        rcases p with ⟨rs', y⟩
        rw [hp'] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        simp [appendAtRow, ih hrs hrem hp']

lemma popAtRowOpt_isSSYT {Q' Q : List (List α)} {k : ℕ} {u : α}
    (hQ' : IsSSYT Q') (hrem : IsRemovableShape (shape Q') k)
    (hp : popAtRowOpt Q' k = some (Q, u)) :
    IsSSYT Q := by
  induction Q' generalizing Q k with
  | nil => simp [popAtRowOpt] at hp
  | cons r rs ih =>
    cases k with
    | zero =>
      unfold popAtRowOpt at hp
      cases hpl : popLast r with
      | none => rw [hpl] at hp; simp at hp
      | some p =>
        rcases p with ⟨r_init, y⟩
        rw [hpl] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hr_eq := popLast_some_eq hpl
        have hr_pw : r.Pairwise (· ≤ ·) := by cases rs <;> [exact hQ'.2; exact hQ'.1.2]
        rw [hr_eq, List.pairwise_append] at hr_pw
        split_ifs with hnil
        · cases rs with
          | nil => trivial
          | cons r₂ rs' => exact hQ'.2.2
        · cases rs with
          | nil => exact ⟨hnil, hr_pw.1⟩
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape] at hrem
            rw [hr_eq] at hrem; simp at hrem
            exact ⟨⟨hnil, hr_pw.1⟩, RowDom.drop_last_left (hr_eq ▸ hQ'.2.1) hrem, hQ'.2.2⟩
    | succ k' =>
      cases rs with
      | nil => exact False.elim hrem
      | cons r₂ rs' =>
        simp only [shape, List.map_cons, IsRemovableShape] at hrem
        unfold popAtRowOpt at hp
        cases hp' : popAtRowOpt (r₂ :: rs') k' with
        | none => rw [hp'] at hp; simp at hp
        | some p =>
          rcases p with ⟨rs_new, y⟩
          rw [hp'] at hp
          simp only [Option.some.injEq, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          have hssyt_p : IsSSYT rs_new := ih hQ'.2.2 hrem hp'
          cases hp1 : rs_new with
          | nil => exact hQ'.1
          | cons r₂' rs'' =>
            refine ⟨hQ'.1, ?_, hp1 ▸ hssyt_p⟩
            cases k' with
            | zero =>
              unfold popAtRowOpt at hp'
              cases hpl : popLast r₂ with
              | none => rw [hpl] at hp'; simp at hp'
              | some q =>
                rcases q with ⟨r₂_init, y₂⟩
                rw [hpl] at hp'
                simp only [Option.some.injEq, Prod.mk.injEq] at hp'
                have hr₂_eq := popLast_some_eq hpl
                have hq1 : (if r₂_init = [] then rs' else r₂_init :: rs') = r₂' :: rs'' := by
                  rw [hp'.1, hp1]
                split_ifs at hq1 with hnil
                · subst hnil
                  cases rs' with
                  | nil => simp at hq1
                  | cons r₃ rs''' =>
                    simp only [List.map_cons, IsRemovableShape] at hrem
                    have hr₃_ne : r₃ ≠ [] := by cases rs''' <;> [exact hQ'.2.2.2.2.1; exact hQ'.2.2.2.2.1.1]
                    have hpos := List.length_pos_iff.mpr hr₃_ne
                    rw [hr₂_eq] at hrem; simp only [List.nil_append, List.length_singleton] at hrem; omega
                · simp only [List.cons.injEq] at hq1
                  rw [← hq1.1]
                  have hdom := hQ'.2.1
                  rw [hr₂_eq] at hdom
                  exact RowDom.of_getElem (Nat.le_trans (by simp) hdom.length_le)
                    (fun j hj => by
                      have h := hdom.getElem_lt j (by simp; omega)
                      simpa [List.getElem_append_left hj] using h)
            | succ k'' =>
              unfold popAtRowOpt at hp'
              cases hp'' : popAtRowOpt rs' k'' with
              | none => rw [hp''] at hp'; simp at hp'
              | some q =>
                rcases q with ⟨rs'_new, y₂⟩
                rw [hp''] at hp'
                simp only [Option.some.injEq, Prod.mk.injEq] at hp'
                have hq1 : r₂ :: rs'_new = r₂' :: rs'' := by rw [hp'.1, hp1]
                simp only [List.cons.injEq] at hq1
                rw [← hq1.1]
                exact hQ'.2.1

/-! ### `findMaxRow` on SSYT `Q` -/

def lastOpt : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: xs => lastOpt xs

omit [LinearOrder α] in
lemma lastOpt_append (r : List α) (u : α) : lastOpt (r ++ [u]) = some u := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs => exact ih

omit [LinearOrder α] in
lemma lastOpt_of_nonempty {r : List α} (hr : r ≠ []) : ∃ u, lastOpt r = some u := by
  induction r with
  | nil => exact False.elim (hr rfl)
  | cons a as ih =>
    cases as with
    | nil => exact ⟨a, rfl⟩
    | cons b bs => exact ih (by simp)

omit [LinearOrder α] in
lemma lastOpt_mem {r : List α} {u : α} (h : lastOpt r = some u) : u ∈ r := by
  induction r with
  | nil => simp [lastOpt] at h
  | cons a as ih =>
    cases as with
    | nil => simp [lastOpt] at h; simp [h]
    | cons b bs => exact List.mem_cons_of_mem a (ih h)

lemma le_lastOpt_of_pairwise {r : List α} {u : α}
    (hr : r.Pairwise (· ≤ ·)) (h : lastOpt r = some u) : ∀ x ∈ r, x ≤ u := by
  induction r with
  | nil => simp [lastOpt] at h
  | cons a as ih =>
    rw [List.pairwise_cons] at hr
    cases as with
    | nil =>
      simp [lastOpt] at h
      intro x hx; simp at hx; subst hx; exact le_of_eq h
    | cons b bs =>
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hr.1 u (lastOpt_mem h)
      · exact ih hr.2 h x (by simpa using hx)

omit [LinearOrder α] in
lemma lastOpt_eq_of_popLast {r r' : List α} {u : α} (h : popLast r = some (r', u)) :
    lastOpt r = some u := by
  rw [popLast_some_eq h, lastOpt_append]

def findMaxRow : List (List α) → Option (ℕ × α)
  | [] => none
  | r :: rs =>
    match lastOpt r, findMaxRow rs with
    | none, _ => none
    | some a, none => some (0, a)
    | some a, some (k, b) =>
      if a < b then some (k + 1, b) else some (0, a)

lemma findMaxRow_of_isSSYT_nonempty {Q : List (List α)} (hQ : IsSSYT Q) (hne : Q ≠ []) :
    ∃ k u, findMaxRow Q = some (k, u) := by
  induction Q with
  | nil => exact False.elim (hne rfl)
  | cons r rs ih =>
    have hr : r ≠ [] := by cases rs <;> [exact hQ.1; exact hQ.1.1]
    obtain ⟨a, ha⟩ := lastOpt_of_nonempty hr
    cases rs with
    | nil => exact ⟨0, a, by simp [findMaxRow, ha]⟩
    | cons r₂ rs' =>
      obtain ⟨k, b, hfm⟩ := ih hQ.2.2 (by simp)
      unfold findMaxRow
      rw [ha, hfm]
      dsimp only
      split_ifs
      · exact ⟨k + 1, b, rfl⟩
      · exact ⟨0, a, rfl⟩

lemma findMaxRow_le {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hfm : findMaxRow Q = some (k, u)) :
    ∀ r ∈ Q, ∀ x ∈ r, x ≤ u := by
  induction Q generalizing k u with
  | nil => simp [findMaxRow] at hfm
  | cons r rs ih =>
    have hr : IsRow r := by cases rs <;> [exact hQ; exact hQ.1]
    unfold findMaxRow at hfm
    cases hl : lastOpt r with
    | none => rw [hl] at hfm; simp at hfm
    | some a =>
      rw [hl] at hfm
      cases hfm' : findMaxRow rs with
      | none =>
        rw [hfm'] at hfm
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨rfl, rfl⟩
        have hrs_nil : rs = [] := by
          cases rs with
          | nil => rfl
          | cons r₂ rs' =>
            obtain ⟨k', b', h'⟩ := findMaxRow_of_isSSYT_nonempty hQ.2.2 (by simp)
            rw [h'] at hfm'; simp at hfm'
        subst hrs_nil
        intro r' hr' x hx
        simp at hr'; subst hr'
        exact le_lastOpt_of_pairwise hr.2 hl x hx
      | some p =>
        rcases p with ⟨k', b⟩
        rw [hfm'] at hfm
        dsimp only at hfm
        have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ.2.2]
        split_ifs at hfm with hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          intro r' hr' x hx
          simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact le_trans (le_lastOpt_of_pairwise hr.2 hl x hx) (le_of_lt hab)
          · exact ih hrs hfm' r' hr' x hx
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          intro r' hr' x hx
          simp only [List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact le_lastOpt_of_pairwise hr.2 hl x hx
          · exact le_trans (ih hrs hfm' r' hr' x hx) (not_lt.mp hab)

lemma findMaxRow_allLtAbove {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hfm : findMaxRow Q = some (k, u)) :
    AllLtAbove Q k u := by
  induction Q generalizing k u with
  | nil => simp [findMaxRow] at hfm
  | cons r rs ih =>
    have hr : IsRow r := by cases rs <;> [exact hQ; exact hQ.1]
    unfold findMaxRow at hfm
    cases hl : lastOpt r with
    | none => rw [hl] at hfm; simp at hfm
    | some a =>
      rw [hl] at hfm
      cases hfm' : findMaxRow rs with
      | none =>
        rw [hfm'] at hfm
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨rfl, rfl⟩
        trivial
      | some p =>
        rcases p with ⟨k', b⟩
        rw [hfm'] at hfm
        dsimp only at hfm
        have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ.2.2]
        split_ifs at hfm with hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          exact ⟨fun x hx => lt_of_le_of_lt (le_lastOpt_of_pairwise hr.2 hl x hx) hab, ih hrs hfm'⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          trivial

lemma findMaxRow_mem {Q : List (List α)} {k : ℕ} {u : α}
    (hfm : findMaxRow Q = some (k, u)) : ∃ r ∈ Q, u ∈ r := by
  induction Q generalizing k u with
  | nil => simp [findMaxRow] at hfm
  | cons r rs ih =>
    unfold findMaxRow at hfm
    cases hl : lastOpt r with
    | none => rw [hl] at hfm; simp at hfm
    | some a =>
      rw [hl] at hfm
      cases hfm' : findMaxRow rs with
      | none =>
        rw [hfm'] at hfm
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨rfl, rfl⟩
        exact ⟨r, by simp, lastOpt_mem hl⟩
      | some p =>
        rcases p with ⟨k', b⟩
        rw [hfm'] at hfm
        dsimp only at hfm
        split_ifs at hfm with hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          obtain ⟨r', hr', hu⟩ := ih hfm'
          exact ⟨r', List.mem_cons_of_mem r hr', hu⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          exact ⟨r, by simp, lastOpt_mem hl⟩

lemma findMaxRow_removable_and_pop {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hfm : findMaxRow Q = some (k, u)) :
    IsRemovableShape (shape Q) k ∧ ∃ Q', popAtRowOpt Q k = some (Q', u) := by
  induction Q generalizing k u with
  | nil => simp [findMaxRow] at hfm
  | cons r rs ih =>
    have hr : IsRow r := by cases rs <;> [exact hQ; exact hQ.1]
    unfold findMaxRow at hfm
    cases hl : lastOpt r with
    | none => rw [hl] at hfm; simp at hfm
    | some a =>
      rw [hl] at hfm
      cases hfm' : findMaxRow rs with
      | none =>
        rw [hfm'] at hfm
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨rfl, rfl⟩
        have hrs_nil : rs = [] := by
          cases rs with
          | nil => rfl
          | cons r₂ rs' =>
            obtain ⟨k', b', h'⟩ := findMaxRow_of_isSSYT_nonempty hQ.2.2 (by simp)
            rw [h'] at hfm'; simp at hfm'
        subst hrs_nil
        obtain ⟨r', y, hpl⟩ := popLast_of_nonempty hr.1
        have hya : y = a := Option.some.inj ((lastOpt_eq_of_popLast hpl).symm.trans hl)
        subst hya
        exact ⟨List.length_pos_iff.mpr hr.1, if r' = [] then [] else [r'], by simp [popAtRowOpt, hpl]⟩
      | some p =>
        rcases p with ⟨k', b⟩
        rw [hfm'] at hfm
        dsimp only at hfm
        have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ.2.2]
        split_ifs at hfm with hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          obtain ⟨hrem, Q', hpop⟩ := ih hrs hfm'
          exact ⟨by simpa [shape, IsRemovableShape] using hrem, r :: Q', by simp [popAtRowOpt, hpop]⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          obtain ⟨r', y, hpl⟩ := popLast_of_nonempty hr.1
          have hya : y = a := Option.some.inj ((lastOpt_eq_of_popLast hpl).symm.trans hl)
          subst hya
          refine ⟨?_, if r' = [] then rs else r' :: rs, by simp [popAtRowOpt, hpl]⟩
          cases rs with
          | nil => exact List.length_pos_iff.mpr hr.1
          | cons r₂ rs' =>
            simp only [shape, List.map_cons, IsRemovableShape]
            have hle := hQ.2.1.length_le
            by_contra hlt
            have heq : r₂.length = r.length := by omega
            have hr_eq := popLast_some_eq hpl
            have hpos : 0 < r.length := List.length_pos_iff.mpr hr.1
            have hidx : r.length - 1 < r₂.length := by omega
            have hlt_elem := hQ.2.1.getElem_lt (r.length - 1) hidx
            have hlast : r[r.length - 1]'(by omega) = y := by
              simp [hr_eq]
            rw [hlast] at hlt_elem
            have hmax := findMaxRow_le hQ.2.2 hfm' r₂ (by simp) (r₂[r.length - 1]'hidx) (List.getElem_mem hidx)
            exact not_lt.mpr (le_trans hmax (not_lt.mp hab)) hlt_elem

lemma findMaxRow_appendAtRow {Q : List (List α)} {k : ℕ} {u : α}
    (hQ : IsSSYT Q) (hk : k ≤ Q.length)
    (hle : ∀ r ∈ Q, ∀ x ∈ r, x ≤ u) (hlt : AllLtAbove Q k u) :
    findMaxRow (appendAtRow Q k u) = some (k, u) := by
  induction Q generalizing k with
  | nil =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simp [appendAtRow, findMaxRow, lastOpt]
  | cons r rs ih =>
    cases k with
    | zero =>
      simp only [appendAtRow, findMaxRow, lastOpt_append]
      cases hfm' : findMaxRow rs with
      | none => rfl
      | some p =>
        rcases p with ⟨k', b⟩
        obtain ⟨r', hr', hp2⟩ := findMaxRow_mem hfm'
        have hpu : b ≤ u := hle r' (List.mem_cons_of_mem r hr') b hp2
        simp [not_lt.mpr hpu]
    | succ k' =>
      have hr : r ≠ [] := by cases rs <;> [exact hQ.1; exact hQ.1.1]
      have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hQ.2.2]
      obtain ⟨a, ha⟩ := lastOpt_of_nonempty hr
      have hau : a < u := hlt.1 a (lastOpt_mem ha)
      have hih := ih hrs (Nat.le_of_succ_le_succ hk)
        (fun r' hr' => hle r' (List.mem_cons_of_mem r hr')) hlt.2
      simp [appendAtRow, findMaxRow, ha, hih, hau]

lemma allLtAbove_mem_imp_le {Q : List (List α)} {k k' : ℕ} {u : α}
    (hlt : AllLtAbove Q k u) (hmem : ∃ r, Q[k']? = some r ∧ u ∈ r) :
    k ≤ k' := by
  induction Q generalizing k k' with
  | nil =>
    obtain ⟨r, hr, _⟩ := hmem
    simp at hr
  | cons r rs ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k₁ =>
      cases k' with
      | zero =>
        obtain ⟨r', hr', hu⟩ := hmem
        simp at hr'; subst hr'
        exact False.elim (lt_irrefl u (hlt.1 u hu))
      | succ k₁' =>
        exact Nat.succ_le_succ (ih hlt.2 hmem)

lemma findMaxRow_getElem_mem {Q : List (List α)} {k : ℕ} {u : α}
    (hfm : findMaxRow Q = some (k, u)) : ∃ r, Q[k]? = some r ∧ u ∈ r := by
  induction Q generalizing k u with
  | nil => simp [findMaxRow] at hfm
  | cons r rs ih =>
    unfold findMaxRow at hfm
    cases hl : lastOpt r with
    | none => rw [hl] at hfm; simp at hfm
    | some a =>
      rw [hl] at hfm
      cases hfm' : findMaxRow rs with
      | none =>
        rw [hfm'] at hfm
        simp only [Option.some.injEq, Prod.mk.injEq] at hfm
        rcases hfm with ⟨rfl, rfl⟩
        exact ⟨r, rfl, lastOpt_mem hl⟩
      | some p =>
        rcases p with ⟨k', b⟩
        rw [hfm'] at hfm
        dsimp only at hfm
        split_ifs at hfm with hab
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          exact ih hfm'
        · simp only [Option.some.injEq, Prod.mk.injEq] at hfm
          rcases hfm with ⟨rfl, rfl⟩
          exact ⟨r, rfl, lastOpt_mem hl⟩

omit [LinearOrder α] in
lemma mem_appendAtRow_at {Q : List (List α)} {k k' : ℕ} {u x : α}
    (h : ∃ r, Q[k']? = some r ∧ x ∈ r) :
    ∃ r', (appendAtRow Q k u)[k']? = some r' ∧ x ∈ r' := by
  induction Q generalizing k k' with
  | nil =>
    obtain ⟨r, hr, _⟩ := h
    simp at hr
  | cons r rs ih =>
    cases k with
    | zero =>
      cases k' with
      | zero =>
        obtain ⟨r0, hr0, hx⟩ := h
        simp at hr0; subst hr0
        exact ⟨r ++ [u], rfl, by simp [hx]⟩
      | succ k'' => exact h
    | succ k₁ =>
      cases k' with
      | zero => exact h
      | succ k'' => exact ih h

omit [LinearOrder α] in
lemma mem_appendAtRow_subset {Q : List (List α)} {k : ℕ} {u : α} :
    ∀ r ∈ appendAtRow Q k u, ∀ x ∈ r, x = u ∨ ∃ r' ∈ Q, x ∈ r' := by
  induction Q generalizing k with
  | nil =>
    intro r hr x hx
    simp [appendAtRow] at hr; subst hr
    simp at hx; exact Or.inl hx
  | cons r₀ rs ih =>
    cases k with
    | zero =>
      intro r hr x hx
      simp only [appendAtRow, List.mem_cons] at hr
      rcases hr with rfl | hr
      · simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr ⟨r₀, by simp, hx⟩
        · exact Or.inl rfl
      · exact Or.inr ⟨r, List.mem_cons_of_mem r₀ hr, hx⟩
    | succ k' =>
      intro r hr x hx
      simp only [appendAtRow, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact Or.inr ⟨r, by simp, hx⟩
      · rcases ih r hr x hx with rfl | ⟨r', hr', hx'⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨r', List.mem_cons_of_mem r₀ hr', hx'⟩

lemma allLtAbove_mono {Q : List (List α)} {k₁ k₂ : ℕ} {u : α}
    (hle : k₁ ≤ k₂) (h : AllLtAbove Q k₂ u) : AllLtAbove Q k₁ u := by
  induction Q generalizing k₁ k₂ with
  | nil => cases k₁ <;> trivial
  | cons r rs ih =>
    cases k₁ with
    | zero => trivial
    | succ k₁' =>
      cases k₂ with
      | zero => omega
      | succ k₂' => exact ⟨h.1, ih (Nat.le_of_succ_le_succ hle) h.2⟩

lemma allLtAbove_of_forall_lt {Q : List (List α)} {r : ℕ} {u : α}
    (h : ∀ row ∈ Q, ∀ x ∈ row, x < u) : AllLtAbove Q r u := by
  induction Q generalizing r with
  | nil => cases r <;> trivial
  | cons r₀ rs₀ ih =>
    cases r with
    | zero => trivial
    | succ r' =>
      exact ⟨fun x hx => h r₀ (by simp) x hx,
        ih (fun r₁ hr₁ => h r₁ (List.mem_cons_of_mem r₀ hr₁))⟩

lemma size_eq_zero_iff {P : List (List α)} (hP : IsSSYT P) : size P = 0 ↔ P = [] := by
  constructor
  · intro h
    cases P with
    | nil => rfl
    | cons r rs =>
      have hr : r ≠ [] := by cases rs <;> [exact hP.1; exact hP.1.1]
      simp [size, shape] at h
      exact False.elim (hr h.1)
  · rintro rfl; rfl

/-! ### RSK Correspondence: `Biword α m ≃ SSYTPair α m` -/

def lexLe (p q : α × α) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

lemma lexLe_trans {a b c : α × α} (hab : lexLe a b) (hbc : lexLe b c) : lexLe a c := by
  rcases hab with h1 | ⟨he1, h2⟩ <;> rcases hbc with h3 | ⟨he2, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (he2 ▸ h1)
  · exact Or.inl (he1 ▸ h3)
  · exact Or.inr ⟨he1.trans he2, le_trans h2 h4⟩

def IsBiword (w : List (α × α)) : Prop :=
  w.Pairwise lexLe

def rskStep (PQ : List (List α) × List (List α)) (uv : α × α) :
    List (List α) × List (List α) :=
  let res := rowInsert PQ.1 uv.2
  (res.1, appendAtRow PQ.2 res.2 uv.1)

def rsk (w : List (α × α)) : List (List α) × List (List α) :=
  w.foldl rskStep ([], [])

def rskInvAux : ℕ → List (List α) × List (List α) → List (α × α)
  | 0, _ => []
  | m + 1, (P, Q) =>
    match findMaxRow Q with
    | none => []
    | some (k, u) =>
      match rowDeleteOpt P k, popAtRowOpt Q k with
      | some (P', v), some (Q', _) => rskInvAux m (P', Q') ++ [(u, v)]
      | _, _ => []

lemma rsk_append_singleton (w : List (α × α)) (uv : α × α) :
    rsk (w ++ [uv]) = rskStep (rsk w) uv := by
  simp [rsk]

lemma rsk_forward (w : List (α × α)) (hw : IsBiword w) :
    let PQ := rsk w
    IsSSYT PQ.1 ∧ IsSSYT PQ.2 ∧ shape PQ.1 = shape PQ.2 ∧ size PQ.1 = w.length ∧
    (∀ r ∈ PQ.2, ∀ x ∈ r, ∃ p ∈ w, p.1 = x) ∧
    rskInvAux w.length PQ = w ∧
    (∀ w₀ u₀ v₀, w = w₀ ++ [(u₀, v₀)] →
      IsSSYT (rsk w₀).1 ∧
      let res := rowInsert (rsk w₀).1 v₀
      PQ.1 = res.1 ∧ findMaxRow PQ.2 = some (res.2, u₀)) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨trivial, trivial, rfl, rfl, ?_, rfl, ?_⟩
    · intro r hr; simp [rsk] at hr
    · intro w₀ u₀ v₀ h; simp at h
  | append_singleton w_prev uv ih =>
    rcases uv with ⟨u, v⟩
    have hw_prev : IsBiword w_prev := by
      unfold IsBiword at hw
      rw [List.pairwise_append] at hw
      exact hw.1
    have hw_last : ∀ p ∈ w_prev, lexLe p (u, v) := by
      unfold IsBiword at hw
      rw [List.pairwise_append] at hw
      intro p hp
      exact hw.2.2 p hp (u, v) (by simp)
    obtain ⟨hP_prev, hQ_prev, hsh_prev, hsz_prev, hmem_prev, hinv_prev, hlast_prev⟩ := ih hw_prev
    set P_prev := (rsk w_prev).1
    set Q_prev := (rsk w_prev).2
    set res := rowInsert P_prev v
    set P := res.1
    set r := res.2
    set Q := appendAtRow Q_prev r u
    have hPQ_eq : rsk (w_prev ++ [(u, v)]) = (P, Q) := rsk_append_singleton w_prev (u, v)
    have hle_Q : ∀ row ∈ Q_prev, ∀ x ∈ row, x ≤ u := by
      intro row hrow x hx
      obtain ⟨p, hp, rfl⟩ := hmem_prev row hrow x hx
      rcases hw_last p hp with hlt | ⟨heq, _⟩
      · exact le_of_lt hlt
      · exact le_of_eq heq
    have hlt_above : AllLtAbove Q_prev r u := by
      by_cases hall : ∀ p ∈ w_prev, p.1 < u
      · exact allLtAbove_of_forall_lt fun row hrow x hx => by
          obtain ⟨p, hp, rfl⟩ := hmem_prev row hrow x hx
          exact hall p hp
      · push Not at hall
        obtain ⟨p, hp, hup⟩ := hall
        have hne : w_prev ≠ [] := List.ne_nil_of_mem hp
        obtain ⟨w₀, uv₀, hpl⟩ := popLast_of_nonempty hne
        have hw_eq : w_prev = w₀ ++ [uv₀] := popLast_some_eq hpl
        rcases uv₀ with ⟨u₀, v₀⟩
        have hu₀_eq : u₀ = u := by
          have h1 : p.1 ≤ u₀ := by
            rw [hw_eq] at hp
            simp only [List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · unfold IsBiword at hw_prev
              rw [hw_eq, List.pairwise_append] at hw_prev
              rcases hw_prev.2.2 p hp (u₀, v₀) (by simp) with hlt | ⟨heq, _⟩
              · exact le_of_lt hlt
              · exact le_of_eq heq
            · exact le_refl u₀
          have h2 : u₀ ≤ u := by
            have hm : (u₀, v₀) ∈ w_prev := by rw [hw_eq]; simp
            rcases hw_last (u₀, v₀) hm with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq
          exact le_antisymm h2 (le_trans hup h1)
        rcases hu₀_eq with rfl
        have hv₀_le : v₀ ≤ v := by
          have hm : (u₀, v₀) ∈ w_prev := by rw [hw_eq]; simp
          rcases hw_last (u₀, v₀) hm with hlt | ⟨_, hle⟩
          · exact False.elim (lt_irrefl u₀ hlt)
          · exact hle
        obtain ⟨hP₀_ssyt, hP_prev_eq, hfm_prev⟩ := hlast_prev w₀ u₀ v₀ hw_eq
        have hr_le : r ≤ (rowInsert (rsk w₀).1 v₀).2 := by
          have h := rowInsert_le_of_le hP₀_ssyt hv₀_le
          rw [← hP_prev_eq] at h
          exact h
        exact allLtAbove_mono hr_le (findMaxRow_allLtAbove hQ_prev hfm_prev)
    have hP_ssyt : IsSSYT P := rowInsert_isSSYT hP_prev v
    have hadd_Q : IsAddableShape (shape Q_prev) r := hsh_prev ▸ rowInsert_isAddable hP_prev v
    have hQ_ssyt : IsSSYT Q := appendAtRow_isSSYT hQ_prev hadd_Q hle_Q hlt_above
    have hsh : shape P = shape Q := by
      rw [rowInsert_shape, appendAtRow_shape, hsh_prev]
    have hsz : size P = (w_prev ++ [(u, v)]).length := by
      rw [rowInsert_size, hsz_prev, List.length_append, List.length_singleton]
    have hmem : ∀ row ∈ Q, ∀ x ∈ row, ∃ p ∈ w_prev ++ [(u, v)], p.1 = x := by
      intro row hrow x hx
      rcases mem_appendAtRow_subset row hrow x hx with hxu | ⟨row', hrow', hx'⟩
      · exact ⟨(u, v), by simp, hxu.symm⟩
      · obtain ⟨p, hp, rfl⟩ := hmem_prev row' hrow' x hx'
        exact ⟨p, List.mem_append_left _ hp, rfl⟩
    have hr_le_len : r ≤ Q_prev.length := by
      have hlen_eq : P_prev.length = Q_prev.length := by
        simpa [shape] using congrArg List.length hsh_prev
      rw [← hlen_eq]
      exact rowInsert_idx_le P_prev v
    have hfm : findMaxRow Q = some (r, u) := findMaxRow_appendAtRow hQ_prev hr_le_len hle_Q hlt_above
    have hdel : rowDeleteOpt P r = some (P_prev, v) := rowDeleteOpt_rowInsert hP_prev v
    have hpop : popAtRowOpt Q r = some (Q_prev, u) := popAtRowOpt_appendAtRow hQ_prev hr_le_len
    have hinv : rskInvAux (w_prev ++ [(u, v)]).length (P, Q) = w_prev ++ [(u, v)] := by
      rw [List.length_append, List.length_singleton]
      simp only [rskInvAux, hfm, hdel, hpop]
      exact congrArg (· ++ [(u, v)]) hinv_prev
    rw [hPQ_eq]
    refine ⟨hP_ssyt, hQ_ssyt, hsh, hsz, hmem, hinv, ?_⟩
    intro w₀ u₀ v₀ hcat
    have h1 := List.append_inj_left' hcat (by simp)
    have h2 := List.append_inj_right' hcat (by simp)
    simp only [List.singleton_inj, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl⟩
    subst h1
    exact ⟨hP_prev, rfl, hfm⟩

lemma rsk_backward : ∀ (m : ℕ) (P Q : List (List α)),
    IsSSYT P → IsSSYT Q → shape P = shape Q → size P = m →
    (rskInvAux m (P, Q)).length = m ∧
    IsBiword (rskInvAux m (P, Q)) ∧
    rsk (rskInvAux m (P, Q)) = (P, Q) ∧
    (∀ k u P' v Q', m = (m - 1) + 1 →
      findMaxRow Q = some (k, u) →
      rowDeleteOpt P k = some (P', v) →
      popAtRowOpt Q k = some (Q', u) →
      rskInvAux m (P, Q) = rskInvAux (m - 1) (P', Q') ++ [(u, v)]) := by
  intro m
  induction m with
  | zero =>
    intro P Q hP hQ hsh hsz
    have hP_nil : P = [] := (size_eq_zero_iff hP).mp hsz
    subst hP_nil
    have hQ_nil : Q = [] := by
      have hlen : Q.length = 0 := by simpa [shape] using congrArg List.length hsh.symm
      exact List.eq_nil_of_length_eq_zero hlen
    subst hQ_nil
    refine ⟨rfl, by simp [IsBiword, rskInvAux], rfl, ?_⟩
    intro _ _ _ _ _ h; omega
  | succ m' ih =>
    intro P Q hP hQ hsh hsz
    have hQ_ne : Q ≠ [] := by
      intro hnil
      subst hnil
      have hlen : P.length = 0 := by simpa [shape] using congrArg List.length hsh
      rw [List.eq_nil_of_length_eq_zero hlen] at hsz
      simp [size, shape] at hsz
    obtain ⟨k, u, hfm⟩ := findMaxRow_of_isSSYT_nonempty hQ hQ_ne
    obtain ⟨hremQ, Q', hpopQ⟩ := findMaxRow_removable_and_pop hQ hfm
    have hremP : IsRemovableShape (shape P) k := hsh ▸ hremQ
    obtain ⟨P', v, hdelP, hP'_ssyt, _⟩ := rowDeleteOpt_exists_and_isSSYT hP hremP
    have hQ'_ssyt : IsSSYT Q' := popAtRowOpt_isSSYT hQ hremQ hpopQ
    have hP_ins : rowInsert P' v = (P, k) := rowInsert_rowDeleteOpt hP hremP hdelP
    have hQ_app : appendAtRow Q' k u = Q := appendAtRow_popAtRowOpt hQ hremQ hpopQ
    have hsh' : shape P' = shape Q' := by
      have h1 : incAt (shape P') k = shape P := by
        have := rowInsert_shape P' v
        rw [hP_ins] at this
        exact this.symm
      have h2 : incAt (shape Q') k = shape Q := by
        have := appendAtRow_shape Q' k u
        rw [hQ_app] at this
        exact this.symm
      exact incAt_inj (isSSYT_shape_pos hP'_ssyt) (isSSYT_shape_pos hQ'_ssyt) (h1.trans (hsh.trans h2.symm))
    have hsz' : size P' = m' := by
      have h := rowInsert_size P' v
      rw [hP_ins, hsz] at h
      omega
    obtain ⟨hlen', hbw', hrsk', _⟩ := ih P' Q' hP'_ssyt hQ'_ssyt hsh' hsz'
    have hinv_eq : rskInvAux (m' + 1) (P, Q) = rskInvAux m' (P', Q') ++ [(u, v)] := by
      simp only [rskInvAux, hfm, hdelP, hpopQ]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hinv_eq, List.length_append, List.length_singleton, hlen']
    · rw [hinv_eq]
      unfold IsBiword
      rw [List.pairwise_append]
      refine ⟨hbw', by simp, ?_⟩
      cases m' with
      | zero =>
        have hnil : rskInvAux 0 (P', Q') = [] := rfl
        rw [hnil]; simp
      | succ m'' =>
        have hQ'_ne : Q' ≠ [] := by
          intro hnil; subst hnil
          have hlen : P'.length = 0 := by simpa [shape] using congrArg List.length hsh'
          rw [List.eq_nil_of_length_eq_zero hlen] at hsz'
          simp [size, shape] at hsz'
        obtain ⟨k', u', hfm'⟩ := findMaxRow_of_isSSYT_nonempty hQ'_ssyt hQ'_ne
        obtain ⟨hremQ', Q'', hpopQ'⟩ := findMaxRow_removable_and_pop hQ'_ssyt hfm'
        have hremP' : IsRemovableShape (shape P') k' := hsh' ▸ hremQ'
        obtain ⟨P'', v', hdelP', hP''_ssyt, _⟩ := rowDeleteOpt_exists_and_isSSYT hP'_ssyt hremP'
        have hP'_ins : rowInsert P'' v' = (P', k') := rowInsert_rowDeleteOpt hP'_ssyt hremP' hdelP'
        have hinv'_eq : rskInvAux (m'' + 1) (P', Q') = rskInvAux m'' (P'', Q'') ++ [(u', v')] := by
          simp only [rskInvAux, hfm', hdelP', hpopQ']
        have hlex_last : lexLe (u', v') (u, v) := by
          obtain ⟨r_u', hr_u', hu'_mem⟩ := findMaxRow_getElem_mem hfm'
          have hmem_Q : ∃ r, Q[k']? = some r ∧ u' ∈ r := by
            rw [← hQ_app]
            exact mem_appendAtRow_at ⟨r_u', hr_u', hu'_mem⟩
          obtain ⟨r_Q, hr_Q, hu'_Q⟩ := hmem_Q
          have hu'_le : u' ≤ u :=
            findMaxRow_le hQ hfm r_Q (List.mem_of_getElem? hr_Q) u' hu'_Q
          rcases lt_or_eq_of_le hu'_le with hlt | rfl
          · exact Or.inl hlt
          · refine Or.inr ⟨rfl, ?_⟩
            have hk_le : k ≤ k' :=
              allLtAbove_mem_imp_le (findMaxRow_allLtAbove hQ hfm) ⟨r_Q, hr_Q, hu'_Q⟩
            by_contra hlt_v
            have hv_lt : v < v' := not_le.mp hlt_v
            have hbump := rowInsert_lt_of_lt P'' hv_lt
            rw [hP'_ins, hP_ins] at hbump
            exact not_lt.mpr hk_le hbump
        intro p hp q hq
        simp only [List.mem_singleton] at hq; subst hq
        rw [hinv'_eq] at hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · unfold IsBiword at hbw'
          rw [hinv'_eq, List.pairwise_append] at hbw'
          exact lexLe_trans (hbw'.2.2 p hp (u', v') (by simp)) hlex_last
        · exact hlex_last
    · rw [hinv_eq, rsk_append_singleton, hrsk']
      simp [rskStep, hP_ins, hQ_app]
    · intro k₁ u₁ P₁ v₁ Q₁ _ hfm₁ hdel₁ hpop₁
      rw [hfm] at hfm₁; simp only [Option.some.injEq, Prod.mk.injEq] at hfm₁
      rcases hfm₁ with ⟨rfl, rfl⟩
      rw [hdelP] at hdel₁; simp only [Option.some.injEq, Prod.mk.injEq] at hdel₁
      rcases hdel₁ with ⟨rfl, rfl⟩
      rw [hpopQ] at hpop₁; simp only [Option.some.injEq, Prod.mk.injEq] at hpop₁
      rcases hpop₁ with ⟨rfl, _⟩
      exact hinv_eq

def rskEquiv (α : Type*) [LinearOrder α] (m : ℕ) :
    {w : List (α × α) // w.length = m ∧ IsBiword w} ≃
    {PQ : List (List α) × List (List α) //
      IsSSYT PQ.1 ∧ IsSSYT PQ.2 ∧ shape PQ.1 = shape PQ.2 ∧ size PQ.1 = m} where
  toFun w :=
    let h := rsk_forward w.1 w.2.2
    ⟨rsk w.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans w.2.1⟩
  invFun PQ :=
    let h := rsk_backward m PQ.1.1 PQ.1.2 PQ.2.1 PQ.2.2.1 PQ.2.2.2.1 PQ.2.2.2.2
    ⟨rskInvAux m PQ.1, h.1, h.2.1⟩
  left_inv w := Subtype.ext (by
    have h := (rsk_forward w.1 w.2.2).2.2.2.2.2.1
    simpa [w.2.1] using h)
  right_inv PQ := Subtype.ext (rsk_backward m PQ.1.1 PQ.1.2 PQ.2.1 PQ.2.2.1 PQ.2.2.2.1 PQ.2.2.2.2).2.2.1

end Core

/-! ### Bridge to `Sym (Fin n ×ₗ Fin n) n` and `OMA.S_oeis_a262030` -/

section Bridge

lemma toLex_le_iff {α : Type*} [LinearOrder α] (p q : α × α) :
    toLex p ≤ toLex q ↔ lexLe p q := by
  rw [Prod.Lex.le_iff]
  rfl

noncomputable def biwordSymEquiv (n m : ℕ) :
    {w : List (Fin n × Fin n) // w.length = m ∧ IsBiword w} ≃
    Sym (Fin n ×ₗ Fin n) m where
  toFun w := ⟨(w.1.map toLex : Multiset (Fin n ×ₗ Fin n)), by simp [w.2.1]⟩
  invFun s :=
    ⟨(s.1.sort (· ≤ ·)).map ofLex,
      by simp [Multiset.length_sort],
      by
        unfold IsBiword
        rw [List.pairwise_map]
        exact (Multiset.pairwise_sort s.1 (· ≤ ·)).imp fun {a b} hab =>
          (toLex_le_iff (ofLex a) (ofLex b)).mp (by simpa using hab)⟩
  left_inv w := Subtype.ext (by
    have hperm : ((w.1.map toLex : Multiset (Fin n ×ₗ Fin n)).sort (· ≤ ·)).Perm (w.1.map toLex) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hpw1 : ((w.1.map toLex : Multiset (Fin n ×ₗ Fin n)).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      Multiset.pairwise_sort _ (· ≤ ·)
    have hpw2 : (w.1.map toLex).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      exact w.2.2.imp fun {a b} hab => (toLex_le_iff a b).mpr hab
    have heq : ((w.1.map toLex : Multiset (Fin n ×ₗ Fin n)).sort (· ≤ ·)) = w.1.map toLex :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
    simp [heq, Function.comp_def])
  right_inv s := Subtype.ext (by
    dsimp only
    have hmap : ((s.1.sort (· ≤ ·)).map ofLex).map toLex = s.1.sort (· ≤ ·) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, Multiset.sort_eq])

noncomputable def sortedParts {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  p.parts.toList.mergeSort (fun a b => decide (b ≤ a))

lemma sortedParts_perm {n : ℕ} (p : Nat.Partition n) :
    (sortedParts p).Perm p.parts.toList :=
  List.mergeSort_perm _ _

lemma sortedParts_pairwise {n : ℕ} (p : Nat.Partition n) :
    (sortedParts p).Pairwise (· ≥ ·) := by
  have h := List.pairwise_mergeSort (le := fun a b : ℕ => decide (b ≤ a))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total b a)
    p.parts.toList
  exact h.imp fun {a b} hab => of_decide_eq_true hab

lemma sortedParts_pos {n : ℕ} (p : Nat.Partition n) :
    ∀ a ∈ sortedParts p, 0 < a := by
  intro a ha
  have hm : a ∈ p.parts := Multiset.mem_toList.mp ((sortedParts_perm p).subset ha)
  exact p.parts_pos hm

lemma sortedParts_sum {n : ℕ} (p : Nat.Partition n) :
    (sortedParts p).sum = n := by
  rw [(sortedParts_perm p).sum_eq, Multiset.sum_toList, p.parts_sum]

lemma list_length_le_sum_of_pos : ∀ (l : List ℕ), (∀ a ∈ l, 0 < a) → l.length ≤ l.sum
  | [], _ => Nat.zero_le 0
  | a :: as, h => by
    have ha : 0 < a := h a (by simp)
    have ih := list_length_le_sum_of_pos as (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma sortedParts_length_le {n : ℕ} (p : Nat.Partition n) :
    (sortedParts p).length ≤ n :=
  (list_length_le_sum_of_pos (sortedParts p) (sortedParts_pos p)).trans_eq (sortedParts_sum p)

lemma sortedParts_elem_le {n : ℕ} (p : Nat.Partition n) {a : ℕ} (ha : a ∈ sortedParts p) :
    a ≤ n :=
  (List.le_sum_of_mem ha).trans_eq (sortedParts_sum p)

lemma rowLen_eq_getD {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    OMA.S_oeis_a262030.rowLen p i = (sortedParts p).getD i 0 := rfl

lemma lt_length_of_lt_rowLen {n : ℕ} {p : Nat.Partition n} {i j : ℕ}
    (h : j < OMA.S_oeis_a262030.rowLen p i) : i < (sortedParts p).length := by
  rw [rowLen_eq_getD] at h
  by_contra hge
  have h0 : (sortedParts p).getD i 0 = 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hge)]
  omega

lemma rowLen_eq_getElem {n : ℕ} {p : Nat.Partition n} {i : ℕ}
    (hi : i < (sortedParts p).length) :
    OMA.S_oeis_a262030.rowLen p i = (sortedParts p)[i] := by
  rw [rowLen_eq_getD, List.getD_eq_getElem _ _ hi]

lemma isSSYT_shape_pairwise {α : Type*} [LinearOrder α] {T : List (List α)} (hT : IsSSYT T) :
    (shape T).Pairwise (· ≥ ·) := by
  induction T with
  | nil => simp [shape]
  | cons r rs ih =>
    cases rs with
    | nil => simp [shape]
    | cons r₂ rs' =>
      have hih := ih hT.2.2
      simp only [shape, List.map_cons, List.pairwise_cons] at hih ⊢
      refine ⟨?_, hih⟩
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hT.2.1.length_le
      · exact le_trans (hih.1 a ha) hT.2.1.length_le

lemma isSSYT_getElem_row_le {α : Type*} [LinearOrder α] {T : List (List α)} (hT : IsSSYT T)
    {i j j' : ℕ} (hi : i < T.length) (hj' : j' < T[i].length) (hjj' : j < j') :
    T[i][j]'(lt_trans hjj' hj') ≤ T[i][j'] := by
  induction T generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    cases i with
    | zero =>
      have hr : r.Pairwise (· ≤ ·) := by cases rs <;> [exact hT.2; exact hT.1.2]
      exact (List.pairwise_iff_getElem.mp hr) j j' (lt_trans hjj' hj') hj' hjj'
    | succ i' =>
      have hrs : IsSSYT rs := by cases rs <;> [trivial; exact hT.2.2]
      exact ih hrs (Nat.lt_of_succ_lt_succ hi) hj'

lemma isSSYT_getElem_col_lt {α : Type*} [LinearOrder α] {T : List (List α)} (hT : IsSSYT T)
    {i i' j : ℕ} (hi' : i' < T.length) (hj : j < T[i'].length) (hii' : i < i') :
    (T[i]'(lt_trans hii' hi'))[j]'(by
      have hpw := isSSYT_shape_pairwise hT
      have hlen : T[i'].length ≤ T[i].length := by
        have h := (List.pairwise_iff_getElem.mp hpw) i i'
          (by simpa [shape] using lt_trans hii' hi') (by simpa [shape] using hi') hii'
        simpa [shape] using h
      exact lt_of_lt_of_le hj hlen) < T[i'][j] := by
  induction T generalizing i i' with
  | nil => simp at hi'
  | cons r rs ih =>
    cases rs with
    | nil => simp at hi'; omega
    | cons r₂ rs' =>
      cases i with
      | zero =>
        cases i' with
        | zero => omega
        | succ k =>
          cases k with
          | zero =>
            simpa using hT.2.1.getElem_lt j hj
          | succ k' =>
            have hpw := isSSYT_shape_pairwise hT.2.2
            have hle : ((r₂ :: rs')[k' + 1]'(Nat.lt_of_succ_lt_succ hi')).length ≤ r₂.length := by
              have h := (List.pairwise_iff_getElem.mp hpw) 0 (k' + 1) (by simp [shape])
                (by simpa [shape] using Nat.lt_of_succ_lt_succ hi') (Nat.zero_lt_succ k')
              simpa [shape] using h
            have hj2 : j < r₂.length := lt_of_lt_of_le hj hle
            have h1 : r[j]'(lt_of_lt_of_le hj2 hT.2.1.length_le) < r₂[j] := hT.2.1.getElem_lt j hj2
            have h2 := ih hT.2.2 (i := 0) (i' := k' + 1) (Nat.lt_of_succ_lt_succ hi') hj (Nat.zero_lt_succ k')
            exact lt_trans h1 h2
      | succ i₁ =>
        cases i' with
        | zero => omega
        | succ i₁' =>
          exact ih hT.2.2 (Nat.lt_of_succ_lt_succ hi') hj (Nat.lt_of_succ_lt_succ hii')

lemma isSSYT_of_getElem {α : Type*} [LinearOrder α] (T : List (List α))
    (hne : ∀ i (hi : i < T.length), T[i] ≠ [])
    (hrow : ∀ i (hi : i < T.length), T[i].Pairwise (· ≤ ·))
    (hlen : ∀ i (hi : i + 1 < T.length), T[i + 1].length ≤ T[i].length)
    (hcol : ∀ i j (hi : i + 1 < T.length) (hj : j < T[i + 1].length),
      (T[i]'(lt_trans (Nat.lt_succ_self i) hi))[j]'(lt_of_lt_of_le hj (hlen i hi)) < T[i + 1][j]) :
    IsSSYT T := by
  induction T with
  | nil => trivial
  | cons r rs ih =>
    cases rs with
    | nil =>
      exact ⟨hne 0 (by simp), hrow 0 (by simp)⟩
    | cons r₂ rs' =>
      refine ⟨⟨hne 0 (by simp), hrow 0 (by simp)⟩, ?_, ?_⟩
      · exact RowDom.of_getElem (hlen 0 (by simp)) (fun j hj => hcol 0 j (by simp) hj)
      · exact ih
          (fun i hi => hne (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => hrow (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => hlen (i + 1) (Nat.succ_lt_succ hi))
          (fun i j hi hj => hcol (i + 1) j (Nat.succ_lt_succ hi) hj)

abbrev OMA_SSYT (n : ℕ) (p : Nat.Partition n) :=
  {T : Fin n → Fin n → ℕ //
    (∀ i j, ¬ (j.val < OMA.S_oeis_a262030.rowLen p i.val) → T i j = 0) ∧
    (∀ i j, j.val < OMA.S_oeis_a262030.rowLen p i.val → 1 ≤ T i j ∧ T i j ≤ n) ∧
    (∀ i j j', j < j' → j'.val < OMA.S_oeis_a262030.rowLen p i.val → T i j ≤ T i j') ∧
    (∀ i i' j, i < i' → j.val < OMA.S_oeis_a262030.rowLen p i'.val → T i j < T i' j)}

abbrev SSYTList (n : ℕ) (p : Nat.Partition n) :=
  {L : List (List (Fin n)) // IsSSYT L ∧ shape L = sortedParts p}

lemma oma_ssyt_finite (n : ℕ) (p : Nat.Partition n) : Finite (OMA_SSYT n p) := by
  let f : OMA_SSYT n p → (Fin n → Fin n → Fin (n + 1)) := fun T i j =>
    ⟨T.1 i j, by
      by_cases h : j.val < OMA.S_oeis_a262030.rowLen p i.val
      · have hle := (T.2.2.1 i j h).2; omega
      · rw [T.2.1 i j h]; omega⟩
  have hf : Function.Injective f := by
    intro T₁ T₂ heq
    apply Subtype.ext
    funext i j
    exact congrArg Fin.val (congrFun (congrFun heq i) j)
  exact Finite.of_injective f hf

lemma length_eq_of_shape_eq {α : Type*} {L : List (List α)} {sh : List ℕ}
    (h : shape L = sh) : L.length = sh.length := by
  simpa [shape] using congrArg List.length h

lemma row_length_eq_of_shape_eq {α : Type*} {L : List (List α)} {sh : List ℕ}
    (h : shape L = sh) {i : ℕ} (hi : i < L.length) :
    L[i].length = sh[i]'(length_eq_of_shape_eq h ▸ hi) := by
  have := congrArg (fun l => l[i]?) h
  have hi' : i < sh.length := length_eq_of_shape_eq h ▸ hi
  simp [shape, hi, hi'] at this
  exact this

noncomputable def ssytEquiv (n : ℕ) (p : Nat.Partition n) :
    OMA_SSYT n p ≃ SSYTList n p where
  toFun T :=
    ⟨List.ofFn fun i : Fin (sortedParts p).length =>
      List.ofFn fun j : Fin ((sortedParts p)[i.val]) =>
        ⟨T.1 ⟨i.val, lt_of_lt_of_le i.isLt (sortedParts_length_le p)⟩
             ⟨j.val, lt_of_lt_of_le j.isLt (sortedParts_elem_le p (List.getElem_mem i.isLt))⟩ - 1,
          by
            have hlt : j.val < OMA.S_oeis_a262030.rowLen p i.val := by
              rw [rowLen_eq_getElem i.isLt]; exact j.isLt
            have hb := T.2.2.1 ⟨i.val, lt_of_lt_of_le i.isLt (sortedParts_length_le p)⟩
              ⟨j.val, lt_of_lt_of_le j.isLt (sortedParts_elem_le p (List.getElem_mem i.isLt))⟩ hlt
            omega⟩,
      by
        refine ⟨?_, ?_⟩
        · refine isSSYT_of_getElem _ ?_ ?_ ?_ ?_
          · intro i hi
            simp only [List.length_ofFn] at hi
            simp only [List.getElem_ofFn, ne_eq, List.ofFn_eq_nil_iff]
            have hpos := sortedParts_pos p ((sortedParts p)[i]) (List.getElem_mem hi)
            omega
          · intro i hi
            simp only [List.length_ofFn] at hi
            simp only [List.getElem_ofFn]
            rw [List.pairwise_iff_getElem]
            intro j j' hj hj' hjj'
            simp only [List.length_ofFn] at hj hj'
            simp only [List.getElem_ofFn, Fin.mk_le_mk]
            have hlt' : j' < OMA.S_oeis_a262030.rowLen p i := by
              rw [rowLen_eq_getElem hi]; exact hj'
            have hle := T.2.2.2.1
              ⟨i, lt_of_lt_of_le hi (sortedParts_length_le p)⟩
              ⟨j, lt_of_lt_of_le hj (sortedParts_elem_le p (List.getElem_mem hi))⟩
              ⟨j', lt_of_lt_of_le hj' (sortedParts_elem_le p (List.getElem_mem hi))⟩
              (Fin.mk_lt_mk.mpr hjj') hlt'
            omega
          · intro i hi
            simp only [List.length_ofFn] at hi
            simp only [List.getElem_ofFn, List.length_ofFn]
            have hpw := sortedParts_pairwise p
            exact (List.pairwise_iff_getElem.mp hpw) i (i + 1) (lt_trans (Nat.lt_succ_self i) hi) hi (Nat.lt_succ_self i)
          · intro i j hi hj
            simp only [List.length_ofFn] at hi
            simp only [List.getElem_ofFn, List.length_ofFn] at hj
            simp only [List.getElem_ofFn, Fin.mk_lt_mk]
            have hi0 : i < (sortedParts p).length := lt_trans (Nat.lt_succ_self i) hi
            have hj_le : j < (sortedParts p)[i] :=
              lt_of_lt_of_le hj ((List.pairwise_iff_getElem.mp (sortedParts_pairwise p)) i (i + 1) hi0 hi (Nat.lt_succ_self i))
            have hlt_row : j < OMA.S_oeis_a262030.rowLen p (i + 1) := by
              rw [rowLen_eq_getElem hi]; exact hj
            have hlt_row0 : j < OMA.S_oeis_a262030.rowLen p i := by
              rw [rowLen_eq_getElem hi0]; exact hj_le
            have hb0 := T.2.2.1
              ⟨i, lt_of_lt_of_le hi0 (sortedParts_length_le p)⟩
              ⟨j, lt_of_lt_of_le hj_le (sortedParts_elem_le p (List.getElem_mem hi0))⟩ hlt_row0
            have hb1 := T.2.2.1
              ⟨i + 1, lt_of_lt_of_le hi (sortedParts_length_le p)⟩
              ⟨j, lt_of_lt_of_le hj (sortedParts_elem_le p (List.getElem_mem hi))⟩ hlt_row
            have hlt_val := T.2.2.2.2
              ⟨i, lt_of_lt_of_le hi0 (sortedParts_length_le p)⟩
              ⟨i + 1, lt_of_lt_of_le hi (sortedParts_length_le p)⟩
              ⟨j, lt_of_lt_of_le hj (sortedParts_elem_le p (List.getElem_mem hi))⟩
              (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)) hlt_row
            omega
        · apply List.ext_getElem
          · simp [shape]
          · intro i hi1 hi2
            simp [shape]⟩
  invFun L :=
    ⟨fun i j =>
      if h : j.val < OMA.S_oeis_a262030.rowLen p i.val then
        have hi : i.val < L.1.length :=
          (length_eq_of_shape_eq L.2.2).symm ▸ lt_length_of_lt_rowLen h
        have hj : j.val < (L.1[i.val]'hi).length := by
          rw [row_length_eq_of_shape_eq L.2.2 hi, ← rowLen_eq_getElem (lt_length_of_lt_rowLen h)]
          exact h
        ((L.1[i.val]'hi)[j.val]'hj).val + 1
      else 0,
      by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j h; simp [h]
        · intro i j h
          simp only [dif_pos h]
          have hi : i.val < L.1.length :=
            (length_eq_of_shape_eq L.2.2).symm ▸ lt_length_of_lt_rowLen h
          have hj : j.val < (L.1[i.val]'hi).length := by
            rw [row_length_eq_of_shape_eq L.2.2 hi, ← rowLen_eq_getElem (lt_length_of_lt_rowLen h)]
            exact h
          exact ⟨Nat.succ_pos _, Nat.succ_le_of_lt ((L.1[i.val]'hi)[j.val]'hj).isLt⟩
        · intro i j j' hjj' hj'
          have hj : j.val < OMA.S_oeis_a262030.rowLen p i.val := lt_trans (Fin.lt_def.mp hjj') hj'
          simp only [dif_pos hj, dif_pos hj']
          have hi : i.val < L.1.length :=
            (length_eq_of_shape_eq L.2.2).symm ▸ lt_length_of_lt_rowLen hj'
          have hj'_len : j'.val < (L.1[i.val]'hi).length := by
            rw [row_length_eq_of_shape_eq L.2.2 hi, ← rowLen_eq_getElem (lt_length_of_lt_rowLen hj')]
            exact hj'
          exact Nat.succ_le_succ (Fin.le_def.mp (isSSYT_getElem_row_le L.2.1 hi hj'_len (Fin.lt_def.mp hjj')))
        · intro i i' j hii' hj'
          have hi'_sp : i'.val < (sortedParts p).length := lt_length_of_lt_rowLen hj'
          have hi_sp : i.val < (sortedParts p).length := lt_trans (Fin.lt_def.mp hii') hi'_sp
          have hj : j.val < OMA.S_oeis_a262030.rowLen p i.val := by
            rw [rowLen_eq_getElem hi_sp]
            rw [rowLen_eq_getElem hi'_sp] at hj'
            exact lt_of_lt_of_le hj' ((List.pairwise_iff_getElem.mp (sortedParts_pairwise p)) i.val i'.val hi_sp hi'_sp (Fin.lt_def.mp hii'))
          simp only [dif_pos hj, dif_pos hj']
          have hi' : i'.val < L.1.length := (length_eq_of_shape_eq L.2.2).symm ▸ hi'_sp
          have hj'_len : j.val < (L.1[i'.val]'hi').length := by
            rw [row_length_eq_of_shape_eq L.2.2 hi', ← rowLen_eq_getElem hi'_sp]
            exact hj'
          have hcol := isSSYT_getElem_col_lt L.2.1 hi' hj'_len (Fin.lt_def.mp hii')
          exact Nat.succ_lt_succ (Fin.lt_def.mp hcol)⟩
  left_inv T := by
    apply Subtype.ext
    funext i j
    dsimp only
    split_ifs with h
    · simp only [List.getElem_ofFn, Fin.eta]
      have hb := (T.2.2.1 i j h).1
      omega
    · exact (T.2.1 i j h).symm
  right_inv L := by
    apply Subtype.ext
    dsimp only
    have hlen : L.1.length = (sortedParts p).length := length_eq_of_shape_eq L.2.2
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn]
      have hrow_len : L.1[i].length = (sortedParts p)[i] :=
        row_length_eq_of_shape_eq L.2.2 hi2
      apply List.ext_getElem
      · simp [hrow_len]
      · intro j hj1 hj2
        simp only [List.length_ofFn] at hj1
        have hlt : j < OMA.S_oeis_a262030.rowLen p i := by
          rw [rowLen_eq_getElem hi1]; exact hj1
        simp only [List.getElem_ofFn, dif_pos hlt]
        ext
        simp

lemma sortedParts_mk {n : ℕ} {sh : List ℕ}
    (hpw : sh.Pairwise (· ≥ ·)) (hpos : ∀ a ∈ sh, 0 < a) (hsum : sh.sum = n) :
    sortedParts (⟨(sh : Multiset ℕ), fun {a} ha => hpos a ha, by simpa using hsum⟩ : Nat.Partition n) = sh := by
  let p : Nat.Partition n := ⟨(sh : Multiset ℕ), fun {a} ha => hpos a ha, by simpa using hsum⟩
  have hperm : (sortedParts p).Perm sh := by
    rw [← Multiset.coe_eq_coe]
    have h1 : ((sortedParts p : List ℕ) : Multiset ℕ) = (p.parts.toList : Multiset ℕ) :=
      Multiset.coe_eq_coe.mpr (sortedParts_perm p)
    rw [h1, Multiset.coe_toList]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) (sortedParts_pairwise p) hpw

lemma ssytPair_heq {n : ℕ} {p₁ p₂ : Nat.Partition n} (hp : p₁ = p₂)
    (a₁ b₁ : SSYTList n p₁) (a₂ b₂ : SSYTList n p₂)
    (ha : a₁.1 = a₂.1) (hb : b₁.1 = b₂.1) :
    ((a₁, b₁) : SSYTList n p₁ × SSYTList n p₁) ≍ ((a₂, b₂) : SSYTList n p₂ × SSYTList n p₂) := by
  subst hp
  exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

noncomputable def pairSigmaEquiv (n : ℕ) :
    {PQ : List (List (Fin n)) × List (List (Fin n)) //
      IsSSYT PQ.1 ∧ IsSSYT PQ.2 ∧ shape PQ.1 = shape PQ.2 ∧ size PQ.1 = n} ≃
    Σ p : Nat.Partition n, SSYTList n p × SSYTList n p where
  toFun PQ :=
    let p : Nat.Partition n :=
      ⟨(shape PQ.1.1 : Multiset ℕ), fun {a} ha => isSSYT_shape_pos PQ.2.1 a ha, by
        simpa [size] using PQ.2.2.2.2⟩
    have hsp : sortedParts p = shape PQ.1.1 :=
      sortedParts_mk (isSSYT_shape_pairwise PQ.2.1) (isSSYT_shape_pos PQ.2.1) PQ.2.2.2.2
    ⟨p, (⟨PQ.1.1, PQ.2.1, hsp.symm⟩, ⟨PQ.1.2, PQ.2.2.1, PQ.2.2.2.1.symm.trans hsp.symm⟩)⟩
  invFun x :=
    ⟨(x.2.1.1, x.2.2.1), x.2.1.2.1, x.2.2.2.1, x.2.1.2.2.trans x.2.2.2.2.symm,
      by rw [size, x.2.1.2.2, sortedParts_sum]⟩
  left_inv PQ := rfl
  right_inv x := by
    rcases x with ⟨p, P, Q⟩
    have hp : (⟨(shape P.1 : Multiset ℕ), fun {a} ha => isSSYT_shape_pos P.2.1 a ha, by
        simpa [size] using (by rw [size, P.2.2, sortedParts_sum] : size P.1 = n)⟩ : Nat.Partition n) = p := by
      apply Nat.Partition.ext
      dsimp only
      rw [P.2.2]
      have h1 : ((sortedParts p : List ℕ) : Multiset ℕ) = (p.parts.toList : Multiset ℕ) :=
        Multiset.coe_eq_coe.mpr (sortedParts_perm p)
      rw [h1, Multiset.coe_toList]
    exact Sigma.ext hp (ssytPair_heq hp _ _ _ _ rfl rfl)

lemma main_proof (n : ℕ) (_hn : 1 ≤ n) :
    ∑ p : Nat.Partition n, (OMA.S_oeis_a262030.ssyt n p) ^ 2 = Nat.choose (n ^ 2 + n - 1) n := by
  have : ∀ p : Nat.Partition n, Finite (OMA_SSYT n p) := oma_ssyt_finite n
  have : ∀ p : Nat.Partition n, Fintype (OMA_SSYT n p) := fun p => Fintype.ofFinite _
  let e : Sym (Fin n ×ₗ Fin n) n ≃ Σ p : Nat.Partition n, OMA_SSYT n p × OMA_SSYT n p :=
    (biwordSymEquiv n n).symm.trans
      ((rskEquiv (Fin n) n).trans
        ((pairSigmaEquiv n).trans
          (Equiv.sigmaCongrRight fun p => (ssytEquiv n p).symm.prodCongr (ssytEquiv n p).symm)))
  calc ∑ p : Nat.Partition n, (OMA.S_oeis_a262030.ssyt n p) ^ 2
      = ∑ p : Nat.Partition n, Fintype.card (OMA_SSYT n p × OMA_SSYT n p) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [OMA.S_oeis_a262030.ssyt, Nat.card_eq_fintype_card, Fintype.card_prod, sq]
    _ = Fintype.card (Σ p : Nat.Partition n, OMA_SSYT n p × OMA_SSYT n p) := by
          rw [Fintype.card_sigma]
    _ = Fintype.card (Sym (Fin n ×ₗ Fin n) n) := (Fintype.card_congr e).symm
    _ = Nat.choose (Fintype.card (Fin n ×ₗ Fin n) + n - 1) n := by
          rw [Sym.card_sym_eq_multichoose, Nat.multichoose_eq]
    _ = Nat.choose (n ^ 2 + n - 1) n := by
          have hcard : Fintype.card (Fin n ×ₗ Fin n) = n ^ 2 := by
            rw [Fintype.card_congr (ofLex : Fin n ×ₗ Fin n ≃ Fin n × Fin n),
              Fintype.card_prod, Fintype.card_fin, sq]
          rw [hcard]

end Bridge

end RSKProof

theorem OMA.solution : type_of% @OMA.S_oeis_a262030.main := RSKProof.main_proof

