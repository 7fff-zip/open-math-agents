import OMAStatements.S_mo_73624

namespace OMA.S_mo_73624_Proof

open OMA.S_mo_73624

/-! ### Part 1: Word-level Knuth equivalence -/

def WordKnuthStep (w₁ w₂ : List ℕ) : Prop :=
  ∃ u v : List ℕ, ∃ a b c : ℕ,
    (w₁ = u ++ [a, b, c] ++ v ∧ w₂ = u ++ [a, c, b] ++ v ∧ Btw b a c) ∨
    (w₁ = u ++ [a, b, c] ++ v ∧ w₂ = u ++ [b, a, c] ++ v ∧ Btw a c b)

def WordKnuthEq (w₁ w₂ : List ℕ) : Prop :=
  Relation.EqvGen WordKnuthStep w₁ w₂

lemma btw_symm {a b c : ℕ} (h : Btw a b c) : Btw c b a := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

lemma wordKnuthStep_symm {w₁ w₂ : List ℕ} (h : WordKnuthStep w₁ w₂) : WordKnuthStep w₂ w₁ := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, hbtw⟩ | ⟨rfl, rfl, hbtw⟩⟩
  · exact ⟨u, v, a, c, b, Or.inl ⟨rfl, rfl, btw_symm hbtw⟩⟩
  · exact ⟨u, v, b, a, c, Or.inr ⟨rfl, rfl, btw_symm hbtw⟩⟩

lemma wordKnuthStep_append_left (p : List ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthStep w₁ w₂) :
    WordKnuthStep (p ++ w₁) (p ++ w₂) := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, hbtw⟩ | ⟨rfl, rfl, hbtw⟩⟩
  · exact ⟨p ++ u, v, a, b, c, Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc], hbtw⟩⟩
  · exact ⟨p ++ u, v, a, b, c, Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc], hbtw⟩⟩

lemma wordKnuthStep_append_right (q : List ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthStep w₁ w₂) :
    WordKnuthStep (w₁ ++ q) (w₂ ++ q) := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, hbtw⟩ | ⟨rfl, rfl, hbtw⟩⟩
  · exact ⟨u, v ++ q, a, b, c, Or.inl ⟨by simp [List.append_assoc], by simp [List.append_assoc], hbtw⟩⟩
  · exact ⟨u, v ++ q, a, b, c, Or.inr ⟨by simp [List.append_assoc], by simp [List.append_assoc], hbtw⟩⟩

lemma wordKnuthEq_append_left (p : List ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthEq w₁ w₂) :
    WordKnuthEq (p ++ w₁) (p ++ w₂) := by
  induction h with
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (wordKnuthStep_append_left p hstep)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma wordKnuthEq_append_right (q : List ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthEq w₁ w₂) :
    WordKnuthEq (w₁ ++ q) (w₂ ++ q) := by
  induction h with
  | rel _ _ hstep => exact Relation.EqvGen.rel _ _ (wordKnuthStep_append_right q hstep)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma wordKnuthStep_perm {w₁ w₂ : List ℕ} (h : WordKnuthStep w₁ w₂) : w₁.Perm w₂ := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩⟩
  · simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.cons a (List.Perm.swap c b [])))
  · simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.swap b a [c]))

lemma wordKnuthEq_perm {w₁ w₂ : List ℕ} (h : WordKnuthEq w₁ w₂) : w₁.Perm w₂ := by
  induction h with
  | rel _ _ hs => exact wordKnuthStep_perm hs
  | refl _ => exact List.Perm.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma wordKnuthStep_filter_lt (m : ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthStep w₁ w₂) :
    w₁.filter (· < m) = w₂.filter (· < m) ∨
    WordKnuthStep (w₁.filter (· < m)) (w₂.filter (· < m)) := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, hbtw⟩ | ⟨rfl, rfl, hbtw⟩⟩
  · by_cases hb : b < m <;> by_cases hc : c < m
    · have ha : a < m := by rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      right
      refine ⟨u.filter (· < m), v.filter (· < m), a, b, c, Or.inl ⟨?_, ?_, hbtw⟩⟩ <;>
        simp [List.filter_append, ha, hb, hc]
    · left; by_cases ha : a < m <;> simp [List.filter_append, ha, hb, hc]
    · left; by_cases ha : a < m <;> simp [List.filter_append, ha, hb, hc]
    · left; by_cases ha : a < m <;> simp [List.filter_append, ha, hb, hc]
  · by_cases ha : a < m <;> by_cases hb : b < m
    · have hc : c < m := by rcases hbtw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      right
      refine ⟨u.filter (· < m), v.filter (· < m), a, b, c, Or.inr ⟨?_, ?_, hbtw⟩⟩ <;>
        simp [List.filter_append, ha, hb, hc]
    · left; by_cases hc : c < m <;> simp [List.filter_append, ha, hb, hc]
    · left; by_cases hc : c < m <;> simp [List.filter_append, ha, hb, hc]
    · left; by_cases hc : c < m <;> simp [List.filter_append, ha, hb, hc]

lemma wordKnuthEq_filter_lt (m : ℕ) {w₁ w₂ : List ℕ} (h : WordKnuthEq w₁ w₂) :
    WordKnuthEq (w₁.filter (· < m)) (w₂.filter (· < m)) := by
  induction h with
  | rel _ _ hs =>
    rcases wordKnuthStep_filter_lt m hs with heq | hstep
    · rw [heq]; exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ hstep
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-! ### Part 2: Correspondence between `Equiv.Perm (Fin n)` and `List ℕ` -/

lemma idxOf_getElem_of_nodup {l : List ℕ} (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, has⟩
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
      have hne : a ≠ as[i] := fun heq => ha (heq ▸ List.getElem_mem hi')
      simp [List.idxOf_cons_ne _ hne, ih has i hi']

def toWord {n : ℕ} (π : Equiv.Perm (Fin n)) : List ℕ :=
  (List.finRange n).map (fun i => (π i).val)

lemma toWord_length {n : ℕ} (π : Equiv.Perm (Fin n)) : (toWord π).length = n := by
  simp [toWord]

lemma toWord_getElem {n : ℕ} (π : Equiv.Perm (Fin n)) (i : ℕ) (hi : i < (toWord π).length) :
    (toWord π)[i] = (π ⟨i, by simpa [toWord_length] using hi⟩).val := by
  simp [toWord]

lemma toWord_nodup {n : ℕ} (π : Equiv.Perm (Fin n)) : (toWord π).Nodup := by
  unfold toWord
  refine List.Nodup.map ?_ (List.nodup_finRange n)
  intro i j h
  exact π.injective (Fin.ext h)

lemma mem_toWord {n : ℕ} (π : Equiv.Perm (Fin n)) (x : ℕ) : x ∈ toWord π ↔ x < n := by
  constructor
  · intro hx
    simp only [toWord, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    exact (π i).isLt
  · intro hx
    simp only [toWord, List.mem_map, List.mem_finRange, true_and]
    exact ⟨π⁻¹ ⟨x, hx⟩, by simp⟩

lemma idxOf_toWord {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    (toWord π).idxOf x.val = (π⁻¹ x).val := by
  have hnd := toWord_nodup π
  have hlt : (π⁻¹ x).val < (toWord π).length := by rw [toWord_length]; exact (π⁻¹ x).isLt
  have hget : (toWord π)[(π⁻¹ x).val]'hlt = x.val := by
    rw [toWord_getElem]; simp
  rw [← hget]
  exact idxOf_getElem_of_nodup hnd (π⁻¹ x).val hlt

lemma list_split_triple (l : List ℕ) (p : ℕ) (hp : p + 2 < l.length) :
    l = l.take p ++ [l[p], l[p + 1], l[p + 2]] ++ l.drop (p + 3) := by
  have h1 : l = l.take p ++ l.drop p := (List.take_append_drop p l).symm
  have h2 : l.drop p = l[p] :: l.drop (p + 1) := List.drop_eq_getElem_cons (by omega)
  have h3 : l.drop (p + 1) = l[p + 1] :: l.drop (p + 2) := List.drop_eq_getElem_cons (by omega)
  have h4 : l.drop (p + 2) = l[p + 2] :: l.drop (p + 3) := List.drop_eq_getElem_cons hp
  rw [h4] at h3; rw [h3] at h2; rw [h2] at h1
  simpa [List.append_assoc] using h1

lemma toWord_take_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) (m : ℕ)
    (hx : m ≤ x.val) (hy : m ≤ y.val) :
    (toWord (π * Equiv.swap x y)).take m = (toWord π).take m := by
  apply List.ext_getElem
  · simp [toWord_length]
  · intro i hi1 hi2
    have him : i < m := by simp [toWord_length] at hi1; exact hi1.1
    have hin : i < n := by simp [toWord_length] at hi1; exact hi1.2
    rw [List.getElem_take, List.getElem_take, toWord_getElem, toWord_getElem]
    have hne_x : (⟨i, hin⟩ : Fin n) ≠ x := fun h => by
      have h' : i = x.val := congrArg Fin.val h; omega
    have hne_y : (⟨i, hin⟩ : Fin n) ≠ y := fun h => by
      have h' : i = y.val := congrArg Fin.val h; omega
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_x hne_y]

lemma toWord_drop_swap {n : ℕ} (π : Equiv.Perm (Fin n)) (x y : Fin n) (m : ℕ)
    (hx : x.val < m) (hy : y.val < m) :
    (toWord (π * Equiv.swap x y)).drop m = (toWord π).drop m := by
  apply List.ext_getElem
  · simp [toWord_length]
  · intro i hi1 hi2
    have hin : m + i < n := by simp [toWord_length] at hi1; omega
    rw [List.getElem_drop, List.getElem_drop, toWord_getElem, toWord_getElem]
    have hne_x : (⟨m + i, hin⟩ : Fin n) ≠ x := fun h => by
      have h' : m + i = x.val := congrArg Fin.val h; omega
    have hne_y : (⟨m + i, hin⟩ : Fin n) ≠ y := fun h => by
      have h' : m + i = y.val := congrArg Fin.val h; omega
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_x hne_y]

lemma toWord_swap_split {n : ℕ} (π : Equiv.Perm (Fin n)) (a b c : Fin n)
    (h1 : b.val = a.val + 1) (h2 : c.val = b.val + 1) :
    toWord π = (toWord π).take a.val ++ [(π a).val, (π b).val, (π c).val] ++ (toWord π).drop (c.val + 1) ∧
    toWord (π * Equiv.swap b c) = (toWord π).take a.val ++ [(π a).val, (π c).val, (π b).val] ++ (toWord π).drop (c.val + 1) ∧
    toWord (π * Equiv.swap a b) = (toWord π).take a.val ++ [(π b).val, (π a).val, (π c).val] ++ (toWord π).drop (c.val + 1) := by
  have hc : c.val < n := c.isLt
  have hp : a.val + 2 < n := by omega
  have ha_eq : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
  have hb_eq : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
  have hc_eq : (⟨a.val + 2, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hc3 : c.val + 1 = a.val + 3 := by omega
  rw [hc3]
  refine ⟨?_, ?_, ?_⟩
  · have hs := list_split_triple (toWord π) a.val (by rw [toWord_length]; exact hp)
    simp only [toWord_getElem, ha_eq, hb_eq, hc_eq] at hs
    exact hs
  · have hs := list_split_triple (toWord (π * Equiv.swap b c)) a.val (by rw [toWord_length]; exact hp)
    rw [toWord_take_swap π b c a.val (by omega) (by omega),
        toWord_drop_swap π b c (a.val + 3) (by omega) (by omega)] at hs
    simp only [toWord_getElem, ha_eq, hb_eq, hc_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
    exact hs
  · have hs := list_split_triple (toWord (π * Equiv.swap a b)) a.val (by rw [toWord_length]; exact hp)
    rw [toWord_take_swap π a b a.val (le_refl _) (by omega),
        toWord_drop_swap π a b (a.val + 3) (by omega) (by omega)] at hs
    simp only [toWord_getElem, ha_eq, hb_eq, hc_eq, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left, Equiv.swap_apply_right] at hs
    exact hs

lemma knuthStep_to_wordKnuthStep {n : ℕ} {π σ : Equiv.Perm (Fin n)} (h : KnuthStep π σ) :
    WordKnuthStep (toWord π) (toWord σ) := by
  rcases h with ⟨i, j, hj, rfl, k, hk | hk, hbtw⟩
  · rcases toWord_swap_split π k i j hk.symm hj with ⟨h1, h2, _⟩
    exact ⟨(toWord π).take k.val, (toWord π).drop (j.val + 1), (π k).val, (π i).val, (π j).val,
      Or.inl ⟨h1, h2, hbtw⟩⟩
  · rcases toWord_swap_split π i j k hj hk with ⟨h1, _, h3⟩
    exact ⟨(toWord π).take i.val, (toWord π).drop (k.val + 1), (π i).val, (π j).val, (π k).val,
      Or.inr ⟨h1, h3, hbtw⟩⟩

lemma knuthEq_to_wordKnuthEq {n : ℕ} {π σ : Equiv.Perm (Fin n)} (h : KnuthEq π σ) :
    WordKnuthEq (toWord π) (toWord σ) := by
  induction h with
  | rel _ _ hs => exact Relation.EqvGen.rel _ _ (knuthStep_to_wordKnuthStep hs)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma toWord_injective {n : ℕ} {π σ : Equiv.Perm (Fin n)} (h : toWord π = toWord σ) : π = σ := by
  ext i
  have h1 := congrArg (fun l => l[i.val]?) h
  simp [toWord] at h1
  exact h1

lemma exists_perm_of_perm_toWord {n : ℕ} (π : Equiv.Perm (Fin n)) (w : List ℕ)
    (hp : w.Perm (toWord π)) : ∃ ρ : Equiv.Perm (Fin n), toWord ρ = w := by
  have hlen : w.length = n := by rw [hp.length_eq, toWord_length]
  have hlt : ∀ i : Fin n, w[i.val]'(by omega) < n := by
    intro i
    have hmem : w[i.val]'(by omega) ∈ toWord π := hp.subset (List.getElem_mem _)
    exact (mem_toWord π _).mp hmem
  have hnd : w.Nodup := hp.nodup_iff.mpr (toWord_nodup π)
  let f : Fin n → Fin n := fun i => ⟨w[i.val]'(by omega), hlt i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : w[i.val]'(by omega) = w[j.val]'(by omega) := congrArg Fin.val hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  let ρ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨ρ, ?_⟩
  apply List.ext_getElem
  · rw [toWord_length, hlen]
  · intro i hi1 hi2
    rw [toWord_getElem]
    rfl

lemma drop_append_triple (u v : List ℕ) (a b c : ℕ) :
    (u ++ [a, b, c] ++ v).drop (u.length + 3) = v := by
  rw [List.append_assoc, List.drop_append]
  have h1 : u.drop (u.length + 3) = [] := List.drop_eq_nil_of_le (by omega)
  have h2 : u.length + 3 - u.length = 3 := by omega
  rw [h1, h2]; rfl

lemma wordKnuthStep_to_knuthStep {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    (h : WordKnuthStep (toWord π) (toWord σ)) : KnuthStep π σ := by
  rcases h with ⟨u, v, a, b, c, ⟨h1, h2, hbtw⟩ | ⟨h1, h2, hbtw⟩⟩
  · have hlen : u.length + 3 + v.length = n := by
      have := congrArg List.length h1
      simp [toWord_length] at this; omega
    let k : Fin n := ⟨u.length, by omega⟩
    let i : Fin n := ⟨u.length + 1, by omega⟩
    let j : Fin n := ⟨u.length + 2, by omega⟩
    have ha : (π k).val = a := by
      have hget : (toWord π)[u.length]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hget
      exact hget
    have hb : (π i).val = b := by
      have hget : (toWord π)[u.length + 1]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length + 1]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ u.length + 1),
        Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at hget
      exact hget
    have hc : (π j).val = c := by
      have hget : (toWord π)[u.length + 2]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length + 2]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ u.length + 2),
        Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at hget
      exact hget
    have htake : (toWord π).take k.val = u := by
      rw [h1]; simp [k]
    have hdrop : (toWord π).drop (j.val + 1) = v := by
      rw [h1]; exact drop_append_triple u v a b c
    have hσ : σ = π * Equiv.swap i j := by
      apply toWord_injective
      rcases toWord_swap_split π k i j rfl rfl with ⟨_, hswap, _⟩
      rw [hswap, htake, hdrop, ha, hb, hc, h2]
    refine ⟨i, j, rfl, hσ, k, Or.inl rfl, ?_⟩
    rw [ha, hb, hc]; exact hbtw
  · have hlen : u.length + 3 + v.length = n := by
      have := congrArg List.length h1
      simp [toWord_length] at this; omega
    let i : Fin n := ⟨u.length, by omega⟩
    let j : Fin n := ⟨u.length + 1, by omega⟩
    let k : Fin n := ⟨u.length + 2, by omega⟩
    have ha : (π i).val = a := by
      have hget : (toWord π)[u.length]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hget
      exact hget
    have hb : (π j).val = b := by
      have hget : (toWord π)[u.length + 1]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length + 1]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ u.length + 1),
        Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at hget
      exact hget
    have hc : (π k).val = c := by
      have hget : (toWord π)[u.length + 2]'(by rw [toWord_length]; omega) =
          (u ++ [a, b, c] ++ v)[u.length + 2]'(by rw [← h1, toWord_length]; omega) := by congr 1
      rw [toWord_getElem] at hget
      simp only [List.append_assoc, List.getElem_append_right (by omega : u.length ≤ u.length + 2),
        Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at hget
      exact hget
    have htake : (toWord π).take i.val = u := by
      rw [h1]; simp [i]
    have hdrop : (toWord π).drop (k.val + 1) = v := by
      rw [h1]; exact drop_append_triple u v a b c
    have hσ : σ = π * Equiv.swap i j := by
      apply toWord_injective
      rcases toWord_swap_split π i j k rfl rfl with ⟨_, _, hswap⟩
      rw [hswap, htake, hdrop, ha, hb, hc, h2]
    refine ⟨i, j, rfl, hσ, k, Or.inr rfl, ?_⟩
    rw [ha, hb, hc]; exact hbtw

lemma wordKnuthEq_to_knuthEq {n : ℕ} {π σ : Equiv.Perm (Fin n)}
    (h : WordKnuthEq (toWord π) (toWord σ)) : KnuthEq π σ := by
  have hgen : ∀ w₁ w₂, WordKnuthEq w₁ w₂ →
      ∀ ρ₁ ρ₂ : Equiv.Perm (Fin n), toWord ρ₁ = w₁ → toWord ρ₂ = w₂ → KnuthEq ρ₁ ρ₂ := by
    intro w₁ w₂ heq
    induction heq with
    | rel a b hstep =>
      intro ρ₁ ρ₂ h1 h2
      rw [← h1, ← h2] at hstep
      exact Relation.EqvGen.rel _ _ (wordKnuthStep_to_knuthStep hstep)
    | refl a =>
      intro ρ₁ ρ₂ h1 h2
      have : ρ₁ = ρ₂ := toWord_injective (h1.trans h2.symm)
      subst this; exact Relation.EqvGen.refl _
    | symm a b _ ih =>
      intro ρ₁ ρ₂ h1 h2
      exact Relation.EqvGen.symm _ _ (ih ρ₂ ρ₁ h2 h1)
    | trans a b c h12 _ ih1 ih2 =>
      intro ρ₁ ρ₂ h1 h2
      have hp : b.Perm (toWord ρ₁) := (wordKnuthEq_perm h12).symm.trans (by rw [h1])
      rcases exists_perm_of_perm_toWord ρ₁ b hp with ⟨ρm, hm⟩
      exact Relation.EqvGen.trans _ _ _ (ih1 ρ₁ ρm h1 hm) (ih2 ρm ρ₂ hm h2)
  exact hgen _ _ h π σ rfl rfl

/-! ### Part 3: Standard Young Tableaux and Schensted Row Insertion -/

structure ValidTab (T : List (List ℕ)) : Prop where
  nonempty : ∀ r ∈ T, r ≠ []
  row_inc : ∀ r ∈ T, r.Pairwise (· < ·)
  col_inc : ∀ i, (hi : i + 1 < T.length) →
    ∃ hle : T[i + 1].length ≤ T[i].length,
    ∀ j (hj : j < T[i + 1].length), T[i][j]'(Nat.lt_of_lt_of_le hj hle) < T[i + 1][j]
  nodup : T.flatten.Nodup

lemma ValidTab.tail {r : List ℕ} {rs : List (List ℕ)} (h : ValidTab (r :: rs)) : ValidTab rs where
  nonempty s hs := h.nonempty s (List.mem_cons_of_mem r hs)
  row_inc s hs := h.row_inc s (List.mem_cons_of_mem r hs)
  col_inc i hi := h.col_inc (i + 1) (Nat.succ_lt_succ hi)
  nodup := (List.nodup_append.mp (by simpa [List.flatten_cons] using h.nodup)).2.1

lemma ValidTab.col_inc_le {T : List (List ℕ)} (h : ValidTab T) {i₁ i₂ : ℕ}
    (h12 : i₁ < i₂) (hi₂ : i₂ < T.length) :
    ∃ hle : T[i₂].length ≤ T[i₁].length,
    ∀ j (hj : j < T[i₂].length), T[i₁][j]'(Nat.lt_of_lt_of_le hj hle) < T[i₂][j] := by
  induction i₂ with
  | zero => omega
  | succ k ih =>
    rcases h.col_inc k hi₂ with ⟨hstep1, hstep2⟩
    by_cases hk : i₁ = k
    · subst hk; exact ⟨hstep1, hstep2⟩
    · have hik : i₁ < k := by omega
      rcases ih hik (by omega) with ⟨hprev1, hprev2⟩
      refine ⟨le_trans hstep1 hprev1, fun j hj => ?_⟩
      exact lt_trans (hprev2 j (Nat.lt_of_lt_of_le hj hstep1)) (hstep2 j hj)

def insertRow (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: as =>
    if x < a then (x :: as, some a)
    else
      let res := insertRow x as
      (a :: res.1, res.2)

def insertTab (x : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[x]]
  | r :: rs =>
    match insertRow x r with
    | (r', none) => r' :: rs
    | (r', some y) => r' :: insertTab y rs

def P (w : List ℕ) : List (List ℕ) :=
  w.foldl (fun T x => insertTab x T) []

def readingWord (T : List (List ℕ)) : List ℕ :=
  T.reverse.flatten

lemma readingWord_perm_flatten (T : List (List ℕ)) : (readingWord T).Perm T.flatten := by
  induction T with
  | nil => simp [readingWord]
  | cons r rs ih =>
    simp only [readingWord, List.reverse_cons, List.flatten_append, List.flatten_cons,
      List.flatten_nil, List.append_nil]
    exact (List.Perm.append_right r ih).trans List.perm_append_comm

lemma insertRow_none_spec {x : ℕ} {r r' : List ℕ}
    (hinc : r.Pairwise (· < ·)) (hnotmem : x ∉ r)
    (h : insertRow x r = (r', none)) :
    r' = r ++ [x] ∧ ∀ y ∈ r, y < x := by
  induction r generalizing r' with
  | nil =>
    simp [insertRow] at h
    exact ⟨h.symm, by simp⟩
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · simp at h
    · have hne : x ≠ a := fun heq => hnotmem (by simp [heq])
      have hax : a < x := by omega
      have hsub : insertRow x as = ((insertRow x as).1, none) := by
        have h2 := congrArg Prod.snd h
        simp at h2
        exact Prod.ext rfl h2
      have h1 := congrArg Prod.fst h
      simp at h1
      have hinc_as : as.Pairwise (· < ·) := (List.pairwise_cons.mp hinc).2
      have hnotmem_as : x ∉ as := fun hm => hnotmem (List.mem_cons_of_mem a hm)
      rcases ih hinc_as hnotmem_as hsub with ⟨hr', hall⟩
      refine ⟨by rw [← h1, hr']; rfl, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyas
      · exact hax
      · exact hall y hyas

lemma insertRow_some_spec {x y : ℕ} {r r' : List ℕ}
    (hinc : r.Pairwise (· < ·)) (hnotmem : x ∉ r)
    (h : insertRow x r = (r', some y)) :
    ∃ hlen : r'.length = r.length,
    r'.Pairwise (· < ·) ∧
    x < y ∧
    y ∈ r ∧
    (y :: r').Perm (x :: r) ∧
    ∃ p, ∃ hp : p < r.length,
      r[p] = y ∧
      r'[p]'(by omega) = x ∧
      (∀ j (hj : j < p), r[j]'(by omega) < x) ∧
      (∀ j (hj : j < r.length), j ≠ p → r'[j]'(by omega) = r[j]) := by
  induction r generalizing r' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · rcases Prod.mk.inj h with ⟨rfl, hy⟩
      injection hy with hy; subst hy
      have hpair := List.pairwise_cons.mp hinc
      refine ⟨rfl, List.pairwise_cons.mpr ⟨fun z hz => lt_trans hlt (hpair.1 z hz), hpair.2⟩,
        hlt, List.mem_cons_self .., List.Perm.swap x a as, 0, Nat.zero_lt_succ _,
        rfl, rfl, fun j hj => by omega, ?_⟩
      intro j hj hne
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
    · have hne : x ≠ a := fun heq => hnotmem (by simp [heq])
      have hax : a < x := by omega
      rcases Prod.mk.inj h with ⟨hr1, hr2⟩
      have hsub : insertRow x as = ((insertRow x as).1, some y) := Prod.ext rfl hr2
      have hpair := List.pairwise_cons.mp hinc
      have hnotmem_as : x ∉ as := fun hm => hnotmem (List.mem_cons_of_mem a hm)
      rcases ih hpair.2 hnotmem_as hsub with ⟨hlen, hinc', hxy, hymem, hperm, p, hp, hrp, hr'p, hltp, hoth⟩
      subst hr1
      refine ⟨by simp [hlen], ?_, hxy, List.mem_cons_of_mem a hymem, ?_, p + 1,
        Nat.succ_lt_succ hp, hrp, hr'p, ?_, ?_⟩
      · refine List.pairwise_cons.mpr ⟨?_, hinc'⟩
        intro z hz
        have hzmem : z ∈ x :: as := hperm.subset (List.mem_cons_of_mem y hz)
        rcases List.mem_cons.mp hzmem with rfl | hzas
        · exact hax
        · exact hpair.1 z hzas
      · exact (List.Perm.swap a y _).trans
          ((List.Perm.cons a hperm).trans (List.Perm.swap x a as))
      · intro j hj
        cases j with
        | zero => exact hax
        | succ j => exact hltp j (Nat.lt_of_succ_lt_succ hj)
      · intro j hj hne
        cases j with
        | zero => rfl
        | succ j => exact hoth j (Nat.lt_of_succ_lt_succ hj) (fun heq => hne (congrArg Nat.succ heq))

lemma insertTab_perm (x : ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (hnotmem : x ∉ T.flatten) : (insertTab x T).flatten.Perm (x :: T.flatten) := by
  induction T generalizing x with
  | nil => simp [insertTab]
  | cons r rs ih =>
    simp only [insertTab]
    have hr_inc : r.Pairwise (· < ·) := hT.row_inc r (List.mem_cons_self ..)
    have hnd_app := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.nodup)
    have hx_not_r : x ∉ r := fun hm => hnotmem (List.mem_flatten.mpr ⟨r, List.mem_cons_self .., hm⟩)
    cases hres : insertRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        rcases insertRow_none_spec hr_inc hx_not_r hres with ⟨rfl, _⟩
        simp only [List.flatten_cons]
        simpa [List.append_assoc] using List.Perm.append_right rs.flatten (List.perm_append_singleton x r)
      | some y =>
        rcases insertRow_some_spec hr_inc hx_not_r hres with ⟨_, _, _, hymem, hperm, _⟩
        have hy_not_rs : y ∉ rs.flatten := fun hm => hnd_app.2.2 y hymem y hm rfl
        have hih := ih y hT.tail hy_not_rs
        simp only [List.flatten_cons]
        have h1 : (r' ++ (insertTab y rs).flatten).Perm (r' ++ (y :: rs.flatten)) :=
          List.Perm.append_left r' hih
        have h2 : (r' ++ (y :: rs.flatten)).Perm ((y :: r') ++ rs.flatten) := by
          simpa [List.cons_append] using List.perm_middle
        have h3 : ((y :: r') ++ rs.flatten).Perm ((x :: r) ++ rs.flatten) :=
          List.Perm.append_right rs.flatten hperm
        exact h1.trans (h2.trans h3)

lemma insertTab_valid (x : ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (hnotmem : x ∉ T.flatten) : ValidTab (insertTab x T) := by
  induction T generalizing x with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [insertTab]
    · simp [insertTab]
    · intro i hi; simp [insertTab] at hi
    · simp [insertTab]
  | cons r rs ih =>
    have hr_inc : r.Pairwise (· < ·) := hT.row_inc r (List.mem_cons_self ..)
    have hr_ne : r ≠ [] := hT.nonempty r (List.mem_cons_self ..)
    have hnd_app := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.nodup)
    have hx_not_r : x ∉ r := fun hm => hnotmem (List.mem_flatten.mpr ⟨r, List.mem_cons_self .., hm⟩)
    have hperm_all := insertTab_perm x (r :: rs) hT hnotmem
    have hnodup_all : (insertTab x (r :: rs)).flatten.Nodup :=
      hperm_all.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnotmem, hT.nodup⟩)
    simp only [insertTab] at hnodup_all ⊢
    cases hres : insertRow x r with
    | mk r' opt =>
      rw [hres] at hnodup_all
      cases opt with
      | none =>
        rcases insertRow_none_spec hr_inc hx_not_r hres with ⟨rfl, hall⟩
        refine ⟨?_, ?_, ?_, hnodup_all⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsrs
          · simp
          · exact hT.nonempty s (List.mem_cons_of_mem r hsrs)
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsrs
          · exact List.pairwise_append.mpr ⟨hr_inc, List.pairwise_singleton _ _, fun a ha b hb => by
              simp at hb; subst hb; exact hall a ha⟩
          · exact hT.row_inc s (List.mem_cons_of_mem r hsrs)
        · intro i hi
          cases i with
          | zero =>
            rcases hT.col_inc 0 (by simpa using hi) with ⟨h0_1, h0_2⟩
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0_1 h0_2 ⊢
            refine ⟨by simp; omega, fun j hj => ?_⟩
            have hjr : j < r.length := Nat.lt_of_lt_of_le hj h0_1
            rw [List.getElem_append_left hjr]
            exact h0_2 j hj
          | succ i =>
            exact hT.col_inc (i + 1) (by simpa using hi)
      | some y =>
        rcases insertRow_some_spec hr_inc hx_not_r hres with
          ⟨hlen, hinc', hxy, hymem, hperm, p, hp, hrp, hr'p, hltp, hoth⟩
        have hy_not_rs : y ∉ rs.flatten := fun hm => hnd_app.2.2 y hymem y hm rfl
        have hrs_valid : ValidTab (insertTab y rs) := ih y hT.tail hy_not_rs
        refine ⟨?_, ?_, ?_, hnodup_all⟩
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsrs
          · intro hnil; rw [hnil] at hlen; simp at hlen; exact hr_ne (List.eq_nil_of_length_eq_zero hlen.symm)
          · exact hrs_valid.nonempty s hsrs
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hsrs
          · exact hinc'
          · exact hrs_valid.row_inc s hsrs
        · intro i hi
          cases i with
          | succ i =>
            exact hrs_valid.col_inc i (Nat.lt_of_succ_lt_succ hi)
          | zero =>
            have hle_r : ∀ j (hj : j < r.length), r'[j]'(by omega) ≤ r[j] := by
              intro j hj
              by_cases hjp : j = p
              · subst hjp; rw [hr'p, hrp]; exact le_of_lt hxy
              · rw [hoth j hj hjp]
            have hlt_p : ∀ j (hj : j ≤ p), r'[j]'(by omega) < y := by
              intro j hj
              by_cases hjp : j = p
              · subst hjp; rw [hr'p]; exact hxy
              · rw [hoth j (by omega) hjp, ← hrp]
                exact List.pairwise_iff_getElem.mp hr_inc j p (by omega) hp (by omega)
            cases rs with
            | nil =>
              simp only [insertTab, Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ,
                List.length_singleton]
              refine ⟨by omega, fun j hj => ?_⟩
              have hj0 : j = 0 := by omega
              subst hj0
              exact hlt_p 0 (Nat.zero_le p)
            | cons r₂ rs₂ =>
              have hr₂_inc : r₂.Pairwise (· < ·) := hT.row_inc r₂ (by simp)
              have hy_not_r₂ : y ∉ r₂ := fun hm => hy_not_rs (List.mem_flatten.mpr ⟨r₂, List.mem_cons_self .., hm⟩)
              rcases hT.col_inc 0 (by simp) with ⟨hcol0_1, hcol0_2⟩
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hcol0_1 hcol0_2
              have hres₂_eq : ∃ r₂' rs₂', insertTab y (r₂ :: rs₂) = r₂' :: rs₂' ∧
                  ∃ hle : r₂'.length ≤ r'.length,
                    ∀ j (hj : j < r₂'.length), r'[j]'(Nat.lt_of_lt_of_le hj hle) < r₂'[j] := by
                simp only [insertTab]
                cases hres₂ : insertRow y r₂ with
                | mk r₂' opt₂ =>
                  cases opt₂ with
                  | none =>
                    rcases insertRow_none_spec hr₂_inc hy_not_r₂ hres₂ with ⟨rfl, hall₂⟩
                    have hp_ge : r₂.length ≤ p := by
                      by_contra hlt
                      push_neg at hlt
                      have h1 : r[p] < r₂[p] := hcol0_2 p hlt
                      have h2 : r₂[p] < y := hall₂ r₂[p] (List.getElem_mem hlt)
                      omega
                    refine ⟨r₂ ++ [y], rs₂, rfl, by simp; omega, fun j hj => ?_⟩
                    simp only [List.length_append, List.length_singleton] at hj
                    by_cases hj₂ : j < r₂.length
                    · rw [List.getElem_append_left hj₂]
                      exact lt_of_le_of_lt (hle_r j (by omega)) (hcol0_2 j hj₂)
                    · have hjeq : j = r₂.length := by omega
                      subst hjeq
                      simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
                        List.getElem_singleton]
                      exact hlt_p r₂.length hp_ge
                  | some z =>
                    rcases insertRow_some_spec hr₂_inc hy_not_r₂ hres₂ with
                      ⟨hlen₂, _, _, _, _, q, hq, hr₂q, hr₂'q, hltq, hoth₂⟩
                    have hqp : q ≤ p := by
                      by_contra hlt
                      push_neg at hlt
                      have h1 : r₂[p]'(by omega) < y := hltq p hlt
                      have h2 : r[p] < r₂[p]'(by omega) := hcol0_2 p (by omega)
                      omega
                    refine ⟨r₂', insertTab z rs₂, rfl, by omega, fun j hj => ?_⟩
                    by_cases hjq : j = q
                    · subst j
                      rw [hr₂'q]
                      exact hlt_p q hqp
                    · rw [hoth₂ j (by omega) hjq]
                      exact lt_of_le_of_lt (hle_r j (by omega)) (hcol0_2 j (by omega))
              rcases hres₂_eq with ⟨r₂', rs₂', heq_tab, hle, hlt_rows⟩
              simp only [Nat.zero_add, List.getElem_cons_zero, List.getElem_cons_succ, heq_tab]
              exact ⟨hle, hlt_rows⟩

lemma bubble_left {a x : ℕ} {as : List ℕ}
    (hinc : (a :: as).Pairwise (· < ·)) (hxa : x < a) :
    WordKnuthEq ((a :: as) ++ [x]) (a :: x :: as) := by
  induction as using List.reverseRecOn with
  | nil => exact Relation.EqvGen.refl _
  | append_singleton bs b ih =>
    have hinc_bs : (a :: bs).Pairwise (· < ·) := by
      have h1 : (a :: bs) ++ [b] = a :: (bs ++ [b]) := rfl
      rw [← h1] at hinc
      exact (List.pairwise_append.mp hinc).1
    have hlt_b : ∀ z ∈ a :: bs, z < b := by
      have h1 : (a :: bs) ++ [b] = a :: (bs ++ [b]) := rfl
      rw [← h1] at hinc
      intro z hz
      exact (List.pairwise_append.mp hinc).2.2 z hz b (List.mem_singleton_self b)
    have hstep : WordKnuthStep ((a :: (bs ++ [b])) ++ [x]) (((a :: bs) ++ [x]) ++ [b]) := by
      have hne : a :: bs ≠ [] := List.cons_ne_nil a bs
      let prev := (a :: bs).getLast hne
      let pref := (a :: bs).dropLast
      have hprev : pref ++ [prev] = a :: bs := List.dropLast_append_getLast hne
      have hprev_mem : prev ∈ a :: bs := by rw [← hprev]; simp
      have ha_le_prev : a ≤ prev := by
        rcases List.mem_cons.mp hprev_mem with hpa | hpm
        · rw [hpa]
        · exact le_of_lt ((List.pairwise_cons.mp hinc_bs).1 prev hpm)
      have hprev_b : prev < b := hlt_b prev hprev_mem
      have hbtw : Btw b prev x := Or.inr ⟨lt_of_lt_of_le hxa ha_le_prev, hprev_b⟩
      refine ⟨pref, [], prev, b, x, Or.inl ⟨?_, ?_, hbtw⟩⟩
      · have : a :: (bs ++ [b]) = (a :: bs) ++ [b] := rfl
        rw [this, ← hprev]; simp [List.append_assoc]
      · rw [← hprev]; simp [List.append_assoc]
    have hih := wordKnuthEq_append_right [b] (ih hinc_bs)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hstep) hih

lemma insertRow_knuth {x y : ℕ} {r r' : List ℕ}
    (hinc : r.Pairwise (· < ·)) (hnotmem : x ∉ r)
    (h : insertRow x r = (r', some y)) :
    WordKnuthEq (r ++ [x]) (y :: r') := by
  induction r generalizing r' with
  | nil => simp [insertRow] at h
  | cons a as ih =>
    simp only [insertRow] at h
    split_ifs at h with hlt
    · rcases Prod.mk.inj h with ⟨rfl, hy⟩
      injection hy with hy; subst hy
      exact bubble_left hinc hlt
    · have hne : x ≠ a := fun heq => hnotmem (by simp [heq])
      have hax : a < x := by omega
      rcases Prod.mk.inj h with ⟨hr1, hr2⟩
      have hsub : insertRow x as = ((insertRow x as).1, some y) := Prod.ext rfl hr2
      have hpair := List.pairwise_cons.mp hinc
      have hnotmem_as : x ∉ as := fun hm => hnotmem (List.mem_cons_of_mem a hm)
      have hih := ih hpair.2 hnotmem_as hsub
      subst hr1
      rcases insertRow_some_spec hpair.2 hnotmem_as hsub with
        ⟨hlen, hinc', hxy, hymem, hperm, p, hp, hrp, hr'p, hltp, hoth⟩
      have has'_ne : (insertRow x as).1 ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen; omega
      rcases List.exists_cons_of_ne_nil has'_ne with ⟨z, zs, hzs⟩
      have haz : a < z := by
        have hzmem : z ∈ x :: as := hperm.subset (by rw [hzs]; simp)
        rcases List.mem_cons.mp hzmem with rfl | hzas
        · exact hax
        · exact hpair.1 z hzas
      have hzy : z < y := by
        have hlen_pos : 0 < (insertRow x as).1.length := by rw [hzs]; simp
        have hz0 : (insertRow x as).1[0]'hlen_pos = z := by simp [hzs]
        by_cases hp0 : p = 0
        · subst hp0; rw [← hz0, hr'p]; exact hxy
        · rw [← hz0, hoth 0 (by omega) (Ne.symm hp0), ← hrp]
          exact List.pairwise_iff_getElem.mp hpair.2 0 p (by omega) hp (by omega)
      have hstep : WordKnuthStep (a :: y :: (insertRow x as).1) (y :: a :: (insertRow x as).1) := by
        rw [hzs]
        exact ⟨[], zs, a, y, z, Or.inr ⟨rfl, rfl, Or.inl ⟨haz, hzy⟩⟩⟩
      exact Relation.EqvGen.trans _ _ _
        (wordKnuthEq_append_left [a] hih)
        (Relation.EqvGen.rel _ _ hstep)

lemma insertTab_knuth (x : ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (hnotmem : x ∉ T.flatten) :
    WordKnuthEq (readingWord T ++ [x]) (readingWord (insertTab x T)) := by
  induction T generalizing x with
  | nil => simp [insertTab, readingWord]; exact Relation.EqvGen.refl _
  | cons r rs ih =>
    have hr_inc : r.Pairwise (· < ·) := hT.row_inc r (List.mem_cons_self ..)
    have hnd_app := List.nodup_append.mp (by simpa [List.flatten_cons] using hT.nodup)
    have hx_not_r : x ∉ r := fun hm => hnotmem (List.mem_flatten.mpr ⟨r, List.mem_cons_self .., hm⟩)
    simp only [insertTab, readingWord, List.reverse_cons, List.flatten_append,
      List.flatten_singleton]
    cases hres : insertRow x r with
    | mk r' opt =>
      cases opt with
      | none =>
        rcases insertRow_none_spec hr_inc hx_not_r hres with ⟨rfl, _⟩
        simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_assoc]
        exact Relation.EqvGen.refl _
      | some y =>
        rcases insertRow_some_spec hr_inc hx_not_r hres with ⟨_, _, _, hymem, _, _⟩
        have hy_not_rs : y ∉ rs.flatten := fun hm => hnd_app.2.2 y hymem y hm rfl
        have hrow := insertRow_knuth hr_inc hx_not_r hres
        have hih := ih y hT.tail hy_not_rs
        simp only [readingWord] at hih
        simp only [List.reverse_cons, List.flatten_append, List.flatten_singleton]
        have h1 : WordKnuthEq (rs.reverse.flatten ++ r ++ [x]) (rs.reverse.flatten ++ (y :: r')) := by
          rw [List.append_assoc]
          exact wordKnuthEq_append_left rs.reverse.flatten hrow
        have h2 : rs.reverse.flatten ++ (y :: r') = (rs.reverse.flatten ++ [y]) ++ r' := by
          simp [List.append_assoc]
        rw [h2] at h1
        exact Relation.EqvGen.trans _ _ _ h1 (wordKnuthEq_append_right r' hih)

lemma P_foldl_props (w : List ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (hw : w.Nodup) (hdisj : ∀ x ∈ w, x ∉ T.flatten) :
    let T' := w.foldl (fun acc x => insertTab x acc) T
    ValidTab T' ∧ T'.flatten.Perm (w ++ T.flatten) ∧
    WordKnuthEq (readingWord T ++ w) (readingWord T') := by
  induction w generalizing T with
  | nil =>
    exact ⟨hT, List.Perm.refl _, by simp; exact Relation.EqvGen.refl _⟩
  | cons x xs ih =>
    rcases List.nodup_cons.mp hw with ⟨hx_xs, hxs⟩
    have hx_T : x ∉ T.flatten := hdisj x (List.mem_cons_self ..)
    have hT1 : ValidTab (insertTab x T) := insertTab_valid x T hT hx_T
    have hperm1 : (insertTab x T).flatten.Perm (x :: T.flatten) := insertTab_perm x T hT hx_T
    have hdisj1 : ∀ y ∈ xs, y ∉ (insertTab x T).flatten := by
      intro y hy hm
      have hmem := hperm1.subset hm
      rcases List.mem_cons.mp hmem with rfl | hyT
      · exact hx_xs hy
      · exact hdisj y (List.mem_cons_of_mem x hy) hyT
    rcases ih (insertTab x T) hT1 hxs hdisj1 with ⟨hv, hp, hk⟩
    refine ⟨hv, ?_, ?_⟩
    · have h1 : (xs ++ (insertTab x T).flatten).Perm (xs ++ (x :: T.flatten)) :=
        List.Perm.append_left xs hperm1
      have h2 : (xs ++ (x :: T.flatten)).Perm (x :: (xs ++ T.flatten)) := List.perm_middle
      exact hp.trans (h1.trans h2)
    · have hstep := wordKnuthEq_append_right xs (insertTab_knuth x T hT hx_T)
      have heq : readingWord T ++ (x :: xs) = (readingWord T ++ [x]) ++ xs := by
        simp [List.append_assoc]
      rw [heq]
      exact Relation.EqvGen.trans _ _ _ hstep hk

lemma P_valid {w : List ℕ} (hw : w.Nodup) : ValidTab (P w) :=
  (P_foldl_props w [] ⟨by simp, by simp, by intro i hi; simp at hi, by simp⟩ hw (by simp)).1

lemma P_perm {w : List ℕ} (hw : w.Nodup) : (P w).flatten.Perm w := by
  simpa [P] using (P_foldl_props w [] ⟨by simp, by simp, by intro i hi; simp at hi, by simp⟩ hw (by simp)).2.1

lemma P_knuth {w : List ℕ} (hw : w.Nodup) : WordKnuthEq w (readingWord (P w)) := by
  simpa [P, readingWord] using
    (P_foldl_props w [] ⟨by simp, by simp, by intro i hi; simp at hi, by simp⟩ hw (by simp)).2.2

/-! ### Part 4: Filtering tableaux by `< m` and reconstruction from shapes -/

def tabFilterLt (m : ℕ) (T : List (List ℕ)) : List (List ℕ) :=
  (T.map (fun r => r.filter (· < m))).filter (fun r => !r.isEmpty)

lemma filter_lt_insertRow_ge {m x : ℕ} (hxm : m ≤ x) (r : List ℕ) (hinc : r.Pairwise (· < ·)) :
    (insertRow x r).1.filter (· < m) = r.filter (· < m) ∧
    ∀ y, (insertRow x r).2 = some y → m ≤ y := by
  induction r with
  | nil =>
    simp [insertRow, Nat.not_lt.mpr hxm]
  | cons a as ih =>
    simp only [insertRow]
    split_ifs with hlt
    · have ham : m ≤ a := by omega
      simp [Nat.not_lt.mpr hxm, Nat.not_lt.mpr ham, ham]
    · have hih := ih (List.pairwise_cons.mp hinc).2
      simp only [List.filter_cons]
      exact ⟨by split_ifs <;> simp [hih.1], hih.2⟩

lemma filter_lt_insertRow_lt {m x : ℕ} (hxm : x < m) (r : List ℕ) (hinc : r.Pairwise (· < ·)) :
    match insertRow x r with
    | (r', none) => insertRow x (r.filter (· < m)) = (r'.filter (· < m), none)
    | (r', some y) =>
      if y < m then insertRow x (r.filter (· < m)) = (r'.filter (· < m), some y)
      else insertRow x (r.filter (· < m)) = (r'.filter (· < m), none) := by
  induction r with
  | nil =>
    simp [insertRow, hxm]
  | cons a as ih =>
    have hpair := List.pairwise_cons.mp hinc
    simp only [insertRow]
    split_ifs with hlt
    · by_cases ham : a < m
      · simp [List.filter_cons, ham, hxm, insertRow, hlt]
      · have hall_ge : ∀ z ∈ as, ¬ (z < m) := fun z hz => by
          have := hpair.1 z hz; omega
        have hfilt_as : as.filter (· < m) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; simpa using hall_ge z hz
        simp [List.filter_cons, ham, hxm, hfilt_as, insertRow]
    · have ham : a < m := by omega
      have hih := ih hpair.2
      cases hres : insertRow x as with
      | mk as' opt =>
        rw [hres] at hih
        cases opt with
        | none =>
          dsimp only at hih
          simp only [List.filter_cons, ham, decide_true, insertRow, hlt, ↓reduceIte]
          rw [hih]
        | some y =>
          dsimp only at hih
          simp only [List.filter_cons, ham, decide_true, insertRow, hlt, ↓reduceIte]
          split_ifs at hih ⊢ <;> rw [hih]

lemma tabFilterLt_insertTab_ge {m x : ℕ} (hxm : m ≤ x) (T : List (List ℕ)) (hT : ValidTab T) :
    tabFilterLt m (insertTab x T) = tabFilterLt m T := by
  induction T generalizing x with
  | nil =>
    simp [insertTab, tabFilterLt, Nat.not_lt.mpr hxm]
  | cons r rs ih =>
    have hr_inc := hT.row_inc r (List.mem_cons_self ..)
    have hrow := filter_lt_insertRow_ge hxm r hr_inc
    simp only [insertTab]
    cases hres : insertRow x r with
    | mk r' opt =>
      rw [hres] at hrow
      cases opt with
      | none =>
        simp only [tabFilterLt, List.map_cons, List.filter_cons, hrow.1]
      | some y =>
        have hym : m ≤ y := hrow.2 y rfl
        have hih := ih hym hT.tail
        simp only [tabFilterLt, List.map_cons, List.filter_cons, hrow.1]
        simp only [tabFilterLt] at hih
        rw [hih]

lemma ValidTab.filter_nil_tail {m : ℕ} {r : List ℕ} {rs : List (List ℕ)}
    (hT : ValidTab (r :: rs)) (hr : r.filter (· < m) = []) :
    tabFilterLt m rs = [] := by
  rw [tabFilterLt, List.filter_eq_nil_iff]
  intro s hs
  rcases List.mem_map.mp hs with ⟨r₂, hr₂, rfl⟩
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff]
  rw [List.filter_eq_nil_iff]
  intro z hz
  simp only [decide_eq_true_eq, not_lt]
  rcases List.getElem_of_mem hr₂ with ⟨k, hk, rfl⟩
  rcases hT.col_inc_le (Nat.zero_lt_succ k) (Nat.succ_lt_succ hk) with ⟨hcol1, hcol2⟩
  have hne₂ : rs[k] ≠ [] := hT.nonempty _ (List.mem_cons_of_mem r (List.getElem_mem hk))
  have hpos₂ : 0 < rs[k].length := List.length_pos_iff.mpr hne₂
  have hr0_lt : r[0]'(Nat.lt_of_lt_of_le hpos₂ hcol1) < rs[k][0]'hpos₂ := hcol2 0 hpos₂
  have hr0_ge : m ≤ r[0]'(Nat.lt_of_lt_of_le hpos₂ hcol1) := by
    have hmem := List.getElem_mem (Nat.lt_of_lt_of_le hpos₂ hcol1)
    have := List.filter_eq_nil_iff.mp hr _ hmem
    simpa using this
  have hle_z : rs[k][0]'hpos₂ ≤ z := by
    rcases List.getElem_of_mem hz with ⟨j, hj, rfl⟩
    by_cases hj0 : j = 0
    · subst hj0; exact le_refl _
    · exact le_of_lt (List.pairwise_iff_getElem.mp
        (hT.row_inc _ (List.mem_cons_of_mem r (List.getElem_mem hk))) 0 j hpos₂ hj (by omega))
  omega

lemma tabFilterLt_insertTab_lt {m x : ℕ} (hxm : x < m) (T : List (List ℕ)) (hT : ValidTab T) :
    tabFilterLt m (insertTab x T) = insertTab x (tabFilterLt m T) := by
  induction T generalizing x with
  | nil =>
    simp [insertTab, tabFilterLt, hxm]
  | cons r rs ih =>
    have hr_inc := hT.row_inc r (List.mem_cons_self ..)
    have hrow := filter_lt_insertRow_lt hxm r hr_inc
    simp only [insertTab]
    cases hres : insertRow x r with
    | mk r' opt =>
      rw [hres] at hrow
      by_cases hrempty : r.filter (· < m) = []
      · have hrs_empty : tabFilterLt m rs = [] := hT.filter_nil_tail hrempty
        have htab_empty : tabFilterLt m (r :: rs) = [] := by
          simp only [tabFilterLt, List.map_cons, List.filter_cons, hrempty, List.isEmpty_nil,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact hrs_empty
        rw [htab_empty]
        cases opt with
        | none =>
          dsimp only at hrow
          rw [hrempty] at hrow
          simp only [insertRow] at hrow
          have hr'_eq : r'.filter (· < m) = [x] := (Prod.mk.inj hrow).1.symm
          simp only [tabFilterLt, List.map_cons, List.filter_cons, hr'_eq, List.isEmpty_cons,
            Bool.not_false, ↓reduceIte, insertTab]
          exact congrArg (List.cons [x]) hrs_empty
        | some y =>
          dsimp only at hrow
          rw [hrempty] at hrow
          split_ifs at hrow with hym
          · simp [insertRow] at hrow
          · simp only [insertRow] at hrow
            have hr'_eq : r'.filter (· < m) = [x] := (Prod.mk.inj hrow).1.symm
            have hge := tabFilterLt_insertTab_ge (Nat.le_of_not_lt hym) rs hT.tail
            simp only [tabFilterLt, List.map_cons, List.filter_cons, hr'_eq, List.isEmpty_cons,
              Bool.not_false, ↓reduceIte, insertTab]
            simp only [tabFilterLt] at hge hrs_empty
            rw [hge, hrs_empty]
      · have hr_ne : (r.filter (· < m)).isEmpty = false := by
          simpa [List.isEmpty_iff] using hrempty
        have htab_cons : tabFilterLt m (r :: rs) = r.filter (· < m) :: tabFilterLt m rs := by
          simp only [tabFilterLt, List.map_cons, List.filter_cons, hr_ne, Bool.not_false, ↓reduceIte]
        rw [htab_cons]
        cases opt with
        | none =>
          dsimp only at hrow
          have hr'_ne : (r'.filter (· < m)).isEmpty = false := by
            rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
            intro hnil
            rw [hnil] at hrow
            cases hrf : r.filter (· < m) with
            | nil => exact hrempty hrf
            | cons a as =>
              rw [hrf] at hrow; simp only [insertRow] at hrow
              split_ifs at hrow <;> simp at hrow
          simp only [tabFilterLt, List.map_cons, List.filter_cons, hr'_ne, Bool.not_false,
            ↓reduceIte, insertTab, hrow]
        | some y =>
          dsimp only at hrow
          split_ifs at hrow with hym
          · have hr'_ne : (r'.filter (· < m)).isEmpty = false := by
              rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
              intro hnil
              rw [hnil] at hrow
              cases hrf : r.filter (· < m) with
              | nil => exact hrempty hrf
              | cons a as =>
                rw [hrf] at hrow; simp only [insertRow] at hrow
                split_ifs at hrow <;> simp at hrow
            have hih := ih hym hT.tail
            simp only [tabFilterLt, List.map_cons, List.filter_cons, hr'_ne, Bool.not_false,
              ↓reduceIte, insertTab, hrow]
            simp only [tabFilterLt] at hih
            rw [hih]
          · have hr'_ne : (r'.filter (· < m)).isEmpty = false := by
              rw [Bool.eq_false_iff, ne_eq, List.isEmpty_iff]
              intro hnil
              rw [hnil] at hrow
              cases hrf : r.filter (· < m) with
              | nil => exact hrempty hrf
              | cons a as =>
                rw [hrf] at hrow; simp only [insertRow] at hrow
                split_ifs at hrow <;> simp at hrow
            have hge := tabFilterLt_insertTab_ge (Nat.le_of_not_lt hym) rs hT.tail
            simp only [tabFilterLt, List.map_cons, List.filter_cons, hr'_ne, Bool.not_false,
              ↓reduceIte, insertTab, hrow]
            simp only [tabFilterLt] at hge
            rw [hge]

lemma tabFilterLt_P (m : ℕ) {w : List ℕ} (hw : w.Nodup) :
    tabFilterLt m (P w) = P (w.filter (· < m)) := by
  have hgen : ∀ (u : List ℕ) (T : List (List ℕ)), ValidTab T → u.Nodup → (∀ x ∈ u, x ∉ T.flatten) →
      tabFilterLt m (u.foldl (fun acc x => insertTab x acc) T) =
      (u.filter (· < m)).foldl (fun acc x => insertTab x acc) (tabFilterLt m T) := by
    intro u
    induction u with
    | nil => intro T _ _ _; rfl
    | cons x xs ih =>
      intro T hT hnd hdisj
      rcases List.nodup_cons.mp hnd with ⟨hx_xs, hxs⟩
      have hx_T : x ∉ T.flatten := hdisj x (List.mem_cons_self ..)
      have hT1 : ValidTab (insertTab x T) := insertTab_valid x T hT hx_T
      have hperm1 := insertTab_perm x T hT hx_T
      have hdisj1 : ∀ y ∈ xs, y ∉ (insertTab x T).flatten := by
        intro y hy hm
        rcases List.mem_cons.mp (hperm1.subset hm) with rfl | hyT
        · exact hx_xs hy
        · exact hdisj y (List.mem_cons_of_mem x hy) hyT
      simp only [List.foldl_cons, List.filter_cons]
      rw [ih (insertTab x T) hT1 hxs hdisj1]
      by_cases hxm : x < m
      · simp only [hxm, decide_true, ↓reduceIte, List.foldl_cons]
        rw [tabFilterLt_insertTab_lt hxm T hT]
      · simp only [hxm, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [tabFilterLt_insertTab_ge (Nat.le_of_not_lt hxm) T hT]
  exact hgen w [] ⟨by simp, by simp, by intro i hi; simp at hi, by simp⟩ hw (by simp)

lemma row_filter_succ {m : ℕ} {r : List ℕ} (hinc : r.Pairwise (· < ·)) :
    r.filter (· < m + 1) = r.filter (· < m) ∨
    r.filter (· < m + 1) = r.filter (· < m) ++ [m] := by
  induction r with
  | nil => left; rfl
  | cons a as ih =>
    have hpair := List.pairwise_cons.mp hinc
    by_cases ham : a < m
    · have ham1 : a < m + 1 := by omega
      simp only [List.filter_cons, ham, ham1, decide_true, ↓reduceIte]
      rcases ih hpair.2 with h1 | h2
      · left; rw [h1]
      · right; rw [h2]; rfl
    · by_cases haeq : a = m
      · subst haeq
        have hnil_m : as.filter (· < a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; simp only [decide_eq_true_eq, not_lt]; exact le_of_lt (hpair.1 z hz)
        have hnil_m1 : as.filter (· < a + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz; simp only [decide_eq_true_eq, not_lt]; exact hpair.1 z hz
        right
        simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
          Nat.lt_succ_self, decide_true, hnil_m, hnil_m1, List.nil_append]
      · have hnil_m : (a :: as).filter (· < m) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzas
          · simp; omega
          · have := hpair.1 z hzas; simp; omega
        have hnil_m1 : (a :: as).filter (· < m + 1) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzas
          · simp; omega
          · have := hpair.1 z hzas; simp; omega
        left; rw [hnil_m, hnil_m1]

lemma tabFilterLt_take_prefix (m : ℕ) (T : List (List ℕ)) (hT : ValidTab T) :
    tabFilterLt m T = (T.map (fun r => r.filter (· < m))).take (tabFilterLt m T).length := by
  induction T with
  | nil => simp [tabFilterLt]
  | cons r rs ih =>
    by_cases hrempty : r.filter (· < m) = []
    · have hrs := hT.filter_nil_tail hrempty
      have htot : tabFilterLt m (r :: rs) = [] := by
        simp only [tabFilterLt, List.map_cons, List.filter_cons, hrempty, List.isEmpty_nil,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact hrs
      rw [htot]; simp
    · have hr_ne : (r.filter (· < m)).isEmpty = false := by
        simpa [List.isEmpty_iff] using hrempty
      have hcons : tabFilterLt m (r :: rs) = r.filter (· < m) :: tabFilterLt m rs := by
        simp only [tabFilterLt, List.map_cons, List.filter_cons, hr_ne, Bool.not_false, ↓reduceIte]
      rw [hcons, List.length_cons, List.map_cons, List.take_succ_cons]
      exact congrArg (List.cons _) (ih hT.tail)

lemma tabFilterLt_getElem (m : ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (i : ℕ) (hi : i < (tabFilterLt m T).length) :
    ∃ hiT : i < T.length, (tabFilterLt m T)[i] = (T[i]'hiT).filter (· < m) := by
  have hpref := tabFilterLt_take_prefix m T hT
  have hle : (tabFilterLt m T).length ≤ T.length := by
    have := List.length_filter_le (fun r : List ℕ => !r.isEmpty) (T.map (fun r => r.filter (· < m)))
    simpa [tabFilterLt] using this
  refine ⟨Nat.lt_of_lt_of_le hi hle, ?_⟩
  have h1 : (tabFilterLt m T)[i] = ((T.map (fun r => r.filter (· < m))).take (tabFilterLt m T).length)[i]'(by rw [← hpref]; exact hi) := by
    congr 1
  rw [h1, List.getElem_take, List.getElem_map]

lemma tabFilterLt_ge_empty (m : ℕ) (T : List (List ℕ)) (hT : ValidTab T)
    (i : ℕ) (hiT : i < T.length) (hge : (tabFilterLt m T).length ≤ i) :
    (T[i]'hiT).filter (· < m) = [] := by
  induction T generalizing i with
  | nil => simp at hiT
  | cons r rs ih =>
    by_cases hrempty : r.filter (· < m) = []
    · cases i with
      | zero => exact hrempty
      | succ i =>
        have hrs := hT.filter_nil_tail hrempty
        exact ih hT.tail i (Nat.lt_of_succ_lt_succ hiT) (by rw [hrs]; exact Nat.zero_le _)
    · have hr_ne : (r.filter (· < m)).isEmpty = false := by
        simpa [List.isEmpty_iff] using hrempty
      have hcons : tabFilterLt m (r :: rs) = r.filter (· < m) :: tabFilterLt m rs := by
        simp only [tabFilterLt, List.map_cons, List.filter_cons, hr_ne, Bool.not_false, ↓reduceIte]
      rw [hcons, List.length_cons] at hge
      cases i with
      | zero => omega
      | succ i => exact ih hT.tail i (Nat.lt_of_succ_lt_succ hiT) (by omega)

lemma validTab_eq_of_filter_shapes {n : ℕ} {T₁ T₂ : List (List ℕ)}
    (h1 : ValidTab T₁) (h2 : ValidTab T₂)
    (hbound1 : ∀ x ∈ T₁.flatten, x < n) (hbound2 : ∀ x ∈ T₂.flatten, x < n)
    (hshapes : ∀ m, (tabFilterLt m T₁).map List.length = (tabFilterLt m T₂).map List.length) :
    T₁ = T₂ := by
  have hstep : ∀ m, tabFilterLt m T₁ = tabFilterLt m T₂ := by
    intro m
    induction m with
    | zero =>
      have hnil : ∀ T : List (List ℕ), tabFilterLt 0 T = [] := by
        intro T
        rw [tabFilterLt, List.filter_eq_nil_iff]
        intro s hs
        rcases List.mem_map.mp hs with ⟨r, _, rfl⟩
        simp
      rw [hnil, hnil]
    | succ m ih =>
      have hsh := hshapes (m + 1)
      have hlen : (tabFilterLt (m + 1) T₁).length = (tabFilterLt (m + 1) T₂).length := by
        simpa using congrArg List.length hsh
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have hrowlen : (tabFilterLt (m + 1) T₁)[i].length = (tabFilterLt (m + 1) T₂)[i].length := by
        have := congrArg (fun l => l[i]?) hsh
        simp [hi1, hi2] at this
        exact this
      rcases tabFilterLt_getElem (m + 1) T₁ h1 i hi1 with ⟨hiT1, hget1⟩
      rcases tabFilterLt_getElem (m + 1) T₂ h2 i hi2 with ⟨hiT2, hget2⟩
      rw [hget1, hget2] at hrowlen ⊢
      have hinc1 := h1.row_inc T₁[i] (List.getElem_mem hiT1)
      have hinc2 := h2.row_inc T₂[i] (List.getElem_mem hiT2)
      by_cases him : i < (tabFilterLt m T₁).length
      · have him2 : i < (tabFilterLt m T₂).length := by rw [← ih]; exact him
        rcases tabFilterLt_getElem m T₁ h1 i him with ⟨_, hgm1⟩
        rcases tabFilterLt_getElem m T₂ h2 i him2 with ⟨_, hgm2⟩
        have heqm : T₁[i].filter (· < m) = T₂[i].filter (· < m) := by
          rw [← hgm1, ← hgm2]; congr 1
        rcases row_filter_succ hinc1 with ha1 | ha1 <;> rcases row_filter_succ hinc2 with ha2 | ha2
        · rw [ha1, ha2, heqm]
        · rw [ha1, ha2, heqm] at hrowlen; simp at hrowlen
        · rw [ha1, ha2, heqm] at hrowlen; simp at hrowlen
        · rw [ha1, ha2, heqm]
      · have hge1 : (tabFilterLt m T₁).length ≤ i := by omega
        have hge2 : (tabFilterLt m T₂).length ≤ i := by rw [← ih]; omega
        have he1 := tabFilterLt_ge_empty m T₁ h1 i hiT1 hge1
        have he2 := tabFilterLt_ge_empty m T₂ h2 i hiT2 hge2
        have hne1 : T₁[i].filter (· < m + 1) ≠ [] := by
          have hmem : (tabFilterLt (m + 1) T₁)[i] ∈ tabFilterLt (m + 1) T₁ := List.getElem_mem hi1
          rw [hget1] at hmem
          have := (List.mem_filter.mp hmem).2
          simpa [List.isEmpty_iff] using this
        have hne2 : T₂[i].filter (· < m + 1) ≠ [] := by
          have hmem : (tabFilterLt (m + 1) T₂)[i] ∈ tabFilterLt (m + 1) T₂ := List.getElem_mem hi2
          rw [hget2] at hmem
          have := (List.mem_filter.mp hmem).2
          simpa [List.isEmpty_iff] using this
        rcases row_filter_succ hinc1 with ha1 | ha1
        · rw [he1] at ha1; exact absurd ha1 hne1
        · rcases row_filter_succ hinc2 with ha2 | ha2
          · rw [he2] at ha2; exact absurd ha2 hne2
          · rw [ha1, ha2, he1, he2]
  have hfull : ∀ T : List (List ℕ), ValidTab T → (∀ x ∈ T.flatten, x < n) → tabFilterLt n T = T := by
    intro T hT hbd
    unfold tabFilterLt
    have hmap : T.map (fun r => r.filter (· < n)) = T := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      rw [List.getElem_map, List.filter_eq_self]
      intro x hx
      simpa using hbd x (List.mem_flatten.mpr ⟨T[i], List.getElem_mem hi2, hx⟩)
    rw [hmap, List.filter_eq_self]
    intro r hr
    simpa [List.isEmpty_iff] using hT.nonempty r hr
  rw [← hfull T₁ h1 hbound1, ← hfull T₂ h2 hbound2]
  exact hstep n

/-! ### Part 5: Greene's Invariant (`HasIncColoring`) -/

def IsIncColoring (w : List ℕ) (k : ℕ) (S : Finset ℕ) (c : ℕ → Fin k) : Prop :=
  (∀ x ∈ S, x ∈ w) ∧
  ∀ x ∈ S, ∀ y ∈ S, c x = c y → x < y → w.idxOf x < w.idxOf y

def HasIncColoring (w : List ℕ) (k m : ℕ) : Prop :=
  ∃ (S : Finset ℕ) (c : ℕ → Fin k), S.card = m ∧ IsIncColoring w k S c

def sumFirstK (T : List (List ℕ)) (k : ℕ) : ℕ :=
  ((T.map List.length).take k).sum

lemma list_eq_of_take_sum_eq {L₁ L₂ : List ℕ}
    (hpos1 : ∀ x ∈ L₁, 0 < x) (hpos2 : ∀ x ∈ L₂, 0 < x)
    (hsum : ∀ k, (L₁.take k).sum = (L₂.take k).sum) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      have h1 := hsum 1
      simp at h1
      have hb := hpos2 b (List.mem_cons_self ..)
      omega
  | cons a as ih =>
    cases L₂ with
    | nil =>
      have h1 := hsum 1
      simp at h1
      have ha := hpos1 a (List.mem_cons_self ..)
      omega
    | cons b bs =>
      have hab : a = b := by
        have h1 := hsum 1
        simpa using h1
      subst hab
      congr 1
      refine ih (fun x hx => hpos1 x (List.mem_cons_of_mem a hx))
        (fun x hx => hpos2 x (List.mem_cons_of_mem a hx)) (fun k => ?_)
      have hk := hsum (k + 1)
      simp only [List.take_succ_cons, List.sum_cons] at hk
      omega

lemma idxOf_filter_lt_iff {w : List ℕ} (hnd : w.Nodup) (m : ℕ) {x y : ℕ}
    (hx : x ∈ w) (hy : y ∈ w) (hxm : x < m) (hym : y < m) :
    (w.filter (· < m)).idxOf x < (w.filter (· < m)).idxOf y ↔ w.idxOf x < w.idxOf y := by
  induction w with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_as, has⟩
    by_cases hax : a = x
    · subst hax
      by_cases hay : a = y
      · subst hay; simp
      · simp [List.filter_cons, hxm, List.idxOf_cons_self, List.idxOf_cons_ne _ hay]
    · by_cases hay : a = y
      · subst hay
        simp [List.filter_cons, hym, List.idxOf_cons_self, List.idxOf_cons_ne _ hax]
      · have hxas : x ∈ as := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        have hyas : y ∈ as := (List.mem_cons.mp hy).resolve_left (Ne.symm hay)
        simp only [List.filter_cons, List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
        by_cases ham : a < m
        · simp [ham, List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay, ih has hxas hyas]
        · simp [ham, ih has hxas hyas]

lemma weakLE_hasIncColoring {n : ℕ} {π τ : Equiv.Perm (Fin n)} (h : WeakLE π τ)
    (M k s : ℕ) (hc : HasIncColoring ((toWord τ).filter (· < M)) k s) :
    HasIncColoring ((toWord π).filter (· < M)) k s := by
  rcases hc with ⟨S, c, hcard, hmem, hinc⟩
  refine ⟨S, c, hcard, ?_, ?_⟩
  · intro x hx
    have hxt := hmem x hx
    rw [List.mem_filter] at hxt ⊢
    exact ⟨(mem_toWord π x).mpr ((mem_toWord τ x).mp hxt.1), hxt.2⟩
  · intro x hx y hy hceq hxy
    have hxt := List.mem_filter.mp (hmem x hx)
    have hyt := List.mem_filter.mp (hmem y hy)
    have hxlt : x < n := (mem_toWord τ x).mp hxt.1
    have hylt : y < n := (mem_toWord τ y).mp hyt.1
    have hxm : x < M := by simpa using hxt.2
    have hym : y < M := by simpa using hyt.2
    have hidx_τ : (toWord τ).idxOf x < (toWord τ).idxOf y :=
      (idxOf_filter_lt_iff (toWord_nodup τ) M hxt.1 hyt.1 hxm hym).mp (hinc x hx y hy hceq hxy)
    have hπ_lt : (toWord π).idxOf x < (toWord π).idxOf y := by
      let fx : Fin n := ⟨x, hxlt⟩
      let fy : Fin n := ⟨y, hylt⟩
      have hτ_inv : (τ⁻¹ fx).val < (τ⁻¹ fy).val := by
        rw [← idxOf_toWord τ fx, ← idxOf_toWord τ fy]
        exact hidx_τ
      have hπ_inv : (π⁻¹ fx).val < (π⁻¹ fy).val := by
        by_contra hge
        push_neg at hge
        have hne : π⁻¹ fx ≠ π⁻¹ fy := fun heq => by
          have : x = y := congrArg Fin.val (π⁻¹.injective heq)
          omega
        have hlt_inv : π⁻¹ fy < π⁻¹ fx := lt_of_le_of_ne hge (Ne.symm hne)
        have hmem_inv : (fx, fy) ∈ InvSet π := ⟨hxy, hlt_inv⟩
        have hmem_τ : (fx, fy) ∈ InvSet τ := h hmem_inv
        have : (τ⁻¹ fy).val < (τ⁻¹ fx).val := hmem_τ.2
        omega
      rw [show x = fx.val from rfl, show y = fy.val from rfl, idxOf_toWord, idxOf_toWord]
      exact hπ_inv
    exact (idxOf_filter_lt_iff (toWord_nodup π) M ((mem_toWord π x).mpr hxlt)
      ((mem_toWord π y).mpr hylt) hxm hym).mpr hπ_lt

/-! #### Part 5a: Invariance of `HasIncColoring` under `WordKnuthStep` -/

lemma idxOf_triple_split {u v : List ℕ} {a b c : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) :
    (∀ x ∈ u, (u ++ [a, b, c] ++ v).idxOf x = u.idxOf x ∧ u.idxOf x < u.length) ∧
    (u ++ [a, b, c] ++ v).idxOf a = u.length ∧
    (u ++ [a, b, c] ++ v).idxOf b = u.length + 1 ∧
    (u ++ [a, b, c] ++ v).idxOf c = u.length + 2 ∧
    (∀ x ∈ v, (u ++ [a, b, c] ++ v).idxOf x = u.length + 3 + v.idxOf x) := by
  have h1 := List.nodup_append.mp hnd
  have h2 := List.nodup_append.mp h1.1
  have habc := h2.2.1
  have hab : a ≠ b := by simp at habc; exact habc.1.1
  have hac : a ≠ c := by simp at habc; exact habc.1.2
  have hbc : b ≠ c := by simp at habc; exact habc.2
  have hau : a ∉ u := fun hm => h2.2.2 a hm a (by simp) rfl
  have hbu : b ∉ u := fun hm => h2.2.2 b hm b (by simp) rfl
  have hcu : c ∉ u := fun hm => h2.2.2 c hm c (by simp) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [List.append_assoc, List.idxOf_append_of_mem hx]
    exact ⟨rfl, List.idxOf_lt_length_of_mem hx⟩
  · rw [List.append_assoc, List.idxOf_append_of_notMem hau]
    simp only [List.cons_append, List.nil_append, List.idxOf_cons_self, Nat.add_zero]
  · rw [List.append_assoc, List.idxOf_append_of_notMem hbu]
    simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hab, List.idxOf_cons_self]
  · rw [List.append_assoc, List.idxOf_append_of_notMem hcu]
    simp only [List.cons_append, List.nil_append, List.idxOf_cons_ne _ hac, List.idxOf_cons_ne _ hbc,
      List.idxOf_cons_self]
  · intro x hx
    have hnot : x ∉ u ++ [a, b, c] := fun hm => h1.2.2 x hm x hx rfl
    rw [List.idxOf_append_of_notMem hnot]
    simp

lemma idxOf_swap_bc_eq {u v : List ℕ} {a b c : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) {x : ℕ} (hx : x ∈ u ++ [a, b, c] ++ v)
    (hxb : x ≠ b) (hxc : x ≠ c) :
    (u ++ [a, c, b] ++ v).idxOf x = (u ++ [a, b, c] ++ v).idxOf x := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [a, c, b] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.cons a (List.Perm.swap c b [])))
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split (hperm.nodup_iff.mp hnd)
  have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
    simpa [List.mem_append, List.mem_cons] using hx
  rcases hmem with hxu | rfl | rfl | rfl | hxv
  · rw [(hi1.1 x hxu).1, (hi2.1 x hxu).1]
  · rw [hi1.2.1, hi2.2.1]
  · exact absurd rfl hxb
  · exact absurd rfl hxc
  · rw [hi1.2.2.2.2 x hxv, hi2.2.2.2.2 x hxv]

lemma idxOf_swap_bc_lt {u v : List ℕ} {a b c : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) {x y : ℕ}
    (hx : x ∈ u ++ [a, b, c] ++ v) (hy : y ∈ u ++ [a, b, c] ++ v)
    (hnb : ¬(x = b ∧ y = c)) (hnc : ¬(x = c ∧ y = b)) :
    (u ++ [a, c, b] ++ v).idxOf x < (u ++ [a, c, b] ++ v).idxOf y ↔
    (u ++ [a, b, c] ++ v).idxOf x < (u ++ [a, b, c] ++ v).idxOf y := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [a, c, b] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.cons a (List.Perm.swap c b [])))
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split (hperm.nodup_iff.mp hnd)
  by_cases hxb : x = b
  · subst x
    have hyc : y ≠ c := fun h => hnb ⟨rfl, h⟩
    by_cases hyb : y = b
    · subst y; simp
    · rw [idxOf_swap_bc_eq hnd hy hyb hyc, hi1.2.2.1, hi2.2.2.2.1]
      have hmem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hy
      rcases hmem with hyu | hya | hyb' | hyc' | hyv
      · rw [(hi1.1 y hyu).1]; have := (hi1.1 y hyu).2; omega
      · subst y; rw [hi1.2.1]; omega
      · exact absurd hyb' hyb
      · exact absurd hyc' hyc
      · rw [hi1.2.2.2.2 y hyv]; omega
  · by_cases hxc : x = c
    · subst x
      have hyb : y ≠ b := fun h => hnc ⟨rfl, h⟩
      by_cases hyc : y = c
      · subst y; simp
      · rw [idxOf_swap_bc_eq hnd hy hyb hyc, hi1.2.2.2.1, hi2.2.2.1]
        have hmem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
          simpa [List.mem_append, List.mem_cons] using hy
        rcases hmem with hyu | hya | hyb' | hyc' | hyv
        · rw [(hi1.1 y hyu).1]; have := (hi1.1 y hyu).2; omega
        · subst y; rw [hi1.2.1]; omega
        · exact absurd hyb' hyb
        · exact absurd hyc' hyc
        · rw [hi1.2.2.2.2 y hyv]; omega
    · rw [idxOf_swap_bc_eq hnd hx hxb hxc]
      by_cases hyb : y = b
      · subst y
        rw [hi1.2.2.1, hi2.2.2.2.1]
        have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
          simpa [List.mem_append, List.mem_cons] using hx
        rcases hmem with hxu | hxa | hxb' | hxc' | hxv
        · rw [(hi1.1 x hxu).1]; have := (hi1.1 x hxu).2; omega
        · subst x; rw [hi1.2.1]; omega
        · exact absurd hxb' hxb
        · exact absurd hxc' hxc
        · rw [hi1.2.2.2.2 x hxv]; omega
      · by_cases hyc : y = c
        · subst y
          rw [hi1.2.2.2.1, hi2.2.2.1]
          have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
            simpa [List.mem_append, List.mem_cons] using hx
          rcases hmem with hxu | hxa | hxb' | hxc' | hxv
          · rw [(hi1.1 x hxu).1]; have := (hi1.1 x hxu).2; omega
          · subst x; rw [hi1.2.1]; omega
          · exact absurd hxb' hxb
          · exact absurd hxc' hxc
          · rw [hi1.2.2.2.2 x hxv]; omega
        · rw [idxOf_swap_bc_eq hnd hy hyb hyc]

lemma idxOf_swap_ab_eq {u v : List ℕ} {a b c : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) {x : ℕ} (hx : x ∈ u ++ [a, b, c] ++ v)
    (hxa : x ≠ a) (hxb : x ≠ b) :
    (u ++ [b, a, c] ++ v).idxOf x = (u ++ [a, b, c] ++ v).idxOf x := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [b, a, c] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.swap b a [c]))
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split (hperm.nodup_iff.mp hnd)
  have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
    simpa [List.mem_append, List.mem_cons] using hx
  rcases hmem with hxu | rfl | rfl | rfl | hxv
  · rw [(hi1.1 x hxu).1, (hi2.1 x hxu).1]
  · exact absurd rfl hxa
  · exact absurd rfl hxb
  · rw [hi1.2.2.2.1, hi2.2.2.2.1]
  · rw [hi1.2.2.2.2 x hxv, hi2.2.2.2.2 x hxv]

lemma idxOf_swap_ab_lt {u v : List ℕ} {a b c : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) {x y : ℕ}
    (hx : x ∈ u ++ [a, b, c] ++ v) (hy : y ∈ u ++ [a, b, c] ++ v)
    (hna : ¬(x = a ∧ y = b)) (hnb : ¬(x = b ∧ y = a)) :
    (u ++ [b, a, c] ++ v).idxOf x < (u ++ [b, a, c] ++ v).idxOf y ↔
    (u ++ [a, b, c] ++ v).idxOf x < (u ++ [a, b, c] ++ v).idxOf y := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [b, a, c] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.swap b a [c]))
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split (hperm.nodup_iff.mp hnd)
  by_cases hxa : x = a
  · subst x
    have hyb : y ≠ b := fun h => hna ⟨rfl, h⟩
    by_cases hya : y = a
    · subst y; simp
    · rw [idxOf_swap_ab_eq hnd hy hya hyb, hi1.2.1, hi2.2.2.1]
      have hmem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hy
      rcases hmem with hyu | hya' | hyb' | hyc | hyv
      · rw [(hi1.1 y hyu).1]; have := (hi1.1 y hyu).2; omega
      · exact absurd hya' hya
      · exact absurd hyb' hyb
      · subst y; rw [hi1.2.2.2.1]; omega
      · rw [hi1.2.2.2.2 y hyv]; omega
  · by_cases hxb : x = b
    · subst x
      have hya : y ≠ a := fun h => hnb ⟨rfl, h⟩
      by_cases hyb : y = b
      · subst y; simp
      · rw [idxOf_swap_ab_eq hnd hy hya hyb, hi1.2.2.1, hi2.2.1]
        have hmem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
          simpa [List.mem_append, List.mem_cons] using hy
        rcases hmem with hyu | hya' | hyb' | hyc | hyv
        · rw [(hi1.1 y hyu).1]; have := (hi1.1 y hyu).2; omega
        · exact absurd hya' hya
        · exact absurd hyb' hyb
        · subst y; rw [hi1.2.2.2.1]; omega
        · rw [hi1.2.2.2.2 y hyv]; omega
    · rw [idxOf_swap_ab_eq hnd hx hxa hxb]
      by_cases hya : y = a
      · subst y
        rw [hi1.2.1, hi2.2.2.1]
        have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
          simpa [List.mem_append, List.mem_cons] using hx
        rcases hmem with hxu | hxa' | hxb' | hxc | hxv
        · rw [(hi1.1 x hxu).1]; have := (hi1.1 x hxu).2; omega
        · exact absurd hxa' hxa
        · exact absurd hxb' hxb
        · subst x; rw [hi1.2.2.2.1]; omega
        · rw [hi1.2.2.2.2 x hxv]; omega
      · by_cases hyb : y = b
        · subst y
          rw [hi1.2.2.1, hi2.2.1]
          have hmem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
            simpa [List.mem_append, List.mem_cons] using hx
          rcases hmem with hxu | hxa' | hxb' | hxc | hxv
          · rw [(hi1.1 x hxu).1]; have := (hi1.1 x hxu).2; omega
          · exact absurd hxa' hxa
          · exact absurd hxb' hxb
          · subst x; rw [hi1.2.2.2.1]; omega
          · rw [hi1.2.2.2.2 x hxv]; omega
        · rw [idxOf_swap_ab_eq hnd hy hya hyb]

lemma knuth_left_hasIncColoring {u v : List ℕ} {a b c : ℕ} {k m : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) (hba : b < a) (hac : a < c)
    (hc : HasIncColoring (u ++ [a, b, c] ++ v) k m) :
    HasIncColoring (u ++ [a, c, b] ++ v) k m := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [a, c, b] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.cons a (List.Perm.swap c b [])))
  have hnd2 : (u ++ [a, c, b] ++ v).Nodup := hperm.nodup_iff.mp hnd
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split hnd2
  have hparts := List.nodup_append.mp hnd
  have hparts2 := List.nodup_append.mp hparts.1
  rcases hc with ⟨S, col, hcard, hmem, hinc⟩
  by_cases hbc_same : b ∈ S ∧ c ∈ S ∧ col b = col c
  · rcases hbc_same with ⟨hbS, hcS, hcolbc⟩
    set r := col b
    by_cases haS : a ∈ S
    · set t := col a
      have htr : t ≠ r := by
        intro heq
        have hlt := hinc b hbS a haS heq.symm hba
        rw [hi1.2.1, hi1.2.2.1] at hlt; omega
      let col' : ℕ → Fin k := fun x =>
        if x ∈ u then (if col x = r then t else if col x = t then r else col x)
        else if x = a ∨ x = c then r
        else if x = b then t
        else col x
      refine ⟨S, col', hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
      have hdisj_u : ∀ z ∈ u, z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ∉ v := fun z hz =>
        ⟨fun h => hparts2.2.2 z hz a (by simp) h,
         fun h => hparts2.2.2 z hz b (by simp) h,
         fun h => hparts2.2.2 z hz c (by simp) h,
         fun h => hparts.2.2 z (List.mem_append_left _ hz) z h rfl⟩
      have hdisj_v : ∀ z ∈ v, z ∉ u ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := fun z hz =>
        ⟨fun h => hparts.2.2 z (List.mem_append_left _ h) z hz rfl,
         fun h => hparts.2.2 a (by simp) z hz h.symm,
         fun h => hparts.2.2 b (by simp) z hz h.symm,
         fun h => hparts.2.2 c (by simp) z hz h.symm⟩
      have hau : a ∉ u := fun h => (hdisj_u a h).1 rfl
      have hbu : b ∉ u := fun h => (hdisj_u b h).2.1 rfl
      have hcu : c ∉ u := fun h => (hdisj_u c h).2.2.1 rfl
      have hcol'a : col' a = r := by simp [col', hau]
      have hcol'c : col' c = r := by simp [col', hcu]
      have hcol'b : col' b = t := by simp [col', hbu, ne_of_lt hba, ne_of_lt (lt_trans hba hac)]
      have hcol'v : ∀ z ∈ v, col' z = col z := fun z hz => by
        rcases hdisj_v z hz with ⟨h1, h2, h3, h4⟩; simp [col', h1, h2, h3, h4]
      have hcol'u_r : ∀ z ∈ u, col' z = r → col z = t := fun z hz hzr => by
        simp only [col', hz, ↓reduceIte] at hzr
        split_ifs at hzr with h1 h2
        · exact absurd hzr htr
        · exact h2
        · exact absurd hzr h1
      have hcol'u_t : ∀ z ∈ u, col' z = t → col z = r := fun z hz hzt => by
        simp only [col', hz, ↓reduceIte] at hzt
        split_ifs at hzt with h1 h2
        · exact h1
        · exact absurd hzt htr.symm
        · exact absurd hzt h2
      have hcol'u_other : ∀ z ∈ u, col' z ≠ r → col' z ≠ t → col' z = col z := fun z hz h1 h2 => by
        simp only [col', hz, ↓reduceIte] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢
        · exact absurd rfl h2
        · exact absurd rfl h1
        · rfl
      intro x hx y hy hceq hxy
      have hx_mem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hmem x hx
      have hy_mem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hmem y hy
      rcases hx_mem with hxu | hxa | hxb | hxc | hxv
      · rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · have hcol_eq : col x = col y := by
            by_cases h1 : col' x = r
            · rw [hcol'u_r x hxu h1, hcol'u_r y hyu (hceq.symm.trans h1)]
            · by_cases h2 : col' x = t
              · rw [hcol'u_t x hxu h2, hcol'u_t y hyu (hceq.symm.trans h2)]
              · rw [← hcol'u_other x hxu h1 h2, hceq,
                  hcol'u_other y hyu (by rw [← hceq]; exact h1) (by rw [← hceq]; exact h2)]
          have hlt := hinc x hx y hy hcol_eq hxy
          rw [(hi1.1 x hxu).1, (hi1.1 y hyu).1] at hlt
          rw [(hi2.1 x hxu).1, (hi2.1 y hyu).1]; exact hlt
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.1]; exact (hi2.1 x hxu).2
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.2.2.1]; have := (hi2.1 x hxu).2; omega
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.2.1]; have := (hi2.1 x hxu).2; omega
        · rw [(hi2.1 x hxu).1, hi2.2.2.2.2 y hyv]; have := (hi2.1 x hxu).2; omega
      · subst x; rw [hcol'a] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · have hlt := hinc a haS y hy (hcol'u_r y hyu hceq.symm).symm hxy
          rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; omega
        · subst y; omega
        · subst y; rw [hi2.2.1, hi2.2.2.1]; omega
        · rw [hi2.2.1, hi2.2.2.2.2 y hyv]; omega
      · subst x; rw [hcol'b] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · have hlt := hinc b hbS y hy (hcol'u_t y hyu hceq.symm).symm hxy
          rw [hi1.2.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; rw [hcol'a] at hceq; exact absurd hceq htr
        · subst y; omega
        · subst y; rw [hcol'c] at hceq; exact absurd hceq htr
        · rw [hi2.2.2.2.1, hi2.2.2.2.2 y hyv]; omega
      · subst x; rw [hcol'c] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · have hlt := hinc a haS y hy (hcol'u_r y hyu hceq.symm).symm (lt_trans hac hxy)
          rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; omega
        · subst y; omega
        · subst y; omega
        · rw [hi2.2.2.1, hi2.2.2.2.2 y hyv]; omega
      · rw [hcol'v x hxv] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · by_cases hxr : col x = r
          · have hcx : c < x := by
              by_contra hge; push_neg at hge
              have := hinc x hx c hcS (hxr.trans hcolbc) (lt_of_le_of_ne hge (hdisj_v x hxv).2.2.2)
              rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at this; omega
            have hlt2 := hinc a haS y hy (hcol'u_r y hyu (hceq.symm.trans hxr)).symm (lt_trans hac (lt_trans hcx hxy))
            rw [hi1.2.1, (hi1.1 y hyu).1] at hlt2; have := (hi1.1 y hyu).2; omega
          · by_cases hxt : col x = t
            · have hax : a < x := by
                by_contra hge; push_neg at hge
                have := hinc x hx a haS hxt (lt_of_le_of_ne hge (hdisj_v x hxv).2.1)
                rw [hi1.2.2.2.2 x hxv, hi1.2.1] at this; omega
              have hlt2 := hinc b hbS y hy (hcol'u_t y hyu (hceq.symm.trans hxt)).symm (lt_trans hba (lt_trans hax hxy))
              rw [hi1.2.2.1, (hi1.1 y hyu).1] at hlt2; have := (hi1.1 y hyu).2; omega
            · have hyeq : col y = col x := by
                rw [← hcol'u_other y hyu (by rw [← hceq]; exact hxr) (by rw [← hceq]; exact hxt), ← hceq]
              have hlt := hinc x hx y hy hyeq.symm hxy
              rw [hi1.2.2.2.2 x hxv, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; rw [hcol'a] at hceq
          have hlt := hinc x hx c hcS (hceq.trans hcolbc) (lt_trans hxy hac)
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at hlt; omega
        · subst y; rw [hcol'b] at hceq
          have hlt := hinc x hx a haS hceq (lt_trans hxy hba)
          rw [hi1.2.2.2.2 x hxv, hi1.2.1] at hlt; omega
        · subst y; rw [hcol'c] at hceq
          have hlt := hinc x hx c hcS (hceq.trans hcolbc) hxy
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at hlt; omega
        · rw [hcol'v y hyv] at hceq
          have hlt := hinc x hx y hy hceq hxy
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.2 y hyv] at hlt
          rw [hi2.2.2.2.2 x hxv, hi2.2.2.2.2 y hyv]; omega
    · -- Subcase 1: a ∉ S
      let S' := insert a (S.erase b)
      let col' := Function.update col a r
      have ha_not_erase : a ∉ S.erase b := fun hm => haS (Finset.mem_of_mem_erase hm)
      have hcard' : S'.card = m := by
        rw [Finset.card_insert_of_notMem ha_not_erase, Finset.card_erase_of_mem hbS]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
        omega
      refine ⟨S', col', hcard', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · exact hperm.subset (hmem x (Finset.mem_of_mem_erase hx'))
      · intro x hx y hy hceq hxy
        have hxa_ne : ∀ z ∈ S.erase b, z ≠ a := fun z hz heq => ha_not_erase (heq ▸ hz)
        have hxb_ne : ∀ z ∈ S.erase b, z ≠ b := fun z hz => (Finset.mem_erase.mp hz).1
        rcases Finset.mem_insert.mp hx with hxa_eq | hx'
        · subst x
          rcases Finset.mem_insert.mp hy with hya_eq | hy'
          · subst y; omega
          · have hya := hxa_ne y hy'; have hyb := hxb_ne y hy'
            have hyS := Finset.mem_of_mem_erase hy'
            simp only [col', Function.update_self, Function.update_of_ne hya] at hceq
            have hlt := hinc b hbS y hyS hceq (lt_trans hba hxy)
            rw [idxOf_swap_bc_lt hnd (by simp) (hmem y hyS)
              (fun h => ne_of_gt hba h.1) (fun h => hyb h.2)]
            have hy_mem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
              simpa [List.mem_append, List.mem_cons] using hmem y hyS
            rcases hy_mem with hyu | hya' | hyb' | hyc' | hyv
            · rw [hi1.2.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
            · exact absurd hya' hya
            · exact absurd hyb' hyb
            · subst y; rw [hi1.2.1, hi1.2.2.2.1]; omega
            · rw [hi1.2.1, hi1.2.2.2.2 y hyv]; omega
        · rcases Finset.mem_insert.mp hy with hya_eq | hy'
          · subst y
            have hxa := hxa_ne x hx'; have hxb := hxb_ne x hx'
            have hxS := Finset.mem_of_mem_erase hx'
            simp only [col', Function.update_self, Function.update_of_ne hxa] at hceq
            have hlt := hinc x hxS c hcS (hceq.trans hcolbc) (lt_trans hxy hac)
            rw [idxOf_swap_bc_lt hnd (hmem x hxS) (by simp)
              (fun h => hxb h.1) (fun h => ne_of_gt hba h.2)]
            have hx_mem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
              simpa [List.mem_append, List.mem_cons] using hmem x hxS
            rcases hx_mem with hxu | hxa' | hxb' | hxc' | hxv
            · rw [(hi1.1 x hxu).1, hi1.2.1]; exact (hi1.1 x hxu).2
            · exact absurd hxa' hxa
            · exact absurd hxb' hxb
            · subst x; omega
            · rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at hlt; omega
          · have hxa := hxa_ne x hx'; have hya := hxa_ne y hy'
            have hxb := hxb_ne x hx'; have hyb := hxb_ne y hy'
            have hxS := Finset.mem_of_mem_erase hx'; have hyS := Finset.mem_of_mem_erase hy'
            simp only [col', Function.update_of_ne hxa, Function.update_of_ne hya] at hceq
            rw [idxOf_swap_bc_lt hnd (hmem x hxS) (hmem y hyS)
              (fun h => hxb h.1) (fun h => hyb h.2)]
            exact hinc x hxS y hyS hceq hxy
  · refine ⟨S, col, hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
    intro x hx y hy hceq hxy
    rw [idxOf_swap_bc_lt hnd (hmem x hx) (hmem y hy)
      (fun ⟨h1, h2⟩ => hbc_same ⟨h1 ▸ hx, h2 ▸ hy, h1 ▸ h2 ▸ hceq⟩)
      (fun ⟨h1, h2⟩ => by omega)]
    exact hinc x hx y hy hceq hxy

lemma knuth_right_hasIncColoring {u v : List ℕ} {a b c : ℕ} {k m : ℕ}
    (hnd : (u ++ [a, b, c] ++ v).Nodup) (hac : a < c) (hcb : c < b)
    (hc : HasIncColoring (u ++ [a, b, c] ++ v) k m) :
    HasIncColoring (u ++ [b, a, c] ++ v) k m := by
  have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [b, a, c] ++ v) := by
    simp only [List.append_assoc]
    exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.swap b a [c]))
  have hnd2 : (u ++ [b, a, c] ++ v).Nodup := hperm.nodup_iff.mp hnd
  have hi1 := idxOf_triple_split hnd
  have hi2 := idxOf_triple_split hnd2
  have hparts := List.nodup_append.mp hnd
  have hparts2 := List.nodup_append.mp hparts.1
  rcases hc with ⟨S, col, hcard, hmem, hinc⟩
  by_cases hab_same : a ∈ S ∧ b ∈ S ∧ col a = col b
  · rcases hab_same with ⟨haS, hbS, hcolab⟩
    set r := col a
    by_cases hcS : c ∈ S
    · set t := col c
      have htr : t ≠ r := by
        intro heq
        have hlt := hinc c hcS b hbS (heq.trans hcolab) hcb
        rw [hi1.2.2.2.1, hi1.2.2.1] at hlt; omega
      let col' : ℕ → Fin k := fun x =>
        if x ∈ v then (if col x = r then t else if col x = t then r else col x)
        else if x = a ∨ x = c then r
        else if x = b then t
        else col x
      refine ⟨S, col', hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
      have hdisj_u : ∀ z ∈ u, z ∉ v ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := fun z hz =>
        ⟨fun h => hparts.2.2 z (List.mem_append_left _ hz) z h rfl,
         fun h => hparts2.2.2 z hz a (by simp) h,
         fun h => hparts2.2.2 z hz b (by simp) h,
         fun h => hparts2.2.2 z hz c (by simp) h⟩
      have hdisj_v : ∀ z ∈ v, z ∉ u ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c := fun z hz =>
        ⟨fun h => hparts.2.2 z (List.mem_append_left _ h) z hz rfl,
         fun h => hparts.2.2 a (by simp) z hz h.symm,
         fun h => hparts.2.2 b (by simp) z hz h.symm,
         fun h => hparts.2.2 c (by simp) z hz h.symm⟩
      have hav : a ∉ v := fun h => (hdisj_v a h).2.1 rfl
      have hbv : b ∉ v := fun h => (hdisj_v b h).2.2.1 rfl
      have hcv : c ∉ v := fun h => (hdisj_v c h).2.2.2 rfl
      have hcol'a : col' a = r := by simp [col', hav]
      have hcol'c : col' c = r := by simp [col', hcv]
      have hcol'b : col' b = t := by simp [col', hbv, ne_of_gt (lt_trans hac hcb), ne_of_gt hcb]
      have hcol'u : ∀ z ∈ u, col' z = col z := fun z hz => by
        rcases hdisj_u z hz with ⟨h1, h2, h3, h4⟩; simp [col', h1, h2, h3, h4]
      have hcol'v_r : ∀ z ∈ v, col' z = r → col z = t := fun z hz hzr => by
        simp only [col', hz, ↓reduceIte] at hzr
        split_ifs at hzr with h1 h2
        · exact absurd hzr htr
        · exact h2
        · exact absurd hzr h1
      have hcol'v_t : ∀ z ∈ v, col' z = t → col z = r := fun z hz hzt => by
        simp only [col', hz, ↓reduceIte] at hzt
        split_ifs at hzt with h1 h2
        · exact h1
        · exact absurd hzt htr.symm
        · exact absurd hzt h2
      have hcol'v_other : ∀ z ∈ v, col' z ≠ r → col' z ≠ t → col' z = col z := fun z hz h1 h2 => by
        simp only [col', hz, ↓reduceIte] at h1 h2 ⊢
        split_ifs at h1 h2 ⊢
        · exact absurd rfl h2
        · exact absurd rfl h1
        · rfl
      intro x hx y hy hceq hxy
      have hx_mem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hmem x hx
      have hy_mem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
        simpa [List.mem_append, List.mem_cons] using hmem y hy
      rcases hx_mem with hxu | hxa | hxb | hxc | hxv
      · rw [hcol'u x hxu] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · rw [hcol'u y hyu] at hceq
          have hlt := hinc x hx y hy hceq hxy
          rw [(hi1.1 x hxu).1, (hi1.1 y hyu).1] at hlt
          rw [(hi2.1 x hxu).1, (hi2.1 y hyu).1]; exact hlt
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.2.1]; have := (hi2.1 x hxu).2; omega
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.1]; exact (hi2.1 x hxu).2
        · subst y; rw [(hi2.1 x hxu).1, hi2.2.2.2.1]; have := (hi2.1 x hxu).2; omega
        · rw [(hi2.1 x hxu).1, hi2.2.2.2.2 y hyv]; have := (hi2.1 x hxu).2; omega
      · subst x; rw [hcol'a] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · rw [hcol'u y hyu] at hceq
          have hlt := hinc a haS y hy hceq hxy
          rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; omega
        · subst y; rw [hcol'b] at hceq; exact absurd hceq htr.symm
        · subst y; rw [hi2.2.2.1, hi2.2.2.2.1]; omega
        · rw [hi2.2.2.1, hi2.2.2.2.2 y hyv]; omega
      · subst x; rw [hcol'b] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · rw [hcol'u y hyu] at hceq
          have hlt := hinc c hcS y hy hceq (lt_trans hcb hxy)
          rw [hi1.2.2.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; omega
        · subst y; omega
        · subst y; omega
        · rw [hi2.2.1, hi2.2.2.2.2 y hyv]; omega
      · subst x; rw [hcol'c] at hceq
        rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · rw [hcol'u y hyu] at hceq
          have hlt := hinc a haS y hy hceq (lt_trans hac hxy)
          rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; omega
        · subst y; rw [hcol'b] at hceq; exact absurd hceq htr.symm
        · subst y; omega
        · rw [hi2.2.2.2.1, hi2.2.2.2.2 y hyv]; omega
      · rcases hy_mem with hyu | hya | hyb | hyc | hyv
        · rw [hcol'u y hyu] at hceq
          by_cases hxr : col' x = r
          · have hcx : c < x := by
              by_contra hge; push_neg at hge
              have := hinc x hx c hcS (hcol'v_r x hxv hxr) (lt_of_le_of_ne hge (hdisj_v x hxv).2.2.2)
              rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at this; omega
            have hlt := hinc a haS y hy (hceq.symm.trans hxr).symm (lt_trans hac (lt_trans hcx hxy))
            rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
          · by_cases hxt : col' x = t
            · have hbx : b < x := by
                by_contra hge; push_neg at hge
                have := hinc x hx b hbS ((hcol'v_t x hxv hxt).trans hcolab) (lt_of_le_of_ne hge (hdisj_v x hxv).2.2.1)
                rw [hi1.2.2.2.2 x hxv, hi1.2.2.1] at this; omega
              have hlt := hinc c hcS y hy (hceq.symm.trans hxt).symm (lt_trans hcb (lt_trans hbx hxy))
              rw [hi1.2.2.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
            · have hxeq : col x = col y := by rw [← hcol'v_other x hxv hxr hxt, hceq]
              have hlt := hinc x hx y hy hxeq hxy
              rw [hi1.2.2.2.2 x hxv, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
        · subst y; rw [hcol'a] at hceq
          have hlt := hinc x hx c hcS (hcol'v_r x hxv hceq) (lt_trans hxy hac)
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at hlt; omega
        · subst y; rw [hcol'b] at hceq
          have hlt := hinc x hx b hbS ((hcol'v_t x hxv hceq).trans hcolab) hxy
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.1] at hlt; omega
        · subst y; rw [hcol'c] at hceq
          have hlt := hinc x hx c hcS (hcol'v_r x hxv hceq) hxy
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.1] at hlt; omega
        · have hcol_eq : col x = col y := by
            by_cases h1 : col' x = r
            · rw [hcol'v_r x hxv h1, hcol'v_r y hyv (hceq.symm.trans h1)]
            · by_cases h2 : col' x = t
              · rw [hcol'v_t x hxv h2, hcol'v_t y hyv (hceq.symm.trans h2)]
              · rw [← hcol'v_other x hxv h1 h2, hceq,
                  hcol'v_other y hyv (by rw [← hceq]; exact h1) (by rw [← hceq]; exact h2)]
          have hlt := hinc x hx y hy hcol_eq hxy
          rw [hi1.2.2.2.2 x hxv, hi1.2.2.2.2 y hyv] at hlt
          rw [hi2.2.2.2.2 x hxv, hi2.2.2.2.2 y hyv]; omega
    · -- Subcase 1: c ∉ S
      let S' := insert c (S.erase b)
      let col' := Function.update col c r
      have hc_not_erase : c ∉ S.erase b := fun hm => hcS (Finset.mem_of_mem_erase hm)
      have hcard' : S'.card = m := by
        rw [Finset.card_insert_of_notMem hc_not_erase, Finset.card_erase_of_mem hbS]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
        omega
      refine ⟨S', col', hcard', ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simp
        · exact hperm.subset (hmem x (Finset.mem_of_mem_erase hx'))
      · intro x hx y hy hceq hxy
        have hxc_ne : ∀ z ∈ S.erase b, z ≠ c := fun z hz heq => hc_not_erase (heq ▸ hz)
        have hxb_ne : ∀ z ∈ S.erase b, z ≠ b := fun z hz => (Finset.mem_erase.mp hz).1
        rcases Finset.mem_insert.mp hx with hxc_eq | hx'
        · subst x
          rcases Finset.mem_insert.mp hy with hyc_eq | hy'
          · subst y; omega
          · have hyc := hxc_ne y hy'; have hyb := hxb_ne y hy'
            have hyS := Finset.mem_of_mem_erase hy'
            simp only [col', Function.update_self, Function.update_of_ne hyc] at hceq
            have hlt := hinc a haS y hyS hceq (lt_trans hac hxy)
            rw [idxOf_swap_ab_lt hnd (by simp) (hmem y hyS)
              (fun h => hyb h.2) (fun h => ne_of_lt hcb h.1)]
            have hy_mem : y ∈ u ∨ y = a ∨ y = b ∨ y = c ∨ y ∈ v := by
              simpa [List.mem_append, List.mem_cons] using hmem y hyS
            rcases hy_mem with hyu | hya' | hyb' | hyc' | hyv
            · rw [hi1.2.1, (hi1.1 y hyu).1] at hlt; have := (hi1.1 y hyu).2; omega
            · subst y; omega
            · exact absurd hyb' hyb
            · exact absurd hyc' hyc
            · rw [hi1.2.2.2.1, hi1.2.2.2.2 y hyv]; omega
        · rcases Finset.mem_insert.mp hy with hyc_eq | hy'
          · subst y
            have hxc := hxc_ne x hx'; have hxb := hxb_ne x hx'
            have hxS := Finset.mem_of_mem_erase hx'
            simp only [col', Function.update_self, Function.update_of_ne hxc] at hceq
            have hlt := hinc x hxS b hbS (hceq.trans hcolab) (lt_trans hxy hcb)
            rw [idxOf_swap_ab_lt hnd (hmem x hxS) (by simp)
              (fun h => ne_of_lt hcb h.2) (fun h => hxb h.1)]
            have hx_mem : x ∈ u ∨ x = a ∨ x = b ∨ x = c ∨ x ∈ v := by
              simpa [List.mem_append, List.mem_cons] using hmem x hxS
            rcases hx_mem with hxu | hxa' | hxb' | hxc' | hxv
            · rw [(hi1.1 x hxu).1, hi1.2.2.2.1]; have := (hi1.1 x hxu).2; omega
            · subst x; rw [hi1.2.1, hi1.2.2.2.1]; omega
            · exact absurd hxb' hxb
            · exact absurd hxc' hxc
            · rw [hi1.2.2.2.2 x hxv, hi1.2.2.1] at hlt; omega
          · have hxc := hxc_ne x hx'; have hyc := hxc_ne y hy'
            have hxb := hxb_ne x hx'; have hyb := hxb_ne y hy'
            have hxS := Finset.mem_of_mem_erase hx'; have hyS := Finset.mem_of_mem_erase hy'
            simp only [col', Function.update_of_ne hxc, Function.update_of_ne hyc] at hceq
            rw [idxOf_swap_ab_lt hnd (hmem x hxS) (hmem y hyS)
              (fun h => hyb h.2) (fun h => hxb h.1)]
            exact hinc x hxS y hyS hceq hxy
  · refine ⟨S, col, hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
    intro x hx y hy hceq hxy
    rw [idxOf_swap_ab_lt hnd (hmem x hx) (hmem y hy)
      (fun ⟨h1, h2⟩ => hab_same ⟨h1 ▸ hx, h2 ▸ hy, h1 ▸ h2 ▸ hceq⟩)
      (fun ⟨h1, h2⟩ => by omega)]
    exact hinc x hx y hy hceq hxy

lemma wordKnuthStep_hasIncColoring {w₁ w₂ : List ℕ} {k m : ℕ}
    (hnd : w₁.Nodup) (h : WordKnuthStep w₁ w₂) (hc : HasIncColoring w₁ k m) :
    HasIncColoring w₂ k m := by
  rcases h with ⟨u, v, a, b, c, ⟨rfl, rfl, hbtw⟩ | ⟨rfl, rfl, hbtw⟩⟩
  · rcases hbtw with ⟨hba, hac⟩ | ⟨hca, hab⟩
    · exact knuth_left_hasIncColoring hnd hba hac hc
    · have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [a, c, b] ++ v) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.cons a (List.Perm.swap c b [])))
      have hi1 := idxOf_triple_split hnd
      rcases hc with ⟨S, col, hcard, hmem, hinc⟩
      refine ⟨S, col, hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
      intro x hx y hy hceq hxy
      rw [idxOf_swap_bc_lt hnd (hmem x hx) (hmem y hy)
        (fun ⟨h1, h2⟩ => by omega)
        (fun ⟨h1, h2⟩ => by
          have := hinc x hx y hy hceq hxy
          rw [h1, h2, hi1.2.2.2.1, hi1.2.2.1] at this; omega)]
      exact hinc x hx y hy hceq hxy
  · rcases hbtw with ⟨hac, hcb⟩ | ⟨hbc, hca⟩
    · exact knuth_right_hasIncColoring hnd hac hcb hc
    · have hperm : (u ++ [a, b, c] ++ v).Perm (u ++ [b, a, c] ++ v) := by
        simp only [List.append_assoc]
        exact List.Perm.append_left u (List.Perm.append_right v (List.Perm.swap b a [c]))
      have hi1 := idxOf_triple_split hnd
      rcases hc with ⟨S, col, hcard, hmem, hinc⟩
      refine ⟨S, col, hcard, fun x hx => hperm.subset (hmem x hx), ?_⟩
      intro x hx y hy hceq hxy
      rw [idxOf_swap_ab_lt hnd (hmem x hx) (hmem y hy)
        (fun ⟨h1, h2⟩ => by omega)
        (fun ⟨h1, h2⟩ => by
          have := hinc x hx y hy hceq hxy
          rw [h1, h2, hi1.2.2.1, hi1.2.1] at this; omega)]
      exact hinc x hx y hy hceq hxy

lemma wordKnuthEq_hasIncColoring {w₁ w₂ : List ℕ} {k m : ℕ}
    (hnd : w₁.Nodup) (h : WordKnuthEq w₁ w₂) :
    HasIncColoring w₁ k m ↔ HasIncColoring w₂ k m := by
  induction h with
  | rel a b hs =>
    have hnd_b : b.Nodup := (wordKnuthStep_perm hs).nodup_iff.mp hnd
    exact ⟨wordKnuthStep_hasIncColoring hnd hs,
           wordKnuthStep_hasIncColoring hnd_b (wordKnuthStep_symm hs)⟩
  | refl _ => exact Iff.rfl
  | symm a b hab ih =>
    have hnd_a : a.Nodup := (wordKnuthEq_perm hab).symm.nodup_iff.mp hnd
    exact (ih hnd_a).symm
  | trans a b c hab hbc ih1 ih2 =>
    have hnd_b : b.Nodup := (wordKnuthEq_perm hab).nodup_iff.mp hnd
    exact (ih1 hnd).trans (ih2 hnd_b)

/-! #### Part 5b: Lower and upper bounds on `readingWord T` -/

lemma idxOf_readingWord_same_row {T : List (List ℕ)} (hT : ValidTab T)
    {i : ℕ} (hi : i < T.length) {j₁ j₂ : ℕ} (hj₁ : j₁ < T[i].length) (hj₂ : j₂ < T[i].length)
    (h12 : j₁ < j₂) :
    (readingWord T).idxOf (T[i][j₁]) < (readingWord T).idxOf (T[i][j₂]) := by
  induction T generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    have hnd_rw : (readingWord (r :: rs)).Nodup :=
      (readingWord_perm_flatten (r :: rs)).nodup_iff.mpr hT.nodup
    simp only [readingWord, List.reverse_cons, List.flatten_append, List.flatten_singleton] at hnd_rw ⊢
    have hnd_app := List.nodup_append.mp hnd_rw
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hj₁ hj₂ ⊢
      have hm1 : r[j₁] ∉ rs.reverse.flatten := fun hm =>
        hnd_app.2.2 _ hm _ (List.getElem_mem hj₁) rfl
      have hm2 : r[j₂] ∉ rs.reverse.flatten := fun hm =>
        hnd_app.2.2 _ hm _ (List.getElem_mem hj₂) rfl
      rw [List.idxOf_append_of_notMem hm1, List.idxOf_append_of_notMem hm2]
      rw [idxOf_getElem_of_nodup hnd_app.2.1 j₁ hj₁, idxOf_getElem_of_nodup hnd_app.2.1 j₂ hj₂]
      omega
    | succ i =>
      have hi' : i < rs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hj₁ hj₂ ⊢
      have hm1 : (rs[i]'hi')[j₁] ∈ rs.reverse.flatten :=
        (readingWord_perm_flatten rs).symm.subset
          (List.mem_flatten.mpr ⟨rs[i]'hi', List.getElem_mem hi', List.getElem_mem hj₁⟩)
      have hm2 : (rs[i]'hi')[j₂] ∈ rs.reverse.flatten :=
        (readingWord_perm_flatten rs).symm.subset
          (List.mem_flatten.mpr ⟨rs[i]'hi', List.getElem_mem hi', List.getElem_mem hj₂⟩)
      rw [List.idxOf_append_of_mem hm1, List.idxOf_append_of_mem hm2]
      exact ih hT.tail hi' hj₁ hj₂

lemma idxOf_readingWord_diff_row {T : List (List ℕ)} (hT : ValidTab T)
    {i₁ i₂ : ℕ} (h12 : i₁ < i₂) (hi₂ : i₂ < T.length)
    {x y : ℕ} (hx : x ∈ T[i₁]'(by omega)) (hy : y ∈ T[i₂]) :
    (readingWord T).idxOf y < (readingWord T).idxOf x := by
  induction T generalizing i₁ i₂ with
  | nil => simp at hi₂
  | cons r rs ih =>
    have hnd_rw : (readingWord (r :: rs)).Nodup :=
      (readingWord_perm_flatten (r :: rs)).nodup_iff.mpr hT.nodup
    simp only [readingWord, List.reverse_cons, List.flatten_append, List.flatten_singleton] at hnd_rw ⊢
    have hnd_app := List.nodup_append.mp hnd_rw
    cases i₂ with
    | zero => omega
    | succ i₂ =>
      have hi₂' : i₂ < rs.length := Nat.lt_of_succ_lt_succ hi₂
      simp only [List.getElem_cons_succ] at hy
      have hym : y ∈ rs.reverse.flatten :=
        (readingWord_perm_flatten rs).symm.subset
          (List.mem_flatten.mpr ⟨rs[i₂]'hi₂', List.getElem_mem hi₂', hy⟩)
      cases i₁ with
      | zero =>
        simp only [List.getElem_cons_zero] at hx
        have hxm : x ∉ rs.reverse.flatten := fun hm => hnd_app.2.2 x hm x hx rfl
        rw [List.idxOf_append_of_mem hym, List.idxOf_append_of_notMem hxm]
        have := List.idxOf_lt_length_of_mem hym
        omega
      | succ i₁ =>
        have hi₁' : i₁ < rs.length := by omega
        simp only [List.getElem_cons_succ] at hx
        have hxm : x ∈ rs.reverse.flatten :=
          (readingWord_perm_flatten rs).symm.subset
            (List.mem_flatten.mpr ⟨rs[i₁]'hi₁', List.getElem_mem hi₁', hx⟩)
        rw [List.idxOf_append_of_mem hym, List.idxOf_append_of_mem hxm]
        exact ih hT.tail (by omega) hi₂' hx hy

lemma sum_range_row_length (T : List (List ℕ)) (k : ℕ) :
    ∑ i ∈ Finset.range (min k T.length), (if h : i < T.length then T[i].length else 0) =
    sumFirstK T k := by
  induction T generalizing k with
  | nil => simp [sumFirstK]
  | cons r rs ih =>
    cases k with
    | zero => simp [sumFirstK]
    | succ k =>
      have hmin : min (k + 1) (r :: rs).length = min k rs.length + 1 := by
        simp [Nat.succ_min_succ]
      rw [hmin, Finset.sum_range_succ']
      simp only [Nat.zero_lt_succ, List.length_cons, ↓reduceDIte, List.getElem_cons_zero,
        List.getElem_cons_succ, Nat.succ_lt_succ_iff, sumFirstK, List.map_cons,
        List.take_succ_cons, List.sum_cons]
      rw [ih k, add_comm]
      rfl

lemma readingWord_lower_bound {T : List (List ℕ)} (hT : ValidTab T) {k : ℕ} (hkpos : 0 < k) :
    HasIncColoring (readingWord T) k (sumFirstK T k) := by
    let S : Finset ℕ := ((T.take k).flatten).toFinset
    have hnd_take : (T.take k).flatten.Nodup := by
      have hsub : (T.take k).flatten.Sublist T.flatten :=
        List.Sublist.flatten (List.take_sublist k T)
      exact hsub.nodup hT.nodup
    have hcard : S.card = sumFirstK T k := by
      rw [List.toFinset_card_of_nodup hnd_take, List.length_flatten, sumFirstK, List.map_take]
    have hrow_ex : ∀ x, x ∈ S → ∃ i : Fin k, ∃ hi : i.val < T.length, x ∈ T[i.val] := by
      intro x hx
      have hmem : x ∈ (T.take k).flatten := List.mem_toFinset.mp hx
      rcases List.mem_flatten.mp hmem with ⟨r, hr, hxr⟩
      rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
      have hik : i < k := by simp at hi; exact hi.1
      have hiT : i < T.length := by simp at hi; exact hi.2
      refine ⟨⟨i, hik⟩, hiT, ?_⟩
      simpa [List.getElem_take] using hxr
    classical
    let c : ℕ → Fin k := fun x =>
      if hx : x ∈ S then (hrow_ex x hx).choose else ⟨0, hkpos⟩
    refine ⟨S, c, hcard, ?_, ?_⟩
    · intro x hx
      have hmem : x ∈ T.flatten :=
        (List.Sublist.flatten (List.take_sublist k T)).subset (List.mem_toFinset.mp hx)
      exact (readingWord_perm_flatten T).symm.subset hmem
    · intro x hx y hy hceq hxy
      have hcx : c x = (hrow_ex x hx).choose := dif_pos hx
      have hcy : c y = (hrow_ex y hy).choose := dif_pos hy
      set i := (hrow_ex x hx).choose
      have hi_eq : (hrow_ex y hy).choose = i := by rw [← hcy, ← hceq, hcx]
      rcases (hrow_ex x hx).choose_spec with ⟨hiT, hxTi⟩
      rcases (hrow_ex y hy).choose_spec with ⟨hiTy, hyTi⟩
      have hyTi' : y ∈ T[i.val]'hiT := by
        generalize hiy : (hrow_ex y hy).choose = j at hi_eq hiTy hyTi
        subst hi_eq; exact hyTi
      rcases List.getElem_of_mem hxTi with ⟨j₁, hj₁, hj₁_eq⟩
      rcases List.getElem_of_mem hyTi' with ⟨j₂, hj₂, hj₂_eq⟩
      have h12 : j₁ < j₂ := by
        by_contra hge; push_neg at hge
        rcases eq_or_lt_of_le hge with rfl | h21
        · rw [← hj₁_eq, ← hj₂_eq] at hxy; exact lt_irrefl _ hxy
        · have hlt := List.pairwise_iff_getElem.mp (hT.row_inc T[i.val] (List.getElem_mem hiT)) j₂ j₁ hj₂ hj₁ h21
          rw [hj₁_eq, hj₂_eq] at hlt; omega
      rw [← hj₁_eq, ← hj₂_eq]
      exact idxOf_readingWord_same_row hT hiT hj₁ hj₂ h12

lemma getElem_getElem_congr {L : List (List ℕ)} {i₁ i₂ j₁ j₂ : ℕ}
    {hi₁ : i₁ < L.length} {hi₂ : i₂ < L.length}
    {hj₁ : j₁ < L[i₁].length} {hj₂ : j₂ < L[i₂].length}
    (hi : i₁ = i₂) (hj : j₁ = j₂) : L[i₁][j₁] = L[i₂][j₂] := by
  subst hi; subst hj; rfl

lemma readingWord_upper_bound {T : List (List ℕ)} (hT : ValidTab T) (k m : ℕ)
    (hc : HasIncColoring (readingWord T) k m) : m ≤ sumFirstK T k := by
  rcases hc with ⟨S, c, rfl, hmem, hinc⟩
  cases T with
  | nil =>
    have hS : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := hmem x hx; simp [readingWord] at this
    subst hS; simp [sumFirstK]
  | cons r₀ rs =>
    let W := r₀.length
    have hcell : ∀ x ∈ S, ∃ p : ℕ × ℕ,
        ∃ hi : p.1 < (r₀ :: rs).length, ∃ hj : p.2 < (r₀ :: rs)[p.1].length,
        (r₀ :: rs)[p.1][p.2] = x := by
      intro x hx
      have hfl : x ∈ (r₀ :: rs).flatten := (readingWord_perm_flatten _).subset (hmem x hx)
      rcases List.mem_flatten.mp hfl with ⟨r, hr, hxr⟩
      rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
      rcases List.getElem_of_mem hxr with ⟨j, hj, rfl⟩
      exact ⟨(i, j), hi, hj, rfl⟩
    classical
    let colOf : ℕ → ℕ := fun x => if hx : x ∈ S then (hcell x hx).choose.2 else 0
    have hcol_lt : ∀ x ∈ S, colOf x < W := by
      intro x hx
      simp only [colOf, hx, ↓reduceDIte]
      rcases (hcell x hx).choose_spec with ⟨hi, hj, _⟩
      generalize hrow : (hcell x hx).choose.1 = r_idx at hi hj
      cases r_idx with
      | zero => exact hj
      | succ i =>
        rcases hT.col_inc_le (Nat.zero_lt_succ i) hi with ⟨hle, _⟩
        exact Nat.lt_of_lt_of_le hj hle
    have hpart : S.card = ∑ j ∈ Finset.range W, (S.filter (fun x => colOf x = j)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hx => ⟨colOf x, hcol_lt x hx, hx, rfl⟩, fun ⟨_, _, hx, _⟩ => hx⟩
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    let colHeight (j : ℕ) : ℕ :=
      ((Finset.range (r₀ :: rs).length).filter (fun i =>
        ∃ hi : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length)).card
    have hcol_le_k : ∀ j ∈ Finset.range W, (S.filter (fun x => colOf x = j)).card ≤ k := by
      intro j _
      have hinj : Set.InjOn c ↑(S.filter (fun x => colOf x = j)) := by
        intro x hx y hy hceq
        have hxS := (Finset.mem_filter.mp hx).1
        have hyS := (Finset.mem_filter.mp hy).1
        have hxj := (Finset.mem_filter.mp hx).2
        have hyj := (Finset.mem_filter.mp hy).2
        simp only [colOf, hxS, hyS, ↓reduceDIte] at hxj hyj
        rcases (hcell x hxS).choose_spec with ⟨hix, hjx, hvalx⟩
        rcases (hcell y hyS).choose_spec with ⟨hiy, hjy, hvaly⟩
        set ix := (hcell x hxS).choose.1
        set iy := (hcell y hyS).choose.1
        by_contra hxy_ne
        rcases lt_or_gt_of_ne (show ix ≠ iy from fun heq => by
          apply hxy_ne
          rw [← hvalx, ← hvaly]
          exact getElem_getElem_congr heq (hxj.trans hyj.symm)) with hlt | hlt
        · have hval_lt : x < y := by
            rw [← hvalx, ← hvaly]
            rcases hT.col_inc_le hlt hiy with ⟨hle, hcol⟩
            have h2 := hcol (hcell y hyS).choose.2 hjy
            have heqj : (hcell x hxS).choose.2 = (hcell y hyS).choose.2 := hxj.trans hyj.symm
            exact (getElem_getElem_congr rfl heqj).trans_lt h2
          have hidx1 := hinc x hxS y hyS hceq hval_lt
          have hidx2 := idxOf_readingWord_diff_row hT hlt hiy
            (hvalx ▸ List.getElem_mem hjx) (hvaly ▸ List.getElem_mem hjy)
          omega
        · have hval_lt : y < x := by
            rw [← hvalx, ← hvaly]
            rcases hT.col_inc_le hlt hix with ⟨hle, hcol⟩
            have h2 := hcol (hcell x hxS).choose.2 hjx
            have heqj : (hcell y hyS).choose.2 = (hcell x hxS).choose.2 := hyj.trans hxj.symm
            exact (getElem_getElem_congr rfl heqj).trans_lt h2
          have hidx1 := hinc y hyS x hxS hceq.symm hval_lt
          have hidx2 := idxOf_readingWord_diff_row hT hlt hix
            (hvaly ▸ List.getElem_mem hjy) (hvalx ▸ List.getElem_mem hjx)
          omega
      have := Finset.card_le_card_of_injOn c (fun _ _ => Finset.mem_univ _) hinj
      simpa using this
    have hcol_le_h : ∀ j ∈ Finset.range W, (S.filter (fun x => colOf x = j)).card ≤ colHeight j := by
      intro j _
      let rowOf : ℕ → ℕ := fun x => if hx : x ∈ S then (hcell x hx).choose.1 else 0
      refine Finset.card_le_card_of_injOn rowOf ?_ ?_
      · intro x hx
        have hxS := (Finset.mem_filter.mp hx).1
        have hxj := (Finset.mem_filter.mp hx).2
        simp only [colOf, hxS, ↓reduceDIte] at hxj
        rcases (hcell x hxS).choose_spec with ⟨hix, hjx, _⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, rowOf, hxS, ↓reduceDIte]
        exact ⟨hix, hix, hxj ▸ hjx⟩
      · intro x hx y hy hreq
        have hxS := (Finset.mem_filter.mp hx).1
        have hyS := (Finset.mem_filter.mp hy).1
        have hxj := (Finset.mem_filter.mp hx).2
        have hyj := (Finset.mem_filter.mp hy).2
        simp only [colOf, rowOf, hxS, hyS, ↓reduceDIte] at hxj hyj hreq
        rcases (hcell x hxS).choose_spec with ⟨_, _, hvalx⟩
        rcases (hcell y hyS).choose_spec with ⟨_, _, hvaly⟩
        rw [← hvalx, ← hvaly]
        exact getElem_getElem_congr hreq (hxj.trans hyj.symm)
    have hdouble : ∑ j ∈ Finset.range W, min k (colHeight j) = sumFirstK (r₀ :: rs) k := by
      have hmin_eq : ∀ j ∈ Finset.range W,
          min k (colHeight j) =
          ((Finset.range (min k (r₀ :: rs).length)).filter (fun i =>
            ∃ hi : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length)).card := by
        intro j _
        have hinit : ∀ i₁ i₂, i₁ < i₂ → ∀ hi₂ : i₂ < (r₀ :: rs).length,
            j < (r₀ :: rs)[i₂].length → ∃ hi₁ : i₁ < (r₀ :: rs).length, j < (r₀ :: rs)[i₁].length := by
          intro i₁ i₂ h12 hi₂ hj₂
          rcases hT.col_inc_le h12 hi₂ with ⟨hle, _⟩
          exact ⟨by omega, Nat.lt_of_lt_of_le hj₂ hle⟩
        let A := (Finset.range (r₀ :: rs).length).filter (fun i =>
          ∃ hi : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length)
        have hA_eq : A = Finset.range A.card := by
          have hdown : ∀ a b, a < b → b ∈ A → a ∈ A := by
            intro a b hab hb
            rcases Finset.mem_filter.mp hb with ⟨hb_r, hib, hjb⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinit a b hab hib hjb⟩
          ext x
          simp only [Finset.mem_range]
          constructor
          · intro hx
            have hsub : Finset.range (x + 1) ⊆ A := by
              intro y hy
              have hyx : y ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
              rcases eq_or_lt_of_le hyx with rfl | hlt
              · exact hx
              · exact hdown y x hlt hx
            have := Finset.card_le_card hsub
            simp at this; omega
          · intro hlt
            by_contra hx
            have hsub : A ⊆ Finset.range x := by
              intro y hy
              rw [Finset.mem_range]
              by_contra hge; push_neg at hge
              rcases eq_or_lt_of_le hge with rfl | hxy
              · exact hx hy
              · exact hx (hdown x y hxy hy)
            have := Finset.card_le_card hsub
            simp at this; omega
        have hB_eq : (Finset.range (min k (r₀ :: rs).length)).filter (fun i =>
            ∃ hi : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length) =
            Finset.range k ∩ A := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_inter, A, lt_min_iff]
          tauto
        rw [hB_eq, hA_eq]
        have hinter : Finset.range k ∩ Finset.range A.card = Finset.range (min k A.card) := by
          ext x; simp [lt_min_iff]
        rw [hinter, Finset.card_range]
      rw [Finset.sum_congr rfl hmin_eq]
      trans (∑ i ∈ Finset.range (min k (r₀ :: rs).length),
        ((Finset.range W).filter (fun j => ∃ hi : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length)).card)
      · simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      · rw [← sum_range_row_length (r₀ :: rs) k]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hiT : i < (r₀ :: rs).length := by have := Finset.mem_range.mp hi; omega
        have hleW : (r₀ :: rs)[i].length ≤ W := by
          cases i with
          | zero => exact le_refl _
          | succ i => rcases hT.col_inc_le (Nat.zero_lt_succ i) hiT with ⟨hle, _⟩; exact hle
        have hfilt : (Finset.range W).filter (fun j => ∃ hi' : i < (r₀ :: rs).length, j < (r₀ :: rs)[i].length) =
            Finset.range (r₀ :: rs)[i].length := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨Nat.lt_of_lt_of_le hj hleW, hiT, hj⟩⟩
        rw [hfilt, Finset.card_range, dif_pos hiT]
    rw [hpart, ← hdouble]
    exact Finset.sum_le_sum fun j hj => le_min (hcol_le_k j hj) (hcol_le_h j hj)

/-! ### Part 6: Main Theorem -/

lemma main_proof : ∀ (n : ℕ) (π σ τ : Equiv.Perm (Fin n)),
    KnuthEq π σ → WeakLE π τ → WeakLE τ σ → KnuthEq π τ := by
  intro n π σ τ hKS hπτ hτσ
  have hword_eq : WordKnuthEq (toWord π) (toWord σ) := knuthEq_to_wordKnuthEq hKS
  have hP_eq : P (toWord π) = P (toWord τ) := by
    refine validTab_eq_of_filter_shapes (P_valid (toWord_nodup π)) (P_valid (toWord_nodup τ))
      (fun x hx => (mem_toWord π x).mp ((P_perm (toWord_nodup π)).subset hx))
      (fun x hx => (mem_toWord τ x).mp ((P_perm (toWord_nodup τ)).subset hx)) ?_
    intro M
    rw [tabFilterLt_P M (toWord_nodup π), tabFilterLt_P M (toWord_nodup τ)]
    set wπ := (toWord π).filter (· < M)
    set wτ := (toWord τ).filter (· < M)
    set wσ := (toWord σ).filter (· < M)
    have hndπ : wπ.Nodup := (toWord_nodup π).filter _
    have hndτ : wτ.Nodup := (toWord_nodup τ).filter _
    have hndσ : wσ.Nodup := (toWord_nodup σ).filter _
    have hVπ : ValidTab (P wπ) := P_valid hndπ
    have hVτ : ValidTab (P wτ) := P_valid hndτ
    have hVσ : ValidTab (P wσ) := P_valid hndσ
    refine list_eq_of_take_sum_eq
      (fun l hl => by
        rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
        exact List.length_pos_iff.mpr (hVπ.nonempty r hr))
      (fun l hl => by
        rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
        exact List.length_pos_iff.mpr (hVτ.nonempty r hr)) ?_
    intro k
    change sumFirstK (P wπ) k = sumFirstK (P wτ) k
    cases k with
    | zero => simp [sumFirstK]
    | succ k =>
      have hkpos : 0 < k + 1 := Nat.succ_pos k
      have hle1 : sumFirstK (P wσ) (k + 1) ≤ sumFirstK (P wτ) (k + 1) := by
        have hc1 : HasIncColoring (readingWord (P wσ)) (k + 1) (sumFirstK (P wσ) (k + 1)) :=
          readingWord_lower_bound hVσ hkpos
        have hc2 : HasIncColoring wσ (k + 1) (sumFirstK (P wσ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndσ (P_knuth hndσ)).mpr hc1
        have hc3 : HasIncColoring wτ (k + 1) (sumFirstK (P wσ) (k + 1)) :=
          weakLE_hasIncColoring hτσ M (k + 1) _ hc2
        have hc4 : HasIncColoring (readingWord (P wτ)) (k + 1) (sumFirstK (P wσ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndτ (P_knuth hndτ)).mp hc3
        exact readingWord_upper_bound hVτ (k + 1) _ hc4
      have hle2 : sumFirstK (P wτ) (k + 1) ≤ sumFirstK (P wπ) (k + 1) := by
        have hc1 : HasIncColoring (readingWord (P wτ)) (k + 1) (sumFirstK (P wτ) (k + 1)) :=
          readingWord_lower_bound hVτ hkpos
        have hc2 : HasIncColoring wτ (k + 1) (sumFirstK (P wτ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndτ (P_knuth hndτ)).mpr hc1
        have hc3 : HasIncColoring wπ (k + 1) (sumFirstK (P wτ) (k + 1)) :=
          weakLE_hasIncColoring hπτ M (k + 1) _ hc2
        have hc4 : HasIncColoring (readingWord (P wπ)) (k + 1) (sumFirstK (P wτ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndπ (P_knuth hndπ)).mp hc3
        exact readingWord_upper_bound hVπ (k + 1) _ hc4
      have hle3 : sumFirstK (P wπ) (k + 1) ≤ sumFirstK (P wσ) (k + 1) := by
        have hc1 : HasIncColoring (readingWord (P wπ)) (k + 1) (sumFirstK (P wπ) (k + 1)) :=
          readingWord_lower_bound hVπ hkpos
        have hc2 : HasIncColoring wπ (k + 1) (sumFirstK (P wπ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndπ (P_knuth hndπ)).mpr hc1
        have hc3 : HasIncColoring wσ (k + 1) (sumFirstK (P wπ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndπ (wordKnuthEq_filter_lt M hword_eq)).mp hc2
        have hc4 : HasIncColoring (readingWord (P wσ)) (k + 1) (sumFirstK (P wπ) (k + 1)) :=
          (wordKnuthEq_hasIncColoring hndσ (P_knuth hndσ)).mp hc3
        exact readingWord_upper_bound hVσ (k + 1) _ hc4
      omega
  have h1 : WordKnuthEq (toWord π) (readingWord (P (toWord π))) := P_knuth (toWord_nodup π)
  have h2 : WordKnuthEq (toWord τ) (readingWord (P (toWord τ))) := P_knuth (toWord_nodup τ)
  rw [hP_eq] at h1
  exact wordKnuthEq_to_knuthEq (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2))

end OMA.S_mo_73624_Proof

theorem OMA.solution : type_of% @OMA.S_mo_73624.main :=
  OMA.S_mo_73624_Proof.main_proof
