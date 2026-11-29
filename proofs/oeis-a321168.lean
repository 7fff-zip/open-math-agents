import OMAStatements.S_oeis_a321168

-- Problem: A321168: Maximum number of squarefree conjugates of a ternary word of length n.
-- Upstream: formal-conjectures statements/oeis-a321168.lean:0 (declaration OMA.S_oeis_a321168.main)
-- Credit: @catyeo18
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_oeis_a321168

open OMA.S_oeis_a321168

def SqFree {α : Type*} (l : List α) : Prop :=
  ∀ x : List α, x ≠ [] → ¬ List.IsInfix (x ++ x) l

def CircSqFree {α : Type*} (w : List α) : Prop :=
  ∀ i : ℕ, SqFree (w.rotate i)

lemma sqFree_fin3_iff (l : List (Fin 3)) : SqFree l ↔ IsSqFree l := Iff.rfl

lemma sqFree_iff_getElem {α : Type*} (l : List α) :
    SqFree l ↔
      ∀ s d : ℕ, (hd : 1 ≤ d) → (hlen : s + 2 * d ≤ l.length) →
        ∃ j : ℕ, ∃ hj : j < d,
          l[s + j]'(by omega) ≠ l[s + d + j]'(by omega) := by
  constructor
  · intro h s d hd hlen
    by_contra hne
    push Not at hne
    set x : List α := (l.drop s).take d
    have hxlen : x.length = d := by
      simp [x]
      omega
    have hxne : x ≠ [] := by
      intro hx0
      rw [hx0] at hxlen
      simp at hxlen
      omega
    apply h x hxne
    refine ⟨l.take s, l.drop (s + 2 * d), ?_⟩
    apply List.ext_getElem
    · simp [hxlen]
      omega
    · intro k hk1 hk2
      by_cases h1 : k < s
      · rw [List.getElem_append_left (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      · by_cases h2 : k < s + d
        · rw [List.getElem_append_left (by simp [hxlen]; omega)]
          rw [List.getElem_append_right (by simp; omega)]
          rw [List.getElem_append_left (by simp [hxlen]; omega)]
          have htk : (l.take s).length = s := by simp; omega
          simp only [x, List.getElem_take, List.getElem_drop, htk]
          congr 1; omega
        · by_cases h3 : k < s + 2 * d
          · rw [List.getElem_append_left (by simp [hxlen]; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            rw [List.getElem_append_right (by simp [hxlen]; omega)]
            have htk : (l.take s).length = s := by simp; omega
            simp only [x, List.getElem_take, List.getElem_drop, htk, hxlen]
            have hks : k - s - d < d := by omega
            have heq := hne (k - s - d) hks
            convert heq using 2; omega
          · rw [List.getElem_append_right (by simp [hxlen]; omega)]
            have htk : (l.take s).length = s := by simp; omega
            simp only [List.getElem_drop, List.length_append, htk, hxlen]
            congr 1; omega
  · intro h x hxne hinf
    rcases hinf with ⟨pre, suf, hEq⟩
    have hd : 1 ≤ x.length := List.length_pos_of_ne_nil hxne
    have hlen : pre.length + 2 * x.length ≤ l.length := by
      rw [← hEq]
      simp
      omega
    obtain ⟨j, hj, hneq⟩ := h pre.length x.length hd hlen
    apply hneq
    have h1 : l[pre.length + j]'(by omega) = x[j]'hj := by
      have : (pre ++ (x ++ x) ++ suf)[pre.length + j]'(by rw [hEq]; omega) = x[j]'hj := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
        rw [List.getElem_append_right (by omega)]
        rw [List.getElem_append_left (by omega)]
        congr 1; omega
      simpa [hEq] using this
    have h2 : l[pre.length + x.length + j]'(by omega) = x[j]'hj := by
      have : (pre ++ (x ++ x) ++ suf)[pre.length + x.length + j]'(by rw [hEq]; omega) = x[j]'hj := by
        rw [List.getElem_append_left (by simp only [List.length_append]; omega)]
        rw [List.getElem_append_right (by omega)]
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      simpa [hEq] using this
    rw [h1, h2]

lemma circSqFree_iff_getElem {α : Type*} (w : List α) (hw : 0 < w.length) :
    CircSqFree w ↔
      ∀ start d : ℕ, start < w.length → 1 ≤ d → 2 * d ≤ w.length →
        ∃ j : ℕ, j < d ∧
          w[(start + j) % w.length]'(Nat.mod_lt _ hw) ≠
            w[(start + d + j) % w.length]'(Nat.mod_lt _ hw) := by
  constructor
  · intro h start d hstart hd h2d
    have hrot := (sqFree_iff_getElem (w.rotate start)).mp (h start)
    have hlen : 0 + 2 * d ≤ (w.rotate start).length := by simp; omega
    obtain ⟨j, hj, hneq⟩ := hrot 0 d hd hlen
    refine ⟨j, hj, ?_⟩
    simp only [Nat.zero_add, List.getElem_rotate] at hneq
    have h1 : (j + start) % w.length = (start + j) % w.length := by ring_nf
    have h2 : (d + j + start) % w.length = (start + d + j) % w.length := by ring_nf
    simpa [h1, h2] using hneq
  · intro h r
    rw [sqFree_iff_getElem]
    intro s d hd hlen
    simp only [List.length_rotate] at hlen
    have hstart : (s + r) % w.length < w.length := Nat.mod_lt _ hw
    obtain ⟨j, hj, hneq⟩ := h ((s + r) % w.length) d hstart hd (by omega)
    refine ⟨j, hj, ?_⟩
    simp only [List.getElem_rotate]
    have h1 : ((s + r) % w.length + j) % w.length = (s + j + r) % w.length := by
      rw [Nat.mod_add_mod]
      congr 1; omega
    have h2 : ((s + r) % w.length + d + j) % w.length = (s + d + j + r) % w.length := by
      rw [Nat.add_assoc, Nat.mod_add_mod]
      congr 1; omega
    simpa [h1, h2] using hneq

lemma circSqFree_rotate {α : Type*} (w : List α) (k : ℕ) :
    CircSqFree (w.rotate k) ↔ CircSqFree w := by
  constructor
  · intro h i
    have h1 := h ((w.length - k % w.length) + i)
    rw [List.rotate_rotate] at h1
    by_cases hw : w.length = 0
    · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw
      subst hnil
      simpa using h i
    · have hmod : (k + (w.length - k % w.length + i)) % w.length = i % w.length := by
        have hlt : k % w.length < w.length := Nat.mod_lt _ (Nat.pos_of_ne_zero hw)
        have hdiv : w.length * (k / w.length) + k % w.length = k := Nat.div_add_mod k w.length
        have hsum : k + (w.length - k % w.length + i) = w.length * (k / w.length + 1) + i := by
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hsum, Nat.mul_add_mod]
      rw [← List.rotate_mod, hmod, List.rotate_mod] at h1
      exact h1
  · intro h i
    rw [List.rotate_rotate]
    exact h (k + i)

lemma circSqFree_of_map {α β : Type*} (f : α → β) (w : List α)
    (h : CircSqFree (w.map f)) : CircSqFree w := by
  intro i x hx hinf
  apply h i (x.map f) (by simp [hx])
  rw [← List.map_append, ← List.map_rotate]
  exact hinf.map f

lemma circSqFree_map_of_injective {α β : Type*} (f : α → β) (hf : Function.Injective f)
    (w : List α) (h : CircSqFree w) : CircSqFree (w.map f) := by
  by_cases hw : w.length = 0
  · rw [List.eq_nil_of_length_eq_zero hw]
    intro i x hx hinf
    rcases hinf with ⟨pre, suf, hEq⟩
    have := congr_arg List.length hEq
    simp at this
    exact hx this.2.1
  · have hwpos : 0 < w.length := Nat.pos_of_ne_zero hw
    rw [circSqFree_iff_getElem (w.map f) (by simp; exact hwpos)]
    intro start d hstart hd h2d
    simp only [List.length_map] at hstart h2d ⊢
    obtain ⟨j, hj, hneq⟩ := (circSqFree_iff_getElem w hwpos).mp h start d hstart hd h2d
    refine ⟨j, hj, ?_⟩
    simp only [List.getElem_map]
    intro heq
    exact hneq (hf heq)

def eqPrefix {α : Type*} [DecidableEq α] : ℕ → List α → List α → Bool
  | 0, _, _ => true
  | _ + 1, [], _ => false
  | _ + 1, _, [] => false
  | d + 1, a :: as, b :: bs => decide (a = b) && eqPrefix d as bs

lemma eqPrefix_eq_true {α : Type*} [DecidableEq α] :
    ∀ (d : ℕ) (l1 l2 : List α),
      eqPrefix d l1 l2 = true ↔
        d ≤ l1.length ∧ d ≤ l2.length ∧
          ∀ j : ℕ, (hj1 : j < l1.length) → (hj2 : j < l2.length) → j < d →
            l1[j]'hj1 = l2[j]'hj2
  | 0, _, _ => by simp [eqPrefix]
  | d + 1, [], _ => by simp [eqPrefix]
  | d + 1, _ :: _, [] => by simp [eqPrefix]
  | d + 1, a :: as, b :: bs => by
    simp only [eqPrefix, Bool.and_eq_true, decide_eq_true_eq, eqPrefix_eq_true d as bs,
      List.length_cons]
    constructor
    · rintro ⟨hab, hd1, hd2, h⟩
      refine ⟨by omega, by omega, ?_⟩
      intro j hj1 hj2 hjd
      cases j with
      | zero => simpa using hab
      | succ j' => exact h j' (by omega) (by omega) (by omega)
    · rintro ⟨hd1, hd2, h⟩
      refine ⟨by simpa using h 0 (by omega) (by omega) (by omega), by omega, by omega, ?_⟩
      intro j hj1 hj2 hjd
      exact h (j + 1) (by omega) (by omega) (by omega)

def noSquarePrefixGo {α : Type*} [DecidableEq α] :
    ℕ → ℕ → List α → List α → Bool
  | 0, _, _, _ => true
  | _ + 1, _, _, [] => true
  | fuel + 1, d, l1, b :: tl =>
    !eqPrefix d l1 (b :: tl) && noSquarePrefixGo fuel (d + 1) l1 tl

lemma noSquarePrefixGo_eq_true {α : Type*} [DecidableEq α] :
    ∀ (fuel d : ℕ) (l : List α),
      1 ≤ d →
      noSquarePrefixGo fuel d l (l.drop d) = true →
        ∀ k : ℕ, d ≤ k → k < d + fuel →
          eqPrefix k l (l.drop k) = false
  | 0, _, _, _, _, _, hdk, hkf => by omega
  | fuel + 1, d, l, hd1, h, k, hdk, hkf => by
    cases hdrop : l.drop d with
    | nil =>
      have hlen : l.length ≤ d := List.drop_eq_nil_iff.mp hdrop
      have hkdrop : l.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hkdrop]
      cases k with
      | zero => omega
      | succ k' =>
        cases l with
        | nil => rfl
        | cons _ _ => rfl
    | cons b tl =>
      rw [hdrop] at h
      simp only [noSquarePrefixGo, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨hcur, hnext⟩
      by_cases hkeq : k = d
      · subst hkeq
        simpa [hdrop] using hcur
      · have htl : tl = l.drop (d + 1) := by
          have h1 : (l.drop d).tail = l.drop (d + 1) := by simp [List.tail_drop]
          rw [hdrop] at h1
          simpa using h1
        rw [htl] at hnext
        exact noSquarePrefixGo_eq_true fuel (d + 1) l (by omega) hnext k (by omega) (by omega)

def noSquareSteps {α : Type*} [DecidableEq α] : ℕ → ℕ → List α → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => true
  | s + 1, maxD, a :: tl =>
    noSquarePrefixGo maxD 1 (a :: tl) tl && noSquareSteps s maxD tl

lemma noSquareSteps_eq_true {α : Type*} [DecidableEq α] :
    ∀ (s maxD : ℕ) (l : List α),
      noSquareSteps s maxD l = true →
        ∀ i k : ℕ, i < s → 1 ≤ k → k ≤ maxD →
          eqPrefix k (l.drop i) (l.drop (i + k)) = false
  | 0, _, _, _, _, _, hi, _, _ => by omega
  | s + 1, maxD, [], _, i, k, _, hk1, _ => by
    cases k with
    | zero => omega
    | succ k' => simp [eqPrefix]
  | s + 1, maxD, a :: tl, h, i, k, hi, hk1, hk2 => by
    simp only [noSquareSteps, Bool.and_eq_true] at h
    rcases h with ⟨h0, hrest⟩
    cases i with
    | zero =>
      have hgo := noSquarePrefixGo_eq_true maxD 1 (a :: tl) le_rfl (by simpa using h0) k hk1 (by omega)
      simpa using hgo
    | succ i' =>
      have hrec := noSquareSteps_eq_true s maxD tl hrest i' k (by omega) hk1 hk2
      simpa [Nat.succ_add] using hrec

def isSqFreeBool {α : Type*} [DecidableEq α] (l : List α) : Bool :=
  noSquareSteps l.length (l.length / 2) l

lemma sqFree_of_isSqFreeBool {α : Type*} [DecidableEq α] (l : List α)
    (h : isSqFreeBool l = true) : SqFree l := by
  rw [sqFree_iff_getElem]
  intro s d hd hlen
  by_contra hne
  push Not at hne
  have hfalse := noSquareSteps_eq_true l.length (l.length / 2) l h s d
    (by omega) hd (by omega)
  have htrue : eqPrefix d (l.drop s) (l.drop (s + d)) = true := by
    rw [eqPrefix_eq_true]
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    intro j hj1 hj2 hjd
    simpa [Nat.add_assoc] using hne j hjd
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

def isCircSqFreeBool {α : Type*} [DecidableEq α] (w : List α) : Bool :=
  noSquareSteps w.length (w.length / 2) (w ++ w)

lemma circSqFree_of_isCircSqFreeBool {α : Type*} [DecidableEq α] (w : List α)
    (hw : 0 < w.length) (h : isCircSqFreeBool w = true) : CircSqFree w := by
  rw [circSqFree_iff_getElem w hw]
  intro start d hstart hd h2d
  by_contra hne
  push Not at hne
  have hfalse := noSquareSteps_eq_true w.length (w.length / 2) (w ++ w) h start d
    hstart hd (by omega)
  have htrue : eqPrefix d ((w ++ w).drop start) ((w ++ w).drop (start + d)) = true := by
    rw [eqPrefix_eq_true]
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    intro j hj1 hj2 hjd
    have hget : ∀ m : ℕ, (hm : m < 2 * w.length) →
        (w ++ w)[m]'(by simp; omega) = w[m % w.length]'(Nat.mod_lt _ hw) := by
      intro m hm
      by_cases hlt : m < w.length
      · rw [List.getElem_append_left hlt]
        simp [Nat.mod_eq_of_lt hlt]
      · rw [List.getElem_append_right (by omega)]
        have hsub : m % w.length = m - w.length := by
          have : m = w.length + (m - w.length) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hsub]
    simp only [List.getElem_drop]
    rw [hget (start + j) (by omega), hget (start + d + j) (by omega)]
    exact hne j hjd
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-! ### Synchronizing circular-squarefree morphism `phi : Fin 7 → List (Fin 3)` -/

def marker : List (Fin 3) := [0, 1, 0, 2, 1]

def phi : Fin 7 → List (Fin 3)
  | 0 => [0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2]
  | 1 => [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
  | 2 => [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2]
  | 3 => [0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2]
  | 4 => [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2]
  | 5 => [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2]
  | 6 => [0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2]

def extraLen : Fin 7 → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5

lemma phi_len_eq (c : Fin 7) : (phi c).length = 20 + extraLen c := by
  fin_cases c <;> rfl

lemma phi_len_ge (c : Fin 7) : 20 ≤ (phi c).length := by
  fin_cases c <;> decide

lemma phi_len_le (c : Fin 7) : (phi c).length ≤ 25 := by
  fin_cases c <;> decide

lemma phi_marker_prefix (c : Fin 7) : (phi c).take 5 = marker := by
  fin_cases c <;> rfl

lemma phi_lcp_12 : ∀ a b : Fin 7, a ≠ b → (phi a).take 12 ≠ (phi b).take 12 := by
  decide

lemma phi_lcs_9 : ∀ a b : Fin 7, a ≠ b →
    (phi a).reverse.take 9 ≠ (phi b).reverse.take 9 := by
  decide

lemma phi_marker_unique_bool :
    ∀ a b : Fin 7, ∀ off : Fin 25, off.val < (phi a).length →
      ((phi a ++ phi b).drop off.val).take 5 = marker → off.val = 0 := by
  decide

lemma phi_marker_unique (a b : Fin 7) (off : ℕ) (hoff : off < (phi a).length)
    (hm : ((phi a ++ phi b).drop off).take 5 = marker) : off = 0 := by
  have hlt25 : off < 25 := lt_of_lt_of_le hoff (phi_len_le a)
  exact phi_marker_unique_bool a b ⟨off, hlt25⟩ hoff hm

lemma phi_triple_sqFree_bool_0 :
    ∀ b c : Fin 7, 0 ≠ b → b ≠ c → isSqFreeBool (phi 0 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_1 :
    ∀ b c : Fin 7, 1 ≠ b → b ≠ c → isSqFreeBool (phi 1 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_2 :
    ∀ b c : Fin 7, 2 ≠ b → b ≠ c → isSqFreeBool (phi 2 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_3 :
    ∀ b c : Fin 7, 3 ≠ b → b ≠ c → isSqFreeBool (phi 3 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_4 :
    ∀ b c : Fin 7, 4 ≠ b → b ≠ c → isSqFreeBool (phi 4 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_5 :
    ∀ b c : Fin 7, 5 ≠ b → b ≠ c → isSqFreeBool (phi 5 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool_6 :
    ∀ b c : Fin 7, 6 ≠ b → b ≠ c → isSqFreeBool (phi 6 ++ phi b ++ phi c) = true := by
  decide

lemma phi_triple_sqFree_bool (a b c : Fin 7) (hab : a ≠ b) (hbc : b ≠ c) :
    isSqFreeBool (phi a ++ phi b ++ phi c) = true := by
  fin_cases a
  · exact phi_triple_sqFree_bool_0 b c hab hbc
  · exact phi_triple_sqFree_bool_1 b c hab hbc
  · exact phi_triple_sqFree_bool_2 b c hab hbc
  · exact phi_triple_sqFree_bool_3 b c hab hbc
  · exact phi_triple_sqFree_bool_4 b c hab hbc
  · exact phi_triple_sqFree_bool_5 b c hab hbc
  · exact phi_triple_sqFree_bool_6 b c hab hbc

lemma phi_triple_sqFree (a b c : Fin 7) (hab : a ≠ b) (hbc : b ≠ c) :
    SqFree (phi a ++ phi b ++ phi c) :=
  sqFree_of_isSqFreeBool _ (phi_triple_sqFree_bool a b c hab hbc)

lemma phi_eq_of_prefix_agree (a b : Fin 7) (p : ℕ) (hp : 12 ≤ p)
    (hpa : p ≤ (phi a).length) (hpb : p ≤ (phi b).length)
    (h : ∀ j : ℕ, (hj : j < p) → (phi a)[j]'(by omega) = (phi b)[j]'(by omega)) :
    a = b := by
  by_contra hab
  apply phi_lcp_12 a b hab
  apply List.ext_getElem
  · have := phi_len_ge a; have := phi_len_ge b; simp; omega
  · intro j hj1 hj2
    simp only [List.length_take, lt_min_iff] at hj1
    simp only [List.getElem_take]
    exact h j (by omega)

lemma phi_eq_of_suffix_agree (a b : Fin 7) (t : ℕ) (ht : 9 ≤ t)
    (hta : t ≤ (phi a).length) (htb : t ≤ (phi b).length)
    (h : ∀ j : ℕ, (hj : j < t) →
      (phi a)[(phi a).length - t + j]'(by omega) =
        (phi b)[(phi b).length - t + j]'(by omega)) :
    a = b := by
  by_contra hab
  apply phi_lcs_9 a b hab
  apply List.ext_getElem
  · have := phi_len_ge a; have := phi_len_ge b; simp; omega
  · intro j hj1 hj2
    simp only [List.length_take, List.length_reverse, lt_min_iff] at hj1
    simp only [List.getElem_take, List.getElem_reverse]
    have hidx := h (t - 1 - j) (by omega)
    have h1 : (phi a).length - t + (t - 1 - j) = (phi a).length - 1 - j := by omega
    have h2 : (phi b).length - t + (t - 1 - j) = (phi b).length - 1 - j := by omega
    simpa [h1, h2] using hidx

/-! ### Block offset machinery for `u.flatMap phi` -/

def blockStart (u : List (Fin 7)) (k : ℕ) : ℕ :=
  ((u.take k).flatMap phi).length

lemma blockStart_zero (u : List (Fin 7)) : blockStart u 0 = 0 := by
  simp [blockStart]

lemma blockStart_length (u : List (Fin 7)) :
    blockStart u u.length = (u.flatMap phi).length := by
  simp [blockStart]

lemma blockStart_succ (u : List (Fin 7)) (k : ℕ) (hk : k < u.length) :
    blockStart u (k + 1) = blockStart u k + (phi (u[k]'hk)).length := by
  simp only [blockStart, List.take_succ_eq_append_getElem hk, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]

lemma blockStart_strictMono (u : List (Fin 7)) {i j : ℕ} (hij : i < j) (hj : j ≤ u.length) :
    blockStart u i < blockStart u j := by
  induction j with
  | zero => omega
  | succ j' ih =>
    have hstep : blockStart u j' < blockStart u (j' + 1) := by
      rw [blockStart_succ u j' (by omega)]
      have := phi_len_ge (u[j']'(by omega))
      omega
    by_cases h : i = j'
    · subst h; exact hstep
    · exact lt_trans (ih (by omega) (by omega)) hstep

lemma blockStart_mono (u : List (Fin 7)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ u.length) :
    blockStart u i ≤ blockStart u j := by
  by_cases h : i = j
  · subst h; exact le_rfl
  · exact le_of_lt (blockStart_strictMono u (by omega) hj)

lemma blockStart_le_length (u : List (Fin 7)) (k : ℕ) :
    blockStart u k ≤ (u.flatMap phi).length := by
  by_cases hk : k ≤ u.length
  · rw [← blockStart_length u]
    exact blockStart_mono u hk le_rfl
  · simp [blockStart, List.take_of_length_le (by omega : u.length ≤ k)]

lemma flatMap_phi_pos (u : List (Fin 7)) (hu : 0 < u.length) :
    0 < (u.flatMap phi).length := by
  have h1 := blockStart_succ u 0 hu
  have h2 := blockStart_le_length u 1
  have h3 := phi_len_ge (u[0]'hu)
  rw [blockStart_zero, Nat.zero_add] at h1
  omega

lemma flatMap_phi_eq_append (u : List (Fin 7)) (k : ℕ) :
    u.flatMap phi = (u.take k).flatMap phi ++ (u.drop k).flatMap phi := by
  conv_lhs => rw [← List.take_append_drop k u]
  rw [List.flatMap_append]

lemma getElem_flatMap_phi (u : List (Fin 7)) (k : ℕ) (hk : k < u.length)
    (off : ℕ) (hoff : off < (phi (u[k]'hk)).length) :
    (u.flatMap phi)[blockStart u k + off]'(by
      have h1 := blockStart_succ u k hk
      have h2 := blockStart_le_length u (k + 1)
      omega) = (phi (u[k]'hk))[off]'hoff := by
  have hsplit : u.flatMap phi =
      (u.take k).flatMap phi ++ phi (u[k]'hk) ++ (u.drop (k + 1)).flatMap phi := by
    have hu : u = u.take k ++ [u[k]'hk] ++ u.drop (k + 1) := by
      rw [← List.take_succ_eq_append_getElem hk, List.take_append_drop]
    conv_lhs => rw [hu]
    rw [List.flatMap_append, List.flatMap_append]
    simp [List.append_assoc]
  have hlen : ((u.take k).flatMap phi).length = blockStart u k := rfl
  have hidx : blockStart u k + off < ((u.take k).flatMap phi ++ phi (u[k]'hk)).length := by
    simp [hlen]; omega
  conv_lhs => simp only [hsplit]
  rw [List.getElem_append_left hidx]
  rw [List.getElem_append_right (by simp [hlen])]
  simp [hlen]

lemma exists_block (u : List (Fin 7)) (pos : ℕ) (hpos : pos < (u.flatMap phi).length) :
    ∃ k : ℕ, k < u.length ∧
      blockStart u k ≤ pos ∧ pos < blockStart u (k + 1) := by
  suffices ∀ m : ℕ, m ≤ u.length → pos < blockStart u m →
      ∃ k : ℕ, k < m ∧ blockStart u k ≤ pos ∧ pos < blockStart u (k + 1) by
    obtain ⟨k, hk, h1, h2⟩ := this u.length le_rfl (by simpa [blockStart_length] using hpos)
    exact ⟨k, hk, h1, h2⟩
  intro m hm hlt
  induction m with
  | zero => simp [blockStart_zero] at hlt
  | succ m' ih =>
    by_cases h : pos < blockStart u m'
    · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) h
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨m', by omega, by omega, hlt⟩

lemma rotate_flatMap_phi (u : List (Fin 7)) (k : ℕ) (hk : k < u.length) :
    (u.rotate k).flatMap phi = (u.flatMap phi).rotate (blockStart u k) := by
  have hrot : u.rotate k = u.drop k ++ u.take k := by
    rw [List.rotate_eq_drop_append_take (by omega)]
  rw [hrot, List.flatMap_append]
  have hlen : blockStart u k ≤ (u.flatMap phi).length := blockStart_le_length u k
  rw [List.rotate_eq_drop_append_take hlen]
  have hsplit := flatMap_phi_eq_append u k
  have htake : (u.flatMap phi).take (blockStart u k) = (u.take k).flatMap phi := by
    rw [hsplit]
    exact List.take_left' rfl
  have hdrop : (u.flatMap phi).drop (blockStart u k) = (u.drop k).flatMap phi := by
    rw [hsplit]
    exact List.drop_left' rfl
  rw [htake, hdrop]

lemma circ_getElem_pair (u : List (Fin 7)) (hu : 2 ≤ u.length)
    (k : ℕ) (hk : k < u.length)
    (off : ℕ) (hoff : off < (phi (u[k]'hk)).length)
    (s : ℕ) (hs : s < (phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)))).length) :
    (u.flatMap phi)[(blockStart u k + off + s) % (u.flatMap phi).length]'(
      Nat.mod_lt _ (flatMap_phi_pos u (by omega))) =
    (phi (u[k]'hk) ++ phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))))[off + s]'(by
      simp; omega) := by
  have hNpos : 0 < (u.flatMap phi).length := flatMap_phi_pos u (by omega)
  by_cases h1 : off + s < (phi (u[k]'hk)).length
  · rw [List.getElem_append_left h1]
    have hltN : blockStart u k + off + s < (u.flatMap phi).length := by
      have := blockStart_succ u k hk
      have := blockStart_le_length u (k + 1)
      omega
    have hidx : (blockStart u k + off + s) % (u.flatMap phi).length = blockStart u k + (off + s) := by
      rw [Nat.mod_eq_of_lt hltN]; omega
    simpa only [hidx] using getElem_flatMap_phi u k hk (off + s) h1
  · rw [List.getElem_append_right (by omega)]
    set off2 := off + s - (phi (u[k]'hk)).length
    have hoff2 : off2 < (phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)))).length := by omega
    by_cases hlast : k + 1 < u.length
    · have hmodk : (k + 1) % u.length = k + 1 := Nat.mod_eq_of_lt hlast
      have hsucc := blockStart_succ u k hk
      have hoff2' : off2 < (phi (u[k + 1]'hlast)).length := by simpa [hmodk] using hoff2
      have hltN : blockStart u k + off + s < (u.flatMap phi).length := by
        have h1' := blockStart_succ u (k + 1) hlast
        have h2' := blockStart_le_length u ((k + 1) + 1)
        omega
      have hidx : (blockStart u k + off + s) % (u.flatMap phi).length = blockStart u (k + 1) + off2 := by
        rw [Nat.mod_eq_of_lt hltN]; omega
      have hg := getElem_flatMap_phi u (k + 1) hlast off2 hoff2'
      simpa only [hidx, hmodk] using hg
    · have hk_eq : k + 1 = u.length := by omega
      have hmodk : (k + 1) % u.length = 0 := by rw [hk_eq, Nat.mod_self]
      have hsucc := blockStart_succ u k hk
      have hBN : blockStart u (k + 1) = (u.flatMap phi).length := by rw [hk_eq, blockStart_length]
      have hoff2' : off2 < (phi (u[0]'(by omega))).length := by simpa [hmodk] using hoff2
      have hltN : off2 < (u.flatMap phi).length := by
        have h0 := blockStart_succ u 0 (by omega)
        have h2 := blockStart_le_length u 1
        rw [blockStart_zero, Nat.zero_add] at h0
        omega
      have hidx : (blockStart u k + off + s) % (u.flatMap phi).length = blockStart u 0 + off2 := by
        have hsum : blockStart u k + off + s = (u.flatMap phi).length + off2 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hltN, blockStart_zero, Nat.zero_add]
      have hg := getElem_flatMap_phi u 0 (by omega) off2 hoff2'
      simpa only [hidx, hmodk] using hg

lemma circ_marker_iff (u : List (Fin 7)) (hu : 2 ≤ u.length)
    (pos : ℕ) (hpos : pos < (u.flatMap phi).length) :
    (∀ s : ℕ, (hs : s < 5) →
      (u.flatMap phi)[(pos + s) % (u.flatMap phi).length]'(
        Nat.mod_lt _ (flatMap_phi_pos u (by omega))) =
        marker[s]'hs) ↔
    ∃ k : ℕ, k < u.length ∧ pos = blockStart u k := by
  constructor
  · intro hm
    obtain ⟨k, hk, hle, hlt⟩ := exists_block u pos hpos
    have hsucc := blockStart_succ u k hk
    set off := pos - blockStart u k
    have hoff : off < (phi (u[k]'hk)).length := by omega
    have hpos_eq : pos = blockStart u k + off := by omega
    have hoff0 : off = 0 := by
      apply phi_marker_unique (u[k]'hk) (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))) off hoff
      apply List.ext_getElem
      · have := phi_len_ge (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)))
        simp [marker]; omega
      · intro s hs1 hs2
        have hs5 : s < 5 := by simpa [marker] using hs2
        simp only [List.getElem_take, List.getElem_drop]
        have hp := circ_getElem_pair u hu k hk off hoff s (by
          have := phi_len_ge (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)))
          omega)
        rw [← hp]
        have hms := hm s hs5
        simp only [hpos_eq] at hms
        exact hms
    exact ⟨k, hk, by omega⟩
  · rintro ⟨k, hk, rfl⟩ s hs
    have hp := circ_getElem_pair u hu k hk 0 (by have := phi_len_ge (u[k]'hk); omega) s (by
      have := phi_len_ge (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)))
      omega)
    have hpref := phi_marker_prefix (u[k]'hk)
    have h5 : s < (phi (u[k]'hk)).length := by have := phi_len_ge (u[k]'hk); omega
    have hm : (phi (u[k]'hk))[s]'h5 = marker[s]'hs := by
      have := congr_arg (fun l => l[s]?) hpref
      rw [List.getElem?_take_of_lt hs, List.getElem?_eq_getElem h5,
        List.getElem?_eq_getElem hs] at this
      exact Option.some.inj this
    simpa [List.getElem_append_left h5, hm] using hp

lemma circ_getElem_triple (u : List (Fin 7)) (hu : 3 ≤ u.length)
    (k : ℕ) (hk : k < u.length) (x : ℕ)
    (hx : x < (phi (u[k]'hk) ++ phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))) ++
        phi (u[(k + 2) % u.length]'(Nat.mod_lt _ (by omega)))).length) :
    (u.flatMap phi)[(blockStart u k + x) % (u.flatMap phi).length]'(
      Nat.mod_lt _ (flatMap_phi_pos u (by omega))) =
    (phi (u[k]'hk) ++ phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))) ++
        phi (u[(k + 2) % u.length]'(Nat.mod_lt _ (by omega))))[x]'hx := by
  have hrot := rotate_flatMap_phi u k hk
  set u' := u.rotate k
  have hu'len : u'.length = u.length := by simp [u']
  have hu'0 : u'[0]'(by omega) = u[k]'hk := by
    simp [u', List.getElem_rotate, Nat.mod_eq_of_lt hk]
  have hu'1 : u'[1]'(by omega) = u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)) := by
    simp [u', List.getElem_rotate, Nat.add_comm]
  have hu'2 : u'[2]'(by omega) = u[(k + 2) % u.length]'(Nat.mod_lt _ (by omega)) := by
    simp [u', List.getElem_rotate, Nat.add_comm]
  have htake3 : u'.take 3 = [u'[0]'(by omega), u'[1]'(by omega), u'[2]'(by omega)] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi3 : i < 3 := by simpa using hi2
      interval_cases i <;> simp
  have hsplit := flatMap_phi_eq_append u' 3
  have hpre : (u'.take 3).flatMap phi =
      phi (u[k]'hk) ++ phi (u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))) ++
        phi (u[(k + 2) % u.length]'(Nat.mod_lt _ (by omega))) := by
    rw [htake3]
    simp [hu'0, hu'1, hu'2, List.append_assoc]
  have hNlen : (u'.flatMap phi).length = (u.flatMap phi).length := by
    rw [hrot, List.length_rotate]
  have hxN : x < (u.flatMap phi).length := by
    rw [← hNlen, hsplit, hpre]
    simp at hx ⊢
    omega
  have hlhs : (u.flatMap phi)[(blockStart u k + x) % (u.flatMap phi).length]'(
        Nat.mod_lt _ (flatMap_phi_pos u (by omega))) =
      (u'.flatMap phi)[x]'(by omega) := by
    have h1 : (u'.flatMap phi)[x]'(by omega) =
        ((u.flatMap phi).rotate (blockStart u k))[x]'(by rw [List.length_rotate]; exact hxN) := by
      simp only [hrot]
    rw [h1, List.getElem_rotate]
    congr 1; ring_nf
  rw [hlhs]
  have h1 : (u'.flatMap phi)[x]'(by omega) =
      ((u'.take 3).flatMap phi ++ (u'.drop 3).flatMap phi)[x]'(by rw [← hsplit]; omega) := by
    simp only [hsplit]
  rw [h1, List.getElem_append_left (by rw [hpre]; exact hx)]
  simp only [hpre]

lemma circSqFree_adjacent_ne {α : Type*} (u : List α) (hu2 : 2 ≤ u.length)
    (hu : CircSqFree u) (k : ℕ) (hk : k < u.length) :
    u[k]'hk ≠ u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega)) := by
  have h := (circSqFree_iff_getElem u (by omega)).mp hu k 1 hk le_rfl (by omega)
  obtain ⟨j, hj, hneq⟩ := h
  have hj0 : j = 0 := by omega
  subst hj0
  simpa [Nat.mod_eq_of_lt hk] using hneq

lemma circSqFree_morph (u : List (Fin 7)) (hu3 : 3 ≤ u.length) (hu : CircSqFree u) :
    CircSqFree (u.flatMap phi) := by
  set W := u.flatMap phi
  have hNpos : 0 < W.length := flatMap_phi_pos u (by omega)
  rw [circSqFree_iff_getElem W hNpos]
  intro start d hstart hd h2d
  by_contra hsq
  push Not at hsq
  by_cases hhasM : ∃ t : ℕ, t + 5 ≤ d ∧
      ∃ k : ℕ, k < u.length ∧ (start + t) % W.length = blockStart u k
  · classical
    let P : ℕ → Prop := fun t => t + 5 ≤ d ∧
      ∃ k : ℕ, k < u.length ∧ (start + t) % W.length = blockStart u k
    have hexP : ∃ t, P t := hhasM
    set t0 := Nat.find hexP
    have ht0_spec : P t0 := Nat.find_spec hexP
    have ht0_min : ∀ t' < t0, ¬ P t' := fun t' ht' => Nat.find_min hexP ht'
    rcases ht0_spec with ⟨ht0_le, k0, hk0, hst0⟩
    set u' := u.rotate k0
    have hu'len : u'.length = u.length := by simp [u']
    have hu'csf : CircSqFree u' := (circSqFree_rotate u k0).mpr hu
    set W' := u'.flatMap phi
    have hW'eq : W' = W.rotate (blockStart u k0) := rotate_flatMap_phi u k0 hk0
    have hN' : W'.length = W.length := by rw [hW'eq, List.length_rotate]
    have hN'pos : 0 < W'.length := by omega
    have hsq' : ∀ j : ℕ, j < d →
        W'[(W'.length - t0 + j) % W'.length]'(Nat.mod_lt _ hN'pos) =
          W'[(d - t0 + j) % W'.length]'(Nat.mod_lt _ hN'pos) := by
      intro j hj
      have h1 : W'[(W'.length - t0 + j) % W'.length]'(Nat.mod_lt _ hN'pos) =
          W[(start + j) % W.length]'(Nat.mod_lt _ hNpos) := by
        simp only [hW'eq, List.getElem_rotate, List.length_rotate]
        congr 1
        have hA : ((W.length - t0 + j) % W.length + blockStart u k0) % W.length =
            ((W.length - t0 + j) + (start + t0)) % W.length := by
          rw [Nat.mod_add_mod, ← hst0, Nat.add_mod_mod]
        rw [hA]
        have hB : W.length - t0 + j + (start + t0) = W.length + (start + j) := by omega
        rw [hB, Nat.add_mod_left]
      have h2 : W'[(d - t0 + j) % W'.length]'(Nat.mod_lt _ hN'pos) =
          W[(start + d + j) % W.length]'(Nat.mod_lt _ hNpos) := by
        simp only [hW'eq, List.getElem_rotate, List.length_rotate]
        congr 1
        have hA : ((d - t0 + j) % W.length + blockStart u k0) % W.length =
            ((d - t0 + j) + (start + t0)) % W.length := by
          rw [Nat.mod_add_mod, ← hst0, Nat.add_mod_mod]
        rw [hA]
        have hB : d - t0 + j + (start + t0) = start + d + j := by omega
        rw [hB]
      rw [h1, h2]
      exact hsq j hj
    have hm0 : ∀ s : ℕ, (hs : s < 5) →
        W'[(0 + s) % W'.length]'(Nat.mod_lt _ hN'pos) = marker[s]'hs :=
      (circ_marker_iff u' (by omega) 0 hN'pos).mpr ⟨0, by omega, (blockStart_zero u').symm⟩
    have hmd : ∀ s : ℕ, (hs : s < 5) →
        W'[(d + s) % W'.length]'(Nat.mod_lt _ hN'pos) = marker[s]'hs := by
      intro s hs
      have h := hsq' (t0 + s) (by omega)
      have h1 : (W'.length - t0 + (t0 + s)) % W'.length = (0 + s) % W'.length := by
        have : W'.length - t0 + (t0 + s) = W'.length + s := by omega
        rw [this, Nat.add_mod_left, Nat.zero_add]
      have h2 : (d - t0 + (t0 + s)) % W'.length = (d + s) % W'.length := by
        have : d - t0 + (t0 + s) = d + s := by omega
        rw [this]
      have h' : W'[(0 + s) % W'.length]'(Nat.mod_lt _ hN'pos) =
          W'[(d + s) % W'.length]'(Nat.mod_lt _ hN'pos) := by
        simpa only [h1, h2] using h
      rw [← h']
      exact hm0 s hs
    obtain ⟨l, hl_lt, hd_eq⟩ :=
      (circ_marker_iff u' (by omega) d (by dsimp [W'] at hN' ⊢; omega)).mp hmd
    have hl_pos : 0 < l := by
      by_contra h0
      have hl0 : l = 0 := by omega
      rw [hl0, blockStart_zero] at hd_eq
      omega
    have hpref_match : ∀ j : ℕ, (hj : j < d - t0) →
        W'[j]'(by omega) = W'[d + j]'(by omega) := by
      intro j hj
      have h := hsq' (t0 + j) (by omega)
      have h1 : (W'.length - t0 + (t0 + j)) % W'.length = j := by
        have : W'.length - t0 + (t0 + j) = W'.length + j := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have h2 : (d - t0 + (t0 + j)) % W'.length = d + j := by
        have : d - t0 + (t0 + j) = d + j := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      simpa only [h1, h2] using h
    have hsuf_match : ∀ j : ℕ, (hj : j < t0) →
        W'[W'.length - t0 + j]'(by omega) = W'[d - t0 + j]'(by omega) := by
      intro j hj
      have h := hsq' j (by omega)
      have h1 : (W'.length - t0 + j) % W'.length = W'.length - t0 + j := Nat.mod_eq_of_lt (by omega)
      have h2 : (d - t0 + j) % W'.length = d - t0 + j := Nat.mod_eq_of_lt (by omega)
      simpa only [h1, h2] using h
    have hno_block_tail : ∀ k : ℕ, k < u'.length → ¬ (W'.length - t0 ≤ blockStart u' k) := by
      intro k hk hge
      have hltN : blockStart u' k < W'.length := by
        have := blockStart_strictMono u' hk le_rfl
        rw [blockStart_length] at this
        exact this
      set t' := blockStart u' k - (W'.length - t0)
      have ht'_lt : t' < t0 := by omega
      apply ht0_min t' ht'_lt
      refine ⟨by omega, ?_⟩
      have hm' : ∀ s : ℕ, (hs : s < 5) →
          W'[(blockStart u' k + s) % W'.length]'(Nat.mod_lt _ hN'pos) = marker[s]'hs :=
        (circ_marker_iff u' (by omega) (blockStart u' k) hltN).mpr ⟨k, hk, rfl⟩
      have hm : ∀ s : ℕ, (hs : s < 5) →
          W[((start + t') % W.length + s) % W.length]'(Nat.mod_lt _ hNpos) = marker[s]'hs := by
        intro s hs
        have hidx : ((start + t') % W.length + s) % W.length =
            ((blockStart u' k + s) % W'.length + blockStart u k0) % W.length := by
          rw [Nat.mod_add_mod, hN', Nat.mod_add_mod, ← hst0, Nat.add_mod_mod]
          have : blockStart u' k + s + (start + t0) = W.length + (start + t' + s) := by omega
          rw [this, Nat.add_mod_left]
        have hrot_get := hm' s hs
        have hrot_get' : W[((blockStart u' k + s) % W'.length + blockStart u k0) % W.length]'(
            Nat.mod_lt _ hNpos) = marker[s]'hs := by
          simpa only [hW'eq, List.getElem_rotate, List.length_rotate] using hrot_get
        simpa only [hidx] using hrot_get'
      obtain ⟨k', hk', hpos'⟩ := (circ_marker_iff u (by omega) ((start + t') % W.length)
        (Nat.mod_lt _ hNpos)).mp hm
      exact ⟨k', hk', hpos'⟩
    have ht0_lt_last : t0 < (phi (u'[u'.length - 1]'(by omega))).length := by
      have hno := hno_block_tail (u'.length - 1) (by omega)
      have hsucc := blockStart_succ u' (u'.length - 1) (by omega)
      have hlen_eq : u'.length - 1 + 1 = u'.length := by omega
      rw [hlen_eq, blockStart_length] at hsucc
      have hsucc' : W'.length = blockStart u' (u'.length - 1) +
          (phi (u'[u'.length - 1]'(by omega))).length := hsucc
      omega
    have ht0_lt_lprev : t0 < (phi (u'[l - 1]'(by omega))).length := by
      by_contra hge
      push Not at hge
      have hsucc := blockStart_succ u' (l - 1) (by omega)
      have hl_eq : l - 1 + 1 = l := by omega
      rw [hl_eq] at hsucc
      set bpos := blockStart u' (l - 1)
      have hb_ge : d - t0 ≤ bpos := by omega
      have hb_ltN : bpos < W'.length := by omega
      set j0 := bpos - (d - t0)
      have hj0_le : j0 + 5 ≤ t0 := by
        have := phi_len_ge (u'[l - 1]'(by omega))
        omega
      have hmb : ∀ s : ℕ, (hs : s < 5) →
          W'[(bpos + s) % W'.length]'(Nat.mod_lt _ hN'pos) = marker[s]'hs :=
        (circ_marker_iff u' (by omega) bpos hb_ltN).mpr ⟨l - 1, by omega, rfl⟩
      have hmt : ∀ s : ℕ, (hs : s < 5) →
          W'[((W'.length - t0 + j0) + s) % W'.length]'(Nat.mod_lt _ hN'pos) = marker[s]'hs := by
        intro s hs
        have h1 := hsuf_match (j0 + s) (by omega)
        have hlt1 : W'.length - t0 + (j0 + s) < W'.length := by omega
        have heq1 : (W'.length - t0 + j0 + s) % W'.length = W'.length - t0 + (j0 + s) := by
          have : W'.length - t0 + j0 + s = W'.length - t0 + (j0 + s) := by omega
          rw [this, Nat.mod_eq_of_lt hlt1]
        have heq2 : (bpos + s) % W'.length = d - t0 + (j0 + s) := by
          have : bpos + s = d - t0 + (j0 + s) := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        have h2 := hmb s hs
        have h2' : W'[d - t0 + (j0 + s)]'(by omega) = marker[s]'hs := by
          simpa only [heq2] using h2
        simpa only [heq1, h1] using h2'
      obtain ⟨kt, hkt, hpos_t⟩ :=
        (circ_marker_iff u' (by omega) (W'.length - t0 + j0) (by dsimp [W'] at hN' ⊢; omega)).mp hmt
      exact hno_block_tail kt hkt (by omega)
    have hmatch_blocks : ∀ i : ℕ, i ≤ l - 1 →
        l + i < u'.length ∧ blockStart u' (l + i) = d + blockStart u' i := by
      intro i hi
      induction i with
      | zero =>
        refine ⟨by omega, ?_⟩
        rw [Nat.add_zero, blockStart_zero, Nat.add_zero, hd_eq]
      | succ i' ih =>
        obtain ⟨hlt_i', hB_i'⟩ := ih (by omega)
        have hi'_lt : i' < l - 1 := by omega
        have hBi'_succ := blockStart_succ u' i' (by omega)
        have hBlm1_succ := blockStart_succ u' (l - 1) (by omega)
        have hle_blm1 : blockStart u' (i' + 1) ≤ blockStart u' (l - 1) :=
          blockStart_mono u' (by omega) (by omega)
        have hblm1_lt : blockStart u' (l - 1) < d - t0 := by
          have : l - 1 + 1 = l := by omega
          rw [this] at hBlm1_succ
          omega
        have hphi1 : 20 ≤ (phi (u'[i']'(by omega))).length := phi_len_ge (u'[i']'(by omega))
        have hphi2 : 20 ≤ (phi (u'[l + i']'hlt_i')).length := phi_len_ge (u'[l + i']'hlt_i')
        have heq_char : u'[i']'(by omega) = u'[l + i']'hlt_i' := by
          apply phi_eq_of_prefix_agree _ _ 12 le_rfl (by omega) (by omega)
          intro j hj
          have h1 := getElem_flatMap_phi u' i' (by omega) j (by omega)
          have h2 := getElem_flatMap_phi u' (l + i') hlt_i' j (by omega)
          have h3 := hpref_match (blockStart u' i' + j) (by omega)
          rw [← h1, ← h2]
          have hidx : blockStart u' (l + i') + j = d + (blockStart u' i' + j) := by omega
          simpa only [hidx] using h3
        have hB_next : blockStart u' (l + (i' + 1)) = d + blockStart u' (i' + 1) := by
          have h1 : l + (i' + 1) = (l + i') + 1 := by omega
          rw [h1, blockStart_succ u' (l + i') hlt_i', hB_i', hBi'_succ, heq_char]
          omega
        have hlt_next : l + (i' + 1) < u'.length := by
          by_contra hge
          have heq_len : l + (i' + 1) = u'.length := by omega
          rw [heq_len, blockStart_length] at hB_next
          change W'.length = d + blockStart u' (i' + 1) at hB_next
          omega
        exact ⟨hlt_next, hB_next⟩
    have hmatch_letters : ∀ i : ℕ, (hi : i < l - 1) →
        u'[i]'(by omega) = u'[l + i]'(by exact (hmatch_blocks i (by omega)).1) := by
      intro i hi
      have hBi := (hmatch_blocks i (by omega)).2
      have hBi_lt := (hmatch_blocks i (by omega)).1
      have hBi_succ := blockStart_succ u' i (by omega)
      have hBlm1_succ := blockStart_succ u' (l - 1) (by omega)
      have hle_blm1 : blockStart u' (i + 1) ≤ blockStart u' (l - 1) :=
        blockStart_mono u' (by omega) (by omega)
      have hblm1_lt : blockStart u' (l - 1) < d - t0 := by
        have : l - 1 + 1 = l := by omega
        rw [this] at hBlm1_succ
        omega
      have hphi1 : 20 ≤ (phi (u'[i]'(by omega))).length := phi_len_ge (u'[i]'(by omega))
      have hphi2 : 20 ≤ (phi (u'[l + i]'hBi_lt)).length := phi_len_ge (u'[l + i]'hBi_lt)
      apply phi_eq_of_prefix_agree _ _ 12 le_rfl (by omega) (by omega)
      intro j hj
      have h1 := getElem_flatMap_phi u' i (by omega) j (by omega)
      have h2 := getElem_flatMap_phi u' (l + i) hBi_lt j (by omega)
      have h3 := hpref_match (blockStart u' i + j) (by omega)
      rw [← h1, ← h2]
      have hidx : blockStart u' (l + i) + j = d + (blockStart u' i + j) := by omega
      simpa only [hidx] using h3
    obtain ⟨hl2_lt, hBl2⟩ := hmatch_blocks (l - 1) le_rfl
    set a := u'[u'.length - 1]'(by omega)
    set b := u'[l - 1]'(by omega)
    set c := u'[l + (l - 1)]'hl2_lt
    have hBlm1_succ := blockStart_succ u' (l - 1) (by omega)
    have hBlm1_eq : blockStart u' (l - 1) + (phi b).length = d := by
      have : l - 1 + 1 = l := by omega
      rw [this] at hBlm1_succ
      dsimp [b]
      omega
    set p_len := (phi b).length - t0
    have hbc_or_ab : b = c ∨ a = b := by
      by_cases h12 : 12 ≤ p_len
      · left
        have hlen_c : 12 ≤ (phi c).length := by have := phi_len_ge c; omega
        apply phi_eq_of_prefix_agree b c 12 le_rfl (by omega) hlen_c
        intro j hj
        have h1 := getElem_flatMap_phi u' (l - 1) (by omega) j (by
          have : (phi (u'[l - 1]'(by omega))).length = (phi b).length := rfl
          omega)
        have h2 := getElem_flatMap_phi u' (l + (l - 1)) hl2_lt j (by
          have : (phi (u'[l + (l - 1)]'hl2_lt)).length = (phi c).length := rfl
          omega)
        have h3 := hpref_match (blockStart u' (l - 1) + j) (by omega)
        rw [← h1, ← h2]
        have hidx : blockStart u' (l + (l - 1)) + j = d + (blockStart u' (l - 1) + j) := by omega
        simpa only [hidx] using h3
      · right
        have ht9 : 9 ≤ t0 := by
          have := phi_len_ge b
          omega
        apply phi_eq_of_suffix_agree a b t0 ht9 (by omega) (by omega)
        intro j hj
        have hlast_succ := blockStart_succ u' (u'.length - 1) (by omega)
        have hlast_eq : blockStart u' (u'.length - 1) + (phi a).length = W'.length := by
          have : u'.length - 1 + 1 = u'.length := by omega
          rw [this, blockStart_length] at hlast_succ
          exact hlast_succ.symm
        have h1 := getElem_flatMap_phi u' (u'.length - 1) (by omega) ((phi a).length - t0 + j)
          (by
            have : (phi (u'[u'.length - 1]'(by omega))).length = (phi a).length := rfl
            omega)
        have h2 := getElem_flatMap_phi u' (l - 1) (by omega) ((phi b).length - t0 + j)
          (by
            have : (phi (u'[l - 1]'(by omega))).length = (phi b).length := rfl
            omega)
        have h3 := hsuf_match j hj
        rw [← h1, ← h2]
        have hi1 : blockStart u' (u'.length - 1) + ((phi a).length - t0 + j) = W'.length - t0 + j := by omega
        have hi2 : blockStart u' (l - 1) + ((phi b).length - t0 + j) = d - t0 + j := by omega
        simpa only [hi1, hi2] using h3
    have h2l_le : 2 * l ≤ u'.length := by omega
    rcases hbc_or_ab with hbc | hab
    · obtain ⟨j, hj, hneq⟩ :=
        (circSqFree_iff_getElem u' (by omega)).mp hu'csf 0 l (by omega) hl_pos h2l_le
      apply hneq
      have hm1 : (0 + j) % u'.length = j := by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (0 + l + j) % u'.length = l + j := by
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [hm1, hm2]
      by_cases hlast : j = l - 1
      · subst hlast; exact hbc
      · exact hmatch_letters j (by omega)
    · obtain ⟨j, hj, hneq⟩ :=
        (circSqFree_iff_getElem u' (by omega)).mp hu'csf (u'.length - 1) l (by omega) hl_pos h2l_le
      apply hneq
      cases j with
      | zero =>
        have h1 : (u'.length - 1 + 0) % u'.length = u'.length - 1 := by
          rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u'.length - 1 + l + 0) % u'.length = l - 1 := by
          have : u'.length - 1 + l + 0 = u'.length + (l - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simpa only [h1, h2] using hab
      | succ j' =>
        have h1 : (u'.length - 1 + (j' + 1)) % u'.length = j' := by
          have : u'.length - 1 + (j' + 1) = u'.length + j' := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u'.length - 1 + l + (j' + 1)) % u'.length = l + j' := by
          have : u'.length - 1 + l + (j' + 1) = u'.length + (l + j') := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simpa only [h1, h2] using hmatch_letters j' (by omega)
  · push Not at hhasM
    obtain ⟨k, hk, hle_start, hlt_start⟩ := exists_block u start hstart
    have hsucc_k := blockStart_succ u k hk
    set off := start - blockStart u k
    have hoff : off < (phi (u[k]'hk)).length := by omega
    have hstart_eq : start = blockStart u k + off := by omega
    have hd_bound : off + 2 * d ≤ (phi (u[k]'hk)).length + 33 := by
      by_cases hoff0 : off = 0
      · have hd5 : d < 5 := by
          by_contra hge
          exact hhasM 0 (by omega) k hk (by rw [Nat.add_zero, Nat.mod_eq_of_lt hstart]; omega)
        have := phi_len_ge (u[k]'hk)
        omega
      · set t1 := (phi (u[k]'hk)).length - off
        have ht1_mod : (start + t1) % W.length = blockStart u ((k + 1) % u.length) := by
          by_cases hkl : k + 1 < u.length
          · rw [Nat.mod_eq_of_lt hkl]
            have hltN : blockStart u (k + 1) < W.length := by
              have := blockStart_strictMono u hkl le_rfl
              rw [blockStart_length] at this
              exact this
            have : start + t1 = blockStart u (k + 1) := by omega
            rw [this, Nat.mod_eq_of_lt hltN]
          · have hk_eq : k + 1 = u.length := by omega
            rw [hk_eq, Nat.mod_self, blockStart_zero]
            have hBN : blockStart u (k + 1) = W.length := by rw [hk_eq, blockStart_length]
            have : start + t1 = W.length := by omega
            rw [this, Nat.mod_self]
        have hd_lt : d < t1 + 5 := by
          by_contra hge
          exact hhasM t1 (by omega) ((k + 1) % u.length) (Nat.mod_lt _ (by omega)) ht1_mod
        have := phi_len_le (u[k]'hk)
        omega
    set a := u[k]'hk
    set b := u[(k + 1) % u.length]'(Nat.mod_lt _ (by omega))
    set c := u[(k + 2) % u.length]'(Nat.mod_lt _ (by omega))
    have hab : a ≠ b := circSqFree_adjacent_ne u (by omega) hu k hk
    have hbc : b ≠ c := by
      have h := circSqFree_adjacent_ne u (by omega) hu ((k + 1) % u.length)
        (Nat.mod_lt _ (by omega))
      have hmod2 : ((k + 1) % u.length + 1) % u.length = (k + 2) % u.length := by
        rw [Nat.mod_add_mod]
      simpa [b, c, hmod2] using h
    have htri_len : off + 2 * d ≤ (phi a ++ phi b ++ phi c).length := by
      have hb20 := phi_len_ge b
      have hc20 := phi_len_ge c
      simp; omega
    obtain ⟨j, hj, hneq⟩ :=
      (sqFree_iff_getElem (phi a ++ phi b ++ phi c)).mp (phi_triple_sqFree a b c hab hbc)
        off d hd htri_len
    apply hneq
    have h1 := circ_getElem_triple u hu3 k hk (off + j) (by dsimp [a, b, c] at htri_len; omega)
    have h2 := circ_getElem_triple u hu3 k hk (off + d + j) (by dsimp [a, b, c] at htri_len; omega)
    rw [← h1, ← h2]
    have hi1 : blockStart u k + (off + j) = start + j := by omega
    have hi2 : blockStart u k + (off + d + j) = start + d + j := by omega
    simpa only [hi1, hi2] using hsq j hj

/-! ### Letter-replacement helper and strong induction step for `n ≥ 380` -/

def replaceWith (a : Fin 7) : List (Fin 7) → List (Fin 7) → List (Fin 7)
  | [], _ => []
  | x :: xs, rs =>
    if x = a then
      match rs with
      | [] => x :: replaceWith a xs []
      | r :: rs' => r :: replaceWith a xs rs'
    else x :: replaceWith a xs rs

lemma replaceWith_length (a : Fin 7) : ∀ (u rs : List (Fin 7)),
    (replaceWith a u rs).length = u.length
  | [], _ => rfl
  | x :: xs, rs => by
    simp only [replaceWith]
    split_ifs
    · cases rs with
      | nil => simp [replaceWith_length a xs []]
      | cons r rs' => simp [replaceWith_length a xs rs']
    · simp [replaceWith_length a xs rs]

lemma replaceWith_map {β : Type*} (π : Fin 7 → β) (a : Fin 7) :
    ∀ (u rs : List (Fin 7)), (∀ r ∈ rs, π r = π a) →
      (replaceWith a u rs).map π = u.map π
  | [], _, _ => rfl
  | x :: xs, rs, hrs => by
    simp only [replaceWith]
    split_ifs with hxa
    · subst hxa
      cases rs with
      | nil => simp [replaceWith_map π x xs [] hrs]
      | cons r rs' =>
        simp only [List.map_cons]
        rw [hrs r (by simp), replaceWith_map π x xs rs' (fun y hy => hrs y (by simp [hy]))]
    · simp [replaceWith_map π a xs rs hrs]

lemma flatMap_phi_length (u : List (Fin 7)) :
    (u.flatMap phi).length = 20 * u.length + (u.map extraLen).sum := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons, ih, phi_len_eq]
    omega

lemma replaceWith_extraLen_sum (a : Fin 7) (ha : extraLen a = 0) :
    ∀ (u rs : List (Fin 7)), rs.length ≤ u.count a →
      ((replaceWith a u rs).map extraLen).sum =
        (u.map extraLen).sum + (rs.map extraLen).sum
  | [], [], _ => by simp [replaceWith]
  | [], _ :: _, h => by simp at h
  | x :: xs, rs, h => by
    simp only [replaceWith]
    split_ifs with hxa
    · subst hxa
      cases rs with
      | nil =>
        have ih := replaceWith_extraLen_sum x ha xs [] (by simp)
        simpa using ih
      | cons r rs' =>
        have hcnt : rs'.length ≤ xs.count x := by
          simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at h
          omega
        have ih := replaceWith_extraLen_sum x ha xs rs' hcnt
        simp only [List.map_cons, List.sum_cons, ha] at ih ⊢
        omega
    · have hcnt : rs.length ≤ xs.count a := by
        have hne : (x == a) = false := beq_false_of_ne hxa
        simpa [List.count_cons, hne] using h
      have ih := replaceWith_extraLen_sum a ha xs rs hcnt
      simp only [List.map_cons, List.sum_cons]
      omega

def proj0 : Fin 7 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0

def lift3 : Fin 3 → Fin 7
  | 0 => 0
  | 1 => 1
  | 2 => 2

lemma proj0_lift3 (x : Fin 3) : proj0 (lift3 x) = x := by
  fin_cases x <;> rfl

lemma extraLen_lift3 (x : Fin 3) : extraLen (lift3 x) = 0 := by
  fin_cases x <;> rfl

def reps20 : ℕ → List (Fin 7)
  | 0 => []
  | 2 => [3]
  | 3 => [4]
  | 4 => [5]
  | 5 => [6]
  | 6 => [3, 5]
  | 7 => [3, 6]
  | 8 => [4, 6]
  | 9 => [5, 6]
  | 10 => [6, 6]
  | 11 => [3, 5, 6]
  | 12 => [3, 6, 6]
  | 13 => [4, 6, 6]
  | 14 => [5, 6, 6]
  | 15 => [6, 6, 6]
  | 16 => [3, 5, 6, 6]
  | 17 => [3, 6, 6, 6]
  | 18 => [4, 6, 6, 6]
  | 19 => [5, 6, 6, 6]
  | 20 => [6, 6, 6, 6]
  | 21 => [3, 5, 6, 6, 6]
  | _ => []

lemma reps20_spec : ∀ r : Fin 22, r.val ≠ 1 →
    (reps20 r.val).length ≤ 5 ∧
    ((reps20 r.val).map extraLen).sum = r.val ∧
    ∀ c ∈ reps20 r.val, proj0 c = 0 := by
  decide

lemma count_fin3_sum (w : List (Fin 3)) :
    w.count 0 + w.count 1 + w.count 2 = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> simp <;> omega

def swap01 : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 0
  | 2 => 2

def swap02 : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 1
  | 2 => 0

lemma count_zero_swap01 (w : List (Fin 3)) :
    (w.map swap01).count 0 = w.count 1 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> (simp only [List.map_cons, List.count_cons, ih]; rfl)

lemma count_zero_swap02 (w : List (Fin 3)) :
    (w.map swap02).count 0 = w.count 2 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> (simp only [List.map_cons, List.count_cons, ih]; rfl)

lemma exists_perm_count_zero (w : List (Fin 3)) (hw : CircSqFree w) :
    ∃ w' : List (Fin 3), w'.length = w.length ∧ CircSqFree w' ∧
      w.length ≤ 3 * w'.count 0 := by
  have hsum := count_fin3_sum w
  by_cases h0 : w.length ≤ 3 * w.count 0
  · exact ⟨w, rfl, hw, h0⟩
  · by_cases h1 : w.length ≤ 3 * w.count 1
    · have hf : Function.Injective swap01 := by decide
      refine ⟨w.map swap01, by simp, circSqFree_map_of_injective swap01 hf w hw, ?_⟩
      rw [count_zero_swap01]
      exact h1
    · have hf : Function.Injective swap02 := by decide
      refine ⟨w.map swap02, by simp, circSqFree_map_of_injective swap02 hf w hw, ?_⟩
      rw [count_zero_swap02]
      omega

def baseCase : ℕ → Option (List (Fin 3) ⊕ List (Fin 7))
  | 18 => some (Sum.inl [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2])
  | 19 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2])
  | 20 => some (Sum.inl [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2])
  | 21 => some (Sum.inl [0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1])
  | 22 => some (Sum.inl [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2])
  | 23 => some (Sum.inl [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2])
  | 24 => some (Sum.inl [0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2])
  | 25 => some (Sum.inl [0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1])
  | 26 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2])
  | 27 => some (Sum.inl [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1])
  | 28 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2])
  | 29 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2])
  | 30 => some (Sum.inl [0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2])
  | 31 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2])
  | 32 => some (Sum.inl [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1])
  | 33 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2])
  | 34 => some (Sum.inl [0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1])
  | 35 => some (Sum.inl [0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2])
  | 36 => some (Sum.inl [0, 2, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2])
  | 37 => some (Sum.inl [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1])
  | 38 => some (Sum.inl [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1])
  | 39 => some (Sum.inl [0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1])
  | 40 => some (Sum.inl [0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1])
  | 41 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2])
  | 42 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2])
  | 43 => some (Sum.inl [0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1])
  | 44 => some (Sum.inl [0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2])
  | 45 => some (Sum.inl [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1])
  | 46 => some (Sum.inl [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1])
  | 47 => some (Sum.inl [0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1])
  | 48 => some (Sum.inl [0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2])
  | 49 => some (Sum.inl [0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2])
  | 50 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2])
  | 51 => some (Sum.inl [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1])
  | 52 => some (Sum.inl [0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1])
  | 53 => some (Sum.inl [0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2])
  | 54 => some (Sum.inl [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2])
  | 55 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2])
  | 56 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2])
  | 57 => some (Sum.inl [0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1])
  | 58 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2])
  | 59 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2])
  | 60 => some (Sum.inr [0, 2, 1])
  | 61 => some (Sum.inl [0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1])
  | 62 => some (Sum.inr [3, 2, 0])
  | 63 => some (Sum.inr [2, 4, 1])
  | 64 => some (Sum.inr [2, 1, 5])
  | 65 => some (Sum.inr [4, 1, 3])
  | 66 => some (Sum.inr [5, 0, 3])
  | 67 => some (Sum.inr [4, 1, 5])
  | 68 => some (Sum.inr [4, 6, 0])
  | 69 => some (Sum.inr [4, 3, 5])
  | 70 => some (Sum.inr [4, 3, 6])
  | 71 => some (Sum.inr [6, 5, 3])
  | 72 => some (Sum.inr [6, 4, 5])
  | 73 => some (Sum.inl [0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1])
  | 74 => some (Sum.inl [0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1])
  | 75 => some (Sum.inl [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2])
  | 76 => some (Sum.inl [0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1])
  | 77 => some (Sum.inl [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2])
  | 78 => some (Sum.inl [0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2])
  | 79 => some (Sum.inl [0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2])
  | 80 => some (Sum.inr [1, 2, 0, 2])
  | 81 => some (Sum.inl [0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2])
  | 82 => some (Sum.inr [2, 0, 3, 1])
  | 83 => some (Sum.inr [2, 4, 0, 1])
  | 84 => some (Sum.inr [1, 5, 1, 2])
  | 85 => some (Sum.inr [3, 1, 2, 4])
  | 86 => some (Sum.inr [4, 0, 4, 2])
  | 87 => some (Sum.inr [5, 1, 2, 4])
  | 88 => some (Sum.inr [3, 5, 3, 0])
  | 89 => some (Sum.inr [1, 3, 5, 4])
  | 90 => some (Sum.inr [1, 3, 6, 4])
  | 91 => some (Sum.inr [6, 5, 3, 2])
  | 92 => some (Sum.inr [1, 4, 5, 6])
  | 93 => some (Sum.inr [4, 6, 1, 6])
  | 94 => some (Sum.inr [6, 1, 6, 5])
  | 95 => some (Sum.inr [3, 5, 6, 5])
  | 96 => some (Sum.inr [4, 5, 6, 5])
  | 97 => some (Sum.inr [4, 6, 5, 6])
  | 98 => some (Sum.inl [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2])
  | 99 => some (Sum.inl [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1])
  | 100 => some (Sum.inl [0, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1])
  | 101 => some (Sum.inl [0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1])
  | 102 => some (Sum.inr [3, 2, 1, 0, 1])
  | 103 => some (Sum.inr [4, 2, 1, 2, 0])
  | 104 => some (Sum.inr [2, 3, 1, 0, 3])
  | 105 => some (Sum.inr [2, 6, 2, 0, 1])
  | 106 => some (Sum.inr [4, 2, 1, 4, 0])
  | 107 => some (Sum.inr [5, 2, 0, 2, 4])
  | 108 => some (Sum.inr [2, 6, 1, 2, 4])
  | 109 => some (Sum.inr [2, 0, 1, 5, 6])
  | 110 => some (Sum.inr [5, 2, 5, 3, 1])
  | 111 => some (Sum.inr [5, 2, 1, 6, 3])
  | 112 => some (Sum.inr [5, 4, 3, 0, 4])
  | 113 => some (Sum.inr [2, 1, 5, 6, 5])
  | 114 => some (Sum.inr [0, 6, 4, 5, 3])
  | 115 => some (Sum.inr [3, 1, 6, 4, 6])
  | 116 => some (Sum.inr [5, 6, 3, 0, 6])
  | 117 => some (Sum.inr [3, 5, 4, 6, 4])
  | 118 => some (Sum.inr [5, 3, 4, 5, 6])
  | 119 => some (Sum.inr [3, 4, 6, 5, 6])
  | 120 => some (Sum.inr [2, 0, 1, 0, 2, 1])
  | 122 => some (Sum.inr [3, 2, 0, 2, 1, 2])
  | 123 => some (Sum.inr [2, 1, 2, 0, 2, 4])
  | 124 => some (Sum.inr [1, 3, 2, 0, 2, 3])
  | 125 => some (Sum.inr [2, 4, 0, 1, 0, 3])
  | 126 => some (Sum.inr [3, 1, 3, 0, 3, 2])
  | 127 => some (Sum.inr [5, 1, 4, 2, 0, 1])
  | 128 => some (Sum.inr [4, 2, 1, 6, 2, 0])
  | 129 => some (Sum.inr [1, 0, 5, 1, 4, 3])
  | 130 => some (Sum.inr [5, 0, 1, 2, 5, 3])
  | 131 => some (Sum.inr [3, 0, 4, 1, 3, 5])
  | 132 => some (Sum.inr [2, 5, 0, 1, 4, 6])
  | 133 => some (Sum.inr [4, 0, 6, 2, 0, 6])
  | 134 => some (Sum.inr [6, 4, 1, 2, 5, 3])
  | 135 => some (Sum.inr [4, 2, 1, 5, 4, 6])
  | 136 => some (Sum.inr [4, 0, 5, 2, 6, 5])
  | 137 => some (Sum.inr [6, 2, 0, 4, 6, 5])
  | 138 => some (Sum.inr [0, 3, 5, 6, 4, 5])
  | 139 => some (Sum.inr [1, 5, 4, 5, 6, 4])
  | 140 => some (Sum.inr [3, 5, 4, 5, 3, 6])
  | 141 => some (Sum.inr [1, 6, 3, 6, 5, 6])
  | 142 => some (Sum.inr [1, 6, 4, 6, 5, 6])
  | 143 => some (Sum.inr [5, 3, 6, 4, 5, 6])
  | 144 => some (Sum.inr [6, 5, 4, 5, 6, 4])
  | 145 => some (Sum.inr [3, 0, 2, 4, 1, 2, 1])
  | 146 => some (Sum.inr [5, 2, 0, 1, 2, 3, 1])
  | 147 => some (Sum.inr [1, 5, 2, 0, 1, 0, 4])
  | 148 => some (Sum.inr [0, 4, 1, 6, 2, 0, 1])
  | 149 => some (Sum.inr [1, 0, 3, 4, 1, 0, 5])
  | 150 => some (Sum.inr [0, 4, 5, 2, 0, 2, 4])
  | 151 => some (Sum.inr [2, 5, 3, 6, 2, 1, 0])
  | 152 => some (Sum.inr [3, 0, 4, 5, 2, 4, 0])
  | 153 => some (Sum.inr [6, 5, 0, 2, 0, 5, 2])
  | 154 => some (Sum.inr [2, 6, 5, 2, 3, 0, 4])
  | 155 => some (Sum.inr [2, 1, 6, 3, 2, 4, 6])
  | 156 => some (Sum.inr [4, 1, 4, 3, 1, 4, 6])
  | 157 => some (Sum.inr [2, 4, 1, 3, 4, 5, 6])
  | 158 => some (Sum.inr [6, 1, 4, 1, 6, 4, 3])
  | 159 => some (Sum.inr [3, 0, 2, 4, 6, 5, 6])
  | 160 => some (Sum.inr [6, 0, 5, 6, 2, 5, 3])
  | 161 => some (Sum.inr [6, 0, 3, 4, 6, 5, 3])
  | 162 => some (Sum.inr [2, 6, 4, 3, 4, 6, 5])
  | 163 => some (Sum.inr [0, 5, 4, 5, 6, 3, 6])
  | 164 => some (Sum.inr [3, 2, 6, 5, 6, 4, 6])
  | 165 => some (Sum.inr [2, 5, 6, 4, 5, 6, 5])
  | 166 => some (Sum.inr [4, 6, 3, 6, 5, 6, 3])
  | 167 => some (Sum.inr [5, 4, 5, 6, 3, 5, 6])
  | 168 => some (Sum.inr [6, 5, 3, 6, 5, 6, 4])
  | 169 => some (Sum.inr [6, 2, 3, 1, 2, 0, 2, 3])
  | 170 => some (Sum.inr [5, 1, 5, 3, 2, 1, 0, 2])
  | 171 => some (Sum.inr [4, 1, 3, 2, 3, 0, 1, 5])
  | 172 => some (Sum.inr [0, 5, 0, 2, 1, 6, 2, 4])
  | 173 => some (Sum.inr [1, 4, 3, 5, 3, 2, 3, 0])
  | 174 => some (Sum.inr [6, 2, 6, 3, 1, 0, 2, 3])
  | 175 => some (Sum.inr [6, 3, 1, 2, 0, 4, 3, 4])
  | 176 => some (Sum.inr [4, 0, 4, 5, 2, 5, 1, 3])
  | 177 => some (Sum.inr [0, 2, 5, 2, 1, 5, 6, 5])
  | 178 => some (Sum.inr [0, 4, 3, 6, 3, 2, 3, 5])
  | 179 => some (Sum.inr [3, 2, 4, 6, 2, 4, 3, 5])
  | 180 => some (Sum.inr [3, 2, 5, 0, 3, 6, 5, 4])
  | 181 => some (Sum.inr [1, 0, 4, 6, 0, 6, 4, 6])
  | 182 => some (Sum.inr [4, 3, 6, 0, 3, 6, 1, 6])
  | 183 => some (Sum.inr [2, 1, 6, 3, 4, 5, 6, 5])
  | 184 => some (Sum.inr [0, 3, 2, 6, 4, 6, 5, 6])
  | 185 => some (Sum.inr [0, 6, 3, 4, 5, 6, 3, 5])
  | 186 => some (Sum.inr [3, 4, 6, 5, 0, 6, 5, 4])
  | 187 => some (Sum.inr [0, 4, 6, 4, 5, 6, 3, 6])
  | 188 => some (Sum.inr [2, 3, 6, 5, 6, 4, 5, 6])
  | 189 => some (Sum.inr [4, 2, 5, 6, 4, 6, 5, 6])
  | 190 => some (Sum.inr [2, 6, 4, 6, 5, 6, 4, 6])
  | 191 => some (Sum.inr [3, 6, 4, 6, 3, 6, 5, 6])
  | 192 => some (Sum.inr [6, 3, 6, 4, 6, 5, 6, 4])
  | 193 => some (Sum.inr [4, 6, 5, 6, 4, 5, 6, 5])
  | 194 => some (Sum.inr [0, 6, 3, 1, 6, 2, 0, 2, 3])
  | 195 => some (Sum.inr [1, 0, 2, 3, 4, 5, 3, 0, 5])
  | 196 => some (Sum.inr [6, 0, 5, 0, 4, 1, 2, 5, 2])
  | 197 => some (Sum.inr [3, 6, 2, 3, 0, 4, 3, 1, 4])
  | 198 => some (Sum.inr [4, 3, 6, 1, 4, 2, 0, 6, 0])
  | 199 => some (Sum.inr [2, 4, 5, 3, 5, 0, 4, 1, 4])
  | 200 => some (Sum.inr [1, 6, 3, 1, 0, 5, 0, 6, 5])
  | 201 => some (Sum.inr [4, 6, 1, 6, 3, 4, 1, 4, 2])
  | 202 => some (Sum.inr [3, 5, 0, 4, 2, 3, 5, 4, 5])
  | 203 => some (Sum.inr [5, 1, 4, 6, 3, 5, 0, 4, 3])
  | 204 => some (Sum.inr [3, 6, 0, 2, 0, 5, 6, 4, 6])
  | 205 => some (Sum.inr [5, 4, 0, 4, 2, 5, 6, 5, 3])
  | 206 => some (Sum.inr [6, 1, 6, 2, 0, 6, 5, 6, 3])
  | 207 => some (Sum.inr [6, 2, 5, 0, 5, 4, 5, 6, 3])
  | 208 => some (Sum.inr [2, 4, 2, 6, 5, 3, 6, 5, 6])
  | 209 => some (Sum.inr [3, 1, 5, 4, 6, 3, 6, 4, 6])
  | 210 => some (Sum.inr [2, 0, 5, 6, 5, 4, 6, 5, 6])
  | 211 => some (Sum.inr [5, 2, 6, 0, 6, 5, 6, 4, 6])
  | 212 => some (Sum.inr [6, 0, 5, 4, 5, 6, 3, 6, 5])
  | 213 => some (Sum.inr [0, 4, 5, 6, 5, 4, 6, 5, 6])
  | 214 => some (Sum.inr [2, 6, 5, 4, 6, 5, 6, 4, 6])
  | 215 => some (Sum.inr [3, 5, 4, 5, 6, 4, 6, 5, 6])
  | 216 => some (Sum.inr [5, 4, 6, 5, 6, 4, 6, 3, 6])
  | 217 => some (Sum.inr [0, 3, 5, 0, 3, 0, 4, 0, 5, 3])
  | 218 => some (Sum.inr [1, 3, 5, 4, 6, 1, 3, 0, 3, 2])
  | 219 => some (Sum.inr [4, 0, 5, 2, 0, 4, 1, 5, 0, 6])
  | 220 => some (Sum.inr [3, 2, 0, 5, 6, 1, 6, 0, 1, 5])
  | 221 => some (Sum.inr [0, 6, 1, 5, 3, 0, 1, 3, 4, 6])
  | 222 => some (Sum.inr [3, 1, 4, 2, 5, 0, 5, 1, 5, 6])
  | 223 => some (Sum.inr [2, 1, 2, 3, 2, 5, 4, 6, 5, 6])
  | 224 => some (Sum.inr [4, 3, 4, 2, 6, 0, 4, 6, 4, 2])
  | 225 => some (Sum.inr [1, 3, 0, 1, 3, 6, 5, 4, 5, 6])
  | 226 => some (Sum.inr [4, 5, 2, 6, 1, 4, 3, 1, 6, 5])
  | 227 => some (Sum.inr [4, 1, 2, 6, 5, 3, 4, 5, 3, 5])
  | 228 => some (Sum.inr [4, 1, 5, 2, 0, 5, 4, 6, 5, 6])
  | 229 => some (Sum.inr [4, 0, 1, 2, 6, 5, 6, 4, 6, 5])
  | 230 => some (Sum.inr [3, 4, 2, 6, 2, 4, 6, 4, 5, 6])
  | 231 => some (Sum.inr [1, 5, 0, 4, 5, 6, 4, 6, 5, 4])
  | 232 => some (Sum.inr [3, 4, 2, 3, 4, 6, 5, 6, 4, 6])
  | 233 => some (Sum.inr [6, 1, 3, 6, 5, 0, 6, 4, 6, 5])
  | 234 => some (Sum.inr [3, 2, 5, 3, 5, 6, 4, 6, 5, 6])
  | 235 => some (Sum.inr [6, 3, 4, 5, 1, 5, 6, 4, 6, 5])
  | 236 => some (Sum.inr [6, 5, 6, 1, 6, 5, 6, 2, 6, 4])
  | 237 => some (Sum.inr [1, 4, 6, 4, 5, 6, 4, 6, 5, 6])
  | 238 => some (Sum.inr [4, 5, 6, 5, 0, 6, 4, 6, 5, 6])
  | 239 => some (Sum.inr [3, 6, 4, 5, 6, 4, 6, 5, 4, 6])
  | 240 => some (Sum.inr [5, 6, 4, 6, 5, 4, 5, 6, 3, 6])
  | 241 => some (Sum.inr [0, 3, 6, 2, 1, 5, 3, 6, 0, 4, 2])
  | 242 => some (Sum.inr [5, 6, 5, 3, 4, 0, 5, 1, 0, 2, 1])
  | 243 => some (Sum.inr [6, 3, 0, 6, 4, 5, 0, 1, 5, 0, 2])
  | 244 => some (Sum.inr [6, 2, 0, 3, 2, 1, 6, 1, 4, 6, 5])
  | 245 => some (Sum.inr [6, 3, 2, 6, 4, 2, 6, 3, 4, 1, 0])
  | 246 => some (Sum.inr [2, 0, 4, 3, 0, 1, 6, 3, 6, 5, 6])
  | 247 => some (Sum.inr [2, 6, 0, 2, 6, 1, 6, 5, 6, 1, 4])
  | 248 => some (Sum.inr [2, 3, 2, 6, 3, 0, 3, 6, 5, 6, 4])
  | 249 => some (Sum.inr [1, 5, 6, 3, 6, 0, 1, 2, 6, 4, 6])
  | 250 => some (Sum.inr [2, 6, 5, 2, 3, 1, 3, 6, 5, 6, 4])
  | 251 => some (Sum.inr [0, 4, 5, 1, 0, 4, 5, 6, 4, 6, 5])
  | 252 => some (Sum.inr [6, 4, 2, 4, 0, 4, 6, 4, 5, 3, 5])
  | 253 => some (Sum.inr [1, 0, 5, 1, 5, 6, 5, 3, 6, 5, 6])
  | 254 => some (Sum.inr [2, 1, 4, 1, 6, 5, 6, 4, 6, 5, 6])
  | 255 => some (Sum.inr [5, 2, 6, 1, 2, 6, 5, 6, 4, 5, 6])
  | 256 => some (Sum.inr [3, 0, 6, 0, 5, 6, 4, 6, 5, 4, 6])
  | 257 => some (Sum.inr [3, 4, 1, 4, 6, 3, 6, 5, 6, 4, 6])
  | 258 => some (Sum.inr [0, 6, 4, 3, 4, 6, 5, 4, 5, 6, 5])
  | 259 => some (Sum.inr [0, 6, 1, 6, 5, 6, 4, 6, 5, 4, 6])
  | 260 => some (Sum.inr [4, 6, 0, 6, 4, 5, 4, 6, 4, 5, 6])
  | 261 => some (Sum.inr [2, 4, 5, 6, 5, 4, 6, 5, 6, 4, 6])
  | 262 => some (Sum.inr [5, 2, 5, 6, 5, 4, 6, 5, 6, 4, 6])
  | 263 => some (Sum.inr [4, 3, 6, 4, 6, 5, 6, 4, 5, 6, 5])
  | 264 => some (Sum.inr [5, 4, 5, 6, 3, 6, 5, 6, 4, 5, 6])
  | 265 => some (Sum.inr [4, 5, 6, 5, 4, 6, 5, 6, 4, 6, 5])
  | 266 => some (Sum.inr [3, 4, 3, 0, 1, 2, 5, 0, 6, 4, 3, 6])
  | 267 => some (Sum.inr [3, 0, 5, 1, 6, 5, 3, 6, 0, 3, 1, 4])
  | 268 => some (Sum.inr [3, 4, 2, 5, 0, 4, 5, 3, 0, 4, 3, 6])
  | 269 => some (Sum.inr [6, 4, 0, 1, 4, 6, 5, 4, 0, 1, 5, 3])
  | 270 => some (Sum.inr [0, 6, 2, 6, 3, 6, 0, 2, 6, 3, 5, 3])
  | 271 => some (Sum.inr [6, 5, 2, 1, 3, 5, 3, 2, 4, 5, 6, 3])
  | 272 => some (Sum.inr [0, 4, 3, 6, 4, 5, 1, 3, 5, 6, 2, 5])
  | 273 => some (Sum.inr [1, 6, 2, 6, 4, 3, 6, 3, 4, 2, 6, 4])
  | 274 => some (Sum.inr [0, 4, 5, 6, 1, 0, 1, 6, 5, 6, 4, 6])
  | 275 => some (Sum.inr [1, 4, 1, 6, 4, 6, 1, 6, 5, 3, 4, 6])
  | 276 => some (Sum.inr [6, 5, 4, 1, 5, 2, 1, 4, 6, 5, 6, 4])
  | 277 => some (Sum.inr [1, 5, 4, 5, 6, 5, 4, 6, 3, 1, 3, 6])
  | 278 => some (Sum.inr [6, 2, 5, 6, 2, 1, 5, 6, 4, 6, 5, 4])
  | 279 => some (Sum.inr [2, 5, 6, 1, 0, 6, 5, 6, 4, 5, 6, 5])
  | 280 => some (Sum.inr [0, 3, 6, 2, 4, 5, 6, 5, 4, 6, 5, 6])
  | 281 => some (Sum.inr [6, 1, 0, 4, 6, 4, 5, 6, 5, 4, 6, 5])
  | 282 => some (Sum.inr [2, 3, 4, 6, 3, 6, 5, 6, 4, 5, 6, 5])
  | 283 => some (Sum.inr [1, 6, 3, 4, 6, 4, 5, 6, 3, 6, 5, 6])
  | 284 => some (Sum.inr [3, 0, 5, 6, 5, 4, 5, 6, 4, 6, 5, 6])
  | 285 => some (Sum.inr [2, 6, 3, 5, 6, 5, 4, 6, 5, 6, 4, 6])
  | 286 => some (Sum.inr [1, 6, 5, 4, 6, 5, 6, 4, 6, 5, 4, 6])
  | 287 => some (Sum.inr [6, 5, 3, 5, 6, 4, 6, 3, 6, 5, 6, 4])
  | 288 => some (Sum.inr [3, 6, 4, 6, 3, 6, 5, 6, 4, 6, 5, 6])
  | 289 => some (Sum.inr [3, 6, 5, 6, 4, 5, 6, 5, 4, 6, 5, 6])
  | 290 => some (Sum.inr [1, 0, 3, 4, 6, 2, 3, 5, 0, 1, 6, 5, 6])
  | 291 => some (Sum.inr [0, 2, 3, 5, 2, 5, 6, 0, 2, 6, 5, 6, 3])
  | 292 => some (Sum.inr [0, 1, 0, 5, 3, 1, 0, 5, 6, 4, 6, 5, 6])
  | 293 => some (Sum.inr [2, 5, 4, 0, 5, 1, 2, 5, 3, 6, 3, 5, 6])
  | 294 => some (Sum.inr [0, 3, 1, 4, 5, 1, 0, 4, 6, 5, 6, 4, 6])
  | 295 => some (Sum.inr [2, 3, 6, 1, 2, 0, 5, 6, 5, 3, 6, 4, 6])
  | 296 => some (Sum.inr [1, 5, 6, 2, 3, 4, 1, 5, 3, 4, 5, 6, 5])
  | 297 => some (Sum.inr [6, 3, 6, 5, 2, 4, 2, 5, 4, 1, 6, 3, 5])
  | 298 => some (Sum.inr [2, 5, 2, 1, 2, 6, 4, 5, 6, 4, 6, 5, 6])
  | 299 => some (Sum.inr [3, 1, 2, 4, 6, 0, 6, 4, 6, 5, 4, 5, 6])
  | 300 => some (Sum.inr [6, 4, 3, 1, 5, 2, 5, 4, 5, 6, 5, 3, 5])
  | 301 => some (Sum.inr [1, 2, 3, 6, 0, 6, 4, 6, 5, 6, 4, 5, 6])
  | 302 => some (Sum.inr [4, 0, 5, 6, 0, 6, 3, 5, 3, 6, 5, 4, 6])
  | 303 => some (Sum.inr [0, 6, 0, 3, 6, 3, 5, 6, 4, 6, 5, 6, 4])
  | 304 => some (Sum.inr [0, 4, 5, 3, 4, 6, 4, 5, 6, 4, 6, 5, 4])
  | 305 => some (Sum.inr [4, 5, 0, 1, 6, 4, 5, 6, 5, 4, 6, 5, 6])
  | 306 => some (Sum.inr [3, 2, 3, 6, 5, 4, 6, 5, 6, 4, 5, 6, 5])
  | 307 => some (Sum.inr [0, 5, 4, 5, 3, 6, 5, 6, 4, 6, 5, 4, 6])
  | 308 => some (Sum.inr [3, 4, 6, 5, 3, 4, 6, 3, 6, 5, 6, 4, 6])
  | 309 => some (Sum.inr [2, 4, 6, 5, 6, 3, 5, 6, 5, 4, 6, 5, 6])
  | 310 => some (Sum.inr [5, 3, 6, 3, 5, 6, 5, 3, 6, 5, 6, 4, 6])
  | 311 => some (Sum.inr [5, 3, 4, 6, 5, 6, 3, 6, 5, 6, 4, 5, 6])
  | 312 => some (Sum.inr [5, 3, 6, 5, 6, 4, 5, 4, 6, 5, 6, 4, 6])
  | 313 => some (Sum.inr [4, 6, 4, 5, 6, 4, 6, 5, 6, 4, 5, 6, 5])
  | 314 => some (Sum.inr [3, 5, 0, 4, 5, 2, 5, 6, 3, 4, 3, 1, 6, 0])
  | 315 => some (Sum.inr [0, 3, 0, 1, 6, 2, 5, 1, 5, 4, 6, 4, 5, 6])
  | 316 => some (Sum.inr [3, 1, 0, 2, 1, 3, 4, 6, 5, 4, 5, 6, 4, 6])
  | 317 => some (Sum.inr [4, 1, 6, 1, 0, 5, 4, 1, 3, 6, 3, 5, 6, 5])
  | 318 => some (Sum.inr [2, 4, 6, 4, 3, 2, 6, 3, 1, 6, 4, 5, 3, 5])
  | 319 => some (Sum.inr [6, 3, 5, 4, 5, 0, 1, 3, 1, 6, 5, 3, 6, 4])
  | 320 => some (Sum.inr [1, 2, 5, 2, 6, 0, 4, 5, 3, 6, 5, 6, 4, 6])
  | 321 => some (Sum.inr [5, 2, 6, 2, 0, 2, 6, 3, 4, 6, 5, 6, 4, 6])
  | 322 => some (Sum.inr [1, 0, 6, 3, 2, 5, 2, 6, 5, 6, 4, 6, 5, 6])
  | 323 => some (Sum.inr [3, 4, 0, 4, 2, 5, 0, 6, 5, 6, 4, 6, 5, 6])
  | 324 => some (Sum.inr [3, 4, 1, 6, 3, 2, 3, 6, 4, 6, 5, 6, 4, 6])
  | 325 => some (Sum.inr [1, 6, 3, 1, 2, 6, 5, 4, 6, 5, 6, 4, 6, 5])
  | 326 => some (Sum.inr [2, 4, 2, 3, 4, 6, 5, 4, 5, 6, 4, 6, 5, 6])
  | 327 => some (Sum.inr [2, 3, 6, 0, 5, 3, 6, 4, 6, 5, 6, 4, 5, 6])
  | 328 => some (Sum.inr [3, 4, 6, 4, 5, 6, 0, 3, 4, 6, 4, 5, 6, 5])
  | 329 => some (Sum.inr [3, 5, 4, 5, 3, 4, 5, 6, 3, 6, 4, 5, 6, 4])
  | 330 => some (Sum.inr [4, 6, 5, 1, 3, 6, 5, 4, 5, 6, 4, 6, 3, 6])
  | 331 => some (Sum.inr [6, 5, 6, 3, 1, 5, 6, 3, 6, 4, 5, 6, 5, 4])
  | 332 => some (Sum.inr [6, 0, 6, 4, 3, 5, 6, 3, 6, 5, 6, 4, 6, 5])
  | 333 => some (Sum.inr [6, 5, 2, 6, 4, 6, 5, 6, 3, 4, 6, 5, 6, 4])
  | 334 => some (Sum.inr [5, 4, 6, 2, 5, 6, 5, 4, 6, 5, 6, 4, 5, 6])
  | 335 => some (Sum.inr [3, 5, 6, 5, 4, 6, 3, 6, 5, 6, 4, 5, 6, 5])
  | 336 => some (Sum.inr [3, 6, 4, 5, 6, 5, 4, 6, 5, 6, 4, 5, 6, 5])
  | 337 => some (Sum.inr [6, 5, 4, 5, 6, 4, 6, 5, 6, 3, 6, 5, 6, 4])
  | 338 => some (Sum.inr [5, 2, 0, 6, 2, 1, 3, 1, 6, 5, 3, 5, 6, 5, 4])
  | 339 => some (Sum.inr [4, 6, 3, 4, 2, 3, 6, 3, 1, 4, 2, 5, 4, 3, 6])
  | 340 => some (Sum.inr [2, 6, 3, 5, 3, 1, 2, 0, 3, 4, 6, 5, 6, 4, 6])
  | 341 => some (Sum.inr [6, 2, 0, 5, 4, 3, 6, 1, 2, 3, 6, 4, 5, 6, 4])
  | 342 => some (Sum.inr [4, 5, 3, 1, 3, 2, 6, 1, 5, 2, 6, 4, 6, 5, 6])
  | 343 => some (Sum.inr [2, 1, 3, 0, 6, 2, 3, 6, 5, 6, 4, 6, 5, 4, 6])
  | 344 => some (Sum.inr [5, 0, 1, 2, 3, 2, 6, 5, 6, 4, 5, 6, 5, 4, 6])
  | 345 => some (Sum.inr [0, 3, 4, 2, 3, 2, 5, 6, 5, 4, 6, 5, 6, 4, 6])
  | 346 => some (Sum.inr [3, 2, 5, 2, 6, 5, 3, 4, 5, 4, 3, 4, 6, 5, 6])
  | 347 => some (Sum.inr [0, 5, 4, 6, 4, 5, 6, 5, 4, 5, 0, 6, 5, 1, 4])
  | 348 => some (Sum.inr [2, 1, 6, 3, 0, 6, 3, 6, 5, 6, 4, 6, 5, 4, 6])
  | 349 => some (Sum.inr [3, 4, 2, 6, 5, 6, 1, 5, 4, 5, 3, 5, 6, 4, 6])
  | 350 => some (Sum.inr [2, 5, 3, 5, 6, 5, 2, 6, 3, 6, 5, 4, 6, 3, 6])
  | 351 => some (Sum.inr [5, 4, 5, 6, 0, 5, 4, 6, 1, 6, 4, 3, 6, 4, 6])
  | 352 => some (Sum.inr [1, 3, 6, 1, 5, 6, 5, 3, 6, 5, 6, 4, 5, 6, 5])
  | 353 => some (Sum.inr [3, 6, 5, 2, 0, 5, 6, 5, 4, 5, 6, 4, 6, 5, 6])
  | 354 => some (Sum.inr [3, 5, 3, 2, 5, 6, 5, 3, 6, 5, 6, 4, 6, 5, 6])
  | 355 => some (Sum.inr [4, 6, 5, 4, 3, 0, 6, 5, 6, 4, 5, 4, 6, 5, 6])
  | 356 => some (Sum.inr [0, 5, 3, 5, 6, 5, 4, 6, 5, 6, 4, 6, 5, 4, 6])
  | 357 => some (Sum.inr [6, 4, 0, 6, 3, 6, 5, 6, 4, 5, 6, 5, 4, 6, 5])
  | 358 => some (Sum.inr [4, 3, 4, 5, 6, 5, 4, 6, 4, 5, 6, 4, 6, 5, 6])
  | 359 => some (Sum.inr [5, 6, 1, 4, 3, 6, 2, 6, 0, 4, 0, 1, 3, 4, 6, 3])
  | 360 => some (Sum.inr [4, 3, 6, 4, 6, 5, 6, 4, 5, 6, 5, 4, 6, 5, 6])
  | 361 => some (Sum.inr [3, 5, 6, 4, 6, 5, 6, 4, 5, 6, 5, 4, 6, 5, 6])
  | 362 => some (Sum.inr [6, 1, 2, 1, 5, 1, 2, 5, 1, 6, 4, 5, 6, 4, 6, 5])
  | 363 => some (Sum.inr [3, 6, 0, 5, 4, 3, 5, 2, 5, 1, 0, 3, 6, 5, 4, 6])
  | 364 => some (Sum.inr [4, 1, 3, 2, 4, 6, 2, 5, 0, 3, 6, 5, 4, 5, 6, 5])
  | 365 => some (Sum.inr [1, 6, 0, 2, 5, 2, 1, 6, 0, 6, 5, 6, 4, 6, 5, 6])
  | 366 => some (Sum.inr [3, 0, 6, 0, 1, 0, 5, 4, 5, 3, 5, 6, 4, 6, 5, 6])
  | 367 => some (Sum.inr [4, 2, 3, 1, 6, 3, 5, 1, 5, 4, 5, 6, 5, 3, 5, 6])
  | 368 => some (Sum.inr [2, 6, 0, 4, 5, 3, 4, 1, 0, 6, 5, 6, 4, 6, 5, 6])
  | 369 => some (Sum.inr [6, 4, 6, 1, 3, 1, 2, 3, 6, 3, 5, 6, 5, 4, 6, 5])
  | 370 => some (Sum.inr [1, 6, 4, 1, 3, 1, 5, 3, 6, 4, 6, 5, 6, 4, 5, 6])
  | 371 => some (Sum.inr [6, 2, 0, 4, 2, 3, 6, 4, 5, 6, 5, 4, 6, 5, 6, 4])
  | 372 => some (Sum.inr [2, 1, 6, 5, 0, 6, 5, 4, 2, 6, 5, 6, 4, 6, 5, 6])
  | 373 => some (Sum.inr [0, 1, 6, 4, 2, 6, 5, 3, 6, 5, 4, 6, 5, 6, 4, 6])
  | 374 => some (Sum.inr [4, 5, 0, 6, 4, 0, 3, 4, 6, 5, 6, 4, 6, 5, 4, 6])
  | 375 => some (Sum.inr [3, 5, 0, 2, 3, 6, 5, 6, 4, 5, 6, 5, 4, 6, 5, 6])
  | 376 => some (Sum.inr [3, 0, 4, 6, 3, 4, 5, 6, 4, 5, 4, 6, 5, 6, 4, 6])
  | 377 => some (Sum.inr [6, 5, 2, 6, 5, 0, 4, 6, 5, 6, 3, 5, 6, 5, 4, 5])
  | 378 => some (Sum.inr [5, 6, 4, 6, 5, 2, 3, 5, 3, 6, 5, 6, 4, 5, 4, 6])
  | 379 => some (Sum.inr [5, 1, 3, 6, 4, 5, 6, 5, 4, 5, 6, 4, 6, 5, 6, 4])
  | _ => none

def checkBaseEntry (n : ℕ) : Bool :=
  match baseCase n with
  | some (Sum.inl w) => decide (w.length = n) && isCircSqFreeBool w
  | some (Sum.inr u) =>
      decide (3 ≤ u.length) && decide (20 * u.length + (u.map extraLen).sum = n) &&
        isCircSqFreeBool u
  | none => false

lemma checkBase_c0 : ∀ b : Fin 10, 18 + b.val < 380 → checkBaseEntry (18 + b.val) = true := by decide
lemma checkBase_c1 : ∀ b : Fin 10, 28 + b.val < 380 → checkBaseEntry (28 + b.val) = true := by decide
lemma checkBase_c2 : ∀ b : Fin 10, 38 + b.val < 380 → checkBaseEntry (38 + b.val) = true := by decide
lemma checkBase_c3 : ∀ b : Fin 10, 48 + b.val < 380 → checkBaseEntry (48 + b.val) = true := by decide
lemma checkBase_c4 : ∀ b : Fin 10, 58 + b.val < 380 → checkBaseEntry (58 + b.val) = true := by decide
lemma checkBase_c5 : ∀ b : Fin 10, 68 + b.val < 380 → checkBaseEntry (68 + b.val) = true := by decide
lemma checkBase_c6 : ∀ b : Fin 10, 78 + b.val < 380 → checkBaseEntry (78 + b.val) = true := by decide
lemma checkBase_c7 : ∀ b : Fin 10, 88 + b.val < 380 → checkBaseEntry (88 + b.val) = true := by decide
lemma checkBase_c8 : ∀ b : Fin 10, 98 + b.val < 380 → checkBaseEntry (98 + b.val) = true := by decide
lemma checkBase_c9 : ∀ b : Fin 10, 108 + b.val < 380 → checkBaseEntry (108 + b.val) = true := by decide
def word121 : List (Fin 3) :=
  [0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 1, 2, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2,
   0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 2, 0, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2,
   1, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 2, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1,
   0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]

lemma word121_len : word121.length = 121 := by rfl

lemma word121_h1 : noSquareSteps 61 60 (word121 ++ word121) = true := by decide

lemma word121_h2 : noSquareSteps 60 60 ((word121 ++ word121).drop 61) = true := by decide

lemma circSqFree_of_two_halves {α : Type*} [DecidableEq α] (w : List α)
    (hw : 0 < w.length) (m : ℕ) (hm : m ≤ w.length)
    (h1 : noSquareSteps m (w.length / 2) (w ++ w) = true)
    (h2 : noSquareSteps (w.length - m) (w.length / 2) ((w ++ w).drop m) = true) :
    CircSqFree w := by
  rw [circSqFree_iff_getElem w hw]
  intro start d hstart hd h2d
  by_contra hne
  push Not at hne
  have hfalse : eqPrefix d ((w ++ w).drop start) ((w ++ w).drop (start + d)) = false := by
    by_cases hsm : start < m
    · exact noSquareSteps_eq_true m (w.length / 2) (w ++ w) h1 start d hsm hd (by omega)
    · have hrec := noSquareSteps_eq_true (w.length - m) (w.length / 2) ((w ++ w).drop m) h2
        (start - m) d (by omega) hd (by omega)
      simp only [List.drop_drop] at hrec
      have ha : m + (start - m) = start := by omega
      have hb : m + (start - m + d) = start + d := by omega
      simpa only [ha, hb] using hrec
  have htrue : eqPrefix d ((w ++ w).drop start) ((w ++ w).drop (start + d)) = true := by
    rw [eqPrefix_eq_true]
    refine ⟨by simp; omega, by simp; omega, ?_⟩
    intro j hj1 hj2 hjd
    have hget : ∀ k : ℕ, (hk : k < 2 * w.length) →
        (w ++ w)[k]'(by simp; omega) = w[k % w.length]'(Nat.mod_lt _ hw) := by
      intro k hk
      by_cases hlt : k < w.length
      · rw [List.getElem_append_left hlt]
        simp [Nat.mod_eq_of_lt hlt]
      · rw [List.getElem_append_right (by omega)]
        have hsub : k % w.length = k - w.length := by
          have : k = w.length + (k - w.length) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        simp [hsub]
    simp only [List.getElem_drop]
    rw [hget (start + j) (by omega), hget (start + d + j) (by omega)]
    exact hne j hjd
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

lemma checkBase_c10 : ∀ b : Fin 10, 118 + b.val < 380 → 118 + b.val ≠ 121 →
    checkBaseEntry (118 + b.val) = true := by decide
lemma checkBase_c11 : ∀ b : Fin 10, 128 + b.val < 380 → checkBaseEntry (128 + b.val) = true := by decide
lemma checkBase_c12 : ∀ b : Fin 10, 138 + b.val < 380 → checkBaseEntry (138 + b.val) = true := by decide
lemma checkBase_c13 : ∀ b : Fin 10, 148 + b.val < 380 → checkBaseEntry (148 + b.val) = true := by decide
lemma checkBase_c14 : ∀ b : Fin 10, 158 + b.val < 380 → checkBaseEntry (158 + b.val) = true := by decide
lemma checkBase_c15 : ∀ b : Fin 10, 168 + b.val < 380 → checkBaseEntry (168 + b.val) = true := by decide
lemma checkBase_c16 : ∀ b : Fin 10, 178 + b.val < 380 → checkBaseEntry (178 + b.val) = true := by decide
lemma checkBase_c17 : ∀ b : Fin 10, 188 + b.val < 380 → checkBaseEntry (188 + b.val) = true := by decide
lemma checkBase_c18 : ∀ b : Fin 10, 198 + b.val < 380 → checkBaseEntry (198 + b.val) = true := by decide
lemma checkBase_c19 : ∀ b : Fin 10, 208 + b.val < 380 → checkBaseEntry (208 + b.val) = true := by decide
lemma checkBase_c20 : ∀ b : Fin 10, 218 + b.val < 380 → checkBaseEntry (218 + b.val) = true := by decide
lemma checkBase_c21 : ∀ b : Fin 10, 228 + b.val < 380 → checkBaseEntry (228 + b.val) = true := by decide
lemma checkBase_c22 : ∀ b : Fin 10, 238 + b.val < 380 → checkBaseEntry (238 + b.val) = true := by decide
lemma checkBase_c23 : ∀ b : Fin 10, 248 + b.val < 380 → checkBaseEntry (248 + b.val) = true := by decide
lemma checkBase_c24 : ∀ b : Fin 10, 258 + b.val < 380 → checkBaseEntry (258 + b.val) = true := by decide
lemma checkBase_c25 : ∀ b : Fin 10, 268 + b.val < 380 → checkBaseEntry (268 + b.val) = true := by decide
lemma checkBase_c26 : ∀ b : Fin 10, 278 + b.val < 380 → checkBaseEntry (278 + b.val) = true := by decide
lemma checkBase_c27 : ∀ b : Fin 10, 288 + b.val < 380 → checkBaseEntry (288 + b.val) = true := by decide
lemma checkBase_c28 : ∀ b : Fin 10, 298 + b.val < 380 → checkBaseEntry (298 + b.val) = true := by decide
lemma checkBase_c29 : ∀ b : Fin 10, 308 + b.val < 380 → checkBaseEntry (308 + b.val) = true := by decide
lemma checkBase_c30 : ∀ b : Fin 10, 318 + b.val < 380 → checkBaseEntry (318 + b.val) = true := by decide
lemma checkBase_c31 : ∀ b : Fin 10, 328 + b.val < 380 → checkBaseEntry (328 + b.val) = true := by decide
lemma checkBase_c32 : ∀ b : Fin 10, 338 + b.val < 380 → checkBaseEntry (338 + b.val) = true := by decide
lemma checkBase_c33 : ∀ b : Fin 10, 348 + b.val < 380 → checkBaseEntry (348 + b.val) = true := by decide
lemma checkBase_c34 : ∀ b : Fin 10, 358 + b.val < 380 → checkBaseEntry (358 + b.val) = true := by decide
lemma checkBase_c35 : ∀ b : Fin 10, 368 + b.val < 380 → checkBaseEntry (368 + b.val) = true := by decide
lemma checkBase_c36 : ∀ b : Fin 10, 378 + b.val < 380 → checkBaseEntry (378 + b.val) = true := by decide

lemma checkBase_all (n : ℕ) (h18 : 18 ≤ n) (hlt : n < 380) (hne121 : n ≠ 121) :
    checkBaseEntry n = true := by
  set q := (n - 18) / 10
  set r := (n - 18) % 10
  have hq : q < 37 := by omega
  have hr : r < 10 := by omega
  have hn : 18 + 10 * q + r = n := by omega
  rw [← hn]
  interval_cases q
  · exact checkBase_c0 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c1 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c2 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c3 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c4 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c5 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c6 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c7 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c8 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c9 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c10 ⟨r, hr⟩ (by dsimp; omega) (by dsimp; omega)
  · exact checkBase_c11 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c12 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c13 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c14 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c15 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c16 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c17 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c18 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c19 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c20 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c21 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c22 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c23 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c24 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c25 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c26 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c27 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c28 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c29 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c30 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c31 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c32 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c33 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c34 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c35 ⟨r, hr⟩ (by dsimp; omega)
  · exact checkBase_c36 ⟨r, hr⟩ (by dsimp; omega)

lemma exists_circSqFree_lt_380 (n : ℕ) (h18 : 18 ≤ n) (hlt : n < 380) :
    ∃ w : List (Fin 3), w.length = n ∧ CircSqFree w := by
  by_cases h121 : n = 121
  · subst h121
    exact ⟨word121, word121_len,
      circSqFree_of_two_halves word121 (by rw [word121_len]; omega) 61
        (by rw [word121_len]; omega) (by rw [word121_len]; exact word121_h1)
        (by rw [word121_len]; exact word121_h2)⟩
  have hc := checkBase_all n h18 hlt h121
  unfold checkBaseEntry at hc
  cases hbc : baseCase n with
  | none => rw [hbc] at hc; exact Bool.noConfusion hc
  | some s =>
    rw [hbc] at hc
    cases s with
    | inl w =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨hlen, hcsf⟩
      exact ⟨w, hlen, circSqFree_of_isCircSqFreeBool w (by omega) hcsf⟩
    | inr u =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨hu3, hmlen⟩, hcsf⟩
      have hu_csf : CircSqFree u := circSqFree_of_isCircSqFreeBool u (by omega) hcsf
      refine ⟨u.flatMap phi, ?_, circSqFree_morph u hu3 hu_csf⟩
      rw [flatMap_phi_length]
      exact hmlen

lemma count_zero_map_lift3 (w : List (Fin 3)) :
    (w.map lift3).count 0 = w.count 0 := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    fin_cases x <;> (simp only [List.map_cons, List.count_cons, ih]; rfl)

lemma exists_circSqFree (n : ℕ) (h18 : 18 ≤ n) :
    ∃ w : List (Fin 3), w.length = n ∧ CircSqFree w := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 380
    · exact exists_circSqFree_lt_380 n h18 hlt
    · set q : ℕ := if n % 20 = 1 then n / 20 - 1 else n / 20
      set r : ℕ := n - 20 * q
      have hq18 : 18 ≤ q := by
        dsimp [q]; split_ifs <;> omega
      have hqlt : q < n := by
        dsimp [q]; split_ifs <;> omega
      have hr22 : r < 22 := by
        dsimp [r, q]; split_ifs <;> omega
      have hrne1 : r ≠ 1 := by
        dsimp [r, q]; split_ifs <;> omega
      have hqr : 20 * q + r = n := by
        dsimp [r, q]; split_ifs <;> omega
      obtain ⟨u0, hu0len, hu0csf⟩ := ih q hqlt hq18
      obtain ⟨u1, hu1len, hu1csf, hu1cnt⟩ := exists_perm_count_zero u0 hu0csf
      set u7 : List (Fin 7) := u1.map lift3
      set rs : List (Fin 7) := reps20 r
      obtain ⟨hrslen, hrssum, hrsproj⟩ := reps20_spec ⟨r, hr22⟩ hrne1
      have hcnt7 : u7.count 0 = u1.count 0 := count_zero_map_lift3 u1
      have hrs_le : rs.length ≤ u7.count 0 := by
        dsimp [rs] at hrslen ⊢
        omega
      set u' : List (Fin 7) := replaceWith 0 u7 rs
      have hu'len : u'.length = q := by
        rw [replaceWith_length, List.length_map, hu1len, hu0len]
      have hu'proj : u'.map proj0 = u1 := by
        rw [replaceWith_map proj0 0 u7 rs hrsproj]
        simp [u7, List.map_map, Function.comp_def, proj0_lift3]
      have hu'csf : CircSqFree u' := circSqFree_of_map proj0 u' (by rw [hu'proj]; exact hu1csf)
      have hu7extra : (u7.map extraLen).sum = 0 := by
        simp [u7, List.map_map, Function.comp_def, extraLen_lift3]
      have hmlen : (u'.flatMap phi).length = n := by
        rw [flatMap_phi_length, hu'len, replaceWith_extraLen_sum 0 rfl u7 rs hrs_le,
          hu7extra, Nat.zero_add, hrssum, hqr]
      exact ⟨u'.flatMap phi, hmlen, circSqFree_morph u' (by omega) hu'csf⟩

lemma cnt_le (n : ℕ) (w : List (Fin 3)) : cnt n w ≤ n := by
  unfold cnt
  calc
    {i : ℕ | i < n ∧ IsSqFree (w.rotate i)}.ncard
      ≤ (Finset.range n : Set ℕ).ncard := by
        apply Set.ncard_le_ncard
        · intro i hi
          simp [hi.1]
        · exact (Finset.range n).finite_toSet
    _ = n := by
        rw [Set.ncard_coe_finset, Finset.card_range]

lemma cnt_eq_of_circSqFree (n : ℕ) (w : List (Fin 3)) (hw : CircSqFree w) :
    cnt n w = n := by
  unfold cnt
  have heq : {i : ℕ | i < n ∧ IsSqFree (w.rotate i)} = (Finset.range n : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, and_iff_left_iff_imp]
    intro _
    exact hw i
  rw [heq, Set.ncard_coe_finset, Finset.card_range]

end OMA.P_oeis_a321168

theorem OMA.solution : type_of% @OMA.S_oeis_a321168.main := by
  intro n h18
  obtain ⟨w, hwlen, hwcsf⟩ := OMA.P_oeis_a321168.exists_circSqFree n h18
  have hmem : n ∈ {k : ℕ | ∃ w : List (Fin 3), w.length = n ∧ k = OMA.S_oeis_a321168.cnt n w} :=
    ⟨w, hwlen, (OMA.P_oeis_a321168.cnt_eq_of_circSqFree n w hwcsf).symm⟩
  have hle : ∀ k ∈ {k : ℕ | ∃ w : List (Fin 3), w.length = n ∧ k = OMA.S_oeis_a321168.cnt n w},
      k ≤ n := by
    rintro k ⟨v, _, rfl⟩
    exact OMA.P_oeis_a321168.cnt_le n v
  exact IsGreatest.csSup_eq ⟨hmem, hle⟩
