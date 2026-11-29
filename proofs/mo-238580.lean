import OMAStatements.S_mo_238580
import Mathlib

namespace OMA.P_mo_238580

open OMA.S_mo_238580

section general

variable {α : Type*}

theorem snoc : ∀ (m : ℕ) (U V : List α),
    EditsIn (m + 1) U V ↔ ∃ W, EditsIn m U W ∧ OneEdit W V
  | 0, U, V => by
    simp only [EditsIn]
    constructor
    · rintro ⟨W, h1, rfl⟩
      exact ⟨U, rfl, h1⟩
    · rintro ⟨W, rfl, h1⟩
      exact ⟨V, h1, rfl⟩
  | m + 1, U, V => by
    show (∃ W, OneEdit U W ∧ EditsIn (m + 1) W V) ↔
      ∃ W', (∃ W, OneEdit U W ∧ EditsIn m W W') ∧ OneEdit W' V
    constructor
    · rintro ⟨W, h1, h2⟩
      obtain ⟨W', h3, h4⟩ := (snoc m W V).1 h2
      exact ⟨W', ⟨W, h1, h3⟩, h4⟩
    · rintro ⟨W', ⟨W, h1, h3⟩, h4⟩
      exact ⟨W, h1, (snoc m W V).2 ⟨W', h3, h4⟩⟩

theorem oneEdit_length {U V : List α} (h : OneEdit U V) : V.length ≤ U.length + 1 := by
  rcases h with ⟨a, b, c, rfl, rfl⟩ | ⟨a, b, c, rfl, rfl⟩ | ⟨a, b, c, d, rfl, rfl⟩ <;>
    simp <;> omega

theorem editsIn_length : ∀ (m : ℕ) (U V : List α), EditsIn m U V → V.length ≤ U.length + m
  | 0, U, V, h => by
    simp only [EditsIn] at h
    subst h
    simp
  | m + 1, U, V, h => by
    obtain ⟨W, h1, h2⟩ := h
    have := editsIn_length m W V h2
    have := oneEdit_length h1
    omega

theorem toNil : ∀ U : List α, EditsIn U.length U []
  | [] => rfl
  | c :: U => ⟨U, Or.inr (Or.inl ⟨[], U, c, rfl, rfl⟩), toNil U⟩

theorem fromNil : ∀ V : List α, EditsIn V.length [] V
  | [] => rfl
  | c :: V => (snoc V.length [] (c :: V)).2 ⟨V, fromNil V, Or.inl ⟨[], V, c, rfl, rfl⟩⟩

theorem trans : ∀ (m m' : ℕ) (U W V : List α), EditsIn m U W → EditsIn m' W V →
    EditsIn (m' + m) U V
  | 0, m', U, W, V, h1, h2 => by
    simp only [EditsIn] at h1
    subst h1
    simpa using h2
  | m + 1, m', U, W, V, h1, h2 => by
    obtain ⟨W1, h3, h4⟩ := h1
    exact ⟨W1, h3, trans m m' W1 W V h4 h2⟩

theorem lev_le_iff (U V : List α) (k : ℕ) : lev U V ≤ k ↔ ∃ m ≤ k, EditsIn m U V := by
  constructor
  · intro h
    have hne : {m : ℕ | EditsIn m U V}.Nonempty :=
      ⟨V.length + U.length, trans _ _ U [] V (toNil U) (fromNil V)⟩
    exact ⟨lev U V, h, Nat.sInf_mem hne⟩
  · rintro ⟨m, hm, h⟩
    exact le_trans (Nat.sInf_le h) hm

theorem oneEdit_nil (x : List α) : OneEdit [] x ↔ ∃ c, x = [c] := by
  constructor
  · rintro (⟨a, b, c, h1, rfl⟩ | ⟨a, b, c, h1, rfl⟩ | ⟨a, b, c, d, h1, rfl⟩)
    · rw [eq_comm, List.append_eq_nil_iff] at h1
      obtain ⟨rfl, rfl⟩ := h1
      exact ⟨c, rfl⟩
    · simp at h1
    · simp at h1
  · rintro ⟨c, rfl⟩
    exact Or.inl ⟨[], [], c, rfl, rfl⟩

theorem oneEdit_cons (c : α) (w x : List α) :
    OneEdit (c :: w) x ↔ x = w ∨ (∃ d, x = d :: c :: w) ∨ (∃ d, x = d :: w) ∨
      ∃ y, OneEdit w y ∧ x = c :: y := by
  constructor
  · rintro (⟨a, b, d, h1, rfl⟩ | ⟨a, b, d, h1, rfl⟩ | ⟨a, b, d, e, h1, rfl⟩)
    · rcases a with _ | ⟨a0, a⟩
      · simp at h1
        subst h1
        exact Or.inr (Or.inl ⟨d, rfl⟩)
      · simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inr (Or.inr (Or.inr ⟨a ++ d :: b, Or.inl ⟨a, b, d, rfl, rfl⟩, rfl⟩))
    · rcases a with _ | ⟨a0, a⟩
      · simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inl rfl
      · simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inr (Or.inr (Or.inr ⟨a ++ b, Or.inr (Or.inl ⟨a, b, d, rfl, rfl⟩), rfl⟩))
    · rcases a with _ | ⟨a0, a⟩
      · simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inr (Or.inr (Or.inl ⟨e, rfl⟩))
      · simp at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact Or.inr (Or.inr (Or.inr ⟨a ++ e :: b, Or.inr (Or.inr ⟨a, b, d, e, rfl, rfl⟩), rfl⟩))
  · rintro (rfl | ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨y, h, rfl⟩)
    · exact Or.inr (Or.inl ⟨[], x, c, rfl, rfl⟩)
    · exact Or.inl ⟨[], c :: w, d, rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨[], w, c, d, rfl, rfl⟩)
    · rcases h with ⟨a, b, d, rfl, rfl⟩ | ⟨a, b, d, rfl, rfl⟩ | ⟨a, b, d, e, rfl, rfl⟩
      · exact Or.inl ⟨c :: a, b, d, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨c :: a, b, d, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨c :: a, b, d, e, rfl, rfl⟩)

end general

/-- Binary code of a word, with a leading one bit. -/
def code : List (Fin 2) → ℕ
  | [] => 1
  | b :: w => 2 * code w + b.val

theorem code_pos : ∀ x : List (Fin 2), 1 ≤ code x
  | [] => le_refl 1
  | b :: w => by
    have := code_pos w
    simp only [code]
    omega

theorem code_inj : ∀ x y : List (Fin 2), code x = code y → x = y
  | [], [], _ => rfl
  | [], b :: w, h => by
    have := code_pos w
    simp only [code] at h
    omega
  | b :: w, [], h => by
    have := code_pos w
    simp only [code] at h
    omega
  | b :: w, b' :: w', h => by
    simp only [code] at h
    have hb := b.isLt
    have hb' := b'.isLt
    have h1 : code w = code w' := by omega
    have h2 : b = b' := Fin.ext (by omega)
    rw [code_inj w w' h1, h2]

/-- All one-edit neighbours of a binary word. -/
def nbrs : List (Fin 2) → List (List (Fin 2))
  | [] => [[0], [1]]
  | c :: w => [w, 0 :: c :: w, 1 :: c :: w, 0 :: w, 1 :: w] ++ (nbrs w).map (c :: ·)

theorem mem_nbrs : ∀ (w x : List (Fin 2)), x ∈ nbrs w ↔ OneEdit w x
  | [], x => by
    rw [oneEdit_nil]
    simp [nbrs, Fin.exists_fin_two]
  | c :: w, x => by
    rw [oneEdit_cons]
    simp only [nbrs, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      Fin.exists_fin_two, mem_nbrs w]
    constructor
    · rintro ((h | h | h | h | h | h) | ⟨y, hy, rfl⟩) <;> simp_all
    · rintro (h | (h | h) | (h | h) | ⟨y, hy, rfl⟩) <;> simp_all

def words : ℕ → List (List (Fin 2))
  | 0 => [[]]
  | L + 1 => (words L).flatMap (fun w => [0 :: w, 1 :: w])

theorem mem_words : ∀ (L : ℕ) (w : List (Fin 2)), w ∈ words L ↔ w.length = L
  | 0, w => by simp [words]
  | L + 1, [] => by simp [words]
  | L + 1, b :: w => by
    simp only [words, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨v, hv, h | h⟩ <;>
      · simp only [List.cons.injEq] at h
        rw [h.2]
        exact (mem_words L v).1 hv
    · intro h
      refine ⟨w, (mem_words L w).2 h, ?_⟩
      fin_cases b <;> simp

theorem nodup_words : ∀ L : ℕ, (words L).Nodup
  | 0 => by simp [words]
  | L + 1 => by
    rw [words, List.nodup_flatMap]
    refine ⟨fun w _ => by simp, ?_⟩
    refine (nodup_words L).imp ?_
    intro a b hab x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all

def allW : List (List (Fin 2)) := (List.range 11).flatMap words

theorem mem_allW (w : List (Fin 2)) : w ∈ allW ↔ w.length ≤ 10 := by
  simp only [allW, List.mem_flatMap, List.mem_range, mem_words]
  constructor
  · rintro ⟨L, hL, rfl⟩
    omega
  · intro h
    exact ⟨w.length, by omega, rfl⟩

theorem nodup_allW : allW.Nodup := by
  rw [allW, List.nodup_flatMap]
  refine ⟨fun L _ => nodup_words L, ?_⟩
  refine (List.nodup_range).imp ?_
  intro a b hab x hx hy
  rw [mem_words] at hx hy
  exact hab (hx.symm.trans hy)

def maskOf (l : List (List (Fin 2))) : ℕ := l.foldl (fun m x => m ||| 2 ^ (code x)) 0

theorem testBit_foldl : ∀ (l : List (List (Fin 2))) (m c : ℕ),
    (l.foldl (fun m x => m ||| 2 ^ (code x)) m).testBit c = true ↔
      m.testBit c = true ∨ ∃ x ∈ l, code x = c
  | [], m, c => by simp
  | x :: l, m, c => by
    rw [List.foldl_cons, testBit_foldl l, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
    tauto

theorem testBit_maskOf (l : List (List (Fin 2))) (c : ℕ) :
    (maskOf l).testBit c = true ↔ ∃ x ∈ l, code x = c := by
  rw [maskOf, testBit_foldl]
  simp

def nextMask (M : ℕ) : ℕ :=
  M ||| maskOf ((allW.filter (fun w => M.testBit (code w))).flatMap nbrs)

theorem testBit_nextMask (M : ℕ) (V : List (Fin 2)) :
    (nextMask M).testBit (code V) = true ↔ M.testBit (code V) = true ∨
      ∃ w, w.length ≤ 10 ∧ M.testBit (code w) = true ∧ OneEdit w V := by
  rw [nextMask, Nat.testBit_or, Bool.or_eq_true, testBit_maskOf]
  simp only [List.mem_flatMap, List.mem_filter, mem_allW, mem_nbrs]
  constructor
  · rintro (h | ⟨x, ⟨w, ⟨hw1, hw2⟩, hx⟩, hc⟩)
    · exact Or.inl h
    · rw [code_inj x V hc] at hx
      exact Or.inr ⟨w, hw1, hw2, hx⟩
  · rintro (h | ⟨w, hw1, hw2, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨V, ⟨w, ⟨hw1, hw2⟩, hx⟩, rfl⟩

def Mk (U : List (Fin 2)) : ℕ → ℕ
  | 0 => 2 ^ code U
  | j + 1 => nextMask (Mk U j)

theorem reach_iff (U : List (Fin 2)) : ∀ (j : ℕ), U.length + j ≤ 11 → ∀ V : List (Fin 2),
    ((Mk U j).testBit (code V) = true ↔ ∃ m ≤ j, EditsIn m U V)
  | 0, _, V => by
    rw [Mk, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨0, le_refl 0, code_inj U V h⟩
    · rintro ⟨m, hm, h⟩
      obtain rfl : m = 0 := by omega
      simp only [EditsIn] at h
      rw [h]
  | j + 1, hj, V => by
    rw [Mk, testBit_nextMask, reach_iff U j (by omega) V]
    constructor
    · rintro (⟨m, hm, h⟩ | ⟨w, _, hw, h⟩)
      · exact ⟨m, by omega, h⟩
      · obtain ⟨m, hm, h2⟩ := (reach_iff U j (by omega) w).1 hw
        exact ⟨m + 1, by omega, (snoc m U V).2 ⟨w, h2, h⟩⟩
    · rintro ⟨m, hm, h⟩
      rcases Nat.lt_or_ge m (j + 1) with h1 | h1
      · exact Or.inl ⟨m, by omega, h⟩
      · obtain rfl : m = j + 1 := by omega
        obtain ⟨W, h2, h3⟩ := (snoc j U V).1 h
        have := editsIn_length j U W h2
        exact Or.inr ⟨W, by omega, (reach_iff U j (by omega) W).2 ⟨j, le_refl j, h2⟩, h3⟩

theorem N_eq (U : List (Fin 2)) (hU : U.length = 7) :
    N 3 U = ↑((allW.filter (fun w => (Mk U 3).testBit (code w))).toFinset) := by
  ext V
  simp only [N, Set.mem_ofPred_eq, lev_le_iff, Finset.mem_coe, List.mem_toFinset,
    List.mem_filter, mem_allW, ← reach_iff U 3 (by omega) V]
  constructor
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨m, hm, h2⟩ := (reach_iff U 3 (by omega) V).1 h
    have := editsIn_length m U V h2
    omega
  · exact fun h => h.2

theorem encard_N (U : List (Fin 2)) (hU : U.length = 7) :
    (N 3 U).encard = ((allW.filter (fun w => (Mk U 3).testBit (code w))).length : ℕ∞) := by
  rw [N_eq U hU, Set.encard_coe_eq_coe_finsetCard,
    List.toFinset_card_of_nodup (nodup_allW.filter _)]

def per : List (Fin 2) := [0, 1, 0, 1, 0, 1, 0]
def Uce : List (Fin 2) := [0, 1, 0, 1, 1, 0, 1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_per : (allW.filter (fun w => (Mk per 3).testBit (code w))).length = 775 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem count_Uce : (allW.filter (fun w => (Mk Uce 3).testBit (code w))).length = 779 := by
  decide +kernel

theorem periodic_eq : periodic 2 (by norm_num) 7 = per := by
  decide

end OMA.P_mo_238580

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238580.main) := by
  intro h
  have h1 := h 2 (by norm_num) 7 3 OMA.P_mo_238580.Uce rfl
  rw [OMA.P_mo_238580.periodic_eq, OMA.P_mo_238580.encard_N _ rfl,
    OMA.P_mo_238580.encard_N _ rfl, OMA.P_mo_238580.count_per,
    OMA.P_mo_238580.count_Uce] at h1
  norm_num at h1
