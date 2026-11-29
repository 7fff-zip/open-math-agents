import OMAStatements.S_oeis_a284388

/-!
# A284388: index distances between consecutive 1s of the 0-limiting word of 0 -> 1, 1 -> 001

Let D(0) = 1 and D(k+1) = 1 followed by the image of D(k). Then the even iterates (from the
second on) are 00 D(2n) and the odd ones 1 D(2n+1), and D(k) is an initial segment of D(k+1).
So the 0-limiting word is 00x and the 1-limiting word is 1x for the same infinite word x, and
the 0-limiting word is the image of the 1-limiting word. In an image the 1s are exactly the last
letters of the images of the letters; the c-th 1 (counting from 0) ends the image of letter c
of the preimage, so the next 1 comes after the image of letter c + 1: one step later for a 0 and
three steps later for a 1. Letter c + 1 of 1x is letter c + 2 of 00x, i.e. a(c + 3).
-/

namespace OMA.P284388

open OMA.S_oeis_a284388
open List hiding iter

/-- D(0) = 1, D(k+1) = 1 followed by the image of D(k). -/
def D : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => 1 :: (D k).flatMap sub

lemma D_succ (k : ℕ) : D (k + 1) = 1 :: (D k).flatMap sub := rfl

lemma iter_succ (k : ℕ) : iter (k + 1) = (iter k).flatMap sub := rfl

lemma iter_even_odd (n : ℕ) :
    iter (2 * n + 2) = [0, 0] ++ D (2 * n) ∧ iter (2 * n + 3) = [1] ++ D (2 * n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have h1 : iter (2 * (n + 1) + 2) = [0, 0] ++ D (2 * (n + 1)) := by
      rw [show 2 * (n + 1) + 2 = (2 * n + 3) + 1 by ring, iter_succ, ih.2,
        show 2 * (n + 1) = (2 * n + 1) + 1 by ring, D_succ (2 * n + 1)]
      simp [sub]
    refine ⟨h1, ?_⟩
    rw [show 2 * (n + 1) + 3 = (2 * (n + 1) + 2) + 1 by ring, iter_succ, h1,
      D_succ (2 * (n + 1))]
    simp [sub]

lemma flatMap_prefix {u v : List ℕ} (h : u <+: v) : u.flatMap sub <+: v.flatMap sub := by
  obtain ⟨t, rfl⟩ := h
  rw [flatMap_append]
  exact prefix_append _ _

lemma D_prefix_succ (k : ℕ) : D k <+: D (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 0, 1], rfl⟩
  | succ k ih =>
    rw [D_succ, D_succ (k + 1)]
    exact cons_prefix_cons.mpr ⟨rfl, flatMap_prefix ih⟩

lemma D_mono {j k : ℕ} (h : j ≤ k) : D j <+: D k := by
  induction k, h using Nat.le_induction with
  | base => exact prefix_refl _
  | succ k _ ih => exact ih.trans (D_prefix_succ k)

lemma flatMap_length_ge (w : List ℕ) : w.length ≤ (w.flatMap sub).length := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [flatMap_cons, length_append, length_cons]
    have : 1 ≤ (sub x).length := by cases x <;> simp [sub]
    omega

lemma D_length (k : ℕ) : k + 1 ≤ (D k).length := by
  induction k with
  | zero => simp [D]
  | succ k ih =>
    rw [D_succ, length_cons]
    have := flatMap_length_ge (D k)
    omega

/-- Letter j (from 0) of the limit of the D(k). -/
def e (j : ℕ) : ℕ := (D j).getD j 0

lemma D_get (k j : ℕ) (h : j < (D k).length) : (D k)[j]? = some (e j) := by
  have hj : j < (D j).length := by have := D_length j; omega
  have key : (D k)[j]? = (D j)[j]? := by
    rcases le_total j k with hjk | hkj
    · obtain ⟨t, ht⟩ := D_mono hjk
      rw [← ht, getElem?_append_left hj]
    · obtain ⟨t, ht⟩ := D_mono hkj
      rw [← ht, getElem?_append_left h]
  rw [key, e, getD_eq_getElem?_getD, getElem?_eq_getElem hj]
  rfl

lemma a_get (K j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ K + 1) :
    (iter (2 * K + 2))[j - 1]? = some (a j) := by
  have hj : 2 * j = 2 * (j - 1) + 2 := by omega
  have hA : iter (2 * j) = [0, 0] ++ D (2 * (j - 1)) := by rw [hj]; exact (iter_even_odd _).1
  obtain ⟨t, ht⟩ := D_mono (show 2 * (j - 1) ≤ 2 * K by omega)
  have hlen := D_length (2 * (j - 1))
  have hlt : j - 1 < ([0, 0] ++ D (2 * (j - 1))).length := by simp; omega
  unfold a
  rw [(iter_even_odd K).1, ← ht, hA, ← append_assoc, getElem?_append_left hlt,
    getD_eq_getElem?_getD, getElem?_eq_getElem hlt]
  rfl

lemma a_e (j : ℕ) : a (j + 3) = e j := by
  have h := a_get (j + 2) (j + 3) (by omega) (by omega)
  rw [(iter_even_odd (j + 2)).1, show j + 3 - 1 = 2 + j by omega,
    getElem?_append_right (by simp), D_get] at h
  · simp at h
    exact h.symm
  · have := D_length (2 * (j + 2))
    simp
    omega

lemma iter_le_one (k : ℕ) : ∀ x ∈ iter k, x ≤ 1 := by
  induction k with
  | zero => intro x hx; simp [iter] at hx; omega
  | succ k ih =>
    intro x hx
    rw [iter_succ, mem_flatMap] at hx
    obtain ⟨y, _, hy⟩ := hx
    cases y <;> simp [sub] at hy <;> omega

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  unfold a
  rw [getD_eq_getElem?_getD]
  rcases h : (iter (2 * n))[n - 1]? with _ | x
  · simp
  · simpa using iter_le_one _ x (mem_of_getElem? h)

lemma sub_ne_zero {x : ℕ} (hx : x ≠ 0) : sub x = [0, 0, 1] := by
  cases x
  exacts [(hx rfl).elim, rfl]

lemma head_info (w : List ℕ) :
    (w[0]? = some 0 → (w.flatMap sub)[0]? = some 1) ∧
    (∀ x, w[0]? = some x → x ≠ 0 →
      (w.flatMap sub)[0]? = some 0 ∧ (w.flatMap sub)[1]? = some 0 ∧
      (w.flatMap sub)[2]? = some 1) := by
  cases w with
  | nil => simp
  | cons z w =>
    refine ⟨fun h => ?_, fun x h hx => ?_⟩
    · simp at h
      subst h
      simp [sub]
    · simp at h
      subst h
      simp [sub_ne_zero hx]

/-- In the image of w, the 1 at index t is the c-th 1, c the number of 1s before it; the next
letters are given by the image of letter c + 1 of w. -/
lemma G (w : List ℕ) (t : ℕ) (ht : (w.flatMap sub)[t]? = some 1) :
    (w[((w.flatMap sub).take t).count 1 + 1]? = some 0 → (w.flatMap sub)[t + 1]? = some 1) ∧
    (∀ x, w[((w.flatMap sub).take t).count 1 + 1]? = some x → x ≠ 0 →
      (w.flatMap sub)[t + 1]? = some 0 ∧ (w.flatMap sub)[t + 2]? = some 0 ∧
      (w.flatMap sub)[t + 3]? = some 1) := by
  induction w generalizing t with
  | nil => simp at ht
  | cons y w ih =>
    rw [flatMap_cons] at ht ⊢
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [sub] at ht ⊢
      rcases t with _ | t
      · simpa using head_info w
      · have ht' : (w.flatMap sub)[t]? = some 1 := by simpa using ht
        obtain ⟨ih1, ih2⟩ := ih t ht'
        simpa using And.intro ih1 ih2
    · rw [sub_ne_zero (by omega)] at ht ⊢
      rcases t with _ | _ | _ | t
      · simp at ht
      · simp at ht
      · simpa using head_info w
      · have ht' : (w.flatMap sub)[t]? = some 1 := by simpa using ht
        obtain ⟨ih1, ih2⟩ := ih t ht'
        simpa using And.intro ih1 ih2

/-- The indices of 1s of the sequence. -/
abbrev isOne (i : ℕ) : Prop := 1 ≤ i ∧ a i = 1

lemma count_eq (K : ℕ) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ K + 2) :
    Nat.count isOne i = ((iter (2 * K + 2)).take (i - 1)).count 1 := by
  induction i, h1 using Nat.le_induction with
  | base => simp [Nat.count_succ]
  | succ i hi ih =>
    rw [Nat.count_succ, ih (by omega), show i + 1 - 1 = (i - 1) + 1 by omega, take_add_one,
      a_get K i hi (by omega), count_append]
    by_cases h : a i = 1 <;> simp [isOne, hi, h]

lemma key (i : ℕ) (hi : 1 ≤ i) (ha : a i = 1) :
    (a (i + 1) = 1 ∧ a (Nat.count isOne i + 3) = 0) ∨
    (a (i + 1) = 0 ∧ a (i + 2) = 0 ∧ a (i + 3) = 1 ∧ a (Nat.count isOne i + 3) = 1) := by
  have hL : iter (2 * (i + 3) + 2) = (iter (2 * (i + 2) + 3)).flatMap sub := rfl
  have ht : (iter (2 * (i + 3) + 2))[i - 1]? = some 1 := by
    rw [a_get (i + 3) i hi (by omega), ha]
  have hc := count_eq (i + 3) i hi (by omega)
  rw [hL] at ht hc
  obtain ⟨g1, g2⟩ := G _ _ ht
  rw [← hc, ← hL] at g1 g2
  set c := Nat.count isOne i
  have := Nat.count_le (p := isOne) (n := i)
  have hW : (iter (2 * (i + 2) + 3))[c + 1]? = some (a (c + 3)) := by
    rw [(iter_even_odd (i + 2)).2, a_e, getElem?_append_right (by simp)]
    simp only [length_singleton, Nat.add_sub_cancel]
    apply D_get
    have := D_length (2 * (i + 2) + 1)
    omega
  have e (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) :
      (iter (2 * (i + 3) + 2))[i - 1 + k]? = some (a (i + k)) := by
    rw [show i - 1 + k = (i + k) - 1 by omega]; exact a_get _ _ (by omega) (by omega)
  rcases Nat.eq_zero_or_pos (a (c + 3)) with h0 | hpos
  · left
    have := g1 (by rw [hW, h0])
    rw [e 1 (by omega)] at this
    exact ⟨by simpa using this, h0⟩
  · right
    obtain ⟨f1, f2, f3⟩ := g2 _ hW (by omega)
    rw [e 1 (by omega)] at f1
    rw [e 2 (by omega)] at f2
    rw [e 3 (by omega)] at f3
    have := a_le_one (c + 3)
    exact ⟨by simpa using f1, by simpa using f2, by simpa using f3, by omega⟩

lemma exists_ge (n : ℕ) : ∃ j, n ≤ j ∧ isOne j := by
  induction n with
  | zero => exact ⟨3, by omega, by omega, by decide⟩
  | succ n ih =>
    obtain ⟨j, hj, hp⟩ := ih
    rcases Nat.lt_or_ge n j with h | h
    · exact ⟨j, h, hp⟩
    · rcases key j hp.1 hp.2 with ⟨h1, _⟩ | ⟨_, _, h3, _⟩
      · exact ⟨j + 1, by omega, by omega, h1⟩
      · exact ⟨j + 3, by omega, by omega, h3⟩

lemma inf : (Set.ofPred isOne).Infinite := by
  refine Set.infinite_of_forall_exists_gt ?_
  intro n
  obtain ⟨j, hj, hp⟩ := exists_ge (n + 1)
  exact ⟨j, hp, by omega⟩

theorem sol : type_of% @OMA.S_oeis_a284388.main := by
  intro m hm
  show (Nat.nth isOne (m + 1 - 1) - Nat.nth isOne (m - 1) = 1 ∧ a (m + 2) = 0) ∨
    (Nat.nth isOne (m + 1 - 1) - Nat.nth isOne (m - 1) = 3 ∧ a (m + 2) = 1)
  have hpP : isOne (Nat.nth isOne (m - 1)) := Nat.nth_mem_of_infinite inf (m - 1)
  have hcP : Nat.count isOne (Nat.nth isOne (m - 1)) = m - 1 :=
    Nat.count_nth_of_infinite inf (m - 1)
  rw [show m + 1 - 1 = m by omega]
  generalize Nat.nth isOne (m - 1) = P at hpP hcP
  rcases key P hpP.1 hpP.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left
    have hc : Nat.count isOne (P + 1) = m := by
      rw [Nat.count_succ, hcP, if_pos hpP]; omega
    have hq : Nat.nth isOne m = P + 1 := by
      rw [← hc]; exact Nat.nth_count ⟨by omega, h1⟩
    rw [hcP, show m - 1 + 3 = m + 2 by omega] at h2
    exact ⟨by omega, h2⟩
  · right
    have n1 : ¬ isOne (P + 1) := fun h => by have := h.2; omega
    have n2 : ¬ isOne (P + 2) := fun h => by have := h.2; omega
    have hc : Nat.count isOne (P + 3) = m := by
      rw [Nat.count_succ, Nat.count_succ, Nat.count_succ, hcP, if_pos hpP, if_neg n1, if_neg n2]
      omega
    have hq : Nat.nth isOne m = P + 3 := by
      rw [← hc]; exact Nat.nth_count ⟨by omega, h3⟩
    rw [hcP, show m - 1 + 3 = m + 2 by omega] at h4
    exact ⟨by omega, h4⟩

end OMA.P284388

theorem OMA.solution : type_of% @OMA.S_oeis_a284388.main := OMA.P284388.sol
