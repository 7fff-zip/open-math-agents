import OMAStatements.S_oeis_a180987

/-!
# The column-height bijection for A180987

Lexicographic order forces each column to be an initial segment of ones.
Subtracting the column index from the strictly increasing heights gives weakly
increasing heights in the smaller rectangle. Complementing its entries gives
the row and column orders of A180986.
-/

namespace OMA.A180987Proof

abbrev BinaryMatrix (n k : ℕ) := Fin n → Fin k → Bool

variable {n k d : ℕ} {s : Bool} {M : BinaryMatrix n k}

def LexLE (a b : Fin d → Bool) : Prop :=
  ∀ j, a j = true → b j = false → ∃ i < j, a i = false ∧ b i = true

def Shape (s : Bool) (M : BinaryMatrix n k) : Prop :=
  (∀ i i' : Fin n, i < i' → LexLE (M i') (M i)) ∧
  (∀ j j' : Fin k, j < j' → LexLE (fun i => M i j) (fun i => M i j') ∧
    (s = true → (fun i => M i j) ≠ (fun i => M i j')))

theorem noRowInversion
    (h : Shape s M) (i : Fin n) :
    ∀ j l : Fin k, j < l → M i j = true → M i l = false → False := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction with
  | h i ih =>
    intro j l hjl hij hil
    obtain ⟨p, hpi, hpj, hpl⟩ := (h.2 j l hjl).1 i hij hil
    obtain ⟨q, hqj, hiq, hpq⟩ := h.1 p i hpi j hij hpj
    exact ih p hpi q j hqj hpq hpj

theorem noColInversion
    (h : Shape s M) {i p : Fin n} (hip : i < p) (j : Fin k) :
    M p j = true → M i j = false → False := fun hpj hij =>
  let ⟨q, hqj, _, hiq⟩ := h.1 i p hip j hpj hij
  noRowInversion h i q j hqj hiq hij

def support (c : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i = true)

def height (c : Fin n → Bool) : Fin (n + 1) :=
  ⟨(support c).card, by have := Finset.card_le_univ (support c); simp at this; omega⟩

def column (h : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (i.val < h.val)

theorem column_height (c : Fin n → Bool)
    (hc : ∀ i p : Fin n, i < p → c p = true → c i = false → False) :
    column (height c) = c := by
  funext i
  cases hci : c i with
  | false =>
    have hs : support c ⊆ Finset.Iio i := by
      intro p hp
      simp [support] at hp
      apply Finset.mem_Iio.mpr
      rcases lt_trichotomy p i with h | rfl | h
      · exact h
      · simp_all
      · exact (hc i p h hp hci).elim
    have hh := Finset.card_le_card hs
    rw [Fin.card_Iio] at hh
    exact decide_eq_false (Nat.not_lt.mpr hh)
  | true =>
    have hs : Finset.Iic i ⊆ support c := by
      intro p hp
      simp [support]
      rcases (Finset.mem_Iic.mp hp).lt_or_eq with h | rfl
      · by_contra! hcp
        exact hc p i h hci (Bool.eq_false_of_not_eq_true hcp)
      · exact hci
    have hh := Finset.card_le_card hs
    rw [Fin.card_Iic] at hh
    exact decide_eq_true (show i.val < (support c).card by omega)

theorem height_column (h : Fin (n + 1)) : height (column h) = h := by
  apply Fin.ext
  change (support (column h)).card = h.val
  by_cases hh : h.val < n
  · let p : Fin n := ⟨h.val, hh⟩
    have he : support (column h) = Finset.Iio p := by
      ext i
      simp [support, column, p, Fin.lt_def]
    rw [he, Fin.card_Iio]
  · have hv := h.isLt
    have he : support (column h) = Finset.univ := by
      ext i
      have := i.isLt
      simp [support, column, show i.val < h.val by omega]
    simp [he, show h.val = n by omega]

def heights (M : BinaryMatrix n k) (j : Fin k) : Fin (n + 1) :=
  height (fun i => M i j)

def matrixOfHeights (f : Fin k → Fin (n + 1)) (i : Fin n) (j : Fin k) : Bool :=
  column (f j) i

theorem matrix_heights (h : Shape s M) :
    matrixOfHeights (heights M) = M := by
  funext i j
  exact congrFun (column_height (fun p => M p j) (fun p q hpq => noColInversion h hpq j)) i

theorem heights_matrix (f : Fin k → Fin (n + 1)) :
    heights (matrixOfHeights f) = f :=
  funext fun j => height_column (f j)

theorem heights_mono (h : Shape s M) :
    Monotone (heights M) := by
  intro j l hjl
  rcases hjl.lt_or_eq with hlt | rfl
  · change (support (fun i => M i j)).card ≤ (support (fun i => M i l)).card
    apply Finset.card_le_card
    intro p hp
    simp [support] at hp ⊢
    by_contra! hl
    exact noRowInversion h p j l hlt hp (Bool.eq_false_of_not_eq_true hl)
  · rfl

theorem heights_strict (h : Shape true M) :
    StrictMono (heights M) := by
  intro j l hjl
  apply lt_of_le_of_ne (heights_mono h hjl.le)
  intro he
  apply (h.2 j l hjl).2 rfl
  rw [← matrix_heights h]
  exact congrArg column he

theorem matrix_shape (f : Fin k → Fin (n + 1))
    (hm : Monotone f) (hs : s = true → StrictMono f) : Shape s (matrixOfHeights f) := by
  constructor
  · intro i p hip j hpj hij
    simp only [matrixOfHeights, column, decide_eq_true_eq, decide_eq_false_iff_not] at hpj hij
    exact (hij (lt_trans hip hpj)).elim
  · intro j l hjl
    constructor
    · intro i hij hil
      simp only [matrixOfHeights, column, decide_eq_true_eq, decide_eq_false_iff_not] at hij hil
      exact (hil (lt_of_lt_of_le hij (hm hjl.le))).elim
    · intro hb he
      apply (hs hb hjl).ne
      rw [← heights_matrix f]
      exact congrArg height he

def strictHeights (n k : ℕ) :
    {M : BinaryMatrix n k // Shape true M} ≃ {f : Fin k → Fin (n + 1) // StrictMono f} where
  toFun M := ⟨heights M.1, heights_strict M.2⟩
  invFun f := ⟨matrixOfHeights f.1, matrix_shape f.1 f.2.monotone (fun _ => f.2)⟩
  left_inv M := Subtype.ext (matrix_heights M.2)
  right_inv f := Subtype.ext (heights_matrix f.1)

def weakHeights (n k : ℕ) :
    {M : BinaryMatrix n k // Shape false M} ≃ {f : Fin k → Fin (n + 1) // Monotone f} where
  toFun M := ⟨heights M.1, heights_mono M.2⟩
  invFun f := ⟨matrixOfHeights f.1, matrix_shape f.1 f.2 (by simp)⟩
  left_inv M := Subtype.ext (matrix_heights M.2)
  right_inv f := Subtype.ext (heights_matrix f.1)

lemma heightGap (f : Fin k → Fin (n+1)) (hf : StrictMono f)
    (i j : Fin k) (hij : i ≤ j) : (f i).val + (j.val - i.val) ≤ (f j).val := by
  have maps : Set.MapsTo f (Finset.Ico i j) (Finset.Ico (f i) (f j)) := by
    simpa [Set.MapsTo, Finset.mem_Ico] using fun x (h₁ : i ≤ x) (h₂ : x < j) =>
      And.intro (hf.monotone h₁) (hf h₂)
  have h := Finset.card_le_card_of_injOn f maps hf.injective.injOn
  simp only [Fin.card_Ico] at h
  have bound : (f i).val ≤ (f j).val := hf.monotone hij
  omega

def heightShift (hk : k ≤ n) :
    {h : Fin k → Fin (n+1) // StrictMono h} ≃
      {h : Fin k → Fin ((n-k+1)+1) // Monotone h} where
  toFun h := ⟨fun i => ⟨h.1 i - i, by
    have := heightGap h.1 h.2 i ⟨k-1, Nat.sub_one_lt_of_lt i.2⟩ (Nat.le_sub_one_of_lt i.2)
    have := (h.1 ⟨k-1, Nat.sub_one_lt_of_lt i.2⟩).2
    simp only at *
    omega⟩, fun i j hij => Fin.mk_le_mk.2 <| by
    have := heightGap h.1 h.2 i j hij
    have : i.val ≤ j := hij
    omega⟩
  invFun h := ⟨fun i => ⟨h.1 i + i, by omega⟩, fun i j hij => Fin.mk_lt_mk.2 <| by
    have : h.1 i ≤ h.1 j := h.2 hij.le
    have : i.val < j := hij
    omega⟩
  left_inv h := Subtype.ext <| funext fun i => Fin.ext <| Nat.sub_add_cancel <| by
    have := heightGap h.1 h.2 ⟨0, i.pos⟩ i (Nat.zero_le _)
    simp at this
    omega
  right_inv h := Subtype.ext <| funext fun i => Fin.ext <| Nat.add_sub_cancel ..

theorem lexBridge (a b : Fin d → Bool) :
    toLex a ≤ toLex b ↔ LexLE a b := by
  constructor
  · intro hab j ha hb
    rcases lt_or_eq_of_le hab with h | h
    · obtain ⟨i, hp, hi⟩ := h
      change a i < b i at hi
      obtain ⟨hai, hbi⟩ := Bool.lt_iff.mp hi
      refine ⟨i, ?_, hai, hbi⟩
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · simp_all
      · have he : a j = b j := hp j h
        simp_all
    · have h' : a = b := toLex_inj.mp h
      simp_all
  · intro h
    by_contra! hba
    obtain ⟨j, hp, hj⟩ := hba
    change b j < a j at hj
    obtain ⟨hbj, haj⟩ := Bool.lt_iff.mp hj
    obtain ⟨i, hij, ha, hb⟩ := h j haj hbj
    have he : b i = a i := hp i hij
    simp_all

theorem flipLex (a b : Fin d → Bool) :
    LexLE (fun i => !(a i)) (fun i => !(b i)) ↔ LexLE b a := by
  simp only [LexLE, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true]
  constructor <;> intro h j ha hb <;>
    obtain ⟨i, hi, hbits⟩ := h j hb ha <;> exact ⟨i, hi, hbits.symm⟩

end OMA.A180987Proof

open OMA.A180987Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a180987.main := by
  intro n k _ hk
  apply Set.ncard_congr'
  exact (Equiv.subtypeEquivRight fun M => by
    simp only [Set.mem_ofPred_eq, Shape, lexBridge, fun a b : Fin n → Bool =>
      show toLex a < toLex b ↔ toLex a ≤ toLex b ∧ toLex a ≠ toLex b from lt_iff_le_and_ne, ne_eq, toLex_inj, true_implies]).trans <| (strictHeights n k).trans <| (heightShift hk).trans <|
    (weakHeights (n - k + 1) k).symm.trans (Equiv.subtypeEquiv
      (Function.Involutive.toPerm (fun (M : BinaryMatrix _ k) i j => !M i j) fun M => by simp)
      fun M => by
        simp only [Shape, Function.Involutive.toPerm, Equiv.coe_fn_mk, Bool.false_eq_true,
          false_implies, and_true, Set.mem_ofPred_eq, lexBridge, flipLex]).symm
