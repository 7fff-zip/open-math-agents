import OMAStatements.S_oeis_a210100

namespace OMA.S_oeis_a210100

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance



instance {R C K : ℕ} : DecidablePred (@BlocksOK R C K) := fun x => by
  unfold BlocksOK; infer_instance


/-! ## Rows -/

/-- No condition inside a row. -/
def hrow (_ : Fin 2 → Fin 3) : Prop := True

/-- The row s may lie directly below the row r: the 2 X 2 subblocks of the two rows have one or three
distinct values. -/
def ok (r s : Fin 2 → Fin 3) : Prop :=
  ∀ j j' : Fin 2, j'.val = j.val + 1 →
    ({r j, r j', s j, s j'} : Finset (Fin 3)).card = 1 ∨
    ({r j, r j', s j, s j'} : Finset (Fin 3)).card = 3

instance : DecidablePred hrow := fun r => by unfold hrow; infer_instance

instance : DecidableRel ok := fun r s => by unfold ok; infer_instance

/-- Rows valid and consecutive rows compatible. -/
def Valid {n : ℕ} (g : Fin n → Fin 2 → Fin 3) : Prop :=
  (∀ i, hrow (g i)) ∧ ∀ i i' : Fin n, i'.val = i.val + 1 → ok (g i) (g i')

instance {n : ℕ} : DecidablePred (@Valid n) := fun g => by unfold Valid; infer_instance

lemma cond_iff {n : ℕ} (x : Fin n → Fin 2 → Fin 3) : BlocksOK x ↔ Valid x := by
  unfold BlocksOK Valid hrow ok blockCount
  constructor
  · intro h
    exact ⟨fun _ => trivial, fun i i' hi j j' hj => h i i' j j' hi hj⟩
  · rintro ⟨_, h⟩ i i' j j' hi hj
    exact h i i' hi j j' hj

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def RGSfrom {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@RGSfrom R C K c) := fun x => by
  unfold RGSfrom; infer_instance

/-- The same for one row. -/
def rowRgs {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@rowRgs C K c) := fun r => by
  unfold rowRgs; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma lt_newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < newc c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold newc
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma newc_le {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : newc c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma rmn_iff {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ RGSfrom 0 x := by
  unfold RowMajorNew RGSfrom
  simp only [Nat.not_lt_zero, false_or]

lemma RGSfrom_one {C K : ℕ} (c : ℕ) (f : Fin 1 → Fin C → Fin K) : RGSfrom c f ↔ rowRgs c (f 0) := by
  constructor
  · intro H j u hu
    rcases H 0 j u hu with h | ⟨i', j', hb, he⟩
    · exact Or.inl h
    · right
      have hi : i' = 0 := Fin.fin_one_eq_zero i'
      subst hi
      rcases hb with hb | ⟨_, hj⟩
      · exact absurd hb (lt_irrefl _)
      · exact ⟨j', hj, he⟩
  · intro H i j u hu
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    rcases H j u hu with h | ⟨j', hj, he⟩
    · exact Or.inl h
    · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, he⟩

lemma RGSfrom_cons {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin (n + 1) → Fin C → Fin K) :
    RGSfrom c (Fin.cons r h : Fin (n + 2) → Fin C → Fin K) ↔
      rowRgs c r ∧ RGSfrom (newc c r) h := by
  constructor
  · intro H
    refine ⟨fun j u hu => ?_, fun i j u hu => ?_⟩
    · rcases H 0 j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · exact Or.inl h1
      · right
        rcases hb with hb | ⟨rfl, hj⟩
        · exact absurd hb (Fin.not_lt_zero _)
        · exact ⟨j', hj, by simpa using he⟩
    · rcases H i.succ j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · left
        rw [lt_newc]
        exact Or.inl h1
      · induction i' using Fin.cases with
        | zero =>
          left
          rw [lt_newc]
          right
          refine ⟨j', ?_⟩
          simp only [Fin.cons_zero] at he
          rw [he]
        | succ i'' =>
          right
          refine ⟨i'', j', ?_, by simpa using he⟩
          rcases hb with hb | ⟨hb, hj⟩
          · exact Or.inl (Fin.succ_lt_succ_iff.mp hb)
          · exact Or.inr ⟨Fin.succ_injective _ hb, hj⟩
  · rintro ⟨H0, H⟩ i j u hu
    induction i using Fin.cases with
    | zero =>
      rcases H0 j u (by simpa using hu) with h1 | ⟨j', hj, he⟩
      · exact Or.inl h1
      · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, by simpa using he⟩
    | succ i =>
      rcases H i j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · rw [lt_newc] at h1
        rcases h1 with h1 | ⟨j', hj'⟩
        · exact Or.inl h1
        · rcases Nat.lt_or_eq_of_le hj' with hlt | heq
          · rcases H0 j' u hlt with h2 | ⟨j'', _, he⟩
            · exact Or.inl h2
            · exact Or.inr ⟨0, j'', Or.inl (Fin.succ_pos _), by simpa using he⟩
          · exact Or.inr ⟨0, j', Or.inl (Fin.succ_pos _), by simpa using (Fin.ext heq).symm⟩
      · right
        refine ⟨i'.succ, j', ?_, by simpa using he⟩
        rcases hb with hb | ⟨rfl, hj⟩
        · exact Or.inl (Fin.succ_lt_succ_iff.mpr hb)
        · exact Or.inr ⟨rfl, hj⟩

/-! ## Counting by the first row -/

/-- W(n, r, c): arrays with n + 1 rows, first row r, consecutive rows compatible, values introduced
in row major order after the values below c. -/
def W (n : ℕ) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
    (fun g => Valid g ∧ RGSfrom c g ∧ g 0 = r)).card

lemma valid_cons {n : ℕ} (x : Fin 2 → Fin 3) (g : Fin (n + 1) → Fin 2 → Fin 3) :
    Valid (Fin.cons x g : Fin (n + 2) → Fin 2 → Fin 3) ↔ hrow x ∧ ok x (g 0) ∧ Valid g := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨by simpa using hr 0, ?_, fun i => by simpa using hr i.succ, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨hx, h0, hg, hgo⟩
    refine ⟨?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hg i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          have hj : j = 0 := by ext; simp at hij; omega
          subst hj
          simpa using h0
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact hgo i j (by simp at hij; omega)

lemma W_zero (r : Fin 2 → Fin 3) (c : ℕ) : W 0 r c = if hrow r ∧ rowRgs c r then 1 else 0 := by
  unfold W
  split_ifs with hr
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hf⟩
      funext i
      rw [Fin.fin_one_eq_zero i, hf]
    · rintro rfl
      refine ⟨⟨fun _ => hr.1, ?_⟩, (RGSfrom_one c _).2 hr.2, rfl⟩
      intro i j hij
      have := j.isLt
      omega
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, hR, h0⟩
    apply hr
    rw [← h0]
    exact ⟨h1 0, (RGSfrom_one c f).1 hR⟩

/-- Prepending the row r to an array with n + 1 rows. -/
def consEmb (n : ℕ) (r : Fin 2 → Fin 3) :
    (Fin (n + 1) → Fin 2 → Fin 3) ↪ (Fin (n + 2) → Fin 2 → Fin 3) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Fin 2 → Fin 3) (g : Fin (n + 1) → Fin 2 → Fin 3) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r : Fin 2 → Fin 3) (c : ℕ) :
    W (n + 1) r c = if hrow r ∧ rowRgs c r then
      ∑ s : Fin 2 → Fin 3, (if ok r s then W n s (newc c r) else 0) else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 2 → Fin 3)).filter
      (fun f => Valid f ∧ RGSfrom c f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 2 → Fin 3)).filter
        (fun g => ((hrow r ∧ rowRgs c r) ∧ ok r (g 0)) ∧ Valid g ∧
          RGSfrom (newc c r) g)).map (consEmb n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, hR, h0⟩
      refine ⟨Fin.tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (Fin.tail f) := by
          rw [← h0]; exact (Fin.cons_self_tail f).symm
        rw [hf, valid_cons] at hv
        rw [hf, RGSfrom_cons] at hR
        exact ⟨⟨⟨hv.1, hR.1⟩, hv.2.1⟩, hv.2.2, hR.2⟩
      · rw [← h0]; exact Fin.cons_self_tail f
    · rintro ⟨g, ⟨⟨⟨h1, h2⟩, h3⟩, hg, hR⟩, rfl⟩
      exact ⟨(valid_cons r g).2 ⟨h1, h3, hg⟩, (RGSfrom_cons c r g).2 ⟨h2, hR⟩, by simp⟩
  unfold W
  rw [e, Finset.card_map]
  split_ifs with hrc
  · rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs with hrs
    · congr 1
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hg⟩, h0⟩
        exact ⟨hg.1, hg.2, h0⟩
      · rintro ⟨hg, hR, h0⟩
        exact ⟨⟨⟨hrc, by rw [h0]; exact hrs⟩, hg, hR⟩, h0⟩
    · rw [Finset.card_eq_zero]
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨⟨_, h2⟩, _⟩, h0⟩
      exact hrs (by rw [← h0]; exact h2)
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, _⟩
    exact hrc h1

/-! ## Kernel form of the transfer -/

lemma sum_cons {m : ℕ} (f : (Fin (m + 1) → Fin 3) → ℕ) :
    ∑ s : Fin (m + 1) → Fin 3, f s = ∑ x : Fin 3, ∑ t : Fin m → Fin 3, f (Fin.cons x t) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3).symm _ _
    (fun s => by simp [Fin.consEquiv, Fin.cons_self_tail])

lemma sum_row (f : (Fin 2 → Fin 3) → ℕ) :
    ∑ s : Fin 2 → Fin 3, f s = ∑ x : Fin 3, ∑ y : Fin 3, f ![x, y] := by
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_unique]
  exact congrArg f (by funext j; fin_cases j <;> rfl)

lemma row_eta (r : Fin 2 → Fin 3) : r = ![r 0, r 1] := by
  funext j
  fin_cases j <;> rfl

/-- One step of the transfer, the rows below r enumerated entry by entry. -/
def T (g : (Fin 2 → Fin 3) → ℕ → ℕ) (r : Fin 2 → Fin 3) (c : ℕ) : ℕ :=
  if hrow r ∧ rowRgs c r then
    ∑ x : Fin 3, ∑ y : Fin 3, (if ok r ![x, y] then g ![x, y] (newc c r) else 0) else 0

lemma W_succT (n : ℕ) (r : Fin 2 → Fin 3) (c : ℕ) : W (n + 1) r c = T (W n) r c := by
  rw [W_succ, T, sum_row]

lemma T_congr (g g' : (Fin 2 → Fin 3) → ℕ → ℕ) (r : Fin 2 → Fin 3) (c : ℕ)
    (h : ∀ s, g s (newc c r) = g' s (newc c r)) : T g r c = T g' r c := by
  unfold T
  simp only [h]

/-- W(0) as a function. -/
def W0f (s : Fin 2 → Fin 3) (c : ℕ) : ℕ := if hrow s ∧ rowRgs c s then 1 else 0

lemma W_zero_fun : W 0 = W0f := by
  funext s c
  exact W_zero s c

/-- W(1, r, c) for c <= 3, nested by the entries of r and then c. -/
def L1 : List (List (List ℕ)) :=
  [[[2, 2, 3, 3], [5, 5, 5, 5], [0, 0, 5, 5]], [[0, 5, 5, 5], [0, 3, 3, 3], [0, 5, 5, 5]], [[0, 0, 5, 5], [0, 0, 5, 5], [0, 0, 3, 3]]]

/-- W(1) as a table. -/
def tab1 (r : Fin 2 → Fin 3) (c : ℕ) : ℕ := ((L1.getD (r 0).val []).getD (r 1).val []).getD c 0

/-- W(2, r, c) for c <= 3, nested by the entries of r and then c. -/
def L2 : List (List (List ℕ)) :=
  [[[7, 7, 13, 13], [23, 23, 23, 23], [0, 0, 23, 23]], [[0, 23, 23, 23], [0, 13, 13, 13], [0, 23, 23, 23]], [[0, 0, 23, 23], [0, 0, 23, 23], [0, 0, 13, 13]]]

/-- W(2) as a table. -/
def tab2 (r : Fin 2 → Fin 3) (c : ℕ) : ℕ := ((L2.getD (r 0).val []).getD (r 1).val []).getD c 0

lemma check1 : ∀ x y : Fin 3, ∀ c : Fin 4,
    T W0f ![x, y] c.val = tab1 ![x, y] c.val := by
  decide +kernel

lemma check2 : ∀ x y : Fin 3, ∀ c : Fin 4,
    T tab1 ![x, y] c.val = tab2 ![x, y] c.val := by
  decide +kernel

lemma check_rel : ∀ x y : Fin 3, ∀ c : Fin 4,
    T tab2 ![x, y] c.val + 7 * tab1 ![x, y] c.val =
      6 * tab2 ![x, y] c.val + 2 * W0f ![x, y] c.val := by
  decide +kernel

lemma W_1 (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) : W 1 r c = tab1 r c := by
  rw [W_succT, W_zero_fun, row_eta r]
  exact check1 (r 0) (r 1) ⟨c, by omega⟩

lemma W_2 (r : Fin 2 → Fin 3) (c : ℕ) (hc : c ≤ 3) : W 2 r c = tab2 r c := by
  rw [show W 2 r c = W (1 + 1) r c from rfl, W_succT,
    T_congr _ tab1 r c (fun s => W_1 s _ (newc_le c hc r)), row_eta r]
  exact check2 (r 0) (r 1) ⟨c, by omega⟩

lemma W_rec (n : ℕ) : ∀ (r : Fin 2 → Fin 3) (c : ℕ), c ≤ 3 →
    W (n + 3) r c + 7 * W (n + 1) r c = 6 * W (n + 2) r c + 2 * W n r c := by
  induction n with
  | zero =>
    intro r c hc
    rw [show W (0 + 3) r c = W (2 + 1) r c from rfl, W_succT 2 r c,
      T_congr _ tab2 r c (fun s => W_2 s _ (newc_le c hc r)),
      show W 0 r c = W0f r c from congrFun (congrFun W_zero_fun r) c,
      show W (0 + 1) r c = W 1 r c from rfl, W_1 r c hc,
      show W (0 + 2) r c = W 2 r c from rfl, W_2 r c hc,
      row_eta r]
    exact check_rel (r 0) (r 1) ⟨c, by omega⟩
  | succ n ih =>
    intro r c hc
    rw [W_succT (n + 3), W_succT (n + 2), W_succT (n + 1), W_succT n]
    unfold T
    split_ifs with h
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      split_ifs
      · exact ih _ _ (newc_le c hc r)
      · simp
    · simp

lemma a_eq (n : ℕ) : a n = ∑ r : Fin 2 → Fin 3, W n r 0 := by
  unfold a W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.filter_filter]
  refine congrArg Finset.card (Finset.filter_congr (fun f _ => ?_))
  rw [cond_iff, rmn_iff, and_assoc]

lemma a_rec (n : ℕ) : a (n + 3) + 7 * a (n + 1) = 6 * a (n + 2) + 2 * a n := by
  rw [a_eq, a_eq, a_eq, a_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  exact W_rec n r 0 (by norm_num)

lemma a_zero : a 0 = 2 := by
  rw [a_eq, sum_row]
  simp only [W_zero]
  decide +kernel

lemma a_one : a 1 = 7 := by
  have h : ∀ r, W 1 r 0 = tab1 r 0 := fun r => W_1 r 0 (by norm_num)
  rw [a_eq, sum_row]
  simp only [h]
  decide +kernel

lemma a_two : a 2 = 30 := by
  have h : ∀ r, W 2 r 0 = tab2 r 0 := fun r => W_2 r 0 (by norm_num)
  rw [a_eq, sum_row]
  simp only [h]
  decide +kernel

lemma a_three : a 3 = 135 := by
  have h := a_rec 0
  have h0 := a_zero; have h1 := a_one; have h2 := a_two
  norm_num at h
  omega

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = x(7 - 12x + 4x^2) / ((1 - x)(1 - 5x + 2x^2)). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (1 - 5 * X + 2 * X ^ 2)) = X * (7 - 12 * X + 4 * X ^ 2) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * ((1 - X) * (1 - 5 * X + 2 * X ^ 2)) = A - A * X ^ 1 * C 6 + A * X ^ 2 * C 7 - A * X ^ 3 * C 2 := by
    rw [show (C (2 : ℚ) : ℚ⟦X⟧) = 2 from map_ofNat C 2,
      show (C (6 : ℚ) : ℚ⟦X⟧) = 6 from map_ofNat C 6,
      show (C (7 : ℚ) : ℚ⟦X⟧) = 7 from map_ofNat C 7]
    ring
  have e2 : (X * (7 - 12 * X + 4 * X ^ 2) : ℚ⟦X⟧) = X ^ 1 * C 7 - X ^ 2 * C 12 + X ^ 3 * C 4 := by
    rw [show (C (4 : ℚ) : ℚ⟦X⟧) = 4 from map_ofNat C 4,
      show (C (7 : ℚ) : ℚ⟦X⟧) = 7 from map_ofNat C 7,
      show (C (12 : ℚ) : ℚ⟦X⟧) = 12 from map_ofNat C 12]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | _ | n
  · simp
  · simp [a_one] <;> norm_num
  · simp [a_one, a_two] <;> norm_num
  · simp [a_one, a_two, a_three] <;> norm_num
  · have h := a_rec (n + 1)
    rw [show n + 1 + 3 = n + 4 from rfl, show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl] at h
    have hq : (a (n + 4) : ℚ) + 7 * (a (n + 2) : ℚ) = 6 * (a (n + 3) : ℚ) + 2 * (a (n + 1) : ℚ) := by exact_mod_cast h
    simp only [show ¬ (n + 4 = 0) by omega,
      if_false,
      if_true,
      show 1 ≤ n + 4 by omega,
      show n + 4 - 1 = n + 3 by omega,
      show ¬ (n + 3 = 0) by omega,
      show 2 ≤ n + 4 by omega,
      show n + 4 - 2 = n + 2 by omega,
      show ¬ (n + 2 = 0) by omega,
      show 3 ≤ n + 4 by omega,
      show n + 4 - 3 = n + 1 by omega,
      show ¬ (n + 1 = 0) by omega,
      show ¬ (n + 4 = 1) by omega,
      show ¬ (n + 4 = 2) by omega,
      show ¬ (n + 4 = 3) by omega]
    linear_combination hq

theorem cf (b : ℕ → ℕ) (h0 : b 0 = 2) (h1 : b 1 = 7) (h2 : b 2 = 30)
    (hr : ∀ n, b (n + 3) + 7 * b (n + 1) = 6 * b (n + 2) + 2 * b n) :
    ∀ n : ℕ, 1 ≤ n → (b n : ℝ) = 1 / 2 +
      (2 ^ (-2 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-11 + 3 * Real.sqrt 17) +
        (5 + Real.sqrt 17) ^ n * (11 + 3 * Real.sqrt 17))) / Real.sqrt 17 := by
  have s2 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 17 := Real.sqrt_pos.2 (by norm_num)
  set s := Real.sqrt 17 with hsdef
  have hinh : ∀ n, (b (n + 2) : ℝ) = 5 * b (n + 1) - 2 * b n - 1 := by
    intro n
    induction n with
    | zero => rw [h2, h1, h0]; norm_num
    | succ n ih =>
      have h := hr n
      have hq : ((b (n + 3) : ℕ) : ℝ) + 7 * b (n + 1) = 6 * b (n + 2) + 2 * b n := by
        exact_mod_cast h
      rw [show n + 1 + 2 = n + 3 from rfl, show n + 1 + 1 = n + 2 from rfl]
      linear_combination hq + ih
  set G : ℕ → ℝ := fun n => (5 - s) ^ n * (-11 + 3 * s) + (5 + s) ^ n * (11 + 3 * s) with hG
  have Grec : ∀ n, G (n + 2) = 10 * G (n + 1) - 8 * G n := by
    intro n
    simp only [hG]
    have e1 : (5 - s) ^ 2 = 10 * (5 - s) - 8 := by linear_combination s2
    have e2 : (5 + s) ^ 2 = 10 * (5 + s) - 8 := by linear_combination s2
    rw [show (5 - s) ^ (n + 2) = (5 - s) ^ n * (5 - s) ^ 2 by ring,
      show (5 + s) ^ (n + 2) = (5 + s) ^ n * (5 + s) ^ 2 by ring, e1, e2]
    ring
  have G0 : G 0 = 6 * s := by simp only [hG]; ring
  have G1 : G 1 = 52 * s := by simp only [hG]; linear_combination 0 * s2
  have key : ∀ k, G k = ((b k : ℝ) - 1 / 2) * 2 ^ (k + 2) * s ∧
      G (k + 1) = ((b (k + 1) : ℝ) - 1 / 2) * 2 ^ (k + 3) * s := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [G0, h0]; push_cast; ring
      · rw [G1, h1]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hi := hinh k
      rw [show k + 1 + 1 = k + 2 from rfl, Grec, show k + 1 + 3 = k + 4 from rfl]
      linear_combination 10 * ih.2 - 8 * ih.1 - 2 ^ (k + 4) * s * hi
  intro n hn
  have hz : (2 : ℝ) ^ (-2 - (n : ℤ)) = 1 / 2 ^ (n + 2) := by
    rw [show -2 - (n : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  show (b n : ℝ) = 1 / 2 + (2 ^ (-2 - (n : ℤ)) * G n) / s
  rw [hz, (key n).1]
  field_simp
  ring

/-- Barker's closed form. -/
theorem closed_form : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      1 / 2 +
        (2 ^ (-2 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-11 + 3 * Real.sqrt 17) +
          (5 + Real.sqrt 17) ^ n * (11 + 3 * Real.sqrt 17))) / Real.sqrt 17 :=
  cf a a_zero a_one a_two a_rec

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
      ((1 - X) * (1 - 5 * X + 2 * X ^ 2)) = X * (7 - 12 * X + 4 * X ^ 2) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      1 / 2 +
        (2 ^ (-2 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-11 + 3 * Real.sqrt 17) +
          (5 + Real.sqrt 17) ^ n * (11 + 3 * Real.sqrt 17))) / Real.sqrt 17 :=
  ⟨gf, closed_form⟩

/-- Controls: the entry's terms a(1..10), from the recurrence and the first values. -/
theorem controls : a 1 = 7 ∧ a 2 = 30 ∧ a 3 = 135 ∧ a 4 = 614 ∧ a 5 = 2799 ∧ a 6 = 12766 ∧ a 7 = 58231 ∧ a 8 = 265622 ∧ a 9 = 1211647 ∧ a 10 = 5526990 := by
  have r1 := a_rec 1; have r2 := a_rec 2; have r3 := a_rec 3; have r4 := a_rec 4; have r5 := a_rec 5; have r6 := a_rec 6; have r7 := a_rec 7
  have h1 := a_one; have h2 := a_two; have h3 := a_three
  norm_num at r1 r2 r3 r4 r5 r6 r7
  omega

/-- Control by direct enumeration of the definition: a(1) = 7. -/
theorem control_direct : a 1 = 7 := by
  unfold a
  decide +kernel

end OMA.S_oeis_a210100

theorem OMA.solution : type_of% @OMA.S_oeis_a210100.main :=
  OMA.S_oeis_a210100.conjecture
