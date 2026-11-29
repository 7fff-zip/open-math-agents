import OMAStatements.S_oeis_a359356

namespace OMA.S_oeis_a359356

private def accepts (x p : ℕ) : Prop :=
  ∀ d ∈ dstr (x + p), d ∈ dstr x

private theorem digit_lt {x d : ℕ} (h : d ∈ dstr x) : d < 10 := by
  by_cases hx : x = 0
  · have e : d = 0 := by simpa [dstr, hx] using h
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [dstr, hx] using h)

private theorem padded {p r k : ℕ} (hp : 0 < p) (hr : r < 10 ^ k) :
    dstr (r + 10 ^ k * p) = Nat.digits 10 r ++
      List.replicate (k - (Nat.digits 10 r).length) 0 ++ Nat.digits 10 p := by
  have hk : (Nat.digits 10 r).length ≤ k :=
    (Nat.digits_length_le_iff (by decide) r).2 hr
  rw [dstr, if_neg (by positivity), Nat.digits_append_zeroes_append_digits (by decide) hp,
    Nat.add_sub_cancel' hk]

private theorem full_above (B : ℕ) : ∃ x > B, ∀ d < 10, d ∈ dstr x := by
  let x := 10 ^ (B + 1) * 1023456789
  have hpow : B < 10 ^ (B + 1) := by
    have := Nat.lt_pow_self (a := 10) (n := B + 1) (by decide)
    omega
  refine ⟨x, ?_, ?_⟩
  · dsimp [x]
    omega
  · intro d hd
    have e : dstr x = List.replicate (B + 1) 0 ++ Nat.digits 10 1023456789 := by
      simpa [x] using (padded (p := 1023456789) (r := 0) (k := B + 1)
        (by decide) (by positivity))
    rw [e]
    apply List.mem_append_right
    interval_cases d <;> decide

private theorem feasible (l : List ℕ) :
    ∃ x, x ∉ l ∧ accepts x (l.headD 0) := by
  obtain ⟨x, hx, hd⟩ := full_above l.sum
  exact ⟨x, fun h => (not_lt_of_ge (List.le_sum_of_mem h)) hx,
    fun d h => hd d (digit_lt h)⟩

private theorem next_spec (l : List ℕ) :
    next l ∉ l ∧ accepts (next l) (l.headD 0) :=
  Nat.sInf_mem (feasible l)

private theorem next_le {l : List ℕ} {x : ℕ} (hx : x ∉ l)
    (h : accepts x (l.headD 0)) : next l ≤ x :=
  Nat.sInf_le ⟨hx, h⟩

private theorem mem_terms {x n : ℕ} : x ∈ terms n ↔ ∃ i ≤ n, a i = x := by
  induction n with
  | zero => simp [terms, a, eq_comm]
  | succ n ih =>
    change x ∈ next (terms n) :: terms n ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · obtain ⟨i, hi, he⟩ := h
        exact ⟨i, by omega, he⟩
    · rintro ⟨i, hi, he⟩
      by_cases e : i = n + 1
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i, by omega, he⟩

private theorem a_injective : Function.Injective a := by
  have hlt : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j =>
      intro he
      exact (next_spec (terms j)).1 (mem_terms.mpr ⟨i, by omega, he⟩)
  intro i j h
  rcases lt_trichotomy i j with e | e | e
  · exact False.elim (hlt i j e h)
  · exact e
  · exact False.elim (hlt j i e h.symm)

private def missing (x : ℕ) : Prop := ∀ n, a n ≠ x

private theorem missing_pos {x : ℕ} (h : missing x) : 0 < x := by
  have := h 0
  change 0 ≠ x at this
  omega

-- A visited predecessor of a missing term forces the next term to be small.
-- Injectivity allows only finitely many such visits.
private theorem missing_bound {x : ℕ} (hx : missing x) :
    ∃ B, ∀ p > B, accepts x p → missing p := by
  have ht := a_injective.nat_tendsto_atTop
  obtain ⟨N, hN⟩ := (Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ht) (x + 1)))
  refine ⟨(terms N).sum, ?_⟩
  intro p hp hac n hn
  have hnN : N < n := by
    by_contra! h
    have := List.le_sum_of_mem (mem_terms.mpr ⟨n, h, hn⟩)
    omega
  have hle : a (n + 1) ≤ x := next_le
    (fun h => by
      obtain ⟨i, _, hi⟩ := mem_terms.mp h
      exact hx i hi) (by change accepts x (a n); rw [hn]; exact hac)
  have := hN (n + 1) (by omega)
  omega

private theorem full_present {x : ℕ} (h : ∀ d < 10, d ∈ dstr x) : ¬ missing x := by
  intro hx
  obtain ⟨B, hB⟩ := missing_bound hx
  have hac : ∀ p, accepts x p := fun _ d hd => h d (digit_lt hd)
  have ht := a_injective.nat_tendsto_atTop
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp ht) (B + 1))
  exact hB (a n) (hn n le_rfl) (hac _) n rfl

-- Concatenating copies supplies an arbitrarily large prefix with the same digits.
private theorem copy_above {x : ℕ} (hx : 0 < x) (B : ℕ) :
    ∃ p > B, ∀ d, d ∈ dstr p ↔ d ∈ dstr x := by
  induction B with
  | zero => exact ⟨x, hx, fun _ => Iff.rfl⟩
  | succ B ih =>
    obtain ⟨p, hp, he⟩ := ih
    let k := (Nat.digits 10 x).length
    let q := x + 10 ^ k * p
    have hmul : p ≤ 10 ^ k * p := by
      exact Nat.le_mul_of_pos_left _ (by positivity)
    refine ⟨q, by dsimp [q]; omega, ?_⟩
    intro d
    have hq : 0 < q := by dsimp [q]; omega
    have hp' : 0 < p := by omega
    have h := he d
    simp only [dstr, if_neg (ne_of_gt hx), if_neg (ne_of_gt hp')] at h
    rw [dstr, if_neg (ne_of_gt hq), dstr, if_neg (ne_of_gt hx)]
    change d ∈ Nat.digits 10 (x + 10 ^ (Nat.digits 10 x).length * p) ↔ _
    rw [← Nat.digits_append_digits (by decide), List.mem_append, h, or_self]

private theorem acquire_zero {x : ℕ} (hx : missing x) :
    ∃ p, missing p ∧ 0 ∈ dstr p := by
  obtain ⟨B, hB⟩ := missing_bound hx
  have hx' := missing_pos hx
  obtain ⟨p, hp, he⟩ := copy_above hx' B
  let k := (Nat.digits 10 x).length
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (ne_of_gt hx'))
  let q := 10 ^ k * p
  have hq : B < q := lt_of_lt_of_le hp (Nat.le_mul_of_pos_left _ (by positivity))
  have hdq : dstr q = List.replicate k 0 ++ Nat.digits 10 p := by
    simpa [q] using (padded (p := p) (r := 0) (k := k) (by omega) (by positivity))
  refine ⟨q, hB q hq ?_, by simp [hdq, hk.ne']⟩
  intro d hd
  have e : dstr (x + q) = Nat.digits 10 x ++ Nat.digits 10 p := by
    rw [dstr, if_neg (show x + q ≠ 0 by omega)]
    exact (Nat.digits_append_digits (by decide)).symm
  rw [e, List.mem_append] at hd
  have hp' : 0 < p := by omega
  have h := he d
  simp only [dstr, if_neg (ne_of_gt hx'), if_neg (ne_of_gt hp')] at h ⊢
  exact hd.elim id h.mp


-- Borrowing across a block of zeros introduces both 9 and the decremented digit.
private theorem borrow_digit {x d : ℕ} (hx : missing x)
    (hz : 0 ∈ dstr x) (hd : d ∈ dstr x) (hdp : 0 < d) :
    ∃ q, missing q ∧ (∀ e ∈ dstr x, e ∈ dstr q) ∧ 9 ∈ dstr q ∧ d - 1 ∈ dstr q := by
  obtain ⟨B, hB⟩ := missing_bound hx
  have hx' := missing_pos hx
  have hd' := digit_lt hd
  let k := B + x + 1
  have hk : B + x < 10 ^ k := by
    have h := Nat.lt_pow_self (a := 10) (n := k) (by decide)
    dsimp [k] at h ⊢
    omega
  let r := 10 ^ k - x
  let p := 9 + 10 * (d - 1 + 10 * x)
  let q := r + 10 ^ k * p
  have hp : 0 < p := by dsimp [p]; omega
  have hr : r < 10 ^ k := by dsimp [r]; omega
  have hq : B < q := by dsimp [q, r]; omega
  have hqp : x + q = 0 + 10 ^ (k + 1) * (d + 10 * x) := by
    rw [pow_succ, zero_add]
    have h : r + x = 10 ^ k := by dsimp [r]; omega
    have hj : d - 1 + 1 = d := by omega
    calc
      x + q = 10 ^ k + 10 ^ k * p := by dsimp [q]; omega
      _ = 10 ^ k * (1 + p) := by ring
      _ = 10 ^ k * 10 * (d + 10 * x) := by
        have he : 1 + p = 10 * (d + 10 * x) := by dsimp [p]; omega
        rw [he]
        ring
  have hpDigits : Nat.digits 10 p = 9 :: (d - 1) :: Nat.digits 10 x := by
    dsimp [p]
    rw [Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)),
      Nat.digits_add 10 (by decide) (d - 1) x (by omega) (Or.inr hx'.ne')]
  have hqDigits := padded hp hr
  change dstr q = _ at hqDigits
  rw [hpDigits] at hqDigits
  have hs : Nat.digits 10 (d + 10 * x) = d :: Nat.digits 10 x :=
    Nat.digits_add 10 (by decide) d x hd' (Or.inr hx'.ne')
  have hsDigits := padded (p := d + 10 * x) (r := 0) (k := k + 1)
    (by omega) (by positivity)
  rw [hs, ← hqp] at hsDigits
  refine ⟨q, hB q hq ?_, ?_, ?_, ?_⟩
  · intro e he
    rw [hsDigits] at he
    simp only [Nat.digits_zero, List.length_nil, Nat.sub_zero, List.nil_append,
      List.mem_append, List.mem_replicate, List.mem_cons] at he
    rcases he with ⟨_, rfl⟩ | rfl | he
    · exact hz
    · exact hd
    · simpa [dstr, hx'.ne'] using he
  · intro e he
    have he' : e ∈ Nat.digits 10 x := by simpa [dstr, hx'.ne'] using he
    rw [hqDigits]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he'))
  · rw [hqDigits]
    simp
  · rw [hqDigits]
    simp

private theorem missing_nine (h : ∃ x, missing x) :
    ∃ x, missing x ∧ 0 ∈ dstr x ∧ 9 ∈ dstr x := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨p, hp, hz⟩ := acquire_zero hx
  have hp' := (missing_pos hp).ne'
  let l := Nat.digits 10 p
  have hl : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hp'
  let d := l.getLast hl
  have hd : d ∈ dstr p := by
    rw [dstr, if_neg hp']
    exact List.getLast_mem hl
  have hd' : 0 < d := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hp')
  obtain ⟨q, hq, hsub, hn, _⟩ := borrow_digit hp hz hd hd'
  exact ⟨q, hq, hsub 0 hz, hn⟩

-- Starting from 9, preserve the existing digits and adjoin the next smaller one.
private theorem descend (n : ℕ) (hn : n ≤ 9)
    (h : ∃ x, missing x ∧ 0 ∈ dstr x ∧ ∀ d, n ≤ d → d < 10 → d ∈ dstr x) :
    ∃ x, missing x ∧ ∀ d < 10, d ∈ dstr x := by
  induction n with
  | zero =>
    obtain ⟨x, hx, _, hd⟩ := h
    exact ⟨x, hx, fun d => hd d (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨x, hx, hz, hd⟩ := h
    obtain ⟨q, hq, hsub, _, he⟩ := borrow_digit hx hz (hd (n + 1) le_rfl (by omega))
      (Nat.succ_pos n)
    refine ih (by omega) ⟨q, hq, hsub 0 hz, ?_⟩
    intro d hnd hd'
    by_cases e : d = n
    · subst d
      simpa using he
    · exact hsub d (hd d (by omega) hd')

private theorem a_surjective : Function.Surjective a := by
  intro x
  by_contra! hx
  obtain ⟨p, hp, hz, h9⟩ := missing_nine ⟨x, hx⟩
  have h : ∀ d, 9 ≤ d → d < 10 → d ∈ dstr p := by
    intro d hd hd'
    have : d = 9 := by omega
    simpa [this] using h9
  obtain ⟨q, hq, hd⟩ := descend 9 le_rfl ⟨p, hp, hz, h⟩
  exact full_present hd hq

end OMA.S_oeis_a359356

theorem OMA.solution : type_of% @OMA.S_oeis_a359356.main :=
  ⟨OMA.S_oeis_a359356.a_injective, OMA.S_oeis_a359356.a_surjective⟩
