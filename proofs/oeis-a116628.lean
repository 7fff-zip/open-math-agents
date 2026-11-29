import OMAStatements.S_oeis_a116628

namespace OMA.P_oeis_a116628

open OMA.S_oeis_a116628

private def Eligible (L : List ℕ) (i : ℕ) : Prop :=
  0 < i ∧ i ∉ L ∧ i ∉ xors L ∧ (i ^^^ L.getLastD 0) ∉ L ∧
    (i ^^^ L.getLastD 0) ∉ xors L ∧ (i ^^^ L.getLastD 0) ≠ i

private theorem next_le {L : List ℕ} {i : ℕ} (h : Eligible L i) : next L ≤ i :=
  Nat.sInf_le (s := {i | Eligible L i}) h

private theorem power_eligible {L : List ℕ} {k : ℕ}
    (h : ∀ x ∈ L, x < 2 ^ k) (hl : L.getLastD 0 ∈ L)
    (hp : 0 < L.getLastD 0) : Eligible L (2 ^ k) := by
  have hx : ∀ x ∈ xors L, x < 2 ^ k := by
    intro x hm
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hu, hv⟩ := List.of_mem_zip huv
    exact Nat.xor_lt_two_pow (h u hu) (h v (List.mem_of_mem_tail hv))
  have hxor : 2 ^ k ≤ 2 ^ k ^^^ L.getLastD 0 := by
    by_contra! hlt
    have hh := Nat.xor_lt_two_pow hlt (h _ hl)
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] at hh
    exact (lt_irrefl _) hh
  refine ⟨by positivity, fun hm => (lt_irrefl _) (h _ hm),
    fun hm => (lt_irrefl _) (hx _ hm), fun hm => (not_lt_of_ge hxor) (h _ hm),
    fun hm => (not_lt_of_ge hxor) (hx _ hm), ?_⟩
  intro he
  have hz : (2 ^ k : ℕ) ^^^ L.getLastD 0 = 2 ^ k ^^^ 0 := by simpa using he
  exact hp.ne' (Nat.xor_right_inj.mp hz)

private theorem next_eligible {L : List ℕ} (hl : L.getLastD 0 ∈ L)
    (hp : 0 < L.getLastD 0) : Eligible L (next L) := by
  apply Nat.sInf_mem (s := {i | Eligible L i})
  refine ⟨2 ^ L.sum, power_eligible (fun x hx => ?_) hl hp⟩
  exact (List.le_sum_of_mem hx).trans_lt Nat.lt_two_pow_self

private noncomputable def term (n : ℕ) := (pre n).getLastD 0

private theorem term_zero : term 0 = 1 := rfl

private theorem term_succ (n : ℕ) : term (n + 1) = next (pre n) := by
  exact List.getLastD_concat

private theorem term_mem (n : ℕ) : term n ∈ pre n := by
  cases n with
  | zero => simp [pre, term_zero]
  | succ n => simp [pre, term_succ]

private theorem term_pos (n : ℕ) : 0 < term n := by
  induction n with
  | zero => simp [term_zero]
  | succ n ih =>
    rw [term_succ]
    exact (next_eligible (term_mem n) ih).1

private theorem mem_pre {x n : ℕ} : x ∈ pre n ↔ ∃ j ≤ n, term j = x := by
  induction n with
  | zero => simp [pre, term_zero, eq_comm]
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton, ih, ← term_succ]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨n + 1, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hj' : j ≤ n
      · exact Or.inl ⟨j, hj', rfl⟩
      · right
        obtain rfl : j = n + 1 := by omega
        rfl

private theorem term_injective : Function.Injective term := by
  have hne : ∀ i j, i < j → term i ≠ term j := by
    intro i j hij he
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact (next_eligible (term_mem n) (term_pos n)).2.1
      (mem_pre.mpr ⟨i, by omega, he.trans (term_succ n)⟩)
  intro i j h
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hne i j hij h).elim
  · exact hij
  · exact (hne j i hij h.symm).elim

private theorem reaches (p : ℕ) : ∃ n, p ≤ term n := by
  by_contra! h
  apply (Set.infinite_range_of_injective term_injective)
  exact (Set.finite_Iio p).subset (by rintro _ ⟨n, rfl⟩; exact h n)

private noncomputable def first (k : ℕ) : ℕ := by
  classical
  exact Nat.find (reaches (2 ^ k))

private theorem first_ge (k : ℕ) : 2 ^ k ≤ term (first k) := by
  classical
  exact Nat.find_spec (reaches (2 ^ k))

private theorem below_first {k j : ℕ} (hj : j < first k) : term j < 2 ^ k := by
  classical
  exact lt_of_not_ge (Nat.find_min (reaches (2 ^ k)) hj)

private theorem first_eq (k : ℕ) : term (first k) = 2 ^ k := by
  apply le_antisymm _ (first_ge k)
  cases he : first k with
  | zero => rw [term_zero]; exact Nat.one_le_pow _ _ (by decide)
  | succ n =>
    rw [term_succ]
    apply next_le
    refine power_eligible (fun x hx => ?_) (term_mem n) (term_pos n)
    obtain ⟨j, hj, rfl⟩ := mem_pre.mp hx
    exact below_first (k := k) (by omega)

private theorem first_strict : StrictMono first := by
  intro i j hij
  have hp : (2 : ℕ) ^ i < 2 ^ j := (pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)) hij
  by_contra! h
  rcases lt_or_eq_of_le h with hlt | he
  · exact (not_lt_of_ge (hp.le.trans (first_ge j))) (below_first hlt)
  · exact hp.ne (by rw [← first_eq i, ← first_eq j, he])

private theorem b_succ (n : ℕ) : b (n + 1) = term n := by simp [b, term]

private theorem result :
    (∀ k : ℕ, ∃ m : ℕ, 1 ≤ m ∧ b m = 2 ^ k) ∧
      (∀ n : ℕ, 1 ≤ n → b (a n) = 2 ^ (n - 1)) := by
  let f : ℕ → ℕ := fun k => first k + 1
  let P : ℕ → Prop := fun m => 1 ≤ m ∧ ∃ k : ℕ, b m = 2 ^ k
  have hf : StrictMono f := fun _ _ h => Nat.succ_lt_succ (first_strict h)
  have hb (k : ℕ) : b (f k) = 2 ^ k := (b_succ _).trans (first_eq k)
  have hP (k : ℕ) : P (f k) := ⟨Nat.succ_pos _, k, hb k⟩
  have hr {m : ℕ} (hm : P m) : ∃ k, f k = m := by
    obtain ⟨hm, k, hk⟩ := hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact ⟨k, congrArg (· + 1) (term_injective ((first_eq k).trans
      ((b_succ j).symm.trans hk).symm))⟩
  have hnth (k : ℕ) : Nat.nth P k = f k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [Nat.nth_eq_sInf]
      have hmem : f k ∈ {m | P m ∧ ∀ j < k, Nat.nth P j < m} :=
        ⟨hP k, fun j hj => (ih j hj).symm ▸ hf hj⟩
      refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
      rintro m (⟨hm, hlt⟩ : P m ∧ ∀ j < k, Nat.nth P j < m)
      obtain ⟨j, rfl⟩ := hr hm
      apply hf.monotone
      by_contra! hj
      exact (lt_irrefl _) ((ih j hj).symm ▸ hlt j hj)
  refine ⟨fun k => ⟨f k, Nat.succ_pos _, hb k⟩, fun n _ => ?_⟩
  change b (Nat.nth P (n - 1)) = _
  rw [hnth, hb]

end OMA.P_oeis_a116628

theorem OMA.solution : type_of% @OMA.S_oeis_a116628.main := OMA.P_oeis_a116628.result
