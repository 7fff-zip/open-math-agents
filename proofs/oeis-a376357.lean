import OMAStatements.S_oeis_a376357

-- Problem: A376357: Positions of numbers in A007961 that end in 0.
-- Upstream: formal-conjectures statements/oeis-a376357.lean:0 (declaration OMA.S_oeis_a376357.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: D r b is the remainder of r after the greedy steps for the place values
-- (b+1)^2, ..., 2^2. For n >= 1 the last decimal digit of A007961(n) is D n n, which is at most 3,
-- and D (n+1) (n+1) is either D n n + 1 or 0. So every four consecutive numbers after any n
-- contain a term, which bounds the gaps by 4; the gaps 1, 2, 3, 4 occur at 8-9, 34-36, 13-16
-- and 4-8.

namespace S07A376357

open OMA.S_oeis_a376357

/-- D r b: the remainder of r after the greedy steps for the place values (b+1)^2, ..., 2^2. -/
def D : ℕ → ℕ → ℕ
  | r, 0 => r
  | r, b + 1 => D (r % (b + 2) ^ 2) b

theorem D_zero (r : ℕ) : D r 0 = r := rfl

theorem D_succ (r b : ℕ) : D r (b + 1) = D (r % (b + 2) ^ 2) b := rfl

theorem D_zero_r : ∀ b : ℕ, D 0 b = 0
  | 0 => rfl
  | b + 1 => by
    rw [D_succ, Nat.zero_mod]
    exact D_zero_r b

theorem D_lt : ∀ b r : ℕ, D r (b + 1) < 4
  | 0, r => by
    rw [D_succ, D_zero]
    have h4 : (0 + 2) ^ 2 = 4 := by norm_num
    rw [h4]
    omega
  | b + 1, r => by
    rw [D_succ]
    exact D_lt b _

theorem D_step : ∀ b r : ℕ, D (r + 1) b = D r b + 1 ∨ D (r + 1) b = 0
  | 0, r => Or.inl rfl
  | b + 1, r => by
    rw [D_succ, D_succ]
    have hq : 1 < (b + 2) ^ 2 :=
      lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ b + 2 by omega) 2)
    have hlt : r % (b + 2) ^ 2 < (b + 2) ^ 2 := Nat.mod_lt _ (by omega)
    have hadd : (r + 1) % (b + 2) ^ 2 = (r % (b + 2) ^ 2 + 1) % (b + 2) ^ 2 := by
      rw [Nat.add_mod r 1, Nat.mod_eq_of_lt hq]
    rcases Nat.lt_or_ge (r % (b + 2) ^ 2 + 1) ((b + 2) ^ 2) with h | h
    · rw [hadd, Nat.mod_eq_of_lt h]
      exact D_step b (r % (b + 2) ^ 2)
    · right
      have he : r % (b + 2) ^ 2 + 1 = (b + 2) ^ 2 := by omega
      rw [hadd, he, Nat.mod_self]
      exact D_zero_r b

theorem D_stable (r b : ℕ) (hr : r < (b + 2) ^ 2) {c : ℕ} (hbc : b ≤ c) :
    D r c = D r b := by
  induction c, hbc using Nat.le_induction with
  | base => rfl
  | succ c hbc ih =>
    have h : (b + 2) ^ 2 ≤ (c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    rw [D_succ, Nat.mod_eq_of_lt (hr.trans_le h), ih]

theorem rep_mod : ∀ b r : ℕ, rep r (b + 1) % 10 = D r b % 10
  | 0, r => by simp [rep, D]
  | b + 1, r => by
    rw [rep, pow_succ (10 : ℕ) b, ← mul_assoc, Nat.mul_add_mod', D_succ, rep_mod]

theorem Dnn_lt (n : ℕ) (hn : 1 ≤ n) : D n n < 4 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact D_lt c _

theorem last_digit (n : ℕ) (hn : 1 ≤ n) : A007961 n % 10 = D n n := by
  have hs := Nat.sqrt_pos.mpr (show 0 < n by omega)
  obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hlt : n < (b + 2) ^ 2 := Nat.sqrt_lt'.mp (by omega)
  have hn' := Nat.sqrt_le_self n
  have stable := D_stable n b hlt (show b ≤ n by omega)
  rw [A007961, hb, rep_mod, ← stable, Nat.mod_eq_of_lt (lt_trans (Dnn_lt n hn) (by decide))]

theorem E_step (n : ℕ) : D (n + 1) (n + 1) = D n n + 1 ∨ D (n + 1) (n + 1) = 0 := by
  have stable := D_stable n n (by nlinarith) (Nat.le_succ n)
  rw [← stable]
  exact D_step (n + 1) n

theorem window (n : ℕ) : ∃ j, n < j ∧ j ≤ n + 4 ∧ D j j = 0 := by
  by_contra! h
  have rising (k : ℕ) (hk : k ≤ 4) : D (n + k) (n + k) = D n n + k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases E_step (n + k) with hs | hz
      · rw [show n + (k + 1) = n + k + 1 by omega, hs, ih (by omega), Nat.add_assoc]
      · exact (h _ (by omega) (by omega) hz).elim
  have := rising 4 (by decide)
  have := Dnn_lt (n + 4) (by omega)
  omega

/-- The predicate of the statement. -/
abbrev P (m : ℕ) : Prop := 1 ≤ m ∧ A007961 m % 10 = 0

theorem P_iff (m : ℕ) : P m ↔ 1 ≤ m ∧ D m m = 0 := by
  exact and_congr_right fun h => by rw [last_digit m h]

theorem pval (m : ℕ) (h1 : 1 ≤ m) (h : D m m = 0) : P m := (P_iff m).2 ⟨h1, h⟩

theorem npval (m : ℕ) (h : D m m ≠ 0) : ¬ P m := fun hp => h ((P_iff m).1 hp).2

theorem P_infinite : (Set.ofPred P).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj1, -, hj3⟩ := window N
  exact ⟨j, pval j (by omega) hj3, hj1⟩

theorem a_succ (k : ℕ) : a (k + 1) = Nat.nth P k := by
  show Nat.nth P (k + 1 - 1) = Nat.nth P k
  rw [Nat.add_sub_cancel]

theorem a_succ_succ (k : ℕ) : a (k + 1 + 1) = Nat.nth P (k + 1) := a_succ (k + 1)

theorem gap (k : ℕ) : Nat.nth P k < Nat.nth P (k + 1) ∧ Nat.nth P (k + 1) ≤ Nat.nth P k + 4 := by
  have hlt : Nat.nth P k < Nat.nth P (k + 1) :=
    Nat.nth_strictMono P_infinite (show k < k + 1 by omega)
  refine ⟨hlt, ?_⟩
  obtain ⟨j, hj1, hj2, hj3⟩ := window (Nat.nth P k)
  have hPj : P j := pval j (by omega) hj3
  by_contra hcon
  have h1 : j < Nat.nth P (k + 1) := by omega
  have h2 := Nat.le_nth_of_lt_nth_succ h1 hPj
  omega

theorem consec (m m' : ℕ) (hm : P m) (hm' : P m') (hlt : m < m')
    (hgap : ∀ j, m < j → j < m' → ¬ P j) : ∃ n, 1 ≤ n ∧ a (n + 1) - a n = m' - m := by
  have hr : m ∈ Set.range (Nat.nth P) := by
    rw [Nat.range_nth_of_infinite P_infinite]
    exact hm
  obtain ⟨k, hk⟩ := Set.mem_range.mp hr
  have h1 : Nat.nth P k < Nat.nth P (k + 1) :=
    Nat.nth_strictMono P_infinite (show k < k + 1 by omega)
  have h2 : P (Nat.nth P (k + 1)) := Nat.nth_mem_of_infinite P_infinite (k + 1)
  have h3 : m' ≤ Nat.nth P (k + 1) := by
    by_contra hc
    exact hgap _ (by omega) (by omega) h2
  have h4 : Nat.nth P (k + 1) ≤ m' := by
    by_contra hc
    have h5 := Nat.le_nth_of_lt_nth_succ (show m' < Nat.nth P (k + 1) by omega) hm'
    omega
  refine ⟨k + 1, by omega, ?_⟩
  rw [a_succ_succ, a_succ]
  omega

private theorem gap_witness (d : ℕ) (h₁ : 1 ≤ d) (h₄ : d ≤ 4) :
    ∃ n, 1 ≤ n ∧ a (n + 1) - a n = d := by
  let start : Fin 4 → ℕ := ![8, 34, 13, 4]
  have checked : ∀ i : Fin 4,
      let m := start i
      let m' := m + i.val + 1
      1 ≤ m ∧ D m m = 0 ∧ D m' m' = 0 ∧
        ∀ j : Fin m', m < j.val → D j.val j.val ≠ 0 := by decide +kernel
  let i : Fin 4 := ⟨d - 1, by omega⟩
  obtain ⟨hm, h0, h0', hbetween⟩ := checked i
  obtain ⟨n, hn, hg⟩ := consec (start i) (start i + i.val + 1)
    (pval _ hm h0) (pval _ (by omega) h0') (by omega)
    (fun j hj hj' => npval j (hbetween ⟨j, hj'⟩ hj))
  refine ⟨n, hn, ?_⟩
  dsimp [i] at hg
  omega

theorem main_proof : {d : ℕ | ∃ n : ℕ, 1 ≤ n ∧ a (n + 1) - a n = d} = {1, 2, 3, 4} := by
  apply Set.ext
  intro d
  constructor
  · rintro ⟨n, hn, hd⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_succ_succ, a_succ] at hd
    obtain ⟨g1, g2⟩ := gap k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    exact gap_witness d (by omega) (by omega)

end S07A376357

theorem OMA.solution : type_of% @OMA.S_oeis_a376357.main := S07A376357.main_proof