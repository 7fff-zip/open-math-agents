import OMAStatements.S_oeis_a316942

/-!
# Proof of the conjecture in OEIS A316942: `a(n)/n -> 1/2`

Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(1) = a(2) = 1` and `a(n) = n - a(pi(n)) - a(n - pi(n))`, with `pi` the prime counting
function.

1. The list-based definition of the statement satisfies this recurrence (`a_rec`).
2. Consecutive terms differ by 0 or 1 (`a_step`, strong induction: passing from `n` to `n+1`
   moves exactly one of the two arguments `pi(n)`, `n - pi(n)` by one).
3. Hence `|2 a(n) - n| <= pi(n)` for `n >= 3` (`key_bound`): with `p = pi(n)`,
   `n - 2 a(n) = a(p) + a(n-p) - a(n)`, where `0 <= a(n) - a(n-p) <= p` and `0 <= a(p) <= p`.
4. `pi(n)/n -> 0` by Chebyshev's upper bound, so `a(n)/n -> 1/2`.
-/

open OMA.S_oeis_a316942 Filter Topology

/-! ### The list-based definition satisfies the recurrence -/

private theorem table_succ (k : ℕ) :
    table (k + 1) = table k ++
      [((table k).length + 1) - term (table k) (Nat.primeCounting ((table k).length + 1))
        - term (table k) (((table k).length + 1) - Nat.primeCounting ((table k).length + 1))] :=
  rfl

private theorem table_length (k : ℕ) : (table k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [table_succ, List.length_append, List.length_singleton, ih]

private theorem table_getD_succ (k i : ℕ) (hi : i < k + 2) :
    (table (k + 1)).getD i 0 = (table k).getD i 0 := by
  rw [table_succ]
  exact List.getD_append _ _ _ _ (by rw [table_length]; exact hi)

private theorem table_getD_mono (k i : ℕ) (hi : i < k + 2) (j : ℕ) (hkj : k ≤ j) :
    (table j).getD i 0 = (table k).getD i 0 := by
  induction j, hkj using Nat.le_induction with
  | base => rfl
  | succ j hkj ih => rw [table_getD_succ j i (by omega), ih]

private theorem term_table (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k + 2) : term (table k) n = a n := by
  unfold a term
  rw [if_neg (by omega), if_neg (by omega),
    table_getD_mono (n - 2) (n - 1) (by omega) k (by omega),
    table_getD_mono (n - 2) (n - 1) (by omega) n (by omega)]

private theorem a_one : a 1 = 1 := (term_table 1 0 (by omega) (by omega)).symm

private theorem a_two : a 2 = 1 := (term_table 2 0 (by omega) (by omega)).symm

private theorem pc_succ (n : ℕ) :
    Nat.primeCounting (n + 1) = Nat.primeCounting n + if (n + 1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (n + 1)

private theorem pc_lt (n : ℕ) (hn : 1 ≤ n) : Nat.primeCounting n < n := by
  induction n, hn using Nat.le_induction with
  | base => rw [Nat.primeCounting_one]; omega
  | succ n hn ih =>
    rw [pc_succ]
    split_ifs <;> omega

private theorem pc_pos (n : ℕ) (hn : 2 ≤ n) : 1 ≤ Nat.primeCounting n := by
  have h : Nat.primeCounting n ≠ 0 := by
    intro h0
    rw [Nat.primeCounting_eq_zero_iff] at h0
    omega
  omega

private theorem a_rec (n : ℕ) (hn : 3 ≤ n) :
    a n = n - a (Nat.primeCounting n) - a (n - Nat.primeCounting n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hp1 : 1 ≤ Nat.primeCounting (k + 3) := pc_pos _ (by omega)
  have hp2 : Nat.primeCounting (k + 3) < k + 3 := pc_lt _ (by omega)
  have h1 : term (table (k + 1)) (k + 3) = a (k + 3) := term_table (k + 3) (k + 1) (by omega) (by omega)
  have h2 : term (table (k + 1)) (k + 3)
      = (k + 3) - term (table k) (Nat.primeCounting (k + 3))
        - term (table k) ((k + 3) - Nat.primeCounting (k + 3)) := by
    have h3 : term (table (k + 1)) (k + 3) = (table (k + 1)).getD (k + 2) 0 := by
      unfold term
      rw [if_neg (by omega)]
      rfl
    rw [h3, table_succ, List.getD_append_right _ _ _ _ (by rw [table_length]), table_length]
    have h4 : k + 2 - (k + 2) = 0 := by omega
    rw [h4]
    rfl
  rw [← h1, h2, term_table _ k hp1 (by omega), term_table _ k (by omega) (by omega)]

/-! ### Consecutive terms differ by 0 or 1 -/

private theorem a_le_of_steps (m : ℕ)
    (h : ∀ k, 1 ≤ k → k < m → a k ≤ a (k + 1) ∧ a (k + 1) ≤ a k + 1) :
    ∀ k, 1 ≤ k → k ≤ m → a k ≤ k := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base => intro _; rw [a_one]
  | succ k hk ih =>
    intro hkm
    have h1 := h k hk (by omega)
    have h2 := ih (by omega)
    omega

private theorem a_step : ∀ n, 1 ≤ n → a n ≤ a (n + 1) ∧ a (n + 1) ≤ a n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge n 3 with h3 | h3
    · have hcases : n = 1 ∨ n = 2 := by omega
      rcases hcases with rfl | rfl
      · rw [a_one, a_two]; omega
      · have h := a_rec 3 (le_refl 3)
        have hp : Nat.primeCounting 3 = 2 := by decide
        rw [hp, a_two, a_one] at h
        rw [a_two, h]
        omega
    · have hle := a_le_of_steps n (fun k hk1 hkn => ih k hkn hk1)
      have hp1 : 1 ≤ Nat.primeCounting n := pc_pos n (by omega)
      have hp2 : Nat.primeCounting n < n := pc_lt n (by omega)
      have hr := a_rec n h3
      have hr' := a_rec (n + 1) (by omega)
      rw [pc_succ n] at hr'
      have hap := hle (Nat.primeCounting n) hp1 (by omega)
      have hanp := hle (n - Nat.primeCounting n) (by omega) (by omega)
      have hs1 := ih (Nat.primeCounting n) hp2 hp1
      have hs2 := ih (n - Nat.primeCounting n) (by omega) (by omega)
      generalize Nat.primeCounting n = p at hp1 hp2 hr hr' hap hanp hs1 hs2
      by_cases hprime : (n + 1).Prime
      · rw [if_pos hprime] at hr'
        have e : n + 1 - (p + 1) = n - p := by omega
        rw [e] at hr'
        omega
      · rw [if_neg hprime, add_zero] at hr'
        have e : n + 1 - p = (n - p) + 1 := by omega
        rw [e] at hr'
        omega

private theorem a_lip (k : ℕ) (hk : 1 ≤ k) (m : ℕ) : a k ≤ a (k + m) ∧ a (k + m) ≤ a k + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := a_step (k + m) (by omega)
    rw [← add_assoc]
    omega

private theorem a_le (k : ℕ) (hk : 1 ≤ k) : a k ≤ k := by
  have h := a_lip 1 (le_refl 1) (k - 1)
  have e : 1 + (k - 1) = k := by omega
  rw [e, a_one] at h
  omega

/-! ### The deviation from `n/2` is at most `π(n)` -/

private theorem key_bound (n : ℕ) (hn : 3 ≤ n) :
    2 * a n ≤ n + Nat.primeCounting n ∧ n ≤ 2 * a n + Nat.primeCounting n := by
  have hp1 : 1 ≤ Nat.primeCounting n := pc_pos n (by omega)
  have hp2 : Nat.primeCounting n < n := pc_lt n (by omega)
  have hr := a_rec n hn
  have hap := a_le (Nat.primeCounting n) hp1
  have hanp := a_le (n - Nat.primeCounting n) (by omega)
  have hl := a_lip (n - Nat.primeCounting n) (by omega) (Nat.primeCounting n)
  have e : n - Nat.primeCounting n + Nat.primeCounting n = n := by omega
  rw [e] at hl
  generalize Nat.primeCounting n = p at hp1 hp2 hr hap hanp hl
  omega

/-! ### `π(n)/n → 0` and the limit -/

private theorem pc_div_tendsto :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hC := Chebyshev.eventually_primeCounting_le (ε := 1) one_pos
  have hC' : ∀ᶠ n : ℕ in atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
    have := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually hC
    filter_upwards [this] with n hn
    simpa using hn
  have hlim : Tendsto (fun n : ℕ => (Real.log 4 + 1) / Real.log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with n
    positivity
  · filter_upwards [hC', eventually_ge_atTop 2] with n hn h2
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    rw [div_le_iff₀ hn0]
    have e : (Real.log 4 + 1) / Real.log (n : ℝ) * (n : ℝ)
        = (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by ring
    rw [e]
    exact hn

theorem OMA.solution : type_of% @OMA.S_oeis_a316942.main := by
  have h0 := pc_div_tendsto
  have hlo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h0
    rw [sub_zero] at h
    exact h
  have hhi : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + (Nat.primeCounting n : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
    rw [add_zero] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨_, h2⟩ := key_bound n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h2' : (n : ℝ) ≤ 2 * (a n : ℝ) + (Nat.primeCounting n : ℝ) := by exact_mod_cast h2
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn0]
    linarith
  · filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨h1, _⟩ := key_bound n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1' : 2 * (a n : ℝ) ≤ (n : ℝ) + (Nat.primeCounting n : ℝ) := by exact_mod_cast h1
    rw [div_le_iff₀ hn0]
    have e : ((1 / 2 : ℝ) + (Nat.primeCounting n : ℝ) / (n : ℝ)) * (n : ℝ)
        = (n : ℝ) / 2 + (Nat.primeCounting n : ℝ) := by
      field_simp
    rw [e]
    linarith

