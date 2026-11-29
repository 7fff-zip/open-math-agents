import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4

-- Proof of CollatzConjecture.collatz_conjecture.R3.H1.R4.H1 (Abel-summation density inequality)
-- Credit: @Twalways

/-!
# Lower Natural Density <= Lower Logarithmic Density via Discrete Abel Summation

We prove unconditionally for every `S : ℕ → Prop` that if `S` has lower logarithmic density `0`
(measured against the harmonic sums `H(Y) = ∑_{n < Y} 1 / (n + 1)`), then `S` has lower natural
density `0`:

1. **Exact discrete Abel summation (summation by parts)**: for every `Y >= 1`,
   `∑_{1 <= n < Y, S n} 1 / n = S1(Y) / Y + ∑_{1 <= k < Y} S1(k + 1) / (k * (k + 1))`.
2. **Divergence of harmonic sums**: `H(2 ^ r) >= 1 + r / 2` for every `r : ℕ`, so `H(M) >= 2 * H(N0)`
   for `M = 2 ^ (4 * N0)`.
3. **Contrapositive contradiction**: if `d * |S ∩ [0, X)| >= X` for all `X >= N`, then
   `(2 * d) * S1(k + 1) >= k + 1` for all `k >= max N (2 * d)`, whence
   `(2 * d) * ∑_{1 <= n < Y, S n} 1 / n >= H(Y) - H(N0)`, contradicting lower logarithmic density `0`
   at factor `4 * d`.
-/

private lemma harmonic_le_nat (n : ℕ) :
    (∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1)) ≤ (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (1 : ℚ) / ((n : ℚ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    push_cast
    linarith

private lemma harmonic_block_ge_half (m : ℕ) :
    (1 : ℚ) / 2 ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℚ) / (k + 1) := by
  have hterm : ∀ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
      (1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ) ≤ (1 : ℚ) / (k + 1) := by
    intro k hk
    have hk_lt : k < 2 ^ (m + 1) := (Finset.mem_Ico.mp hk).2
    have hle : ((k : ℚ) + 1) ≤ ((2 ^ (m + 1) : ℕ) : ℚ) := by
      exact_mod_cast (by omega : k + 1 ≤ 2 ^ (m + 1))
    exact one_div_le_one_div_of_le (by positivity) hle
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hcard : 2 ^ (m + 1) - 2 ^ m = 2 ^ m := by rw [pow_succ']; omega
  rw [hcard] at hsum
  have hval : ((2 ^ m : ℕ) : ℚ) * ((1 : ℚ) / ((2 ^ (m + 1) : ℕ) : ℚ)) = (1 : ℚ) / 2 := by
    push_cast
    have hne : (2 : ℚ) ^ m ≠ 0 := by positivity
    rw [pow_succ']
    field_simp
  linarith

private lemma harmonic_two_pow_ge : ∀ r : ℕ,
    (r : ℚ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ r), (1 : ℚ) / (k + 1)
  | 0 => by simp
  | r + 1 => by
    have ih := harmonic_two_pow_ge r
    have hblk := harmonic_block_ge_half r
    have hle : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit : ∑ k ∈ Finset.range (2 ^ (r + 1)), (1 : ℚ) / (k + 1) =
        (∑ k ∈ Finset.range (2 ^ r), (1 : ℚ) / (k + 1)) +
        (∑ k ∈ Finset.Ico (2 ^ r : ℕ) (2 ^ (r + 1) : ℕ), (1 : ℚ) / (k + 1)) := by
      have hu : Finset.range (2 ^ r) ∪ Finset.Ico (2 ^ r) (2 ^ (r + 1)) = Finset.range (2 ^ (r + 1)) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hd : Disjoint (Finset.range (2 ^ r)) (Finset.Ico (2 ^ r) (2 ^ (r + 1))) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
        omega
      rw [← hu, Finset.sum_union hd]
    rw [hsplit]
    push_cast
    linarith

private lemma harmonic_mono {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.range a, (1 : ℚ) / (k + 1) ≤ ∑ k ∈ Finset.range b, (1 : ℚ) / (k + 1) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
  intro k _ _
  positivity

private lemma abel_sum_identity (S : ℕ → Prop) [DecidablePred S] : ∀ Y : ℕ, 1 ≤ Y →
    ∑ n ∈ (Finset.range Y).filter (fun n => 1 ≤ n ∧ S n), (1 : ℚ) / n =
      (((Finset.range Y).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) / Y +
      ∑ k ∈ Finset.Ico 1 Y,
        (((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) / ((k : ℚ) * (k + 1)) := by
  intro Y hY
  induction Y, hY using Nat.le_induction with
  | base =>
    have hempty : (Finset.range 1).filter (fun n => 1 ≤ n ∧ S n) = ∅ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hempty]
    simp
  | succ Y hY ih =>
    have hIco : Finset.Ico 1 (Y + 1) = insert Y (Finset.Ico 1 Y) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : Y ∉ Finset.Ico 1 Y := by simp
    rw [hIco, Finset.sum_insert hnotmem]
    have hfilt : (Finset.range (Y + 1)).filter (fun n => 1 ≤ n ∧ S n) =
        if S Y then insert Y ((Finset.range Y).filter (fun n => 1 ≤ n ∧ S n))
        else (Finset.range Y).filter (fun n => 1 ≤ n ∧ S n) := by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hSY : S Y
      · simp [hSY, hY]
      · simp [hSY]
    have hYnot : Y ∉ (Finset.range Y).filter (fun n => 1 ≤ n ∧ S n) := by
      simp
    have hYpos : (Y : ℚ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
    have hY1pos : ((Y : ℚ) + 1) ≠ 0 := by positivity
    by_cases hSY : S Y
    · rw [hfilt, if_pos hSY, Finset.sum_insert hYnot, Finset.card_insert_of_notMem hYnot, ih]
      push_cast
      field_simp
      ring
    · rw [hfilt, if_neg hSY, ih]
      push_cast
      field_simp
      ring

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4.H1 := by
  classical
  intro S hlog d N hd
  by_contra hno
  push_neg at hno
  set N0 := max N (2 * d)
  have hN0_ge_N : N ≤ N0 := le_max_left _ _
  have hN0_ge_2d : 2 * d ≤ N0 := le_max_right _ _
  have hN0_pos : 1 ≤ N0 := by omega
  set M := max (N0 + 2) (2 ^ (4 * N0))
  obtain ⟨Y, hYM, hYlog⟩ := hlog (4 * d) M (by omega)
  have hY_ge_N0 : N0 + 2 ≤ Y := le_trans (le_max_left _ _) hYM
  have hY_ge_pow : 2 ^ (4 * N0) ≤ Y := le_trans (le_max_right _ _) hYM
  have hY1 : 1 ≤ Y := by omega
  have habel := abel_sum_identity S Y hY1
  let L := ∑ n ∈ (Finset.range Y).filter (fun n => 1 ≤ n ∧ S n), (1 : ℚ) / n
  have hterm_ge : ∀ k ∈ Finset.Ico N0 Y,
      (1 : ℚ) / (k + 1) ≤
        (2 * d : ℚ) *
          ((((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) /
            ((k : ℚ) * (k + 1))) := by
    intro k hk
    have hk_ge : N0 ≤ k := (Finset.mem_Ico.mp hk).1
    have hX : k + 1 ≤ d * ((Finset.range (k + 1)).filter S).card := by
      refine le_trans (hno (k + 1) (by omega)) (le_of_eq ?_)
      congr 2
    have hcard_diff :
        ((Finset.range (k + 1)).filter S).card ≤
          ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card + 1 := by
      have hsub : (Finset.range (k + 1)).filter S ⊆
          ({0} : Finset ℕ) ∪ (Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n) := by
        intro x hx
        obtain ⟨hxk, hxS⟩ := Finset.mem_filter.mp hx
        by_cases hx0 : x = 0
        · exact Finset.mem_union_left _ (by simp [hx0])
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxk, by omega, hxS⟩)
      calc ((Finset.range (k + 1)).filter S).card
          ≤ (({0} : Finset ℕ) ∪ (Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card :=
            Finset.card_le_card hsub
        _ ≤ ({0} : Finset ℕ).card + ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card :=
            Finset.card_union_le _ _
        _ = ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card + 1 := by
            simp [add_comm]
    have h2d_nat : k + 1 ≤ 2 * d * ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card := by
      have h1 : k + 1 ≤ d * (((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card + 1) :=
        le_trans hX (Nat.mul_le_mul_left d hcard_diff)
      have h2 : d * (((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card + 1) =
          d * ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card + d := by ring
      have h3 : 2 * d * ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card =
          d * ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card +
          d * ((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card := by ring
      omega
    have h2d_q : ((k : ℚ) + 1) ≤
        (2 * d : ℚ) * (((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) := by
      exact_mod_cast h2d_nat
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hstep1 : (1 : ℚ) / (k : ℚ) ≤
        (2 * d : ℚ) *
          ((((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) /
            ((k : ℚ) * (k + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (mul_pos hk_pos hk1_pos), one_div, inv_mul_eq_div,
          div_le_iff₀ hk_pos]
      nlinarith only [h2d_q, hk_pos]
    have hstep2 : (1 : ℚ) / ((k : ℚ) + 1) ≤ (1 : ℚ) / (k : ℚ) :=
      one_div_le_one_div_of_le hk_pos (by linarith)
    exact le_trans hstep2 hstep1
  have hIco_sub : Finset.Ico N0 Y ⊆ Finset.Ico 1 Y := by
    intro k hk
    simp only [Finset.mem_Ico] at hk ⊢
    omega
  have h2dL : ∑ k ∈ Finset.Ico N0 Y, (1 : ℚ) / (k + 1) ≤ (2 * d : ℚ) * L := by
    calc ∑ k ∈ Finset.Ico N0 Y, (1 : ℚ) / (k + 1)
        ≤ ∑ k ∈ Finset.Ico N0 Y,
            (2 * d : ℚ) *
              ((((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) /
                ((k : ℚ) * (k + 1))) := Finset.sum_le_sum hterm_ge
      _ ≤ ∑ k ∈ Finset.Ico 1 Y,
            (2 * d : ℚ) *
              ((((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) /
                ((k : ℚ) * (k + 1))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hIco_sub
          intro k _ _
          positivity
      _ = (2 * d : ℚ) *
            ∑ k ∈ Finset.Ico 1 Y,
              (((Finset.range (k + 1)).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) /
                ((k : ℚ) * (k + 1)) := by rw [← Finset.mul_sum]
      _ ≤ (2 * d : ℚ) * L := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [L]
          rw [habel]
          have hnonneg : (0 : ℚ) ≤ (((Finset.range Y).filter (fun n => 1 ≤ n ∧ S n)).card : ℚ) / Y := by
            positivity
          linarith
  have hsplit : ∑ k ∈ Finset.range Y, (1 : ℚ) / (k + 1) =
      (∑ k ∈ Finset.range N0, (1 : ℚ) / (k + 1)) +
      (∑ k ∈ Finset.Ico N0 Y, (1 : ℚ) / (k + 1)) := by
    have hu : Finset.range N0 ∪ Finset.Ico N0 Y = Finset.range Y := by
      ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hd' : Disjoint (Finset.range N0) (Finset.Ico N0 Y) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [← hu, Finset.sum_union hd']
  have hHY_ge : 2 * (∑ k ∈ Finset.range N0, (1 : ℚ) / (k + 1)) ≤
      ∑ k ∈ Finset.range Y, (1 : ℚ) / (k + 1) := by
    have h1 := harmonic_le_nat N0
    have h2 := harmonic_two_pow_ge (4 * N0)
    have h3 := harmonic_mono hY_ge_pow
    push_cast at h2
    linarith only [h1, h2, h3]
  have h4dL_ge : ∑ k ∈ Finset.range Y, (1 : ℚ) / (k + 1) ≤ (4 * d : ℚ) * L := by
    linarith only [hsplit, hHY_ge, h2dL]
  have h4dL_lt : (4 * d : ℚ) * L < ∑ k ∈ Finset.range Y, (1 : ℚ) / (k + 1) := by
    refine lt_of_eq_of_lt ?_ hYlog
    have h4 : (4 * d : ℚ) = ((4 * d : ℕ) : ℚ) := by push_cast; rfl
    rw [h4]
  exact absurd h4dL_ge (not_le_of_gt h4dL_lt)
