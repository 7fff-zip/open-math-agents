import OMAStatements.S_oeis_a079555

/-!
# oeis-a079555: Euler's identity at `q = 1/2`

Let `c n = 1 / ∏_{i=2}^n (2^i - 1)` and `T N n = c n · ∏_{j<n} (1 - 2^{-(N-j)})` (natural
subtraction, so `T N n = 0` for `n > N`). The `q`-Pascal recursion
`T (N+1) (n+1) = T N (n+1) + 2^{-(N+1)} T N n` (from `c (n+1) (2^{n+1} - 1) = c n`) gives the
finite identity `∏_{k=1}^N (1 + 2^{-k}) = ∑_{n ≤ N} T N n` by induction. Each `T N n → c n` and
`0 ≤ T N n ≤ c n ≤ 2 · 2^{-n}`, so Tannery's theorem gives the limit `∑ c n`, which is
`c 0 + c 1 + ∑_{k} c (k+2) = 2 + ∑_k 1 / ∏_{i=2}^{k+2} (2^i - 1)`.
-/

-- Problem: OEIS A079555 (Schulte's series for ∏ (1 + 2^-k))
-- Credit: @SulkBash

open Finset Filter Topology

namespace A079555

/-- `c n = 1 / ∏_{i=2}^n (2^i - 1)`. -/
noncomputable def c (n : ℕ) : ℝ := 1 / ∏ i ∈ Icc 2 n, ((2 : ℝ) ^ i - 1)

lemma prod_pos' (n : ℕ) : 0 < ∏ i ∈ Icc 2 n, ((2 : ℝ) ^ i - 1) := by
  apply Finset.prod_pos
  intro i hi
  have h2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
  have h4 : (4 : ℝ) ≤ 2 ^ i := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h2
  linarith

lemma c_pos (n : ℕ) : 0 < c n := div_pos one_pos (prod_pos' n)

lemma c_zero : c 0 = 1 := by
  have h : Finset.Icc 2 0 = (∅ : Finset ℕ) := by decide
  simp [c, h]

lemma c_one : c 1 = 1 := by
  have h : Finset.Icc 2 1 = (∅ : Finset ℕ) := by decide
  simp [c, h]

lemma c_succ (n : ℕ) : c (n + 1) * ((2 : ℝ) ^ (n + 1) - 1) = c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [c_one, c_zero]
    norm_num
  · unfold c
    rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ n + 1)]
    have h1 := prod_pos' n
    have h2 : (0 : ℝ) < 2 ^ (n + 1) - 1 := by
      have : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    field_simp

lemma c_le (n : ℕ) : c n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => rw [c_zero]; norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [c_one]; norm_num
    · have h := c_succ n
      have h3 : (2 : ℝ) ≤ 2 ^ (n + 1) - 1 := by
        have : (4 : ℝ) ≤ 2 ^ (n + 1) := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      have hc := c_pos (n + 1)
      have hm := mul_le_mul_of_nonneg_left h3 hc.le
      rw [pow_succ]
      nlinarith

/-- The finite `q`-binomial terms. -/
noncomputable def T (N n : ℕ) : ℝ := c n * ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j))

lemma T_zero (N : ℕ) : T N 0 = 1 := by simp [T, c_zero]

lemma T_big (N : ℕ) {n : ℕ} (h : N < n) : T N n = 0 := by
  unfold T
  rw [Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr h) (by simp)]
  simp

lemma factor_nonneg (N j : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ (N - j) := by
  have : (1 / 2 : ℝ) ^ (N - j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma T_nonneg (N n : ℕ) : 0 ≤ T N n :=
  mul_nonneg (c_pos n).le (Finset.prod_nonneg (fun j _ => factor_nonneg N j))

lemma T_le (N n : ℕ) : T N n ≤ c n := by
  unfold T
  have hP : ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j)) ≤ 1 := by
    apply Finset.prod_le_one (fun j _ => factor_nonneg N j)
    intro j _
    have : 0 ≤ (1 / 2 : ℝ) ^ (N - j) := by positivity
    linarith
  calc c n * ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j)) ≤ c n * 1 :=
        mul_le_mul_of_nonneg_left hP (c_pos n).le
    _ = c n := mul_one _

lemma T_succ (N n : ℕ) : T (N + 1) (n + 1) = T N (n + 1) + (1 / 2 : ℝ) ^ (N + 1) * T N n := by
  unfold T
  rw [Finset.prod_range_succ' (fun j => 1 - (1 / 2 : ℝ) ^ (N + 1 - j)),
    Finset.prod_range_succ (fun j => 1 - (1 / 2 : ℝ) ^ (N - j))]
  have hsh : ∀ j, (1 - (1 / 2 : ℝ) ^ (N + 1 - (j + 1))) = 1 - (1 / 2 : ℝ) ^ (N - j) := by
    intro j
    congr 2
    omega
  simp only [hsh, Nat.sub_zero]
  have hc := c_succ n
  by_cases hn : n ≤ N
  · obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
    have e1 : n + d - n = d := by omega
    rw [e1]
    have e2 : (1 / 2 : ℝ) ^ (n + d + 1) = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e2, ← hc]
    have hx : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination (-(c (n + 1) * (∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (n + d - j))) *
      (1 / 2 : ℝ) ^ d)) * hx
  · have hP : ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j)) = 0 :=
      Finset.prod_eq_zero (i := N) (Finset.mem_range.mpr (by omega)) (by simp)
    rw [hP]
    ring

lemma prod_eq_sum (N : ℕ) :
    ∏ k ∈ Icc 1 N, (1 + (1 / 2 : ℝ) ^ k) = ∑ n ∈ range (N + 1), T N n := by
  induction N with
  | zero =>
    have h : Finset.Icc 1 0 = (∅ : Finset ℕ) := by decide
    simp [h, T_zero]
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
    have hS : ∑ n ∈ range (N + 1), T N (n + 1) + 1 = ∑ n ∈ range (N + 1), T N n := by
      have h1 := Finset.sum_range_succ' (fun n => T N n) (N + 1)
      rw [Finset.sum_range_succ (fun n => T N n) (N + 1), T_big N (by omega : N < N + 1),
        add_zero, T_zero] at h1
      linarith
    rw [Finset.sum_range_succ' (fun n => T (N + 1) n) (N + 1), T_zero]
    simp only [T_succ]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (-1 : ℝ) * hS

lemma summable_c : Summable c :=
  Summable.of_nonneg_of_le (fun n => (c_pos n).le) c_le
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2)

end A079555

open A079555 in
theorem OMA.solution : type_of% @OMA.S_oeis_a079555.main := by
  have hfun : (fun N : ℕ => ∏ k ∈ Icc 1 N, (1 + (1 / 2 : ℝ) ^ k)) = fun N => ∑' n, T N n := by
    funext N
    rw [prod_eq_sum, tsum_eq_sum (s := range (N + 1))]
    intro n hn
    exact T_big N (by simp at hn; omega)
  have hlim : Tendsto (fun N => ∑' n, T N n) atTop (𝓝 (∑' n, c n)) := by
    apply tendsto_tsum_of_dominated_convergence (bound := fun n => 2 * (1 / 2 : ℝ) ^ n)
    · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
    · intro n
      have hprod : Tendsto (fun N : ℕ => ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j))) atTop
          (𝓝 (∏ j ∈ range n, ((1 : ℝ) - 0))) := by
        apply tendsto_finsetProd
        intro j _
        apply Tendsto.const_sub
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_sub_atTop_nat j)
      simp only [sub_zero, Finset.prod_const_one] at hprod
      have := hprod.const_mul (c n)
      simpa [T] using this
    · refine Eventually.of_forall (fun N n => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (T_nonneg N n)]
      exact (T_le N n).trans (c_le n)
  have hs1 : Summable (fun n => c (n + 1)) := (summable_nat_add_iff 1).mpr summable_c
  have heq : (2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1)) =
      ∑' n, c n := by
    rw [summable_c.tsum_eq_zero_add, hs1.tsum_eq_zero_add, c_zero, zero_add, c_one]
    have h2 : ∀ k : ℕ, c (k + 1 + 1) = (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1) :=
      fun k => rfl
    simp only [h2]
    ring
  rw [hfun, heq]
  exact hlim
