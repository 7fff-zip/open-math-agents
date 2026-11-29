import OMAStatements.S_oeis_a162634

namespace OMA.S_oeis_a162634

open BigOperators

private theorem bit_le (k : ℕ) : tm k ≤ 1 := by
  unfold tm
  omega

private theorem block_complement (n k : ℕ) (hk : k < 2 ^ n) :
    tm (2 ^ n + k) + tm k = 1 := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    decide
  | succ n ih =>
    rw [pow_succ] at hk ⊢
    have hdiv : k / 2 < 2 ^ n := by omega
    have hm : (2 ^ n * 2 + k) % 2 = k % 2 := by omega
    have hd : (2 ^ n * 2 + k) / 2 = 2 ^ n + k / 2 := by omega
    have ha := ih (k / 2) hdiv
    unfold tm at ha ⊢
    rw [Nat.digits_def' (by decide : 1 < 2) (by positivity), hm, hd, List.sum_cons]
    by_cases h : k = 0
    · subst k
      simpa [Nat.digits_zero] using ha
    · rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < k), List.sum_cons]
      omega

private noncomputable def initialSum (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (tm k : ℝ) / 2 ^ (k + 1)

private theorem geom_prefix (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 : ℝ) / 2 ^ (k + 1) = 1 - 1 / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private theorem prefix_double (n : ℕ) :
    initialSum (2 ^ (n + 1)) =
      initialSum (2 ^ n) + (1 - 1 / (2 : ℝ) ^ (2 ^ n) - initialSum (2 ^ n)) / 2 ^ (2 ^ n) := by
  rw [pow_succ, mul_two]
  unfold initialSum
  rw [Finset.sum_range_add, ← geom_prefix, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hc : (tm (2 ^ n + k) : ℝ) + (tm k : ℝ) = 1 := by
    exact_mod_cast block_complement n k (Finset.mem_range.mp hk)
  rw [show 2 ^ n + k + 1 = 2 ^ n + (k + 1) by omega, pow_add]
  rw [show (tm (2 ^ n + k) : ℝ) = 1 - (tm k : ℝ) by linarith]
  ring

private theorem a_succ_real (n : ℕ) :
    (a (n + 1) : ℝ) = 1 + ((2 : ℝ) ^ (2 ^ n) - 1) * a n := by
  rw [a, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow]
  norm_num

private theorem block_base (n : ℕ) :
    (2 : ℝ) ^ (2 ^ (n + 1) : ℕ) = ((2 : ℝ) ^ (2 ^ n : ℕ)) ^ 2 := by
  rw [pow_succ (2 : ℕ), pow_mul]

/-- The first block, read as a binary integer, is `a n - 1`. -/
private theorem prefix_formula (n : ℕ) :
    initialSum (2 ^ n) = ((a n : ℝ) - 1) / 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [initialSum, a, tm]
  | succ n ih =>
    rw [prefix_double, ih, a_succ_real, block_base]
    have h : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    field_simp; ring

private noncomputable def tail (m : ℕ) : ℝ :=
  ∑' k : ℕ, (tm (m + k) : ℝ) / 2 ^ (k + 1)

private theorem geom_sum : HasSum (fun k : ℕ => (1 : ℝ) / 2 ^ (k + 1)) 1 := by
  simpa only [pow_succ', div_div] using hasSum_geometric_two' 1

private theorem tail_summable (m : ℕ) :
    Summable (fun k : ℕ => (tm (m + k) : ℝ) / 2 ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) geom_sum.summable
  exact div_le_div_of_nonneg_right (by exact_mod_cast bit_le (m + k)) (by positivity)

private theorem tail_bounds (m : ℕ) : 0 ≤ tail m ∧ tail m ≤ 1 := by
  refine ⟨tsum_nonneg (fun _ => by positivity), ?_⟩
  rw [← geom_sum.tsum_eq]
  exact (tail_summable m).tsum_le_tsum
    (fun k => div_le_div_of_nonneg_right (by exact_mod_cast bit_le (m + k)) (by positivity))
    geom_sum.summable

private theorem tail_split (m l : ℕ) :
    tail m = (∑ k ∈ Finset.range l, (tm (m + k) : ℝ) / 2 ^ (k + 1)) +
      tail (m + l) / 2 ^ l := by
  unfold tail
  rw [← (tail_summable m).sum_add_tsum_nat_add l, ← tsum_div_const]
  congr 1
  apply tsum_congr
  intro k
  rw [show m + (k + l) = m + l + k by omega,
    show k + l + 1 = (k + 1) + l by omega, pow_add, div_div]

/-- Starting at the next block, the first three digits are `100`. -/
private theorem tail_at_block (n : ℕ) (hn : 2 ≤ n) :
    1 / 2 ≤ tail (2 ^ n) ∧ tail (2 ^ n) ≤ 5 / 8 := by
  have hpow : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ (2 : ℕ) := rfl
         _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have h0 := block_complement n 0 (by omega)
  have h1 := block_complement n 1 (by omega)
  have h2 := block_complement n 2 (by omega)
  have e0 : tm 0 = 0 := by decide
  have e1 : tm 1 = 1 := by decide
  have e2 : tm 2 = 1 := by decide
  have b0 : tm (2 ^ n + 0) = 1 := by omega
  have b1 : tm (2 ^ n + 1) = 0 := by omega
  have b2 : tm (2 ^ n + 2) = 0 := by omega
  rw [tail_split (2 ^ n) 3]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, b0, b1, b2]
  norm_num
  have hb := tail_bounds (2 ^ n + 3)
  constructor <;> linarith [hb.1, hb.2]

private noncomputable def approx (n : ℕ) : ℝ := (a n : ℝ) / (2 ^ (2 ^ n) + 1)

private theorem approx_succ (n : ℕ) :
    approx (n + 1) =
      approx n + (1 - 2 * approx n) / (((2 : ℝ) ^ (2 ^ n)) ^ 2 + 1) := by
  unfold approx
  rw [a_succ_real, block_base]
  have h : 0 < (2 : ℝ) ^ (2 ^ n) := by positivity
  field_simp; ring

private theorem approx_bounds (n : ℕ) (hn : 1 ≤ n) :
    2 / 5 ≤ approx n ∧ approx n ≤ 1 / 2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      norm_num [approx, a]
    · have hb := ih (by omega)
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
        exact one_le_pow₀ (by norm_num)
      have hd : (2 : ℝ) ≤ ((2 : ℝ) ^ (2 ^ n)) ^ 2 + 1 := by nlinarith
      rw [approx_succ]
      constructor
      · have hz : 0 ≤ 1 - 2 * approx n := by linarith [hb.2]
        linarith [div_nonneg hz (show 0 ≤ ((2 : ℝ) ^ (2 ^ n)) ^ 2 + 1 by positivity)]
      · have hz : 0 ≤ 1 / 2 - approx n := by linarith [hb.2]
        have hu : (1 - 2 * approx n) / (((2 : ℝ) ^ (2 ^ n)) ^ 2 + 1) ≤ 1 / 2 - approx n := by
          apply (div_le_iff₀ (by positivity)).2
          nlinarith [mul_nonneg hz (sub_nonneg.mpr hd)]
        linarith

private theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    ∃ k : ℕ, (GenContFract.of tmConst).convs k = (a n : ℝ) / ((2 : ℝ) ^ (2 ^ n) + 1) := by
  intro n hn
  let B : ℝ := 2 ^ (2 ^ n)
  have hB : 0 < B := by dsimp [B]; positivity
  have hB4 : 4 ≤ B := by
    have h : 2 ≤ (2 : ℕ) ^ n := by
      calc 2 = 2 ^ (1 : ℕ) := rfl
           _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    dsimp [B]
    calc (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
         _ ≤ 2 ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) h
  have hc : tmConst = initialSum (2 ^ (n + 1)) + tail (2 ^ (n + 1)) / B ^ 2 := by
    have h := tail_split 0 (2 ^ (n + 1))
    simp only [zero_add] at h
    rw [block_base] at h
    simpa [tail, tmConst, initialSum, B] using h
  -- The approximation has the same initial block as the constant and repeats after it.
  have he : tmConst - approx n = (tail (2 ^ (n + 1)) - approx n) / B ^ 2 := by
    rw [hc, prefix_formula, a_succ_real, block_base]
    change (1 + (B - 1) * (a n : ℝ) - 1) / B ^ 2 + _ / B ^ 2 -
      (a n : ℝ) / (B + 1) = (_ - (a n : ℝ) / (B + 1)) / B ^ 2
    field_simp; ring
  have ht := tail_at_block (n + 1) (by omega)
  have hr := approx_bounds n hn
  have herr : |tmConst - approx n| < 1 / (2 * (B + 1) ^ 2) := by
    rw [he, abs_of_nonneg (div_nonneg (by linarith [ht.1, hr.2]) (by positivity))]
    calc
      _ < (1 / 4) / B ^ 2 := by
        apply div_lt_div_of_pos_right _ (by positivity)
        linarith [ht.2, hr.1]
      _ ≤ 1 / (2 * (B + 1) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hB4) (show 0 ≤ B + 2 by positivity)]
  let d : ℕ := 2 ^ (2 ^ n) + 1
  let q : ℚ := Rat.divInt (a n : ℤ) (d : ℤ)
  have hq : (q : ℝ) = approx n := by
    dsimp only [q, approx]
    rw [Rat.cast_divInt]
    push_cast [d]
    rfl
  have hd : q.den ≤ d := Nat.le_of_dvd (by dsimp [d]; positivity)
    (by exact_mod_cast Rat.den_dvd (a n : ℤ) (d : ℤ))
  have hden : (q.den : ℝ) ≤ B + 1 := by
    dsimp [B]
    simpa [d, Nat.cast_add, Nat.cast_pow] using (Nat.cast_le.mpr hd : (q.den : ℝ) ≤ (d : ℝ))
  have hleg : |tmConst - (q : ℝ)| < 1 / (2 * (q.den : ℝ) ^ 2) := by
    rw [hq]
    refine herr.trans_le ?_
    have hpos : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  obtain ⟨k, hk⟩ := Real.exists_convs_eq_rat hleg
  exact ⟨k, hk.trans hq⟩

end OMA.S_oeis_a162634

theorem OMA.solution : type_of% @OMA.S_oeis_a162634.main :=
  OMA.S_oeis_a162634.main_proof
