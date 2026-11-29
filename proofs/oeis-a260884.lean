import OMAStatements.S_oeis_a260884

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a260884.Proof

open PowerSeries BigOperators

private noncomputable def eQ (N : ℕ) : ℚ :=
  (N.factorial : ℚ) *
    ∑ j ∈ Finset.range (N + 1), (PowerSeries.coeff N (g ^ j)) / (j.factorial : ℚ)

private noncomputable def derivQ (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f

private lemma coeff_derivQ (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (derivQ f) = ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (k + 1) f := by
  simp [derivQ]

private lemma coeff_mul_range (f h : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (f * h) =
      ∑ i ∈ Finset.range (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) h := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j h) k

private lemma derivQ_mul (f h : PowerSeries ℚ) :
    derivQ (f * h) = derivQ f * h + f * derivQ h := by
  ext k
  simp only [coeff_derivQ, map_add, coeff_mul_range]
  have h1 :
      ∑ i ∈ Finset.range (k + 2),
          PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) =
        ∑ i ∈ Finset.range (k + 2),
          (((i : ℕ) : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) h +
            PowerSeries.coeff i f * (((k + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (k + 1 - i) h)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((k + 1 : ℕ) : ℚ) = (i : ℚ) + ((k + 1 - i : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hik).symm
    rw [hcast]
    ring
  calc
    ((k + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (k + 2),
        PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) h
      = ∑ i ∈ Finset.range (k + 2),
          PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) h * ((k + 1 : ℕ) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    _ = (∑ i ∈ Finset.range (k + 2),
          ((i : ℕ) : ℚ) * PowerSeries.coeff i f * PowerSeries.coeff (k + 1 - i) h) +
        (∑ i ∈ Finset.range (k + 2),
          PowerSeries.coeff i f * (((k + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (k + 1 - i) h)) := by
        rw [h1, Finset.sum_add_distrib]
    _ = (∑ i ∈ Finset.range (k + 1),
          ((i + 1 : ℕ) : ℚ) * PowerSeries.coeff (i + 1) f * PowerSeries.coeff (k - i) h) +
        (∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i f * (((k - i + 1 : ℕ) : ℚ) * PowerSeries.coeff (k - i + 1) h)) := by
        congr 1
        · rw [Finset.sum_range_succ']
          simp
        · rw [Finset.sum_range_succ]
          simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : k + 1 - i = k - i + 1 := by omega
          rw [hsub]

private lemma derivQ_pow (f : PowerSeries ℚ) :
    ∀ j : ℕ, derivQ (f ^ (j + 1)) = ((j + 1 : ℕ) : ℚ) • (derivQ f * f ^ j)
  | 0 => by simp [pow_one]
  | j + 1 => by
      rw [pow_succ, derivQ_mul, derivQ_pow f j, smul_mul_assoc, mul_assoc, ← pow_succ,
        mul_comm (f ^ (j + 1)) (derivQ f)]
      ext k
      simp only [map_add, map_smul, smul_eq_mul]
      push_cast
      ring

private lemma coeff_g_zero : PowerSeries.coeff 0 g = 0 := by
  simp [g]

private lemma coeff_g_pow_eq_zero_of_lt :
    ∀ j k : ℕ, k < j → PowerSeries.coeff k (g ^ j) = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | j + 1, k, hk => by
      rw [pow_succ, coeff_mul_range]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases h2 : k - i = 0
      · rw [h2, coeff_g_zero, mul_zero]
      · have h1 : i < j := by omega
        rw [coeff_g_pow_eq_zero_of_lt j i h1, zero_mul]

private noncomputable def ESeries : PowerSeries ℚ :=
  PowerSeries.mk fun N =>
    ∑ j ∈ Finset.range (N + 1), (PowerSeries.coeff N (g ^ j)) / (j.factorial : ℚ)

private lemma coeff_ESeries_eq_sum (N M : ℕ) (hNM : N ≤ M) :
    PowerSeries.coeff N ESeries =
      ∑ j ∈ Finset.range (M + 1), (PowerSeries.coeff N (g ^ j)) / (j.factorial : ℚ) := by
  simp only [ESeries, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot => ?_
  have hlt : N < j := by
    simp only [Finset.mem_range] at hj hnot
    omega
  rw [coeff_g_pow_eq_zero_of_lt j N hlt, zero_div]

private lemma derivQ_ESeries : derivQ ESeries = derivQ g * ESeries := by
  ext N
  rw [coeff_derivQ, coeff_ESeries_eq_sum (N + 1) (N + 1) le_rfl]
  rw [Finset.sum_range_succ', pow_zero, PowerSeries.coeff_one]
  simp only [Nat.succ_ne_zero, ↓reduceIte, zero_div, add_zero]
  rw [Finset.mul_sum]
  have hstep :
      ∑ j ∈ Finset.range (N + 1),
          ((N + 1 : ℕ) : ℚ) * (PowerSeries.coeff (N + 1) (g ^ (j + 1)) / ((j + 1).factorial : ℚ)) =
        ∑ j ∈ Finset.range (N + 1),
          PowerSeries.coeff N (derivQ g * g ^ j) / (j.factorial : ℚ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := congr_arg (PowerSeries.coeff N) (derivQ_pow g j)
    rw [coeff_derivQ, map_smul, smul_eq_mul] at h1
    rw [← mul_div_assoc, h1, Nat.factorial_succ]
    push_cast
    have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
    field_simp [hj]
  rw [hstep]
  simp only [coeff_mul_range, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiN : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub : N - i ≤ N := by omega
  rw [coeff_ESeries_eq_sum (N - i) N hsub, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma eQ_succ (N : ℕ) :
    eQ (N + 1) =
      ∑ k ∈ Finset.range (N + 1),
        (if Odd k then -((N.choose k : ℚ) * eQ (N - k)) else 0) := by
  have h := congr_arg (fun x => (N.factorial : ℚ) * PowerSeries.coeff N x) derivQ_ESeries
  have hlhs : (N.factorial : ℚ) * PowerSeries.coeff N (derivQ ESeries) = eQ (N + 1) := by
    rw [coeff_derivQ]
    simp only [eQ, ESeries, PowerSeries.coeff_mk, Nat.factorial_succ]
    push_cast
    ring
  rw [hlhs] at h
  rw [h, coeff_mul_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_derivQ]
  simp only [g, PowerSeries.coeff_mk]
  by_cases hodd : Odd k
  · have heven : Even (k + 1) := by
      rcases hodd with ⟨m, rfl⟩
      exact ⟨m + 1, by omega⟩
    rw [if_pos ⟨heven, Nat.succ_ne_zero k⟩, if_pos hodd]
    have hfac : (N.choose k : ℚ) * (k.factorial : ℚ) * ((N - k).factorial : ℚ) = (N.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkN
    have hkfac : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hk1ne : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hkfne : (k.factorial : ℚ) ≠ 0 := by positivity
    have hnkne : ((N - k).factorial : ℚ) ≠ 0 := by positivity
    simp only [eQ, ESeries, PowerSeries.coeff_mk]
    rw [hkfac, ← hfac]
    field_simp [hk1ne, hkfne, hnkne]
  · have hneven : ¬ Even (k + 1) := by
      intro hev
      apply hodd
      rcases hev with ⟨m, hm⟩
      cases m with
      | zero => omega
      | succ m => exact ⟨m, by omega⟩
    rw [if_neg (fun h => hneven h.1), if_neg hodd]
    ring

private lemma eQ_is_int : ∀ N : ℕ, ∃ z : ℤ, eQ N = (z : ℚ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    cases N with
    | zero =>
      refine ⟨1, ?_⟩
      simp [eQ]
    | succ N =>
      rw [eQ_succ]
      have hterm : ∀ k ∈ Finset.range (N + 1),
          ∃ z : ℤ, (if Odd k then -((N.choose k : ℚ) * eQ (N - k)) else 0) = (z : ℚ) := by
        intro k hk
        have hkN : N - k < N + 1 := by omega
        rcases ih (N - k) hkN with ⟨z, hz⟩
        by_cases hodd : Odd k
        · refine ⟨-((N.choose k : ℤ) * z), ?_⟩
          rw [if_pos hodd, hz]
          push_cast
          ring
        · refine ⟨0, ?_⟩
          rw [if_neg hodd]
          simp
      choose f hf using hterm
      refine ⟨∑ k ∈ Finset.attach (Finset.range (N + 1)), f k.1 k.2, ?_⟩
      rw [Int.cast_sum]
      rw [← Finset.sum_attach (Finset.range (N + 1))]
      refine Finset.sum_congr rfl fun k _ => hf k.1 k.2

private lemma a_cast_eq_eQ (n : ℕ) : ((a n : ℤ) : ℝ) = (eQ (2 * n) : ℝ) := by
  rcases eQ_is_int (2 * n) with ⟨z, hz⟩
  have ha : a n = z := by
    change (eQ (2 * n)).num = z
    rw [hz, Rat.num_intCast]
  rw [ha, hz]
  norm_cast

-- Step 2: Exponential power series and cosh expansion

private noncomputable def expQ (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => c ^ k / (k.factorial : ℚ)

private lemma expQ_zero : expQ 0 = 1 := by
  ext k
  cases k with
  | zero => simp [expQ]
  | succ k => simp [expQ, PowerSeries.coeff_one]

private lemma expQ_mul (x y : ℚ) : expQ x * expQ y = expQ (x + y) := by
  ext k
  simp only [coeff_mul_range, expQ, PowerSeries.coeff_mk]
  rw [add_pow]
  have hkfac : (k.factorial : ℚ) ≠ 0 := by positivity
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hchoose : (k.choose m : ℚ) * (m.factorial : ℚ) * ((k - m).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmk
  have hmne : (m.factorial : ℚ) ≠ 0 := by positivity
  have hkmne : ((k - m).factorial : ℚ) ≠ 0 := by positivity
  have hchoosene : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  rw [← hchoose]
  field_simp [hmne, hkmne, hchoosene]

private lemma expQ_pow (c : ℚ) : ∀ r : ℕ, expQ c ^ r = expQ ((r : ℚ) * c)
  | 0 => by simp [expQ_zero]
  | r + 1 => by
      rw [pow_succ, expQ_pow c r, expQ_mul]
      congr 1
      push_cast
      ring

private noncomputable def cSeries : PowerSeries ℚ :=
  (1 / 2 : ℚ) • (expQ 1 + expQ (-1))

private lemma g_eq_one_sub_cSeries : g = 1 - cSeries := by
  ext k
  simp only [g, cSeries, map_sub, map_smul, map_add, smul_eq_mul, expQ,
    PowerSeries.coeff_mk, PowerSeries.coeff_one, one_pow]
  by_cases hk0 : k = 0
  · subst hk0
    simp
    norm_num
  · by_cases hev : Even k
    · rw [if_pos ⟨hev, hk0⟩, if_neg hk0, hev.neg_one_pow]
      ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hev
      rw [if_neg (fun h => hev h.1), if_neg hk0, hodd.neg_one_pow]
      ring

private noncomputable def Cval (r N : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ r *
    ∑ m ∈ Finset.range (r + 1),
      (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N

private lemma factorial_mul_coeff_cSeries_pow (r N : ℕ) :
    ((N.factorial : ℚ) * PowerSeries.coeff N (cSeries ^ r) : ℝ) = Cval r N := by
  have hc : cSeries ^ r =
      ((1 / 2 : ℚ) ^ r) • ∑ m ∈ Finset.range (r + 1),
        (r.choose m : ℚ) • expQ (2 * (m : ℚ) - (r : ℚ)) := by
    rw [cSeries, smul_pow, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [expQ_pow, expQ_pow, expQ_mul]
    have hcast : (m : ℚ) * 1 + ((r - m : ℕ) : ℚ) * (-1) = 2 * (m : ℚ) - (r : ℚ) := by
      have hsub : ((r - m : ℕ) : ℚ) = (r : ℚ) - (m : ℚ) := Nat.cast_sub hmr
      rw [hsub]
      ring
    rw [hcast, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hc, map_smul, map_sum, smul_eq_mul]
  have hQ :
      (N.factorial : ℚ) * ((1 / 2 : ℚ) ^ r *
        ∑ m ∈ Finset.range (r + 1),
          PowerSeries.coeff N ((r.choose m : ℚ) • expQ (2 * (m : ℚ) - (r : ℚ)))) =
      (1 / 2 : ℚ) ^ r * ∑ m ∈ Finset.range (r + 1),
        (r.choose m : ℚ) * (2 * (m : ℚ) - (r : ℚ)) ^ N := by
    rw [← mul_assoc, mul_comm (N.factorial : ℚ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_smul, smul_eq_mul, expQ, PowerSeries.coeff_mk]
    have hN : (N.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hN]
  rw [← Rat.cast_mul, hQ]
  simp only [Cval, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_sum, Rat.cast_natCast, Rat.cast_sub]

private lemma factorial_mul_coeff_g_pow (j N : ℕ) :
    ((N.factorial : ℝ) * ((PowerSeries.coeff N (g ^ j) : ℚ) : ℝ)) =
      ∑ r ∈ Finset.range (j + 1), (-1 : ℝ) ^ r * (j.choose r : ℝ) * Cval r N := by
  have hg : g ^ j = ∑ r ∈ Finset.range (j + 1),
      ((-1 : ℚ) ^ r * (j.choose r : ℚ)) • cSeries ^ r := by
    rw [g_eq_one_sub_cSeries, sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← neg_one_smul ℚ cSeries, smul_pow, ← nsmul_eq_mul',
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_comm]
  rw [hg, map_sum]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  have hcr := factorial_mul_coeff_cSeries_pow r N
  push_cast at hcr
  calc
    (N.factorial : ℝ) * ((-1 : ℝ) ^ r * (j.choose r : ℝ) * ((PowerSeries.coeff N (cSeries ^ r) : ℚ) : ℝ))
      = (-1 : ℝ) ^ r * (j.choose r : ℝ) * ((N.factorial : ℝ) * ((PowerSeries.coeff N (cSeries ^ r) : ℚ) : ℝ)) := by
        ring
    _ = (-1 : ℝ) ^ r * (j.choose r : ℝ) * Cval r N := by rw [hcr]

-- Step 3: Summability and Dobinski rearrangement

private lemma abs_Cval_le (r N : ℕ) : |Cval r N| ≤ (r : ℝ) ^ N := by
  unfold Cval
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hsum :
      |∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N| ≤
        ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun m hm => ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ N
    rw [abs_le]
    have hmle : (m : ℝ) ≤ (r : ℝ) := by exact_mod_cast hmr
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    constructor <;> linarith
  calc
    (1 / 2 : ℝ) ^ r * |∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (2 * (m : ℝ) - (r : ℝ)) ^ N|
      ≤ (1 / 2 : ℝ) ^ r * ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) * (r : ℝ) ^ N := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 2 : ℝ) ^ r * ((∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ)) * (r : ℝ) ^ N) := by
        rw [Finset.sum_mul]
    _ = (1 / 2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r : ℝ) ^ N) := by
        have hbin : ∑ m ∈ Finset.range (r + 1), (r.choose m : ℝ) = (2 : ℝ) ^ r := by
          exact_mod_cast Nat.sum_range_choose r
        rw [hbin]
    _ = (r : ℝ) ^ N := by
        rw [← mul_assoc, ← mul_pow]
        norm_num

private lemma summable_nat_pow_div_factorial (N : ℕ) :
    Summable (fun r : ℕ => (r : ℝ) ^ N / (r.factorial : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
    (Real.summable_pow_div_factorial ((2 : ℝ) ^ N))
  gcongr
  rw [← pow_mul, mul_comm N r, pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ N
  exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := r))

private lemma summable_inv_factorial :
    Summable (fun s : ℕ => (1 : ℝ) / (s.factorial : ℝ)) := by
  simpa using Real.summable_pow_div_factorial (1 : ℝ)

private lemma tsum_inv_factorial :
    (∑' s : ℕ, (1 : ℝ) / (s.factorial : ℝ)) = Real.exp 1 := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp

private def triEquiv : (Σ j : ℕ, Fin (j + 1)) ≃ ℕ × ℕ where
  toFun x := (x.1 - x.2.1, x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.2, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨j, ⟨r, hr⟩⟩
    dsimp
    have h : j - r + r = j := by omega
    refine Sigma.ext h ?_
    exact (Fin.heq_ext_iff (by simp [h])).mpr rfl
  right_inv p := by
    rcases p with ⟨s, r⟩
    ext <;> simp

private lemma eQ_eq_exp_mul_tsum (n : ℕ) :
    (eQ (2 * n) : ℝ) =
      Real.exp 1 * ∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * Cval r (2 * n) := by
  let f : ℕ → ℝ := fun s => (1 : ℝ) / (s.factorial : ℝ)
  let h : ℕ → ℝ := fun r => ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * Cval r (2 * n)
  have hf_norm : Summable (fun s => ‖f s‖) := by
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (by positivity : ∀ s : ℕ, (0 : ℝ) ≤ 1 / s.factorial)]
      using summable_inv_factorial
  have hh_norm : Summable (fun r => ‖h r‖) := by
    refine Summable.of_nonneg_of_le (fun r => norm_nonneg _) (fun r => ?_)
      (summable_nat_pow_div_factorial (2 * n))
    simp only [h, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r.factorial)]
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (abs_Cval_le r (2 * n)) (Nat.cast_nonneg _)
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖f p.1 * h p.2‖) := by
    simpa [norm_mul] using hf_norm.mul_of_nonneg hh_norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ => f p.1 * h p.2) := hprod_norm.of_norm
  have hmul : Real.exp 1 * (∑' r : ℕ, h r) = ∑' p : ℕ × ℕ, f p.1 * h p.2 := by
    rw [← tsum_inv_factorial]
    exact tsum_mul_tsum_of_summable_norm hf_norm hh_norm
  rw [hmul]
  rw [← triEquiv.tsum_eq (fun p : ℕ × ℕ => f p.1 * h p.2)]
  have hsigma : Summable (fun x : Σ j : ℕ, Fin (j + 1) => f (triEquiv x).1 * h (triEquiv x).2) :=
    (triEquiv.summable_iff).mpr hprod
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  have hinner : ∀ j : ℕ,
      (∑' r : Fin (j + 1), f (j - r.1) * h r.1) =
        ((2 * n).factorial : ℝ) * ((PowerSeries.coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    intro j
    rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun r => f (j - r) * h r)]
    rw [factorial_mul_coeff_g_pow j (2 * n), Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hchoose : (j.choose r : ℝ) * (r.factorial : ℝ) * ((j - r).factorial : ℝ) = (j.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrj
    have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
    have hjrne : ((j - r).factorial : ℝ) ≠ 0 := by positivity
    have hjne : (j.factorial : ℝ) ≠ 0 := by positivity
    have hchoosene : (j.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrj).ne'
    simp only [f, h]
    rw [← hchoose]
    field_simp [hrne, hjrne, hjne, hchoosene]
  have heq : (∑' j : ℕ, ∑' r : Fin (j + 1), f (triEquiv ⟨j, r⟩).1 * h (triEquiv ⟨j, r⟩).2) =
      ∑' j : ℕ, ((2 * n).factorial : ℝ) * ((PowerSeries.coeff (2 * n) (g ^ j) : ℚ) : ℝ) / (j.factorial : ℝ) := by
    refine tsum_congr fun j => ?_
    simpa [triEquiv] using hinner j
  rw [heq]
  rw [tsum_eq_sum (s := Finset.range (2 * n + 1))]
  · simp only [eQ, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sum, Rat.cast_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro j hj
    have hlt : 2 * n < j := by
      simp only [Finset.mem_range] at hj
      omega
    rw [coeff_g_pow_eq_zero_of_lt j (2 * n) hlt]
    simp

-- Step 4: Reindex (r, m) into ℕ × ℕ and split into diagonal + upper + lower

private def splitEquiv : (ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ where
  toFun
    | Sum.inl m => (m, m)
    | Sum.inr (Sum.inl p) => (p.2, p.2 + p.1 + 1)
    | Sum.inr (Sum.inr p) => (p.2 + p.1 + 1, p.2)
  invFun p :=
    if p.1 = p.2 then Sum.inl p.1
    else if p.1 < p.2 then Sum.inr (Sum.inl (p.2 - p.1 - 1, p.1))
    else Sum.inr (Sum.inr (p.1 - p.2 - 1, p.2))
  left_inv x := by
    rcases x with m | (⟨k, m⟩ | ⟨k, m⟩)
    · simp
    · have h1 : m ≠ m + k + 1 := by omega
      have h2 : m < m + k + 1 := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
    · have h1 : m + k + 1 ≠ m := by omega
      have h2 : ¬ (m + k + 1 < m) := by omega
      have h3 : m + k + 1 - m - 1 = k := by omega
      simp [h1, h2, h3]
  right_inv p := by
    rcases p with ⟨a, b⟩
    by_cases h1 : a = b
    · subst h1; simp
    · by_cases h2 : a < b
      · simp [h1, h2]
        omega
      · simp [h1, h2]
        omega

private lemma tsum_sum_eq {α β : Type*} (f : α ⊕ β → ℝ)
    (h1 : Summable (fun a => f (Sum.inl a))) (h2 : Summable (fun b => f (Sum.inr b))) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  let f1 : α ⊕ β → ℝ := Sum.elim (fun a => f (Sum.inl a)) (fun _ => 0)
  let f2 : α ⊕ β → ℝ := Sum.elim (fun _ => 0) (fun b => f (Sum.inr b))
  have hf1 : HasSum f1 (∑' a : α, f (Sum.inl a)) := by
    rw [← Function.Injective.hasSum_iff Sum.inl_injective]
    · exact h1.hasSum
    · rintro (a | b) h
      · exact absurd ⟨a, rfl⟩ h
      · rfl
  have hf2 : HasSum f2 (∑' b : β, f (Sum.inr b)) := by
    rw [← Function.Injective.hasSum_iff Sum.inr_injective]
    · exact h2.hasSum
    · rintro (a | b) h
      · rfl
      · exact absurd ⟨b, rfl⟩ h
  have hadd : HasSum f ((∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b))) := by
    have hsum := hf1.add hf2
    have heq : (fun x => f1 x + f2 x) = f := by
      funext x
      cases x <;> simp [f1, f2]
    rwa [heq] at hsum
  exact hadd.tsum_eq

private noncomputable def Gterm (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  ((-1 : ℝ) / 2) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
    ((p.2 : ℝ) - (p.1 : ℝ)) ^ (2 * n)

private lemma summable_Gterm (n : ℕ) : Summable (Gterm n) := by
  have hG_norm : Summable (fun p : ℕ × ℕ => ‖Gterm n p‖) := by
    let u : ℕ → ℝ := fun a => ((2 : ℝ) ^ (2 * n)) ^ a / (a.factorial : ℝ)
    have hu : Summable u := Real.summable_pow_div_factorial ((2 : ℝ) ^ (2 * n))
    have hu_prod : Summable (fun p : ℕ × ℕ => u p.1 * u p.2) :=
      hu.mul_of_nonneg hu (fun _ => by positivity) (fun _ => by positivity)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hu_prod
    simp only [Gterm, u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p.1.factorial : ℝ) * (p.2.factorial : ℝ))]
    have hhalf : (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) ≤ 1 := by
      have : |(-1 : ℝ)| / |(2 : ℝ)| = 1 / 2 := by norm_num
      rw [this]
      exact pow_le_one₀ (by positivity) (by norm_num)
    have hdiff : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (2 : ℝ) ^ (p.1 + p.2) := by
      have h1 : |(p.2 : ℝ) - (p.1 : ℝ)| ≤ (p.1 : ℝ) + (p.2 : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
      have h2 : (p.1 : ℝ) + (p.2 : ℝ) ≤ (2 : ℝ) ^ (p.1 + p.2) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := p.1 + p.2))
      exact le_trans h1 h2
    have hpow : |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n) ≤
        ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by
      calc
        |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
          ≤ ((2 : ℝ) ^ (p.1 + p.2)) ^ (2 * n) := pow_le_pow_left₀ (abs_nonneg _) hdiff (2 * n)
        _ = ((2 : ℝ) ^ (2 * n)) ^ (p.1 + p.2) := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2 := by rw [pow_add]
    calc
      (|(-1 : ℝ)| / |(2 : ℝ)|) ^ (p.1 + p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
          |(p.2 : ℝ) - (p.1 : ℝ)| ^ (2 * n)
        ≤ 1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ)) *
            (((2 : ℝ) ^ (2 * n)) ^ p.1 * ((2 : ℝ) ^ (2 * n)) ^ p.2) := by
          refine mul_le_mul ?_ hpow (pow_nonneg (abs_nonneg _) _) (by positivity)
          exact div_le_div_of_nonneg_right hhalf (by positivity)
      _ = ((2 : ℝ) ^ (2 * n)) ^ p.1 / (p.1.factorial : ℝ) *
            (((2 : ℝ) ^ (2 * n)) ^ p.2 / (p.2.factorial : ℝ)) := by ring
  exact hG_norm.of_norm

private lemma inner_tsum_eq_tsum_Gterm (n : ℕ) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * Cval r (2 * n)) =
      ∑' p : ℕ × ℕ, Gterm n p := by
  have hG : Summable (Gterm n) := summable_Gterm n
  rw [← triEquiv.tsum_eq (Gterm n)]
  have hsigma : Summable (fun x : Σ r : ℕ, Fin (r + 1) => Gterm n (triEquiv x)) :=
    (triEquiv.summable_iff).mpr hG
  rw [hsigma.tsum_sigma' (fun _ => Summable.of_finite)]
  refine tsum_congr fun r => ?_
  rw [tsum_fintype]
  dsimp only [triEquiv, Equiv.coe_fn_mk]
  rw [Fin.sum_univ_eq_sum_range (fun m => Gterm n (r - m, m))]
  simp only [Cval]
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hadd : r - m + m = r := Nat.sub_add_cancel hmr
  have hchoose : (r.choose m : ℝ) * (m.factorial : ℝ) * ((r - m).factorial : ℝ) = (r.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmr
  have hsub : (m : ℝ) - ((r - m : ℕ) : ℝ) = 2 * (m : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub hmr]
    ring
  have hmne : (m.factorial : ℝ) ≠ 0 := by positivity
  have hrmne : ((r - m).factorial : ℝ) ≠ 0 := by positivity
  have hrne : (r.factorial : ℝ) ≠ 0 := by positivity
  have hchoosene : (r.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmr).ne'
  simp only [Gterm, hadd, hsub]
  rw [← hchoose, div_pow, div_pow]
  field_simp [hmne, hrmne, hrne, hchoosene]
  rw [one_pow, one_mul]

private lemma tsum_Gterm_eq_two_mul_upper (n : ℕ) (hn : 0 < n) :
    (∑' p : ℕ × ℕ, Gterm n p) =
      2 * ∑' p : ℕ × ℕ, Gterm n (p.2, p.2 + p.1 + 1) := by
  have hG : Summable (Gterm n) := summable_Gterm n
  rw [← splitEquiv.tsum_eq (Gterm n)]
  have hsplit : Summable (fun x => Gterm n (splitEquiv x)) := (splitEquiv.summable_iff).mpr hG
  have hdiag_sum : Summable (fun m : ℕ => Gterm n (splitEquiv (Sum.inl m))) :=
    hsplit.comp_injective Sum.inl_injective
  have hrest_sum : Summable (fun y : (ℕ × ℕ) ⊕ (ℕ × ℕ) => Gterm n (splitEquiv (Sum.inr y))) :=
    hsplit.comp_injective Sum.inr_injective
  have hup_sum : Summable (fun p : ℕ × ℕ => Gterm n (splitEquiv (Sum.inr (Sum.inl p)))) :=
    hrest_sum.comp_injective Sum.inl_injective
  have hlo_sum : Summable (fun p : ℕ × ℕ => Gterm n (splitEquiv (Sum.inr (Sum.inr p)))) :=
    hrest_sum.comp_injective Sum.inr_injective
  rw [tsum_sum_eq (fun x => Gterm n (splitEquiv x)) hdiag_sum hrest_sum,
    tsum_sum_eq (fun y => Gterm n (splitEquiv (Sum.inr y))) hup_sum hlo_sum]
  have hdiag : (∑' m : ℕ, Gterm n (splitEquiv (Sum.inl m))) = 0 := by
    rw [tsum_congr fun m => ?_, tsum_zero]
    simp only [splitEquiv, Equiv.coe_fn_mk, Gterm, sub_self, zero_pow (by omega : 2 * n ≠ 0), mul_zero]
  have hsymm : ∀ p : ℕ × ℕ,
      Gterm n (splitEquiv (Sum.inr (Sum.inr p))) = Gterm n (splitEquiv (Sum.inr (Sum.inl p))) := by
    intro ⟨k, m⟩
    simp only [splitEquiv, Equiv.coe_fn_mk, Gterm]
    have hadd : m + k + 1 + m = m + (m + k + 1) := by omega
    have hmul : ((m + k + 1).factorial : ℝ) * (m.factorial : ℝ) =
        (m.factorial : ℝ) * ((m + k + 1).factorial : ℝ) := mul_comm _ _
    have hneg : ((m : ℝ) - ((m + k + 1 : ℕ) : ℝ)) ^ (2 * n) =
        (((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) ^ (2 * n) := by
      have : (m : ℝ) - ((m + k + 1 : ℕ) : ℝ) = -(((m + k + 1 : ℕ) : ℝ) - (m : ℝ)) := by ring
      rw [this, Even.neg_pow (even_two_mul n)]
    rw [hadd, hmul, hneg]
  rw [hdiag, zero_add, tsum_congr hsymm, ← two_mul]
  rfl

private lemma Gterm_upper_eq (n k m : ℕ) :
    Gterm n (m, m + k + 1) =
      (((k : ℝ) + 1) ^ (2 * n)) *
        (((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
  simp only [Gterm]
  have h1 : m + (m + k + 1) = 2 * m + (k + 1) := by omega
  have h2 : ((m + k + 1 : ℕ) : ℝ) - (m : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h3 : m + k + 1 = m + (k + 1) := by omega
  rw [h1, h2, h3]
  ring

private lemma tsum_prod_real (f : ℕ × ℕ → ℝ) (hf : Summable f)
    (hfk : ∀ k : ℕ, Summable (fun m : ℕ => f (k, m))) :
    (∑' p : ℕ × ℕ, f p) = ∑' k : ℕ, ∑' m : ℕ, f (k, m) :=
  hf.tsum_prod' hfk

private lemma tsum_Gterm_upper_prod (n : ℕ) :
    (∑' p : ℕ × ℕ, Gterm n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, ∑' m : ℕ, Gterm n (m, m + k + 1) := by
  have hup_inj : Function.Injective (fun p : ℕ × ℕ => (p.2, p.2 + p.1 + 1)) := by
    intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ h
    simp only [Prod.mk.injEq] at h
    ext <;> omega
  have hup_sum : Summable (fun p : ℕ × ℕ => Gterm n (p.2, p.2 + p.1 + 1)) :=
    (summable_Gterm n).comp_injective hup_inj
  have hup_k : ∀ k : ℕ, Summable (fun m : ℕ => Gterm n ((k, m).2, (k, m).2 + (k, m).1 + 1)) :=
    fun k =>
      hup_sum.comp_injective
        (show Function.Injective (fun m : ℕ => (k, m)) from fun _ _ h => (Prod.mk.inj h).2)
  rw [tsum_prod_real (fun p => Gterm n (p.2, p.2 + p.1 + 1)) hup_sum hup_k]

private lemma tsum_Gterm_upper_inner (n k : ℕ) :
    (∑' m : ℕ, Gterm n (m, m + k + 1)) =
      (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  have hup_k : Summable (fun m : ℕ => Gterm n (m, m + k + 1)) :=
    (summable_Gterm n).comp_injective
      (show Function.Injective (fun m : ℕ => (m, m + k + 1)) from fun _ _ h => (Prod.mk.inj h).1)
  have hc_ne : (((k : ℝ) + 1) ^ (2 * n)) ≠ 0 := by positivity
  have hbes_sum : Summable (fun m : ℕ =>
      ((-1 : ℝ) / 2) ^ (2 * m + (k + 1)) / ((m.factorial : ℝ) * ((m + (k + 1)).factorial : ℝ))) := by
    have hmul := hup_k.mul_left ((((k : ℝ) + 1) ^ (2 * n))⁻¹)
    refine hmul.congr fun m => ?_
    rw [Gterm_upper_eq, inv_mul_cancel_left₀ hc_ne]
  have hhas := hbes_sum.hasSum.mul_left (((k : ℝ) + 1) ^ (2 * n))
  rw [besselIneg1, ← hhas.tsum_eq]
  exact tsum_congr fun m => Gterm_upper_eq n k m

private lemma tsum_Gterm_upper_eq_bessel (n : ℕ) :
    (∑' p : ℕ × ℕ, Gterm n (p.2, p.2 + p.1 + 1)) =
      ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [tsum_Gterm_upper_prod n]
  exact tsum_congr fun k => tsum_Gterm_upper_inner n k

private lemma inner_tsum_eq_two_mul_bessel (n : ℕ) (hn : 0 < n) :
    (∑' r : ℕ, ((-1 : ℝ) ^ r / (r.factorial : ℝ)) * Cval r (2 * n)) =
      2 * ∑' k : ℕ, (((k : ℝ) + 1) ^ (2 * n)) * besselIneg1 (k + 1) := by
  rw [inner_tsum_eq_tsum_Gterm n, tsum_Gterm_eq_two_mul_upper n hn, tsum_Gterm_upper_eq_bessel n]

end OMA.S_oeis_a260884.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a260884.main := by
  intro n hn
  rw [OMA.S_oeis_a260884.Proof.a_cast_eq_eQ n,
    OMA.S_oeis_a260884.Proof.eQ_eq_exp_mul_tsum n,
    OMA.S_oeis_a260884.Proof.inner_tsum_eq_two_mul_bessel n hn]
  ring
