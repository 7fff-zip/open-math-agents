import OMAStatements.S_oeis_a218103

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Topology Asymptotics Finset

namespace OEIS_A218103_Proof

/-! ### Part 1: Asymptotics of `S N = ∑' m : ℕ, m^N * (1/2)^m` -/

private noncomputable def α : ℝ := Real.log 2

private lemma α_pos : 0 < α := Real.log_pos (by norm_num)

private lemma half_pow_eq_exp (m : ℕ) :
    (1 / 2 : ℝ) ^ m = Real.exp (-α * (m : ℝ)) := by
  rw [show -α * (m : ℝ) = (m : ℝ) * (-Real.log 2) by simp [α]; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]

private lemma tendsto_pow_mul_exp_neg_α (N : ℕ) :
    Tendsto (fun x : ℝ => x ^ N * Real.exp (-α * x)) atTop (nhds 0) := by
  have h1 : Tendsto (fun y : ℝ => y ^ N * Real.exp (-y)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have h2 : Tendsto (fun x : ℝ => α * x) atTop atTop :=
    Tendsto.const_mul_atTop α_pos tendsto_id
  have h3 := (h1.comp h2).const_mul ((α ^ N)⁻¹)
  simp only [mul_zero] at h3
  refine h3.congr (fun x => ?_)
  simp only [Function.comp_apply, mul_pow]
  have hα : α ^ N ≠ 0 := pow_ne_zero N (ne_of_gt α_pos)
  field_simp [hα]

private noncomputable def gammaI (N : ℕ) (M : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..M, t ^ N * Real.exp (-α * t)

private lemma gammaI_zero (M : ℝ) :
    gammaI 0 M = (1 - Real.exp (-α * M)) / α := by
  unfold gammaI
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun x => -Real.exp (-α * x) / α) (t ^ 0 * Real.exp (-α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -α * x) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t :=
      h1.exp
    have h3 : HasDerivAt (fun x : ℝ => -Real.exp (-α * x) / α)
        (-(Real.exp (-α * t) * (-α)) / α) t := (h2.neg).div_const α
    refine h3.congr_deriv ?_
    have hα : α ≠ 0 := ne_of_gt α_pos
    simp only [pow_zero, one_mul]
    field_simp [hα]
  have hint : IntervalIntegrable (fun t : ℝ => t ^ 0 * Real.exp (-α * t))
      MeasureTheory.volume 0 M :=
    (Continuous.intervalIntegrable (by fun_prop) 0 M)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_eq_add_neg, neg_div]
  ring

private lemma gammaI_succ (N : ℕ) (M : ℝ) :
    gammaI (N + 1) M =
      ((N + 1 : ℝ) / α) * gammaI N M - (M ^ (N + 1) / α) * Real.exp (-α * M) := by
  unfold gammaI
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) M,
      HasDerivAt (fun x : ℝ => -(x ^ (N + 1) / α) * Real.exp (-α * x))
        (t ^ (N + 1) * Real.exp (-α * t) - ((N + 1 : ℝ) / α) * (t ^ N * Real.exp (-α * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ (N + 1) / α))
        (-(((N + 1 : ℕ) : ℝ) * t ^ N / α)) t :=
      (((hasDerivAt_pow (N + 1) t).div_const α).neg)
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t := by
      have := (hasDerivAt_id t).const_mul (-α)
      simpa using this.exp
    refine (h1.mul h2).congr_deriv ?_
    have hα : α ≠ 0 := ne_of_gt α_pos
    push_cast
    field_simp [hα]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (N + 1) * Real.exp (-α * t))
      MeasureTheory.volume 0 M := Continuous.intervalIntegrable (by fun_prop) 0 M
  have hint2 : IntervalIntegrable (fun t : ℝ => ((N + 1 : ℝ) / α) * (t ^ N * Real.exp (-α * t)))
      MeasureTheory.volume 0 M := Continuous.intervalIntegrable (by fun_prop) 0 M
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  simp only [zero_pow (Nat.succ_ne_zero N), zero_div, neg_zero, zero_mul, sub_zero] at hftc
  linarith

private lemma gammaI_le (N : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    gammaI N M ≤ (N.factorial : ℝ) / α ^ (N + 1) := by
  have hα : 0 < α := α_pos
  induction N with
  | zero =>
    rw [gammaI_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    have hexp : 0 < Real.exp (-α * M) := Real.exp_pos _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt α_pos)
  | succ N ih =>
    rw [gammaI_succ]
    have h1 : 0 ≤ (M ^ (N + 1) / α) * Real.exp (-α * M) := by positivity
    have h2 : ((N + 1 : ℝ) / α) * gammaI N M ≤
        ((N + 1 : ℝ) / α) * ((N.factorial : ℝ) / α ^ (N + 1)) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h3 : ((N + 1 : ℝ) / α) * ((N.factorial : ℝ) / α ^ (N + 1)) =
        ((N + 1).factorial : ℝ) / α ^ (N + 1 + 1) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    linarith

private lemma tendsto_gammaI (N : ℕ) :
    Tendsto (fun M : ℕ => gammaI N (M : ℝ)) atTop (nhds ((N.factorial : ℝ) / α ^ (N + 1))) := by
  induction N with
  | zero =>
    have h1 : Tendsto (fun M : ℕ => (1 - Real.exp (-α * (M : ℝ))) / α) atTop
        (nhds ((1 - 0) / α)) := by
      have h0 : Tendsto (fun M : ℕ => Real.exp (-α * (M : ℝ))) atTop (nhds 0) := by
        have hcomp := (tendsto_pow_mul_exp_neg_α 0).comp tendsto_natCast_atTop_atTop
        refine hcomp.congr (fun M => ?_)
        simp
      exact (tendsto_const_nhds.sub h0).div_const α
    simpa [gammaI_zero] using h1
  | succ N ih =>
    have hterm : Tendsto (fun M : ℕ => ((M : ℝ) ^ (N + 1) / α) * Real.exp (-α * (M : ℝ)))
        atTop (nhds 0) := by
      have h0 := ((tendsto_pow_mul_exp_neg_α (N + 1)).comp tendsto_natCast_atTop_atTop).div_const α
      simp only [zero_div] at h0
      refine h0.congr (fun M => ?_)
      simp only [Function.comp_apply]
      ring
    have hcomb := (ih.const_mul ((N + 1 : ℝ) / α)).sub hterm
    have hlim : ((N + 1 : ℝ) / α) * ((N.factorial : ℝ) / α ^ (N + 1)) - 0 =
        ((N + 1).factorial : ℝ) / α ^ (N + 1 + 1) := by
      rw [sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    rw [hlim] at hcomb
    exact hcomb.congr (fun M => (gammaI_succ N (M : ℝ)).symm)

private lemma gammaI_eq_sum (N M : ℕ) :
    gammaI N (M : ℝ) =
      ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), t ^ N * Real.exp (-α * t) := by
  induction M with
  | zero => simp [gammaI]
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold gammaI
    have h1 : IntervalIntegrable (fun t : ℝ => t ^ N * Real.exp (-α * t))
        MeasureTheory.volume 0 M := Continuous.intervalIntegrable (by fun_prop) 0 M
    have h2 : IntervalIntegrable (fun t : ℝ => t ^ N * Real.exp (-α * t))
        MeasureTheory.volume M (M + 1 : ℕ) :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma fN_hasDerivAt (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ N * Real.exp (-α * x))
      (((N : ℝ) - α * t) * t ^ (N - 1) * Real.exp (-α * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ N) ((N : ℝ) * t ^ (N - 1)) t :=
    hasDerivAt_pow N t
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * t) * (-α)) t := by
    have := (hasDerivAt_id t).const_mul (-α)
    simpa using this.exp
  refine (h1.mul h2).congr_deriv ?_
  have hpow : t ^ N = t * t ^ (N - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_comm]
  rw [hpow]
  ring

private lemma fN_monotoneOn (N : ℕ) (hN : 1 ≤ N) :
    MonotoneOn (fun t : ℝ => t ^ N * Real.exp (-α * t)) (Set.Icc 0 ((N : ℝ) / α)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ((N : ℝ) / α))
  · exact (by fun_prop : Continuous fun t : ℝ => t ^ N * Real.exp (-α * t)).continuousOn
  · intro x _
    exact (fN_hasDerivAt N hN x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(fN_hasDerivAt N hN x).deriv]
    rw [interior_Icc] at hx
    have h1 : 0 ≤ (N : ℝ) - α * x := by
      have hle : x ≤ (N : ℝ) / α := le_of_lt hx.2
      have := (le_div_iff₀ α_pos).mp hle
      linarith
    have h2 : 0 ≤ x ^ (N - 1) := pow_nonneg (le_of_lt hx.1) _
    have h3 : 0 ≤ Real.exp (-α * x) := le_of_lt (Real.exp_pos _)
    positivity

private lemma fN_antitoneOn (N : ℕ) (hN : 1 ≤ N) :
    AntitoneOn (fun t : ℝ => t ^ N * Real.exp (-α * t)) (Set.Ici ((N : ℝ) / α)) := by
  have hα : 0 < α := α_pos
  apply antitoneOn_of_deriv_nonpos (convex_Ici ((N : ℝ) / α))
  · exact (by fun_prop : Continuous fun t : ℝ => t ^ N * Real.exp (-α * t)).continuousOn
  · intro x _
    exact (fN_hasDerivAt N hN x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(fN_hasDerivAt N hN x).deriv]
    rw [interior_Ici] at hx
    have h1 : (N : ℝ) - α * x ≤ 0 := by
      have hle : (N : ℝ) / α ≤ x := le_of_lt hx
      have := (div_le_iff₀ α_pos).mp hle
      linarith
    have h0 : 0 ≤ x := le_trans (by positivity) (le_of_lt hx)
    have h2 : 0 ≤ x ^ (N - 1) := pow_nonneg h0 _
    have h3 : 0 ≤ Real.exp (-α * x) := le_of_lt (Real.exp_pos _)
    nlinarith [mul_nonneg h2 h3]

private lemma fN_le_peak (N : ℕ) (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    t ^ N * Real.exp (-α * t) ≤ ((N : ℝ) / α) ^ N * Real.exp (-α * ((N : ℝ) / α)) := by
  have hα : 0 < α := α_pos
  by_cases hle : t ≤ (N : ℝ) / α
  · exact fN_monotoneOn N hN ⟨ht, hle⟩ ⟨by positivity, le_rfl⟩ hle
  · have hgt : (N : ℝ) / α < t := not_le.mp hle
    exact fN_antitoneOn N hN (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (le_of_lt hgt)) (le_of_lt hgt)

private lemma sum_fN_le_gammaI (N : ℕ) (hN : 1 ≤ N) (M : ℕ) :
    ∑ m ∈ Finset.range M, (m : ℝ) ^ N * Real.exp (-α * (m : ℝ)) ≤
      gammaI N (M : ℝ) + 2 * (((N : ℝ) / α) ^ N * Real.exp (-α * ((N : ℝ) / α))) := by
  have hα : 0 < α := α_pos
  let f : ℝ → ℝ := fun t => t ^ N * Real.exp (-α * t)
  set peak := f ((N : ℝ) / α)
  set K := ⌊(N : ℝ) / α⌋₊
  have hK_le : (K : ℝ) ≤ (N : ℝ) / α := Nat.floor_le (by positivity)
  have hlt_K1 : (N : ℝ) / α < ((K + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hpk : 0 ≤ peak := mul_nonneg (pow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))
  rw [gammaI_eq_sum]
  have hstep1 : ∀ m : ℕ, m < K → f m ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
    intro m hm
    have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) / α := le_trans (Nat.cast_le.mpr hm) hK_le
    have hconst : ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f m = f m := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by push_cast; linarith)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    exact fN_monotoneOn N hN ⟨Nat.cast_nonneg m, le_trans (by push_cast; linarith) hm1⟩
      ⟨le_trans (Nat.cast_nonneg m) ht.1, le_trans ht.2 hm1⟩ ht.1
  have hstep2 : ∀ m : ℕ, K + 1 ≤ m → f (m + 1) ≤ ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
    intro m hm
    have hm0 : (N : ℝ) / α ≤ (m : ℝ) := le_trans (le_of_lt hlt_K1) (Nat.cast_le.mpr hm)
    have hconst : ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f (m + 1) = f (m + 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by push_cast; linarith)
      intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t ht
    exact fN_antitoneOn N hN (Set.mem_Ici.mpr (le_trans hm0 ht.1))
      (Set.mem_Ici.mpr (le_trans hm0 (by linarith))) (by exact_mod_cast ht.2)
  have hsplit : ∑ m ∈ Finset.range M, f m ≤
      (∑ m ∈ Finset.range M, if m < K then f m else 0) +
      (∑ m ∈ Finset.range M, if m = K ∨ m = K + 1 then f m else 0) +
      (∑ m ∈ Finset.range M, if K + 2 ≤ m then f m else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro m _
    by_cases h1 : m < K
    · have h2 : ¬(m = K ∨ m = K + 1) := by omega
      have h3 : ¬(K + 2 ≤ m) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : m = K ∨ m = K + 1
      · have h3 : ¬(K + 2 ≤ m) := by omega
        simp [h1, h2, h3]
      · have h3 : K + 2 ≤ m := by omega
        simp [h1, h2, h3]
  have hmid : (∑ m ∈ Finset.range M, if m = K ∨ m = K + 1 then f m else 0) ≤ 2 * peak := by
    have hsub : ∀ m : ℕ, (if m = K ∨ m = K + 1 then f m else 0) ≤
        (if m = K then peak else 0) + (if m = K + 1 then peak else 0) := by
      intro m
      by_cases h1 : m = K
      · rw [h1]
        have hne : K ≠ K + 1 := by omega
        simp only [true_or, ↓reduceIte, hne, add_zero]
        exact fN_le_peak N hN (Nat.cast_nonneg K)
      · by_cases h2 : m = K + 1
        · rw [h2]
          have hne : K + 1 ≠ K := by omega
          simp only [or_true, ↓reduceIte, hne, zero_add]
          exact fN_le_peak N hN (Nat.cast_nonneg (K + 1))
        · simp [h1, h2]
    calc (∑ m ∈ Finset.range M, if m = K ∨ m = K + 1 then f m else 0)
        ≤ ∑ m ∈ Finset.range M, ((if m = K then peak else 0) + (if m = K + 1 then peak else 0)) :=
          Finset.sum_le_sum (fun m _ => hsub m)
      _ = (∑ m ∈ Finset.range M, if m = K then peak else 0) +
          (∑ m ∈ Finset.range M, if m = K + 1 then peak else 0) := Finset.sum_add_distrib
      _ ≤ peak + peak := by
          gcongr
          · by_cases hM : K ∈ Finset.range M <;> simp [hM, hpk]
          · by_cases hM : K + 1 ∈ Finset.range M <;> simp [hM, hpk]
      _ = 2 * peak := by ring
  have htail : (∑ m ∈ Finset.range M, if m < K then f m else 0) +
      (∑ m ∈ Finset.range M, if K + 2 ≤ m then f m else 0) ≤
      ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
    have hshift : (∑ m ∈ Finset.range M, if K + 2 ≤ m then f m else 0) ≤
        ∑ m ∈ Finset.range M, if K + 1 ≤ m then f (m + 1) else 0 := by
      cases M with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have h0 : ¬(K + 2 ≤ 0) := by omega
        simp only [h0, ↓reduceIte, add_zero]
        have hlast : 0 ≤ if K + 1 ≤ M then f (M + 1) else 0 := by
          split_ifs
          · exact mul_nonneg (pow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))
          · exact le_rfl
        have hsum_eq : (∑ x ∈ Finset.range M, if K + 2 ≤ x + 1 then f ((x + 1 : ℕ) : ℝ) else 0) =
            ∑ x ∈ Finset.range M, if K + 1 ≤ x then f (x + 1) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : K + 1 ≤ x
          · have hx' : K + 2 ≤ x + 1 := by omega
            simp [hx, hx']
          · have hx' : ¬(K + 2 ≤ x + 1) := by omega
            simp [hx, hx']
        linarith
    calc (∑ m ∈ Finset.range M, if m < K then f m else 0) +
          (∑ m ∈ Finset.range M, if K + 2 ≤ m then f m else 0)
        ≤ (∑ m ∈ Finset.range M, if m < K then f m else 0) +
          (∑ m ∈ Finset.range M, if K + 1 ≤ m then f (m + 1) else 0) := by linarith
      _ = ∑ m ∈ Finset.range M, ((if m < K then f m else 0) + (if K + 1 ≤ m then f (m + 1) else 0)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t := by
          apply Finset.sum_le_sum
          intro m _
          by_cases h1 : m < K
          · have h2 : ¬(K + 1 ≤ m) := by omega
            simp only [h1, h2, ↓reduceIte, add_zero]
            exact hstep1 m h1
          · by_cases h2 : K + 1 ≤ m
            · simp only [h1, h2, ↓reduceIte, zero_add]
              exact hstep2 m h2
            · simp only [h1, h2, ↓reduceIte, add_zero]
              apply intervalIntegral.integral_nonneg (by push_cast; linarith)
              intro t ht
              exact mul_nonneg (pow_nonneg (le_trans (Nat.cast_nonneg m) ht.1) _)
                (le_of_lt (Real.exp_pos _))
  linarith

private lemma summable_pow_half (N : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m) := by
  cases N with
  | zero =>
    simpa using summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  | succ N =>
    set N' := N + 1
    have hN' : 1 ≤ N' := Nat.succ_le_succ (Nat.zero_le N)
    have hfeq : ∀ m : ℕ, (m : ℝ) ^ N' * (1 / 2 : ℝ) ^ m = (m : ℝ) ^ N' * Real.exp (-α * (m : ℝ)) :=
      fun m => by rw [half_pow_eq_exp]
    simp_rw [hfeq]
    apply summable_of_sum_range_le
      (c := (N'.factorial : ℝ) / α ^ (N' + 1) + 2 * (((N' : ℝ) / α) ^ N' * Real.exp (-α * ((N' : ℝ) / α))))
    · intro m; exact mul_nonneg (pow_nonneg (Nat.cast_nonneg m) _) (le_of_lt (Real.exp_pos _))
    · intro M
      linarith [sum_fN_le_gammaI N' hN' M, gammaI_le N' (Nat.cast_nonneg M)]

private lemma S_sub_gamma_bound (N : ℕ) (hN : 1 ≤ N) :
    |(∑' m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m) - (N.factorial : ℝ) / α ^ (N + 1)| ≤
      2 * (((N : ℝ) / α) ^ N * Real.exp (-(N : ℝ))) := by
  have hα : 0 < α := α_pos
  let f : ℝ → ℝ := fun t => t ^ N * Real.exp (-α * t)
  have hfeq : ∀ m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m = f m := fun m => by
    dsimp only [f]; rw [half_pow_eq_exp]
  simp_rw [hfeq]
  set peak := f ((N : ℝ) / α)
  have hpeak_eq : peak = ((N : ℝ) / α) ^ N * Real.exp (-(N : ℝ)) := by
    simp only [peak, f]
    have hα0 : α ≠ 0 := ne_of_gt α_pos
    congr 2; field_simp [hα0]
  rw [← hpeak_eq]
  set K := ⌊(N : ℝ) / α⌋₊
  have hK_le : (K : ℝ) ≤ (N : ℝ) / α := Nat.floor_le (by positivity)
  have hlt_K1 : (N : ℝ) / α < ((K + 1 : ℕ) : ℝ) := by
    push_cast; exact Nat.lt_floor_add_one _
  have hsum : Summable (fun m : ℕ => f m) := by
    have := summable_pow_half N
    simpa only [hfeq] using this
  have htend_sum : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, f m) atTop
      (nhds (∑' m : ℕ, f m)) := hsum.hasSum.tendsto_sum_nat
  have htend_I := tendsto_gammaI N
  have hpk : 0 ≤ peak := mul_nonneg (pow_nonneg (by positivity) _) (le_of_lt (Real.exp_pos _))
  have hub : ∀ M : ℕ, ∑ m ∈ Finset.range M, f m ≤ gammaI N (M : ℝ) + 2 * peak :=
    fun M => sum_fN_le_gammaI N hN M
  -- Lower bound on finite sums: gammaI N M ≤ ∑ m ∈ range (M + 1), f m + peak
  have hlb : ∀ M : ℕ, gammaI N (M : ℝ) ≤ (∑ m ∈ Finset.range (M + 1), f m) + peak := by
    intro M
    rw [gammaI_eq_sum]
    have hstep1 : ∀ m : ℕ, m < K → ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤ f (m + 1) := by
      intro m hm
      have hm1 : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) / α := le_trans (Nat.cast_le.mpr hm) hK_le
      have hconst : ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f (m + 1) = f (m + 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by push_cast; linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      intro t ht
      exact fN_monotoneOn N hN ⟨le_trans (Nat.cast_nonneg m) ht.1, le_trans ht.2 hm1⟩
        ⟨by positivity, by push_cast at hm1 ⊢; exact hm1⟩ (by push_cast at ht ⊢; exact ht.2)
    have hstep2 : ∀ m : ℕ, K + 1 ≤ m → ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤ f m := by
      intro m hm
      have hm0 : (N : ℝ) / α ≤ (m : ℝ) := le_trans (le_of_lt hlt_K1) (Nat.cast_le.mpr hm)
      have hconst : ∫ _ in (m : ℝ)..((m + 1 : ℕ) : ℝ), f m = f m := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by push_cast; linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      intro t ht
      exact fN_antitoneOn N hN (Set.mem_Ici.mpr hm0) (Set.mem_Ici.mpr (le_trans hm0 ht.1)) ht.1
    have hstepK : ∫ t in (K : ℝ)..((K + 1 : ℕ) : ℝ), f t ≤ peak := by
      have hconst : ∫ _ in (K : ℝ)..((K + 1 : ℕ) : ℝ), peak = peak := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      rw [← hconst]
      apply intervalIntegral.integral_mono_on (by push_cast; linarith)
        (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      intro t ht
      exact fN_le_peak N hN (le_trans (Nat.cast_nonneg K) ht.1)
    have hpoint : ∀ m : ℕ, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t ≤
        (if m < K then f (m + 1) else 0) + (if m = K then peak else 0) +
        (if K + 1 ≤ m then f m else 0) := by
      intro m
      by_cases h1 : m < K
      · have h2 : m ≠ K := by omega
        have h3 : ¬(K + 1 ≤ m) := by omega
        simp only [h1, h2, h3, ↓reduceIte, add_zero]
        exact hstep1 m h1
      · by_cases h2 : m = K
        · rw [h2]
          have h1' : ¬(K < K) := by omega
          have h3 : ¬(K + 1 ≤ K) := by omega
          simp only [h1', h3, ↓reduceIte, zero_add, add_zero]
          exact hstepK
        · have h3 : K + 1 ≤ m := by omega
          simp only [h1, h2, h3, ↓reduceIte, zero_add]
          exact hstep2 m h3
    calc ∑ m ∈ Finset.range M, ∫ t in (m : ℝ)..((m + 1 : ℕ) : ℝ), f t
        ≤ ∑ m ∈ Finset.range M, ((if m < K then f (m + 1) else 0) +
            (if m = K then peak else 0) + (if K + 1 ≤ m then f m else 0)) :=
          Finset.sum_le_sum (fun m _ => hpoint m)
      _ = (∑ m ∈ Finset.range M, if m < K then f (m + 1) else 0) +
          (∑ m ∈ Finset.range M, if m = K then peak else 0) +
          (∑ m ∈ Finset.range M, if K + 1 ≤ m then f m else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (∑ m ∈ Finset.range (M + 1), if 1 ≤ m ∧ m ≤ K then f m else 0) +
          peak + (∑ m ∈ Finset.range (M + 1), if K + 1 ≤ m then f m else 0) := by
          apply add_le_add (add_le_add ?_ ?_) ?_
          · rw [Finset.sum_range_succ']
            have h0 : ¬(1 ≤ 0 ∧ 0 ≤ K) := by omega
            simp only [h0, ↓reduceIte, add_zero]
            apply Finset.sum_le_sum
            intro m _
            by_cases hm : m < K
            · have hm' : 1 ≤ m + 1 ∧ m + 1 ≤ K := by omega
              simp [hm, hm']
            · have hm' : ¬(1 ≤ m + 1 ∧ m + 1 ≤ K) := by omega
              simp [hm]
          · by_cases hM : K ∈ Finset.range M <;> simp [hM, hpk]
          · rw [Finset.sum_range_succ]
            have : 0 ≤ if K + 1 ≤ M then f M else 0 := by
              split_ifs
              · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_of_lt (Real.exp_pos _))
              · exact le_rfl
            linarith
      _ ≤ (∑ m ∈ Finset.range (M + 1), f m) + peak := by
          have : (∑ m ∈ Finset.range (M + 1), if 1 ≤ m ∧ m ≤ K then f m else 0) +
              (∑ m ∈ Finset.range (M + 1), if K + 1 ≤ m then f m else 0) ≤
              ∑ m ∈ Finset.range (M + 1), f m := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_le_sum
            intro m _
            have hfm : 0 ≤ f m :=
              mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (le_of_lt (Real.exp_pos _))
            by_cases h1 : 1 ≤ m ∧ m ≤ K
            · have h2 : ¬(K + 1 ≤ m) := by omega
              simp [h1, h2]
            · by_cases h2 : K + 1 ≤ m
              · simp [h1, h2]
              · simp [h1, h2, hfm]
          linarith
  have hub_lim : (∑' m : ℕ, f m) ≤ (N.factorial : ℝ) / α ^ (N + 1) + 2 * peak :=
    le_of_tendsto_of_tendsto htend_sum (htend_I.add tendsto_const_nhds) (Eventually.of_forall hub)
  have hlb_lim : (N.factorial : ℝ) / α ^ (N + 1) ≤ (∑' m : ℕ, f m) + peak := by
    have htend_sum' : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range (M + 1), f m) atTop
        (nhds (∑' m : ℕ, f m)) :=
      htend_sum.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto htend_I (htend_sum'.add tendsto_const_nhds) (Eventually.of_forall hlb)
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_pow_exp_neg_div_factorial :
    Tendsto (fun N : ℕ => (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ)) atTop (nhds 0) := by
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ) ≤
        Real.exp 1 / ((Nat.sqrt N : ℝ) + 1) := by
    intro N hN
    set m := Nat.sqrt N
    have hm1 : 1 ≤ m := by
      have : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      exact this
    have hmm : m * m ≤ N := Nat.sqrt_le N
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1) ≤
          (N : ℝ) ^ (N + j) / ((N + j).factorial : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj
      have hfac : ∀ j : ℕ, ((N + j).factorial : ℝ) =
          (N.factorial : ℝ) * ∏ i ∈ Finset.range j, ((N + i + 1 : ℕ) : ℝ) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
          rw [show N + (j + 1) = (N + j) + 1 by omega, Nat.factorial_succ]
          push_cast; ring
      have hfac := hfac j
      have hprod_le : ∏ i ∈ Finset.range j, ((N + i + 1 : ℕ) : ℝ) ≤
          (N : ℝ) ^ j * Real.exp 1 := by
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have hfact : ∏ i ∈ Finset.range j, ((N + i + 1 : ℕ) : ℝ) =
            (N : ℝ) ^ j * ∏ i ∈ Finset.range j, (1 + ((i + 1 : ℕ) : ℝ) / (N : ℝ)) := by
          have hNpow : (N : ℝ) ^ j = ∏ _i ∈ Finset.range j, (N : ℝ) := by simp
          rw [hNpow, ← Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          push_cast
          field_simp [ne_of_gt hNpos]
          ring
        rw [hfact]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt hNpos) _)
        calc ∏ i ∈ Finset.range j, (1 + ((i + 1 : ℕ) : ℝ) / (N : ℝ))
            ≤ ∏ i ∈ Finset.range j, Real.exp (((i + 1 : ℕ) : ℝ) / (N : ℝ)) := by
              apply Finset.prod_le_prod
              · intro i _; positivity
              · intro i _; linarith [Real.add_one_le_exp (((i + 1 : ℕ) : ℝ) / (N : ℝ))]
          _ = Real.exp (∑ i ∈ Finset.range j, ((i + 1 : ℕ) : ℝ) / (N : ℝ)) :=
              (Real.exp_sum _ _).symm
          _ ≤ Real.exp 1 := by
              apply Real.exp_le_exp.mpr
              rw [← Finset.sum_div, div_le_one hNpos]
              have hsum_nat : ∀ k : ℕ, 2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
                intro k
                induction k with
                | zero => simp
                | succ k ih =>
                  rw [Finset.sum_range_succ, mul_add, ih]
                  ring
              have hsum_nat := hsum_nat j
              have hle_nat : ∑ i ∈ Finset.range j, (i + 1) ≤ N := by
                have h1 : j * (j + 1) ≤ 2 * (m * m) := by nlinarith
                omega
              exact_mod_cast hle_nat
      rw [hfac, pow_add]
      have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have hprod_pos : (0 : ℝ) < ∏ i ∈ Finset.range j, ((N + i + 1 : ℕ) : ℝ) :=
        Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (by omega))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (N : ℝ) ^ N * ((N.factorial : ℝ) * ∏ i ∈ Finset.range j, ((N + i + 1 : ℕ) : ℝ))
          ≤ (N : ℝ) ^ N * ((N.factorial : ℝ) * ((N : ℝ) ^ j * Real.exp 1)) := by gcongr
        _ = (N : ℝ) ^ N * (N : ℝ) ^ j * ((N.factorial : ℝ) * Real.exp 1) := by ring
    have hsum_le : ((m : ℝ) + 1) * ((N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1)) ≤
        Real.exp (N : ℝ) := by
      calc ((m : ℝ) + 1) * ((N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1))
          = ∑ _j ∈ Finset.range (m + 1), ((N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ ∑ j ∈ Finset.range (m + 1), (N : ℝ) ^ (N + j) / ((N + j).factorial : ℝ) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.range (N + m + 1), (N : ℝ) ^ k / (k.factorial : ℝ) := by
            have hinj : ∀ j ∈ Finset.range (m + 1), N + j ∈ Finset.range (N + m + 1) := by
              intro j hj; rw [Finset.mem_range] at hj ⊢; omega
            calc ∑ j ∈ Finset.range (m + 1), (N : ℝ) ^ (N + j) / ((N + j).factorial : ℝ)
                = ∑ k ∈ (Finset.range (m + 1)).image (fun j => N + j),
                    (N : ℝ) ^ k / (k.factorial : ℝ) := by
                  rw [Finset.sum_image]
                  intro a _ b _ hab; dsimp only at hab; omega
              _ ≤ ∑ k ∈ Finset.range (N + m + 1), (N : ℝ) ^ k / (k.factorial : ℝ) := by
                  apply Finset.sum_le_sum_of_subset_of_nonneg
                  · intro k hk
                    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
                    exact hinj j hj
                  · intro k _ _; positivity
        _ ≤ Real.exp (N : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg N) _
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [le_div_iff₀ hm_pos]
    have hexp_mul : Real.exp (-(N : ℝ)) * Real.exp (N : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp1_mul : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 := mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (le_of_lt (Real.exp_pos (-(N : ℝ)))) (le_of_lt (Real.exp_pos 1)))
    have hlhs : ((m : ℝ) + 1) * ((N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1)) *
        (Real.exp (-(N : ℝ)) * Real.exp 1) =
        (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ) * ((m : ℝ) + 1) := by
      calc ((m : ℝ) + 1) * ((N : ℝ) ^ N / (N.factorial : ℝ) * Real.exp (-1)) *
            (Real.exp (-(N : ℝ)) * Real.exp 1)
          = (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ) * ((m : ℝ) + 1) *
            (Real.exp (-1) * Real.exp 1) := by ring
        _ = (N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ) * ((m : ℝ) + 1) := by
            rw [hexp1_mul, mul_one]
    have hrhs : Real.exp (N : ℝ) * (Real.exp (-(N : ℝ)) * Real.exp 1) = Real.exp 1 := by
      calc Real.exp (N : ℝ) * (Real.exp (-(N : ℝ)) * Real.exp 1)
          = (Real.exp (-(N : ℝ)) * Real.exp (N : ℝ)) * Real.exp 1 := by ring
        _ = Real.exp 1 := by rw [hexp_mul, one_mul]
    linarith
  have htend_rhs : Tendsto (fun N : ℕ => Real.exp 1 / ((Nat.sqrt N : ℝ) + 1)) atTop (nhds 0) := by
    have hsqrt : Tendsto (fun N : ℕ => (Nat.sqrt N : ℝ) + 1) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      use (Nat.ceil (max b 0)) ^ 2
      intro N hN
      have h1 : Nat.ceil (max b 0) ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by simpa [sq] using hN)
      have h2 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (max b 0) : ℝ) ≤ (Nat.sqrt N : ℝ) := Nat.cast_le.mpr h1
      linarith [le_max_left b 0]
    exact tendsto_const_nhds.div_atTop hsqrt
  exact squeeze_zero' (Eventually.of_forall (fun N => by positivity))
    (eventually_atTop.mpr ⟨1, hbound⟩) htend_rhs

private lemma S_isEquivalent :
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => ∑' m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m)
      (fun N : ℕ => (N.factorial : ℝ) / α ^ (N + 1)) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have h0 := (tendsto_pow_exp_neg_div_factorial.const_mul (2 * α))
    simp only [mul_zero] at h0
    filter_upwards [eventually_ge_atTop 1, h0.eventually (gt_mem_nhds hε)] with N hN hlt
    rw [Real.dist_eq]
    simp only [Pi.div_apply]
    have hgpos : (0 : ℝ) < (N.factorial : ℝ) / α ^ (N + 1) := by
      have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
      have : (0 : ℝ) < α ^ (N + 1) := pow_pos α_pos _
      positivity
    have hdiv : (∑' m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m) / ((N.factorial : ℝ) / α ^ (N + 1)) - 1 =
        ((∑' m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m) - (N.factorial : ℝ) / α ^ (N + 1)) /
          ((N.factorial : ℝ) / α ^ (N + 1)) := by
      rw [sub_div, div_self (ne_of_gt hgpos)]
    rw [hdiv, abs_div, abs_of_pos hgpos]
    calc |(∑' m : ℕ, (m : ℝ) ^ N * (1 / 2 : ℝ) ^ m) - (N.factorial : ℝ) / α ^ (N + 1)| /
          ((N.factorial : ℝ) / α ^ (N + 1))
        ≤ (2 * (((N : ℝ) / α) ^ N * Real.exp (-(N : ℝ)))) / ((N.factorial : ℝ) / α ^ (N + 1)) := by
          gcongr
          exact S_sub_gamma_bound N hN
      _ = 2 * α * ((N : ℝ) ^ N * Real.exp (-(N : ℝ)) / (N.factorial : ℝ)) := by
          have hα : α ≠ 0 := ne_of_gt α_pos
          rw [div_pow, pow_succ]
          field_simp [hα, ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos N))]
      _ < ε := hlt
  · filter_upwards [eventually_ge_atTop 1] with N _
    have : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
    have : (0 : ℝ) < α ^ (N + 1) := pow_pos α_pos _
    positivity

/-! ### Part 2: Exact Identity for `Q p n` via Surjections -/

private noncomputable def surj (n r : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin r // Function.Surjective f}

private lemma surj_zero_of_pos {n : ℕ} (hn : 1 ≤ n) : surj n 0 = 0 := by
  unfold surj
  rw [Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨f, _⟩ => Fin.elim0 (f ⟨0, hn⟩)⟩

private lemma pow_eq_sum_choose_mul_surj (m n : ℕ) :
    m ^ n = ∑ r ∈ Finset.range (n + 1), m.choose r * surj n r := by
  have h1 : m ^ n = Fintype.card (Fin n → Fin m) := by simp
  rw [h1]
  have h2 : Fintype.card (Fin n → Fin m) =
      ∑ S : Finset (Fin m), Fintype.card {f : Fin n → Fin m // Finset.univ.image f = S} := by
    have e : (Fin n → Fin m) ≃ Σ S : Finset (Fin m), {f : Fin n → Fin m // Finset.univ.image f = S} :=
      { toFun := fun f => ⟨Finset.univ.image f, ⟨f, rfl⟩⟩
        invFun := fun x => x.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨S, ⟨f, hf⟩⟩ => by subst hf; rfl }
    rw [Fintype.card_congr e, Fintype.card_sigma]
  rw [h2]
  have hfiber : ∀ S : Finset (Fin m),
      Fintype.card {f : Fin n → Fin m // Finset.univ.image f = S} = surj n S.card := by
    intro S
    unfold surj
    let eS : Fin S.card ≃ S := (S.orderIsoOfFin rfl).toEquiv
    refine Fintype.card_congr
      { toFun := fun ⟨f, hf⟩ =>
          ⟨fun i => eS.symm ⟨f i, by rw [← hf]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩,
           by
             intro j
             have hj : (eS j).val ∈ Finset.univ.image f := hf.symm ▸ (eS j).property
             rcases Finset.mem_image.mp hj with ⟨i, _, hi⟩
             refine ⟨i, ?_⟩
             apply eS.injective
             apply Subtype.ext
             simp [hi]⟩
        invFun := fun ⟨g, hg⟩ =>
          ⟨fun i => (eS (g i)).val, by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩; exact (eS (g i)).property
            · intro hx
              rcases hg (eS.symm ⟨x, hx⟩) with ⟨i, hi⟩
              exact ⟨i, by simp [hi]⟩⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext; funext i; simp
        right_inv := fun ⟨g, hg⟩ => by
          apply Subtype.ext; funext i; simp }
  simp_rw [hfiber]
  -- Group subsets S of Fin m by S.card
  have hgroup : (∑ S : Finset (Fin m), surj n S.card) =
      ∑ r ∈ Finset.range (n + 1), ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r, surj n r := by
    have hzero : ∀ S : Finset (Fin m), n < S.card → surj n S.card = 0 := by
      intro S hS
      unfold surj
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨f, hf⟩ => ?_⟩
      have hle := Fintype.card_le_of_surjective f hf
      simp only [Fintype.card_fin] at hle
      omega
    calc (∑ S : Finset (Fin m), surj n S.card)
        = ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ n), surj n S.card := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro S _ hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          exact hzero S (by omega)
      _ = ∑ r ∈ Finset.range (n + 1),
            ∑ S ∈ ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ n)).filter
              (fun S => S.card = r), surj n S.card := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin m) => S.card)]
          intro S hS
          rw [Finset.mem_filter] at hS
          rw [Finset.mem_range]; omega
      _ = ∑ r ∈ Finset.range (n + 1),
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard r, surj n r := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [Finset.mem_range] at hr
          have hfilt : ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card ≤ n)).filter
              (fun S => S.card = r) = (Finset.univ : Finset (Fin m)).powersetCard r := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
              Finset.subset_univ]
            omega
          rw [hfilt]
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.mem_powersetCard] at hS
          rw [hS.2]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private lemma summable_choose_half (k : ℕ) :
    Summable (fun m : ℕ => (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) := by
  have hdom : Summable (fun m : ℕ => ((m : ℝ) ^ k + 1) * (1 / 2 : ℝ) ^ m) := by
    have h1 := summable_pow_half k
    have h2 : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    simpa [add_mul] using h1.add h2
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hdom
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hle : m.choose k ≤ m ^ k + 1 := by
    cases m with
    | zero =>
      cases k <;> simp
    | succ m =>
      have : (m + 1).choose k ≤ (m + 1) ^ k := by
        calc (m + 1).choose k ≤ (m + 1).descFactorial k := by
              rw [Nat.choose_eq_descFactorial_div_factorial]
              exact Nat.div_le_self _ _
          _ ≤ (m + 1) ^ k := Nat.descFactorial_le_pow (m + 1) k
      omega
  exact_mod_cast hle

private lemma tsum_choose_half (k : ℕ) :
    ∑' m : ℕ, (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m = 2 := by
  induction k with
  | zero =>
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    norm_num
  | succ k ih =>
    set a := ∑' m : ℕ, (m.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ m
    have hsum1 : Summable (fun m : ℕ => (m.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ m) :=
      summable_choose_half (k + 1)
    have hsum2 : Summable (fun m : ℕ => (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) :=
      summable_choose_half k
    have hshift : a = ∑' m : ℕ, ((m + 1).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) := by
      have := hsum1.tsum_eq_zero_add
      simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_add] at this
      exact this
    have hpascal : (∑' m : ℕ, ((m + 1).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)) =
        (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (∑' m : ℕ, (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) := by
      have hterm : ∀ m : ℕ, ((m + 1).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) =
          (1 / 2 : ℝ) * ((m.choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ m) +
          (1 / 2 : ℝ) * ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) := by
        intro m
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ]
        ring
      simp_rw [hterm]
      rw [Summable.tsum_add (hsum1.mul_left _) (hsum2.mul_left _),
          tsum_mul_left, tsum_mul_left]
    linarith

private lemma choose_mul_choose_eq (m r p : ℕ) :
    (m + p).choose p * m.choose r = (r + p).choose p * (m + p).choose (r + p) := by
  by_cases hrm : r ≤ m
  · have h1 := Nat.choose_mul (n := m + p) (k := r + p) (s := p) (by omega)
    simp only [Nat.add_sub_cancel] at h1
    linarith
  · have h1 : m.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (m + p).choose (r + p) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private noncomputable def Q (p n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1), ((r + p).choose p : ℝ) * (surj n r : ℝ)

private lemma summable_choose_mul_pow_half (p n : ℕ) :
    Summable (fun m : ℕ => ((m + p).choose p : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m) := by
  have h1 : ∀ m : ℕ, ((m + p).choose p : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m =
      ∑ r ∈ Finset.range (n + 1),
        (((r + p).choose p * surj n r : ℕ) : ℝ) *
          (((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hpow : ((m : ℝ) ^ n) = ∑ r ∈ Finset.range (n + 1), (m.choose r : ℝ) * (surj n r : ℝ) := by
      exact_mod_cast pow_eq_sum_choose_mul_surj m n
    rw [hpow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    have hc : ((m + p).choose p : ℝ) * (m.choose r : ℝ) =
        ((r + p).choose p : ℝ) * ((m + p).choose (r + p) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq m r p
    push_cast
    calc ((m + p).choose p : ℝ) * ((m.choose r : ℝ) * (surj n r : ℝ)) * (1 / 2 : ℝ) ^ m
        = (((m + p).choose p : ℝ) * (m.choose r : ℝ)) * (surj n r : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      _ = (((r + p).choose p : ℝ) * ((m + p).choose (r + p) : ℝ)) * (surj n r : ℝ) * (1 / 2 : ℝ) ^ m := by rw [hc]
      _ = ((r + p).choose p : ℝ) * (surj n r : ℝ) * (((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by ring
  simp_rw [h1]
  refine summable_sum (fun r _ => ?_)
  apply Summable.mul_left
  have hshift : Summable (fun m : ℕ => ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ (m + p)) :=
    (summable_choose_half (r + p)).comp_injective (add_left_injective p)
  have h2 := hshift.mul_left ((2 : ℝ) ^ p)
  refine h2.congr (fun m => ?_)
  rw [pow_add]
  have : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ p * (((m + p).choose (r + p) : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p))
      = ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p) := by ring
    _ = ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m := by rw [this, mul_one]

private lemma Q_eq_tsum (p n : ℕ) :
    Q p n = (1 / 2 : ℝ) ^ (p + 1) *
      ∑' m : ℕ, ((m + p).choose p : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
  have h1 : ∀ m : ℕ, ((m + p).choose p : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m =
      ∑ r ∈ Finset.range (n + 1),
        (((r + p).choose p : ℝ) * (surj n r : ℝ)) *
          (((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hpow : ((m : ℝ) ^ n) = ∑ r ∈ Finset.range (n + 1), (m.choose r : ℝ) * (surj n r : ℝ) := by
      exact_mod_cast pow_eq_sum_choose_mul_surj m n
    rw [hpow, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    have hc : ((m + p).choose p : ℝ) * (m.choose r : ℝ) =
        ((r + p).choose p : ℝ) * ((m + p).choose (r + p) : ℝ) := by
      exact_mod_cast choose_mul_choose_eq m r p
    calc ((m + p).choose p : ℝ) * ((m.choose r : ℝ) * (surj n r : ℝ)) * (1 / 2 : ℝ) ^ m
        = (((m + p).choose p : ℝ) * (m.choose r : ℝ)) * (surj n r : ℝ) * (1 / 2 : ℝ) ^ m := by ring
      _ = (((r + p).choose p : ℝ) * ((m + p).choose (r + p) : ℝ)) * (surj n r : ℝ) * (1 / 2 : ℝ) ^ m := by rw [hc]
      _ = (((r + p).choose p : ℝ) * (surj n r : ℝ)) * (((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by ring
  have hsum_r : ∀ r : ℕ, Summable (fun m : ℕ => ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by
    intro r
    have hshift : Summable (fun m : ℕ => ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ (m + p)) :=
      (summable_choose_half (r + p)).comp_injective (add_left_injective p)
    refine (hshift.mul_left ((2 : ℝ) ^ p)).congr (fun m => ?_)
    rw [pow_add]
    have : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
    calc (2 : ℝ) ^ p * (((m + p).choose (r + p) : ℝ) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ p))
        = ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m * ((2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p) := by ring
      _ = ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m := by rw [this, mul_one]
  have htsum_shift : ∀ r : ℕ,
      ∑' m : ℕ, ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (p + 1) := by
    intro r
    have hmul : (1 / 2 : ℝ) ^ p * ∑' m : ℕ, ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m = 2 := by
      rw [← tsum_mul_left]
      have hterm : ∀ m : ℕ, (1 / 2 : ℝ) ^ p * (((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) =
          ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ (m + p) := by
        intro m; rw [pow_add]; ring
      simp_rw [hterm]
      have hsplit := (summable_choose_half (r + p)).sum_add_tsum_nat_add p
      have hhead : ∑ i ∈ Finset.range p, (i.choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ i = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
      rw [hhead, zero_add] at hsplit
      rw [hsplit, tsum_choose_half]
    have hpow : (2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p = 1 := by rw [← mul_pow]; norm_num
    calc ∑' m : ℕ, ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m
        = (2 : ℝ) ^ p * ((1 / 2 : ℝ) ^ p * ∑' m : ℕ, ((m + p).choose (r + p) : ℝ) * (1 / 2 : ℝ) ^ m) := by
          rw [← mul_assoc, hpow, one_mul]
      _ = (2 : ℝ) ^ p * 2 := by rw [hmul]
      _ = (2 : ℝ) ^ (p + 1) := by rw [pow_succ]
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun r _ => (hsum_r r).mul_left _)]
  simp_rw [tsum_mul_left, htsum_shift]
  rw [← Finset.sum_mul, mul_comm _ ((2 : ℝ) ^ (p + 1)), ← mul_assoc]
  have : (1 / 2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [this, one_mul]
  rfl

/-! ### Part 3: Asymptotics of `p! * Q p n` -/

private lemma factorial_mul_choose_eq_prod (m p : ℕ) :
    p.factorial * (m + p).choose p = ∏ i ∈ Finset.range p, (m + i + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ]
    have hc : (m + (p + 1)).choose (p + 1) * (p + 1) = (m + p + 1) * (m + p).choose p := by
      have h1 := Nat.choose_mul (n := m + p + 1) (k := p + 1) (s := 1) (by omega)
      simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h1
      simpa [Nat.add_assoc] using h1
    calc (p + 1).factorial * (m + (p + 1)).choose (p + 1)
        = p.factorial * ((m + (p + 1)).choose (p + 1) * (p + 1)) := by
          rw [Nat.factorial_succ]; ring
      _ = p.factorial * ((m + p + 1) * (m + p).choose p) := by rw [hc]
      _ = (p.factorial * (m + p).choose p) * (m + p + 1) := by ring
      _ = (∏ i ∈ Finset.range p, (m + i + 1)) * (m + p + 1) := by rw [ih]

private lemma pow_le_factorial_mul_choose (m p : ℕ) :
    m ^ p ≤ p.factorial * (m + p).choose p := by
  rw [factorial_mul_choose_eq_prod]
  calc m ^ p = ∏ _i ∈ Finset.range p, m := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range p, (m + i + 1) :=
        Finset.prod_le_prod' (fun i _ => by omega)

private lemma factorial_mul_choose_le (m p : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m) :
    p.factorial * (m + p).choose p ≤ m ^ p + (1 + p) ^ p * m ^ (p - 1) := by
  rw [factorial_mul_choose_eq_prod]
  have h1 : ∏ i ∈ Finset.range p, (m + i + 1) ≤ (m + p) ^ p := by
    calc ∏ i ∈ Finset.range p, (m + i + 1)
        ≤ ∏ _i ∈ Finset.range p, (m + p) :=
          Finset.prod_le_prod' (fun i hi => by rw [Finset.mem_range] at hi; omega)
      _ = (m + p) ^ p := by rw [Finset.prod_const, Finset.card_range]
  have h2 : (m + p) ^ p = m ^ p + ∑ j ∈ Finset.range p, m ^ j * p ^ (p - j) * p.choose j := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.cast_id, Nat.sub_self, pow_zero, Nat.choose_self, mul_one, add_comm]
  have h3 : ∑ j ∈ Finset.range p, m ^ j * p ^ (p - j) * p.choose j ≤
      (1 + p) ^ p * m ^ (p - 1) := by
    calc ∑ j ∈ Finset.range p, m ^ j * p ^ (p - j) * p.choose j
        ≤ ∑ j ∈ Finset.range p, m ^ (p - 1) * (p ^ (p - j) * p.choose j) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          have hpow : m ^ j ≤ m ^ (p - 1) := Nat.pow_le_pow_right hm (by omega)
          calc m ^ j * p ^ (p - j) * p.choose j = m ^ j * (p ^ (p - j) * p.choose j) := by ring
            _ ≤ m ^ (p - 1) * (p ^ (p - j) * p.choose j) := Nat.mul_le_mul_right _ hpow
      _ = m ^ (p - 1) * ∑ j ∈ Finset.range p, 1 ^ j * p ^ (p - j) * p.choose j := by
          rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ m ^ (p - 1) * ∑ j ∈ Finset.range (p + 1), 1 ^ j * p ^ (p - j) * p.choose j := by
          apply Nat.mul_le_mul_left
          rw [Finset.sum_range_succ]; omega
      _ = (1 + p) ^ p * m ^ (p - 1) := by
          have hap := add_pow 1 p p
          simp only [Nat.cast_id] at hap
          rw [← hap, mul_comm]
  omega

private lemma factorial_add_isEquivalent (p : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((n + p).factorial : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ p) := by
  induction p with
  | zero => simp [Asymptotics.IsEquivalent.refl]
  | succ p ih =>
    have hstep : Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => ((n + (p + 1) : ℕ) : ℝ))
        (fun n : ℕ => (n : ℝ)) := by
      rw [Asymptotics.isEquivalent_iff_tendsto_one]
      · have h : Tendsto (fun n : ℕ => 1 + ((p + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at h
        refine h.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [Pi.div_apply]
        push_cast; field_simp [hn0]
      · filter_upwards [eventually_ge_atTop 1] with n hn
        exact Nat.cast_ne_zero.mpr (by omega)
    have hmul := hstep.mul ih
    refine hmul.congr_left (Eventually.of_forall (fun n => ?_)) |>.congr_right
      (Eventually.of_forall (fun n => ?_))
    · simp only [Pi.mul_apply]
      rw [show n + (p + 1) = (n + p) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    · simp only [Pi.mul_apply, pow_succ]; ring

private lemma isEquivalent_of_squeeze {u l v w : ℕ → ℝ}
    (hl : ∀ᶠ n in atTop, l n ≤ u n)
    (hu : ∀ᶠ n in atTop, u n ≤ v n)
    (hlw : Asymptotics.IsEquivalent atTop l w)
    (hvw : Asymptotics.IsEquivalent atTop v w)
    (hw : ∀ᶠ n in atTop, 0 < w n) :
    Asymptotics.IsEquivalent atTop u w := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (hw.mono (fun _ h => ne_of_gt h))).mp hlw
    have h2 := (Asymptotics.isEquivalent_iff_tendsto_one (hw.mono (fun _ h => ne_of_gt h))).mp hvw
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
    · filter_upwards [hl, hw] with n hln hwn
      exact div_le_div_of_nonneg_right hln (le_of_lt hwn)
    · filter_upwards [hu, hw] with n hun hwn
      exact div_le_div_of_nonneg_right hun (le_of_lt hwn)
  · exact hw.mono (fun _ h => ne_of_gt h)

private lemma factorial_mul_Q_isEquivalent (p : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (p.factorial : ℝ) * Q p n)
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ p / (2 ^ (p + 1) * α ^ (n + p + 1))) := by
  have hS_shift : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ m)
      (fun n : ℕ => ((n + p).factorial : ℝ) / α ^ (n + p + 1)) :=
    S_isEquivalent.comp_tendsto (tendsto_add_atTop_nat p)
  have htarget : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((n + p).factorial : ℝ) / α ^ (n + p + 1))
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ p / α ^ (n + p + 1)) :=
    (factorial_add_isEquivalent p).div Asymptotics.IsEquivalent.refl
  have hS_main : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ m)
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ p / α ^ (n + p + 1)) :=
    hS_shift.trans htarget
  cases p with
  | zero =>
    have hQ0 : ∀ n : ℕ, ((0 : ℕ).factorial : ℝ) * Q 0 n =
        (1 / 2 : ℝ) * ∑' m : ℕ, (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
      intro n
      rw [Q_eq_tsum]
      simp
    have hmul := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => (1 / 2 : ℝ))).mul hS_main
    refine (hmul.congr_left (Eventually.of_forall (fun n => by
      simp only [Pi.mul_apply]; exact (hQ0 n).symm))).congr_right
      (Eventually.of_forall (fun n => ?_))
    simp only [Pi.mul_apply, Nat.add_zero, pow_zero, mul_one, zero_add, pow_one]
    ring
  | succ p =>
    set p' := p + 1
    have hp' : 1 ≤ p' := Nat.succ_le_succ (Nat.zero_le p)
    have hS_prev_o :
        (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ m) =o[atTop]
        (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p') * (1 / 2 : ℝ) ^ m) := by
      have hprev : Asymptotics.IsEquivalent atTop
          (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ m)
          (fun n : ℕ => ((n + p).factorial : ℝ) / α ^ (n + p + 1)) :=
        S_isEquivalent.comp_tendsto (tendsto_add_atTop_nat p)
      have hratio : Tendsto (fun n : ℕ =>
          (((n + p).factorial : ℝ) / α ^ (n + p + 1)) /
          (((n + p').factorial : ℝ) / α ^ (n + p' + 1))) atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ => α / ((n + p' : ℕ) : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat p'))
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hfac : ((n + p').factorial : ℝ) = ((n + p' : ℕ) : ℝ) * ((n + p).factorial : ℝ) := by
          rw [show n + p' = (n + p) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        rw [hfac, show n + p' + 1 = (n + p + 1) + 1 by omega, pow_succ α (n + p + 1)]
        have h1 : ((n + p).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2 : α ^ (n + p + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt α_pos)
        have h3 : ((n + p' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [h1, h2, h3]
      have ho_g : (fun n : ℕ => ((n + p).factorial : ℝ) / α ^ (n + p + 1)) =o[atTop]
          (fun n : ℕ => ((n + p').factorial : ℝ) / α ^ (n + p' + 1)) :=
        Asymptotics.isLittleO_iff_tendsto' (Eventually.of_forall (fun n h => by
          exfalso
          have : (0 : ℝ) < ((n + p').factorial : ℝ) / α ^ (n + p' + 1) := by
            have : (0 : ℝ) < ((n + p').factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (n + p'))
            have : (0 : ℝ) < α ^ (n + p' + 1) := pow_pos α_pos (n + p' + 1)
            positivity
          linarith)) |>.mpr hratio
      exact hprev.trans_isLittleO (ho_g.trans_isEquivalent hS_shift.symm)
    have hupper_equiv' : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (∑' m : ℕ, (m : ℝ) ^ (n + p') * (1 / 2 : ℝ) ^ m) +
          ((1 + p') ^ p' : ℝ) * ∑' m : ℕ, (m : ℝ) ^ (n + p) * (1 / 2 : ℝ) ^ m)
        (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p') * (1 / 2 : ℝ) ^ m) :=
      Asymptotics.IsEquivalent.add_isLittleO Asymptotics.IsEquivalent.refl (hS_prev_o.const_mul_left _)
    have htsum_squeeze : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => ∑' m : ℕ, (p'.factorial : ℝ) * ((m + p').choose p' : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m)
        (fun n : ℕ => ∑' m : ℕ, (m : ℝ) ^ (n + p') * (1 / 2 : ℝ) ^ m) := by
      refine isEquivalent_of_squeeze ?_ ?_ Asymptotics.IsEquivalent.refl hupper_equiv' ?_
      · filter_upwards [eventually_ge_atTop 1] with n _
        refine Summable.tsum_le_tsum (fun m => ?_) (summable_pow_half (n + p'))
          ((summable_choose_mul_pow_half p' n).mul_left (p'.factorial : ℝ) |>.congr (fun m => by ring))
        have hle : (m : ℝ) ^ p' ≤ (p'.factorial : ℝ) * ((m + p').choose p' : ℝ) := by
          exact_mod_cast pow_le_factorial_mul_choose m p'
        rw [pow_add]
        calc (m : ℝ) ^ n * (m : ℝ) ^ p' * (1 / 2 : ℝ) ^ m
            = (m : ℝ) ^ p' * ((m : ℝ) ^ n * (1 / 2 : ℝ) ^ m) := by ring
          _ ≤ ((p'.factorial : ℝ) * ((m + p').choose p' : ℝ)) * ((m : ℝ) ^ n * (1 / 2 : ℝ) ^ m) := by
              gcongr
          _ = (p'.factorial : ℝ) * ((m + p').choose p' : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by ring
      · filter_upwards [eventually_ge_atTop 1] with n hn
        rw [← tsum_mul_left, ← Summable.tsum_add (summable_pow_half (n + p'))
          ((summable_pow_half (n + p)).mul_left _)]
        refine Summable.tsum_le_tsum (fun m => ?_)
          ((summable_choose_mul_pow_half p' n).mul_left (p'.factorial : ℝ) |>.congr (fun m => by ring))
          ((summable_pow_half (n + p')).add ((summable_pow_half (n + p)).mul_left _))
        cases m with
        | zero =>
          simp [zero_pow (by omega : n ≠ 0), zero_pow (by omega : n + p' ≠ 0),
                zero_pow (by omega : n + p ≠ 0)]
        | succ m =>
          have hle : (p'.factorial : ℝ) * (((m + 1) + p').choose p' : ℝ) ≤
              ((m + 1 : ℕ) : ℝ) ^ p' + ((1 + p') ^ p' : ℝ) * ((m + 1 : ℕ) : ℝ) ^ p := by
            have := factorial_mul_choose_le (m + 1) p' hp' (Nat.succ_pos m)
            simpa [p'] using (Nat.cast_le (α := ℝ)).mpr this
          rw [pow_add ((m + 1 : ℕ) : ℝ) n p', pow_add ((m + 1 : ℕ) : ℝ) n p]
          calc (p'.factorial : ℝ) * (((m + 1) + p').choose p' : ℝ) * ((m + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 1)
              = ((p'.factorial : ℝ) * (((m + 1) + p').choose p' : ℝ)) * (((m + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 1)) := by ring
            _ ≤ (((m + 1 : ℕ) : ℝ) ^ p' + ((1 + p') ^ p' : ℝ) * ((m + 1 : ℕ) : ℝ) ^ p) *
                  (((m + 1 : ℕ) : ℝ) ^ n * (1 / 2 : ℝ) ^ (m + 1)) := by gcongr
            _ = ((m + 1 : ℕ) : ℝ) ^ n * ((m + 1 : ℕ) : ℝ) ^ p' * (1 / 2 : ℝ) ^ (m + 1) +
                  ((1 + p') ^ p' : ℝ) * (((m + 1 : ℕ) : ℝ) ^ n * ((m + 1 : ℕ) : ℝ) ^ p * (1 / 2 : ℝ) ^ (m + 1)) := by ring
      · filter_upwards [eventually_ge_atTop 1] with n _
        have hpos : (0 : ℝ) < ((1 : ℕ) : ℝ) ^ (n + p') * (1 / 2 : ℝ) ^ 1 := by positivity
        exact lt_of_lt_of_le hpos (Summable.le_tsum (summable_pow_half (n + p')) 1 (fun m _ => by positivity))
    have hfull2 := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => (1 / 2 : ℝ) ^ (p' + 1))).mul
      (htsum_squeeze.trans hS_main)
    refine (hfull2.congr_left (Eventually.of_forall (fun n => ?_))).congr_right
      (Eventually.of_forall (fun n => ?_))
    · simp only [Pi.mul_apply]
      rw [Q_eq_tsum]
      have hpull : (∑' m : ℕ, (p'.factorial : ℝ) * ((m + p').choose p' : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m) =
          (p'.factorial : ℝ) * ∑' m : ℕ, ((m + p').choose p' : ℝ) * (m : ℝ) ^ n * (1 / 2 : ℝ) ^ m := by
        rw [← tsum_mul_left]
        congr 1; funext m; ring
      rw [hpull]; ring
    · simp only [Pi.mul_apply, one_div, inv_pow]; ring

/-! ### Part 4: Total Preorders & Combinatorial Sandwich for `T (n + k) n` -/

private def IsTotalPreorder {β : Type*} (R : β → β → Bool) : Prop :=
  (∀ x, R x x = true) ∧
  (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
  (∀ x y, R x y = true ∨ R y x = true)

private instance instDecidableIsTotalPreorder {β : Type*} [Fintype β] (R : β → β → Bool) :
    Decidable (IsTotalPreorder R) := by
  unfold IsTotalPreorder
  infer_instance

private lemma surj_totalPreorder_bij {β : Type*} [Fintype β] [DecidableEq β]
    (hcard : Fintype.card β = n) :
    Fintype.card {R : β → β → Bool // IsTotalPreorder R} =
      ∑ r ∈ Finset.range (n + 1), surj n r := by
  have hequiv : {R : β → β → Bool // IsTotalPreorder R} ≃
      Σ r : Fin (n + 1), {f : β → Fin r.val // Function.Surjective f} := by
    let toR : (Σ r : Fin (n + 1), {f : β → Fin r.val // Function.Surjective f}) →
        {R : β → β → Bool // IsTotalPreorder R} :=
      fun ⟨r, f, _⟩ =>
        ⟨fun x y => decide (f x ≤ f y),
         ⟨fun x => by simp,
          fun x y z hxy hyz => by simp only [decide_eq_true_eq] at hxy hyz ⊢; exact le_trans hxy hyz,
          fun x y => by simp only [decide_eq_true_eq]; exact le_total (f x) (f y)⟩⟩
    have hinj : Function.Injective toR := by
      rintro ⟨r1, f1, hf1⟩ ⟨r2, f2, hf2⟩ h
      have hrel : ∀ x y : β, f1 x ≤ f1 y ↔ f2 x ≤ f2 y := by
        intro x y
        have hxy := congrFun (congrFun (congrArg Subtype.val h) x) y
        simpa [toR] using hxy
      let φ : Fin r1.val → Fin r2.val := fun i => f2 (Classical.choose (hf1 i))
      let ψ : Fin r2.val → Fin r1.val := fun j => f1 (Classical.choose (hf2 j))
      have hφf : ∀ x : β, φ (f1 x) = f2 x := by
        intro x
        have hx : f1 (Classical.choose (hf1 (f1 x))) = f1 x := Classical.choose_spec (hf1 (f1 x))
        exact le_antisymm ((hrel _ _).mp (le_of_eq hx)) ((hrel _ _).mp (le_of_eq hx.symm))
      have hψf : ∀ x : β, ψ (f2 x) = f1 x := by
        intro x
        have hx : f2 (Classical.choose (hf2 (f2 x))) = f2 x := Classical.choose_spec (hf2 (f2 x))
        exact le_antisymm ((hrel _ _).mpr (le_of_eq hx)) ((hrel _ _).mpr (le_of_eq hx.symm))
      have hφ_mono : StrictMono φ := by
        intro i j hij
        have hi := Classical.choose_spec (hf1 i)
        have hj := Classical.choose_spec (hf1 j)
        have hle : f2 (Classical.choose (hf1 i)) ≤ f2 (Classical.choose (hf1 j)) :=
          (hrel _ _).mp (by rw [hi, hj]; exact le_of_lt hij)
        have hne : f2 (Classical.choose (hf1 i)) ≠ f2 (Classical.choose (hf1 j)) := by
          intro heq
          have := (hrel _ _).mpr (le_of_eq heq.symm)
          rw [hi, hj] at this
          exact not_le_of_gt hij this
        exact lt_of_le_of_ne hle hne
      have hψ_mono : StrictMono ψ := by
        intro i j hij
        have hi := Classical.choose_spec (hf2 i)
        have hj := Classical.choose_spec (hf2 j)
        have hle : f1 (Classical.choose (hf2 i)) ≤ f1 (Classical.choose (hf2 j)) :=
          (hrel _ _).mpr (by rw [hi, hj]; exact le_of_lt hij)
        have hne : f1 (Classical.choose (hf2 i)) ≠ f1 (Classical.choose (hf2 j)) := by
          intro heq
          have := (hrel _ _).mp (le_of_eq heq.symm)
          rw [hi, hj] at this
          exact not_le_of_gt hij this
        exact lt_of_le_of_ne hle hne
      have hψφ : ∀ i, ψ (φ i) = i := by
        intro i
        have hi := Classical.choose_spec (hf1 i)
        rw [show φ i = f2 (Classical.choose (hf1 i)) from rfl, hψf, hi]
      have hφψ : ∀ j, φ (ψ j) = j := by
        intro j
        have hj := Classical.choose_spec (hf2 j)
        rw [show ψ j = f1 (Classical.choose (hf2 j)) from rfl, hφf, hj]
      have hr : r1 = r2 := by
        apply Fin.ext
        have e : Fin r1.val ≃ Fin r2.val := ⟨φ, ψ, hψφ, hφψ⟩
        simpa using Fintype.card_congr e
      subst hr
      have hφ_id : ∀ i : Fin r1.val, φ i = i := by
        have hle : ∀ i : Fin r1.val, i.val ≤ (φ i).val := by
          intro ⟨i, hi⟩
          induction i with
          | zero => exact Nat.zero_le _
          | succ i ih =>
            have hlt : (φ ⟨i, by omega⟩).val < (φ ⟨i + 1, hi⟩).val :=
              hφ_mono (show (⟨i, by omega⟩ : Fin r1.val) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
            have hih := ih (by omega)
            dsimp only at hih ⊢
            omega
        have hle' : ∀ i : Fin r1.val, i.val ≤ (ψ i).val := by
          intro ⟨i, hi⟩
          induction i with
          | zero => exact Nat.zero_le _
          | succ i ih =>
            have hlt : (ψ ⟨i, by omega⟩).val < (ψ ⟨i + 1, hi⟩).val :=
              hψ_mono (show (⟨i, by omega⟩ : Fin r1.val) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
            have hih := ih (by omega)
            dsimp only at hih ⊢
            omega
        intro i
        apply Fin.ext
        have h1 := hle i
        have h2 := hle' (φ i)
        rw [hψφ] at h2
        omega
      congr 1
      apply Subtype.ext
      funext x
      dsimp only
      rw [← hφf x, hφ_id]
    have hsurj : Function.Surjective toR := by
      rintro ⟨R, hrefl, htrans, htot⟩
      let deg : β → ℕ := fun x => (Finset.univ.filter (fun y => R y x = true)).card
      have hdeg : ∀ x y : β, R x y = true ↔ deg x ≤ deg y := by
        intro x y
        constructor
        · intro hxy
          apply Finset.card_le_card
          intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ z, htrans z x y hz.2 hxy⟩
        · intro hle
          by_contra hne
          have hfalse : R x y = false := Bool.eq_false_iff.mpr hne
          have hyx : R y x = true := (htot x y).resolve_left hne
          have hss : Finset.univ.filter (fun z => R z y = true) ⊂
              Finset.univ.filter (fun z => R z x = true) := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨x, ?_, ?_⟩
              · simp [hrefl]
              · simp [hfalse]
            · intro z hz
              rw [Finset.mem_filter] at hz ⊢
              exact ⟨Finset.mem_univ z, htrans z y x hz.2 hyx⟩
          exact not_lt_of_ge hle (Finset.card_lt_card hss)
      let S : Finset ℕ := Finset.univ.image deg
      have hScard : S.card < n + 1 := by
        have hle := Finset.card_image_le (s := (Finset.univ : Finset β)) (f := deg)
        rw [Finset.card_univ, hcard] at hle
        exact Nat.lt_succ_of_le hle
      let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
      let f : β → Fin S.card :=
        fun x => eS.symm ⟨deg x, Finset.mem_image_of_mem deg (Finset.mem_univ x)⟩
      have hf_surj : Function.Surjective f := by
        intro i
        have hi : (eS i).val ∈ S := (eS i).property
        rcases Finset.mem_image.mp hi with ⟨x, _, hx⟩
        refine ⟨x, ?_⟩
        apply eS.injective
        apply Subtype.ext
        simp [f, hx]
      refine ⟨⟨⟨S.card, hScard⟩, ⟨f, hf_surj⟩⟩, ?_⟩
      apply Subtype.ext
      funext x y
      simp only [toR]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      rw [hdeg x y]
      have hle_iff : f x ≤ f y ↔ eS (f x) ≤ eS (f y) := eS.le_iff_le.symm
      rw [hle_iff]
      simp [f]
    exact (Equiv.ofBijective toR ⟨hinj, hsurj⟩).symm
  rw [Fintype.card_congr hequiv, Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun r => Fintype.card {f : β → Fin r // Function.Surjective f})]
  apply Finset.sum_congr rfl
  intro r _
  unfold surj
  let eβ : β ≃ Fin n := Fintype.equivFinOfCardEq hcard
  exact Fintype.card_congr
    { toFun := fun ⟨f, hf⟩ => ⟨f ∘ eβ.symm, hf.comp eβ.symm.surjective⟩
      invFun := fun ⟨g, hg⟩ => ⟨g ∘ eβ, hg.comp eβ.surjective⟩
      left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext x; simp
      right_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp }

-- Helper: every total preorder on β admits a unique (r, f) representation
private lemma totalPreorder_exists_surj {β : Type*} [Fintype β] [DecidableEq β]
    {R : β → β → Bool} (hR : IsTotalPreorder R) :
    ∃ (r : ℕ) (_hr : r ≤ Fintype.card β) (f : β → Fin r),
      Function.Surjective f ∧ ∀ x y, R x y = decide (f x ≤ f y) := by
  rcases hR with ⟨hrefl, htrans, htot⟩
  let deg : β → ℕ := fun x => (Finset.univ.filter (fun y => R y x = true)).card
  have hdeg : ∀ x y : β, R x y = true ↔ deg x ≤ deg y := by
    intro x y
    constructor
    · intro hxy
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_univ z, htrans z x y hz.2 hxy⟩
    · intro hle
      by_contra hne
      have hfalse : R x y = false := Bool.eq_false_iff.mpr hne
      have hyx : R y x = true := (htot x y).resolve_left hne
      have hss : Finset.univ.filter (fun z => R z y = true) ⊂
          Finset.univ.filter (fun z => R z x = true) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨x, ?_, ?_⟩
          · simp [hrefl]
          · simp [hfalse]
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          exact ⟨Finset.mem_univ z, htrans z y x hz.2 hyx⟩
      exact not_lt_of_ge hle (Finset.card_lt_card hss)
  let S : Finset ℕ := Finset.univ.image deg
  have hScard : S.card ≤ Fintype.card β := by
    simpa [Finset.card_univ] using Finset.card_image_le (s := (Finset.univ : Finset β)) (f := deg)
  let eS : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let f : β → Fin S.card :=
    fun x => eS.symm ⟨deg x, Finset.mem_image_of_mem deg (Finset.mem_univ x)⟩
  have hf_surj : Function.Surjective f := by
    intro i
    have hi : (eS i).val ∈ S := (eS i).property
    rcases Finset.mem_image.mp hi with ⟨x, _, hx⟩
    refine ⟨x, ?_⟩
    apply eS.injective
    apply Subtype.ext
    simp [f, hx]
  refine ⟨S.card, hScard, f, hf_surj, fun x y => ?_⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hdeg x y, ← eS.le_iff_le]
  simp [f]

private lemma surj_eq_of_rel_eq {β : Type*} {r1 r2 : ℕ}
    {f1 : β → Fin r1} {f2 : β → Fin r2}
    (hf1 : Function.Surjective f1) (hf2 : Function.Surjective f2)
    (hrel : ∀ x y : β, f1 x ≤ f1 y ↔ f2 x ≤ f2 y) :
    ∃ hr : r1 = r2, ∀ x : β, (f1 x).val = (f2 x).val := by
  let φ : Fin r1 → Fin r2 := fun i => f2 (Classical.choose (hf1 i))
  let ψ : Fin r2 → Fin r1 := fun j => f1 (Classical.choose (hf2 j))
  have hφf : ∀ x : β, φ (f1 x) = f2 x := by
    intro x
    have hx : f1 (Classical.choose (hf1 (f1 x))) = f1 x := Classical.choose_spec (hf1 (f1 x))
    exact le_antisymm ((hrel _ _).mp (le_of_eq hx)) ((hrel _ _).mp (le_of_eq hx.symm))
  have hψf : ∀ x : β, ψ (f2 x) = f1 x := by
    intro x
    have hx : f2 (Classical.choose (hf2 (f2 x))) = f2 x := Classical.choose_spec (hf2 (f2 x))
    exact le_antisymm ((hrel _ _).mpr (le_of_eq hx)) ((hrel _ _).mpr (le_of_eq hx.symm))
  have hφ_mono : StrictMono φ := by
    intro i j hij
    have hi := Classical.choose_spec (hf1 i)
    have hj := Classical.choose_spec (hf1 j)
    have hle : f2 (Classical.choose (hf1 i)) ≤ f2 (Classical.choose (hf1 j)) :=
      (hrel _ _).mp (by rw [hi, hj]; exact le_of_lt hij)
    have hne : f2 (Classical.choose (hf1 i)) ≠ f2 (Classical.choose (hf1 j)) := by
      intro heq
      have := (hrel _ _).mpr (le_of_eq heq.symm)
      rw [hi, hj] at this
      exact not_le_of_gt hij this
    exact lt_of_le_of_ne hle hne
  have hψ_mono : StrictMono ψ := by
    intro i j hij
    have hi := Classical.choose_spec (hf2 i)
    have hj := Classical.choose_spec (hf2 j)
    have hle : f1 (Classical.choose (hf2 i)) ≤ f1 (Classical.choose (hf2 j)) :=
      (hrel _ _).mpr (by rw [hi, hj]; exact le_of_lt hij)
    have hne : f1 (Classical.choose (hf2 i)) ≠ f1 (Classical.choose (hf2 j)) := by
      intro heq
      have := (hrel _ _).mp (le_of_eq heq.symm)
      rw [hi, hj] at this
      exact not_le_of_gt hij this
    exact lt_of_le_of_ne hle hne
  have hψφ : ∀ i, ψ (φ i) = i := by
    intro i
    have hi := Classical.choose_spec (hf1 i)
    rw [show φ i = f2 (Classical.choose (hf1 i)) from rfl, hψf, hi]
  have hφψ : ∀ j, φ (ψ j) = j := by
    intro j
    have hj := Classical.choose_spec (hf2 j)
    rw [show ψ j = f1 (Classical.choose (hf2 j)) from rfl, hφf, hj]
  have hr : r1 = r2 := by
    have e : Fin r1 ≃ Fin r2 := ⟨φ, ψ, hψφ, hφψ⟩
    simpa using Fintype.card_congr e
  refine ⟨hr, ?_⟩
  subst hr
  have hle : ∀ i : Fin r1, i.val ≤ (φ i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (φ ⟨i, by omega⟩).val < (φ ⟨i + 1, hi⟩).val :=
        hφ_mono (show (⟨i, by omega⟩ : Fin r1) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have hih := ih (by omega)
      dsimp only at hih ⊢
      omega
  have hle' : ∀ i : Fin r1, i.val ≤ (ψ i).val := by
    intro ⟨i, hi⟩
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt : (ψ ⟨i, by omega⟩).val < (ψ ⟨i + 1, hi⟩).val :=
        hψ_mono (show (⟨i, by omega⟩ : Fin r1) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have hih := ih (by omega)
      dsimp only at hih ⊢
      omega
  intro x
  have h1 := hle (f1 x)
  have h2 := hle' (φ (f1 x))
  rw [hψφ] at h2
  rw [← hφf x]
  omega

private lemma T_zero_eq (n : ℕ) (hn : 1 ≤ n) :
    (OMA.S_oeis_a218103.T n n : ℝ) = Q 0 n := by
  unfold OMA.S_oeis_a218103.T Q
  rw [Nat.card_eq_fintype_card]
  have heq : Fintype.card {R : Fin n → Fin n → Bool //
      (∀ x, R x x = true) ∧
      (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      (∀ x y z, R x y = true → R x z = true → R y z = true ∨ R z y = true) ∧
      (Finset.univ.sup (fun x => (Finset.univ.filter (fun y => R x y = true)).card)) = n} =
      Fintype.card {R : Fin n → Fin n → Bool // IsTotalPreorder R} := by
    refine Fintype.card_congr
      { toFun := fun ⟨R, hrefl, htrans, hconf, hsup⟩ =>
          ⟨R, ⟨hrefl, htrans, fun y z => by
            have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
              ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            rcases Finset.exists_mem_eq_sup Finset.univ hne
              (fun x => (Finset.univ.filter (fun y => R x y = true)).card) with ⟨x0, _, hx0⟩
            rw [hsup] at hx0
            have hall : Finset.univ.filter (fun y => R x0 y = true) = Finset.univ :=
              Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hx0.symm)
            have hy : R x0 y = true := by
              have := Finset.mem_univ y; rw [← hall, Finset.mem_filter] at this; exact this.2
            have hz : R x0 z = true := by
              have := Finset.mem_univ z; rw [← hall, Finset.mem_filter] at this; exact this.2
            exact hconf x0 y z hy hz⟩⟩
        invFun := fun ⟨R, hrefl, htrans, htot⟩ =>
          ⟨R, ⟨hrefl, htrans, fun _ y z _ _ => htot y z, by
            apply le_antisymm
            · apply Finset.sup_le
              intro x _
              exact le_trans (Finset.card_le_univ _) (by simp)
            · rcases totalPreorder_exists_surj ⟨hrefl, htrans, htot⟩ with ⟨r, hr, f, hf, hRf⟩
              have hrpos : 1 ≤ r := by
                by_contra h0
                have hr0 : r = 0 := by omega
                subst hr0
                exact Fin.elim0 (f ⟨0, hn⟩)
              rcases hf ⟨0, hrpos⟩ with ⟨x0, hx0⟩
              have hcard : (Finset.univ.filter (fun y => R x0 y = true)).card = n := by
                have hall : Finset.univ.filter (fun y => R x0 y = true) = Finset.univ := by
                  ext y
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hRf, decide_eq_true_eq, hx0]
                  exact iff_true_intro (Nat.zero_le (f y).val)
                rw [hall, Finset.card_univ, Fintype.card_fin]
              have hle := Finset.le_sup (f := fun x => (Finset.univ.filter (fun y => R x y = true)).card)
                (Finset.mem_univ x0)
              omega⟩⟩
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [heq, surj_totalPreorder_bij (Fintype.card_fin n)]
  simp

-- Lower bound on T (n + k) n
private lemma T_lower_bound (k n : ℕ) :
    (n + k).choose n * ∑ r ∈ Finset.Icc 3 n, (r - 2) ^ k * surj n r ≤
      OMA.S_oeis_a218103.T (n + k) n := by
  unfold OMA.S_oeis_a218103.T
  rw [Nat.card_eq_fintype_card]
  let Good := Σ (U : {s : Finset (Fin (n + k)) // s.card = n}),
    Σ (r : {r : ℕ // r ∈ Finset.Icc 3 n}),
      {f : U.val → Fin r.val // Function.Surjective f} ×
      ({x : Fin (n + k) // x ∉ U.val} → Fin (r.val - 2))
  let build : Good → {R : Fin (n + k) → Fin (n + k) → Bool //
      (∀ x, R x x = true) ∧
      (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
      (∀ x y z, R x y = true → R x z = true → R y z = true ∨ R z y = true) ∧
      (Finset.univ.sup (fun x => (Finset.univ.filter (fun y => R x y = true)).card)) = n} := by
    rintro ⟨⟨U, hU⟩, ⟨r, hr⟩, ⟨f, hf⟩, g⟩
    have hr3 : 3 ≤ r := (Finset.mem_Icc.mp hr).1
    let R : Fin (n + k) → Fin (n + k) → Bool := fun x y =>
      if hx : x ∈ U then
        if hy : y ∈ U then decide (f ⟨x, hx⟩ ≤ f ⟨y, hy⟩) else false
      else
        if hy : y ∈ U then decide (2 + (g ⟨x, hx⟩).val ≤ (f ⟨y, hy⟩).val) else decide (x = y)
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · intro x
      by_cases hx : x ∈ U <;> simp [R, hx]
    · intro x y z hxy hyz
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases hz : z ∈ U <;>
        simp [R, hx, hy, hz] at hxy hyz ⊢
      · exact le_trans hxy hyz
      · exact le_trans hxy hyz
      · subst hxy; exact hyz
      · subst hxy; exact hyz
    · intro x y z hxy hxz
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> by_cases hz : z ∈ U <;>
        simp [R, hx, hy, hz] at hxy hxz ⊢
      · exact le_total (f ⟨y, hy⟩) (f ⟨z, hz⟩)
      · exact le_total (f ⟨y, hy⟩) (f ⟨z, hz⟩)
      · subst hxz; exact hxy
      · subst hxy; exact hxz
      · subst hxy; subst hxz; left; rfl
    · apply le_antisymm
      · apply Finset.sup_le
        intro x _
        by_cases hx : x ∈ U
        · have hsub : Finset.univ.filter (fun y => R x y = true) ⊆ U := by
            intro y hy
            rw [Finset.mem_filter] at hy
            by_contra hyU
            simp [R, hx, hyU] at hy
          exact le_trans (Finset.card_le_card hsub) (le_of_eq hU)
        · rcases hf ⟨0, by dsimp only; omega⟩ with ⟨u0, hu0⟩
          rcases hf ⟨1, by dsimp only; omega⟩ with ⟨u1, hu1⟩
          have hu01 : u0.val ≠ u1.val := by
            intro heq
            have : u0 = u1 := Subtype.ext heq
            rw [this, hu1] at hu0
            exact absurd (congrArg Fin.val hu0) (by simp)
          have hsub : Finset.univ.filter (fun y => R x y = true) ⊆
              insert x ((U.erase u0.val).erase u1.val) := by
            intro y hy
            rw [Finset.mem_filter] at hy
            replace hy := hy.2
            by_cases hyU : y ∈ U
            · simp only [R, hx, hyU, ↓reduceDIte, decide_eq_true_eq] at hy
              apply Finset.mem_insert_of_mem
              rw [Finset.mem_erase, Finset.mem_erase]
              refine ⟨?_, ?_, hyU⟩
              · intro h1
                have : (⟨y, hyU⟩ : U) = u1 := Subtype.ext h1
                rw [this, hu1] at hy; dsimp only at hy; omega
              · intro h0
                have : (⟨y, hyU⟩ : U) = u0 := Subtype.ext h0
                rw [this, hu0] at hy; dsimp only at hy; omega
            · simp only [R, hx, hyU, ↓reduceDIte, decide_eq_true_eq] at hy
              subst hy; exact Finset.mem_insert_self _ _
          have hcard_le : (insert x ((U.erase u0.val).erase u1.val)).card ≤ n := by
            have hu1_mem : u1.val ∈ U.erase u0.val :=
              Finset.mem_erase.mpr ⟨hu01.symm, u1.property⟩
            have hc1 : ((U.erase u0.val).erase u1.val).card = n - 2 := by
              rw [Finset.card_erase_of_mem hu1_mem, Finset.card_erase_of_mem u0.property, hU]
              omega
            have hc2 := Finset.card_insert_le x ((U.erase u0.val).erase u1.val)
            rw [hc1] at hc2
            have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hr).2; omega
            omega
          exact le_trans (Finset.card_le_card hsub) hcard_le
      · rcases hf ⟨0, by dsimp only; omega⟩ with ⟨x0, hx0⟩
        have heq : Finset.univ.filter (fun y => R x0.val y = true) = U := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hy : y ∈ U
          · simp only [R, x0.property, hy, ↓reduceDIte, decide_eq_true_eq, hx0]
            exact iff_true_intro (Nat.zero_le _)
          · simp [R, x0.property, hy]
        have hle := Finset.le_sup (f := fun x => (Finset.univ.filter (fun y => R x y = true)).card)
          (Finset.mem_univ x0.val)
        rw [heq, hU] at hle
        exact hle
  have hinj : Function.Injective build := by
    rintro ⟨⟨U1, hU1⟩, ⟨r1, hr1⟩, ⟨f1, hf1⟩, g1⟩ ⟨⟨U2, hU2⟩, ⟨r2, hr2⟩, ⟨f2, hf2⟩, g2⟩ h
    have hR : ∀ x y, (build ⟨⟨U1, hU1⟩, ⟨r1, hr1⟩, ⟨f1, hf1⟩, g1⟩).val x y =
        (build ⟨⟨U2, hU2⟩, ⟨r2, hr2⟩, ⟨f2, hf2⟩, g2⟩).val x y :=
      fun x y => congrFun (congrFun (congrArg Subtype.val h) x) y
    have hr1_3 : 3 ≤ r1 := (Finset.mem_Icc.mp hr1).1
    have hr2_3 : 3 ≤ r2 := (Finset.mem_Icc.mp hr2).1
    have hUeq : U1 = U2 := by
      rcases hf1 ⟨0, by dsimp only; omega⟩ with ⟨x0, hx0⟩
      -- x0 must be in U2, because every b ∉ U2 has out-degree ≤ n - 1
      have hx0_in_U2 : x0.val ∈ U2 := by
        by_contra hx0_not
        rcases hf2 ⟨0, by dsimp only; omega⟩ with ⟨u0, hu0⟩
        rcases hf2 ⟨1, by dsimp only; omega⟩ with ⟨u1, hu1⟩
        have hu01 : u0.val ≠ u1.val := by
          intro heq; have := Subtype.ext heq; rw [this, hu1] at hu0
          exact absurd (congrArg Fin.val hu0) (by simp)
        have hsub : U1 ⊆ insert x0.val ((U2.erase u0.val).erase u1.val) := by
          intro y hy
          have h1 : (build ⟨⟨U1, hU1⟩, ⟨r1, hr1⟩, ⟨f1, hf1⟩, g1⟩).val x0.val y = true := by
            simp only [build, x0.property, hy, ↓reduceDIte, decide_eq_true_eq, hx0]
            exact Nat.zero_le _
          rw [hR] at h1
          by_cases hy2 : y ∈ U2
          · simp only [build, hx0_not, hy2, ↓reduceDIte, decide_eq_true_eq] at h1
            apply Finset.mem_insert_of_mem
            rw [Finset.mem_erase, Finset.mem_erase]
            refine ⟨?_, ?_, hy2⟩
            · intro heq; have : (⟨y, hy2⟩ : U2) = u1 := Subtype.ext heq
              rw [this, hu1] at h1; dsimp only at h1; omega
            · intro heq; have : (⟨y, hy2⟩ : U2) = u0 := Subtype.ext heq
              rw [this, hu0] at h1; dsimp only at h1; omega
          · simp only [build, hx0_not, hy2, ↓reduceDIte, decide_eq_true_eq] at h1
            subst h1; exact Finset.mem_insert_self _ _
        have hcard := Finset.card_le_card hsub
        have hu1_mem : u1.val ∈ U2.erase u0.val := Finset.mem_erase.mpr ⟨hu01.symm, u1.property⟩
        have hc1 : ((U2.erase u0.val).erase u1.val).card = n - 2 := by
          rw [Finset.card_erase_of_mem hu1_mem, Finset.card_erase_of_mem u0.property, hU2]
          omega
        have hc2 := Finset.card_insert_le x0.val ((U2.erase u0.val).erase u1.val)
        rw [hU1] at hcard
        rw [hc1] at hc2
        have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hr1).2; omega
        omega
      have hsub : U1 ⊆ U2 := by
        intro y hy
        have h1 : (build ⟨⟨U1, hU1⟩, ⟨r1, hr1⟩, ⟨f1, hf1⟩, g1⟩).val x0.val y = true := by
          simp only [build, x0.property, hy, ↓reduceDIte, decide_eq_true_eq, hx0]
          exact Nat.zero_le _
        rw [hR] at h1
        by_contra hy2
        simp [build, hx0_in_U2, hy2] at h1
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hU1, hU2])
    subst hUeq
    have hrel : ∀ x y : U1, f1 x ≤ f1 y ↔ f2 x ≤ f2 y := by
      intro x y
      have hxy := hR x.val y.val
      simpa [build, x.property, y.property] using hxy
    rcases surj_eq_of_rel_eq hf1 hf2 hrel with ⟨hr_eq, hf_eq⟩
    subst hr_eq
    have hf_fun : f1 = f2 := by
      funext x; exact Fin.ext (hf_eq x)
    subst hf_fun
    have hg_fun : g1 = g2 := by
      funext b
      apply Fin.ext
      have hiff : ∀ i : Fin r1, 2 + (g1 b).val ≤ i.val ↔ 2 + (g2 b).val ≤ i.val := by
        intro i
        rcases hf1 i with ⟨u, hu⟩
        have hbu := hR b.val u.val
        simp only [build, b.property, u.property, ↓reduceDIte, hu] at hbu
        simpa using hbu
      have hg1lt := (g1 b).isLt
      have hg2lt := (g2 b).isLt
      dsimp only at hg1lt hg2lt
      have h1 := (hiff ⟨2 + (g1 b).val, by dsimp only; omega⟩).mp le_rfl
      have h2 := (hiff ⟨2 + (g2 b).val, by dsimp only; omega⟩).mpr le_rfl
      dsimp only at h1 h2
      omega
    subst hg_fun
    rfl
  have hcard_good : Fintype.card Good =
      (n + k).choose n * ∑ r ∈ Finset.Icc 3 n, (r - 2) ^ k * surj n r := by
    simp only [Good, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hinner : ∀ U : {s : Finset (Fin (n + k)) // s.card = n},
        (∑ r : {r : ℕ // r ∈ Finset.Icc 3 n},
          Fintype.card {f : U.val → Fin r.val // Function.Surjective f} *
          (r.val - 2) ^ Fintype.card {x : Fin (n + k) // x ∉ U.val}) =
        ∑ r ∈ Finset.Icc 3 n, (r - 2) ^ k * surj n r := by
      intro ⟨U, hU⟩
      rw [Finset.sum_coe_sort (Finset.Icc 3 n) (fun r =>
        Fintype.card {f : U → Fin r // Function.Surjective f} *
        (r - 2) ^ Fintype.card {x : Fin (n + k) // x ∉ U})]
      apply Finset.sum_congr rfl
      intro r _
      have hcomp : Fintype.card {x : Fin (n + k) // x ∉ U} = k := by
        have h1 : Fintype.card {x : Fin (n + k) // x ∉ U} = (Uᶜ : Finset (Fin (n + k))).card := by
          rw [Fintype.card_subtype]
          congr 1; ext x; simp
        rw [h1, Finset.card_compl, Fintype.card_fin, hU]; omega
      have hsurj : Fintype.card {f : U → Fin r // Function.Surjective f} = surj n r := by
        unfold surj
        let eU : U ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU])
        exact Fintype.card_congr
          { toFun := fun ⟨f, hf⟩ => ⟨f ∘ eU.symm, hf.comp eU.symm.surjective⟩
            invFun := fun ⟨g, hg⟩ => ⟨g ∘ eU, hg.comp eU.surjective⟩
            left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext x; simp
            right_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp }
      rw [hcomp, hsurj, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun s : Finset (Fin (n + k)) => s.card = n) =
        (Finset.univ : Finset (Fin (n + k))).powersetCard n := by
      ext s; simp
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_good]
  exact Fintype.card_le_of_injective build hinj

-- Upper bound on T (n + k) n for k ≥ 1, n ≥ 1
private lemma T_upper_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    OMA.S_oeis_a218103.T (n + k) n ≤
      (n + k).choose n * (∑ r ∈ Finset.range (n + 1), r ^ k * surj n r +
        2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) := by
  unfold OMA.S_oeis_a218103.T
  rw [Nat.card_eq_fintype_card]
  let Valid := {R : Fin (n + k) → Fin (n + k) → Bool //
    (∀ x, R x x = true) ∧
    (∀ x y z, R x y = true → R y z = true → R x z = true) ∧
    (∀ x y z, R x y = true → R x z = true → R y z = true ∨ R z y = true) ∧
    (Finset.univ.sup (fun x => (Finset.univ.filter (fun y => R x y = true)).card)) = n}
  let Case1 := Σ (U : {s : Finset (Fin (n + k)) // s.card = n}),
    Σ (r : Fin (n + 1)),
      {f : U.val → Fin r.val // Function.Surjective f} ×
      ({x : Fin (n + k) // x ∉ U.val} → Fin r.val)
  let Case2 := Σ (U : {s : Finset (Fin (n + k)) // s.card = n}),
    Σ (r : Fin (n + 1)),
      {f : U.val → Fin r.val // Function.Surjective f} ×
      Σ (RB : {RB : {x : Fin (n + k) // x ∉ U.val} → {x : Fin (n + k) // x ∉ U.val} → Bool //
          ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true}),
        {t : {x : Fin (n + k) // x ∉ U.val} → Fin r.val //
          ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2}
  -- Construct an injection Valid → Case1 ⊕ Case2 via a left inverse `decode`
  let decode : Case1 ⊕ Case2 → (Fin (n + k) → Fin (n + k) → Bool) := fun c x y =>
    match c with
    | Sum.inl ⟨U, _, f, t⟩ =>
        if hx : x ∈ U.val then
          if hy : y ∈ U.val then decide (f.val ⟨x, hx⟩ ≤ f.val ⟨y, hy⟩) else false
        else
          if hy : y ∈ U.val then decide ((t ⟨x, hx⟩).val + 1 ≤ (f.val ⟨y, hy⟩).val)
          else decide (x = y)
    | Sum.inr ⟨U, _, f, RB, t⟩ =>
        if hx : x ∈ U.val then
          if hy : y ∈ U.val then decide (f.val ⟨x, hx⟩ ≤ f.val ⟨y, hy⟩) else false
        else
          if hy : y ∈ U.val then decide ((t.val ⟨x, hx⟩).val + 1 ≤ (f.val ⟨y, hy⟩).val)
          else RB.val ⟨x, hx⟩ ⟨y, hy⟩
  have hsurj : ∀ R : Valid, ∃ c : Case1 ⊕ Case2, decode c = R.val := by
    rintro ⟨R, hrefl, htrans, hconf, hsup⟩
    have hne : (Finset.univ : Finset (Fin (n + k))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_mem_eq_sup Finset.univ hne
      (fun x => (Finset.univ.filter (fun y => R x y = true)).card) with ⟨x0, _, hx0⟩
    rw [hsup] at hx0
    let U : Finset (Fin (n + k)) := Finset.univ.filter (fun y => R x0 y = true)
    have hU : U.card = n := hx0.symm
    have hRU : IsTotalPreorder (fun u v : U => R u.val v.val) :=
      ⟨fun u => hrefl u.val,
       fun u v w huv hvw => htrans u.val v.val w.val huv hvw,
       fun u v =>
         hconf x0 u.val v.val (Finset.mem_filter.mp u.property).2
           (Finset.mem_filter.mp v.property).2⟩
    rcases totalPreorder_exists_surj hRU with ⟨r, hr, f, hf, hRf⟩
    rw [Fintype.card_coe, hU] at hr
    have hrpos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      rcases hUne with ⟨u, hu⟩
      exact Fin.elim0 (f ⟨u, hu⟩)
    have hUB : ∀ (u : U) (b : {x : Fin (n + k) // x ∉ U}), R u.val b.val = false := by
      intro u b
      by_contra hne
      have htrue : R u.val b.val = true := Bool.eq_true_of_not_eq_false hne
      have hx0u : R x0 u.val = true := (Finset.mem_filter.mp u.property).2
      have hx0b : R x0 b.val = true := htrans x0 u.val b.val hx0u htrue
      exact b.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0b⟩)
    let Sb : {x : Fin (n + k) // x ∉ U} → Finset U :=
      fun b => Finset.univ.filter (fun u : U => R b.val u.val = true)
    have hno0 : ∀ (b : {x : Fin (n + k) // x ∉ U}) (u : U),
        R b.val u.val = true → 1 ≤ (f u).val := by
      intro b u hbu
      by_contra hlt
      have hf0 : (f u).val = 0 := by omega
      have hallU : ∀ v ∈ U, R b.val v = true := by
        intro v hv
        have huv : R u.val v = true := by
          have := hRf u ⟨v, hv⟩
          rw [this, decide_eq_true_eq]
          show (f u).val ≤ (f ⟨v, hv⟩).val
          omega
        exact htrans b.val u.val v hbu huv
      have hsub : insert b.val U ⊆ Finset.univ.filter (fun y => R b.val y = true) := by
        intro y hy
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ y, ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyU
        · exact hrefl b.val
        · exact hallU y hyU
      have hcard1 : (insert b.val U).card = n + 1 := by
        rw [Finset.card_insert_of_notMem b.property, hU]
      have hcard2 := Finset.card_le_card hsub
      have hle_sup := Finset.le_sup (f := fun x => (Finset.univ.filter (fun y => R x y = true)).card)
        (Finset.mem_univ b.val)
      rw [hsup] at hle_sup
      omega
    let tnat : {x : Fin (n + k) // x ∉ U} → ℕ := fun b =>
      if h : (Sb b).Nonempty then
        ((Sb b).image (fun u => (f u).val)).min' (h.image _)
      else r
    have htnat_bounds : ∀ b, 1 ≤ tnat b ∧ tnat b ≤ r := by
      intro b
      dsimp only [tnat]
      split_ifs with h
      · have hmem := Finset.min'_mem ((Sb b).image (fun u => (f u).val)) (h.image _)
        rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
        rw [← heq]
        exact ⟨hno0 b u (Finset.mem_filter.mp hu).2, le_of_lt (f u).isLt⟩
      · exact ⟨hrpos, le_rfl⟩
    let t : {x : Fin (n + k) // x ∉ U} → Fin r := fun b =>
      ⟨tnat b - 1, by have := htnat_bounds b; omega⟩
    have hBU : ∀ (b : {x : Fin (n + k) // x ∉ U}) (u : U),
        R b.val u.val = decide ((t b).val + 1 ≤ (f u).val) := by
      intro b u
      have htb : (t b).val + 1 = tnat b := by
        have := (htnat_bounds b).1; simp only [t]; omega
      rw [htb, Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · intro hbu
        have hne : (Sb b).Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hbu⟩⟩
        simp only [tnat, hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hbu⟩))
      · intro hle
        dsimp only [tnat] at hle
        split_ifs at hle with hne
        · have hmem := Finset.min'_mem ((Sb b).image (fun v => (f v).val)) (hne.image _)
          rcases Finset.mem_image.mp hmem with ⟨u1, hu1, heq⟩
          rw [← heq] at hle
          have hbu1 : R b.val u1.val = true := (Finset.mem_filter.mp hu1).2
          have hu1u : R u1.val u.val = true := by
            rw [hRf u1 u, decide_eq_true_eq]
            exact hle
          exact htrans b.val u1.val u.val hbu1 hu1u
        · exact absurd hle (not_le_of_gt (f u).isLt)
    have hBB : ∀ b1 b2 : {x : Fin (n + k) // x ∉ U},
        R b1.val b2.val = true → t b1 = t b2 := by
      intro b1 b2 hb12
      have hsame : ∀ u : U, R b1.val u.val = R b2.val u.val := by
        intro u
        rw [Bool.eq_iff_iff]
        constructor
        · intro h1u
          rcases hconf b1.val b2.val u.val hb12 h1u with h2u | hu2
          · exact h2u
          · rw [hUB u b2] at hu2; exact absurd hu2 (by simp)
        · intro h2u
          exact htrans b1.val b2.val u.val hb12 h2u
      have hSb : Sb b1 = Sb b2 := by
        ext u; simp [Sb, hsame u]
      apply Fin.ext
      simp only [t, tnat, hSb]
    let RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool :=
      fun b1 b2 => R b1.val b2.val
    by_cases hcase : ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true
    · refine ⟨Sum.inr ⟨⟨U, hU⟩, ⟨r, by omega⟩, ⟨f, hf⟩, ⟨RB, hcase⟩, ⟨t, hBB⟩⟩, ?_⟩
      funext x y
      dsimp only [decode]
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [hx, hy, ↓reduceDIte]
      · exact (hRf ⟨x, hx⟩ ⟨y, hy⟩).symm
      · exact (hUB ⟨x, hx⟩ ⟨y, hy⟩).symm
      · exact (hBU ⟨x, hx⟩ ⟨y, hy⟩).symm
      · rfl
    · refine ⟨Sum.inl ⟨⟨U, hU⟩, ⟨r, by omega⟩, ⟨f, hf⟩, t⟩, ?_⟩
      funext x y
      dsimp only [decode]
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [hx, hy, ↓reduceDIte]
      · exact (hRf ⟨x, hx⟩ ⟨y, hy⟩).symm
      · exact (hUB ⟨x, hx⟩ ⟨y, hy⟩).symm
      · exact (hBU ⟨x, hx⟩ ⟨y, hy⟩).symm
      · push Not at hcase
        by_cases hxy : x = y
        · subst hxy; simp [hrefl]
        · simp only [hxy, decide_false]
          have hne : (⟨x, hx⟩ : {z // z ∉ U}) ≠ ⟨y, hy⟩ :=
            fun heq => hxy (congrArg Subtype.val heq)
          exact (Bool.eq_false_iff.mpr (hcase ⟨x, hx⟩ ⟨y, hy⟩ hne)).symm
  let φ : Valid → Case1 ⊕ Case2 := fun R => Classical.choose (hsurj R)
  have hφ : Function.Injective φ := by
    intro R1 R2 heq
    apply Subtype.ext
    rw [← Classical.choose_spec (hsurj R1), ← Classical.choose_spec (hsurj R2)]
    exact congrArg decode heq
  classical
  have : ∀ (U : Finset (Fin (n + k))),
      Fintype {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
        ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true} := fun _ => Fintype.ofFinite _
  have : ∀ (U : Finset (Fin (n + k))) (r : ℕ)
      (RB : {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
        ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true}),
      Fintype {t : {x : Fin (n + k) // x ∉ U} → Fin r //
        ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2} := fun _ _ _ => Fintype.ofFinite _
  have hle := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_sum] at hle
  -- Compute Fintype.card Case1
  have hcard1 : Fintype.card Case1 =
      (n + k).choose n * ∑ r ∈ Finset.range (n + 1), r ^ k * surj n r := by
    simp only [Case1, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    have hinner : ∀ U : {s : Finset (Fin (n + k)) // s.card = n},
        (∑ r : Fin (n + 1),
          Fintype.card {f : U.val → Fin r.val // Function.Surjective f} *
          r.val ^ Fintype.card {x : Fin (n + k) // x ∉ U.val}) =
        ∑ r ∈ Finset.range (n + 1), r ^ k * surj n r := by
      intro ⟨U, hU⟩
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        Fintype.card {f : U → Fin r // Function.Surjective f} *
        r ^ Fintype.card {x : Fin (n + k) // x ∉ U})]
      apply Finset.sum_congr rfl
      intro r _
      have hcomp : Fintype.card {x : Fin (n + k) // x ∉ U} = k := by
        have h1 : Fintype.card {x : Fin (n + k) // x ∉ U} = (Uᶜ : Finset (Fin (n + k))).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, Finset.card_compl, Fintype.card_fin, hU]; omega
      have hsurj : Fintype.card {f : U → Fin r // Function.Surjective f} = surj n r := by
        unfold surj
        let eU : U ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU])
        exact Fintype.card_congr
          { toFun := fun ⟨f, hf⟩ => ⟨f ∘ eU.symm, hf.comp eU.symm.surjective⟩
            invFun := fun ⟨g, hg⟩ => ⟨g ∘ eU, hg.comp eU.surjective⟩
            left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext x; simp
            right_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp }
      rw [hcomp, hsurj, mul_comm]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    congr 1
    rw [Fintype.card_subtype]
    have : Finset.univ.filter (fun s : Finset (Fin (n + k)) => s.card = n) =
        (Finset.univ : Finset (Fin (n + k))).powersetCard n := by ext s; simp
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Bound Fintype.card Case2
  have hcard2 : Fintype.card Case2 ≤
      (n + k).choose n * (2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) := by
    simp only [Case2, Fintype.card_sigma, Fintype.card_prod]
    have hinner : ∀ U : {s : Finset (Fin (n + k)) // s.card = n},
        (∑ r : Fin (n + 1),
          Fintype.card {f : U.val → Fin r.val // Function.Surjective f} *
          ∑ RB : {RB : {x : Fin (n + k) // x ∉ U.val} → {x : Fin (n + k) // x ∉ U.val} → Bool //
            ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true},
            Fintype.card {t : {x : Fin (n + k) // x ∉ U.val} → Fin r.val //
              ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2}) ≤
        2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r := by
      intro ⟨U, hU⟩
      have hcomp : Fintype.card {x : Fin (n + k) // x ∉ U} = k := by
        have h1 : Fintype.card {x : Fin (n + k) // x ∉ U} = (Uᶜ : Finset (Fin (n + k))).card := by
          rw [Fintype.card_subtype]; congr 1; ext x; simp
        rw [h1, Finset.card_compl, Fintype.card_fin, hU]; omega
      dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun r =>
        Fintype.card {f : U → Fin r // Function.Surjective f} *
        ∑ RB : {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
          ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true},
          Fintype.card {t : {x : Fin (n + k) // x ∉ U} → Fin r //
            ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2}), Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have hsurj : Fintype.card {f : U → Fin r // Function.Surjective f} = surj n r := by
        unfold surj
        let eU : U ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hU])
        exact Fintype.card_congr
          { toFun := fun ⟨f, hf⟩ => ⟨f ∘ eU.symm, hf.comp eU.symm.surjective⟩
            invFun := fun ⟨g, hg⟩ => ⟨g ∘ eU, hg.comp eU.surjective⟩
            left_inv := fun ⟨f, _⟩ => by apply Subtype.ext; funext x; simp
            right_inv := fun ⟨g, _⟩ => by apply Subtype.ext; funext x; simp }
      rw [hsurj]
      have ht_le : ∀ RB : {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
          ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true},
          Fintype.card {t : {x : Fin (n + k) // x ∉ U} → Fin r //
            ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2} ≤ r ^ (k - 1) := by
        rintro ⟨RB, b1, b2, hne, h12⟩
        let rest : {t : {x : Fin (n + k) // x ∉ U} → Fin r //
            ∀ a b, RB a b = true → t a = t b} →
            ({b : {x : Fin (n + k) // x ∉ U} // b ≠ b1} → Fin r) :=
          fun t b => t.val b.val
        have hrest_inj : Function.Injective rest := by
          intro t1 t2 ht
          apply Subtype.ext
          funext b
          by_cases hb : b = b1
          · rw [hb]
            rw [t1.property b1 b2 h12, t2.property b1 b2 h12]
            exact congrFun ht ⟨b2, hne.symm⟩
          · exact congrFun ht ⟨b, hb⟩
        have hle' := Fintype.card_le_of_injective rest hrest_inj
        rw [Fintype.card_fun, Fintype.card_fin] at hle'
        have hcard_sub : Fintype.card {b : {x : Fin (n + k) // x ∉ U} // b ≠ b1} = k - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcomp]
        rw [hcard_sub] at hle'
        convert hle'
      have hRB_le : Fintype.card {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
          ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true} ≤ 2 ^ (k * k) := by
        have h1 := Fintype.card_subtype_le
          (p := fun RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool =>
            ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true)
        simp only [Fintype.card_fun, Fintype.card_bool, hcomp, ← pow_mul] at h1
        convert h1
      calc surj n r * ∑ RB : {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
              ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true},
            Fintype.card {t : {x : Fin (n + k) // x ∉ U} → Fin r //
              ∀ b1 b2, RB.val b1 b2 = true → t b1 = t b2}
          ≤ surj n r * ∑ _RB : {RB : {x : Fin (n + k) // x ∉ U} → {x : Fin (n + k) // x ∉ U} → Bool //
              ∃ b1 b2, b1 ≠ b2 ∧ RB b1 b2 = true}, r ^ (k - 1) :=
            Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun RB _ => ht_le RB))
        _ = surj n r * (Fintype.card _ * r ^ (k - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ surj n r * (2 ^ (k * k) * r ^ (k - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hRB_le)
        _ = 2 ^ (k * k) * (r ^ (k - 1) * surj n r) := by ring
    calc ∑ U : {s : Finset (Fin (n + k)) // s.card = n}, _
        ≤ ∑ _U : {s : Finset (Fin (n + k)) // s.card = n},
            (2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) :=
          Finset.sum_le_sum (fun U _ => hinner U)
      _ = (n + k).choose n * (2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          congr 1
          rw [Fintype.card_subtype]
          have : Finset.univ.filter (fun s : Finset (Fin (n + k)) => s.card = n) =
              (Finset.univ : Finset (Fin (n + k))).powersetCard n := by ext s; simp
          rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc Fintype.card Valid ≤ Fintype.card Case1 + Fintype.card Case2 := hle
    _ ≤ (n + k).choose n * ∑ r ∈ Finset.range (n + 1), r ^ k * surj n r +
        (n + k).choose n * (2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) :=
      Nat.add_le_add (le_of_eq hcard1) hcard2
    _ = (n + k).choose n * (∑ r ∈ Finset.range (n + 1), r ^ k * surj n r +
        2 ^ (k * k) * ∑ r ∈ Finset.range (n + 1), r ^ (k - 1) * surj n r) := by ring

/-! ### Part 5: Combining Combinatorial Sandwich with `Q` Asymptotics -/

private lemma choose_add_isEquivalent (k : ℕ) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((n + k).choose n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ k / (k.factorial : ℝ)) := by
  have hprod : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ∏ i ∈ Finset.range k, ((n : ℝ) + (i : ℝ) + 1))
      (fun n : ℕ => (n : ℝ) ^ k) := by
    induction k with
    | zero => simp [Asymptotics.IsEquivalent.refl]
    | succ k ih =>
      have hfac : Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => (n : ℝ) + (k : ℝ) + 1)
          (fun n : ℕ => (n : ℝ)) := by
        rw [Asymptotics.isEquivalent_iff_tendsto_one]
        · have h0 : Tendsto (fun n : ℕ => 1 + ((k : ℝ) + 1) / (n : ℝ)) atTop (nhds (1 + 0)) :=
            tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at h0
          refine h0.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [Pi.div_apply]
          field_simp [hn0]; ring
        · filter_upwards [eventually_ge_atTop 1] with n hn
          exact Nat.cast_ne_zero.mpr (by omega)
      refine (ih.mul hfac).congr_left (Eventually.of_forall (fun n => ?_)) |>.congr_right
        (Eventually.of_forall (fun n => ?_))
      · simp only [Pi.mul_apply, Finset.prod_range_succ]
      · simp only [Pi.mul_apply, pow_succ]
  have h1 : ∀ n : ℕ, ((n + k).choose n : ℝ) * (k.factorial : ℝ) =
      ∏ i ∈ Finset.range k, ((n : ℝ) + (i : ℝ) + 1) := by
    intro n
    have h := factorial_mul_choose_eq_prod n k
    rw [← Nat.choose_symm_add] at h
    have hr : (k.factorial : ℝ) * ((n + k).choose n : ℝ) =
        ∏ i ∈ Finset.range k, ((n + i + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [mul_comm] at hr
    simpa [Nat.cast_add, Nat.cast_one] using hr
  have hdiv := hprod.div (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => (k.factorial : ℝ)))
  refine hdiv.congr_left (Eventually.of_forall (fun n => ?_))
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [Pi.div_apply]
  rw [← h1 n, mul_div_cancel_right₀ _ hkf]

private lemma factorial_mul_choose_le_shifted (r k : ℕ) (hk : 1 ≤ k) :
    k.factorial * (r + k).choose k ≤
      (if 3 ≤ r then (r - 2) ^ k else 0) + (k + 3) ^ k * ((k - 1).factorial * (r + (k - 1)).choose (k - 1)) := by
  by_cases hr3 : 3 ≤ r
  · simp only [hr3, ↓reduceIte]
    have h1 : k.factorial * (r + k).choose k ≤ (r + k) ^ k := by
      rw [factorial_mul_choose_eq_prod]
      calc ∏ i ∈ Finset.range k, (r + i + 1)
          ≤ ∏ _i ∈ Finset.range k, (r + k) :=
            Finset.prod_le_prod' (fun i hi => by rw [Finset.mem_range] at hi; omega)
        _ = (r + k) ^ k := by rw [Finset.prod_const, Finset.card_range]
    have hrk : r + k = (r - 2) + (k + 2) := by omega
    have h1' : (r + k) ^ k =
        (∑ j ∈ Finset.range k, (r - 2) ^ j * (k + 2) ^ (k - j) * k.choose j) + (r - 2) ^ k := by
      rw [hrk, add_pow, Finset.sum_range_succ]
      simp only [Nat.cast_id, Nat.sub_self, pow_zero, Nat.choose_self, mul_one]
    have hsum_le : ∑ j ∈ Finset.range k, (r - 2) ^ j * (k + 2) ^ (k - j) * k.choose j ≤
        (k + 3) ^ k * r ^ (k - 1) := by
      calc ∑ j ∈ Finset.range k, (r - 2) ^ j * (k + 2) ^ (k - j) * k.choose j
          ≤ ∑ j ∈ Finset.range k, r ^ (k - 1) * ((k + 2) ^ (k - j) * k.choose j) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            have hpow : (r - 2) ^ j ≤ r ^ (k - 1) :=
              le_trans (Nat.pow_le_pow_left (Nat.sub_le r 2) j)
                (Nat.pow_le_pow_right (by omega) (by omega))
            calc (r - 2) ^ j * (k + 2) ^ (k - j) * k.choose j
                = (r - 2) ^ j * ((k + 2) ^ (k - j) * k.choose j) := by ring
              _ ≤ r ^ (k - 1) * ((k + 2) ^ (k - j) * k.choose j) := Nat.mul_le_mul_right _ hpow
        _ = r ^ (k - 1) * ∑ j ∈ Finset.range k, 1 ^ j * (k + 2) ^ (k - j) * k.choose j := by
            rw [← Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro j _; ring
        _ ≤ r ^ (k - 1) * ∑ j ∈ Finset.range (k + 1), 1 ^ j * (k + 2) ^ (k - j) * k.choose j := by
            apply Nat.mul_le_mul_left; rw [Finset.sum_range_succ]; omega
        _ = (k + 3) ^ k * r ^ (k - 1) := by
            have hap := add_pow 1 (k + 2) k
            simp only [Nat.cast_id] at hap
            rw [← hap, show 1 + (k + 2) = k + 3 by omega, mul_comm]
    have hpow_le := pow_le_factorial_mul_choose r (k - 1)
    have hmul_le := Nat.mul_le_mul_left ((k + 3) ^ k) hpow_le
    linarith
  · simp only [hr3, ↓reduceIte, zero_add]
    have hk1 : k = (k - 1) + 1 := by omega
    have hprod : k.factorial * (r + k).choose k =
        (r + k) * ((k - 1).factorial * (r + (k - 1)).choose (k - 1)) := by
      conv_lhs => rw [factorial_mul_choose_eq_prod, hk1, Finset.prod_range_succ]
      rw [← factorial_mul_choose_eq_prod]
      have : r + (k - 1) + 1 = r + k := by omega
      rw [this, mul_comm]
    rw [hprod]
    apply Nat.mul_le_mul_right
    have hle1 : r + k ≤ k + 3 := by omega
    have hle2 : k + 3 ≤ (k + 3) ^ k := Nat.le_self_pow (by omega) (k + 3)
    omega

private lemma main_proof : ∀ k : ℕ,
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (OMA.S_oeis_a218103.T (n + k) n : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ (2 * k) /
        (2 ^ (k + 1) * (k.factorial : ℝ) * Real.log 2 ^ (n + k + 1))) := by
  intro k
  cases k with
  | zero =>
    have hQ0 := factorial_mul_Q_isEquivalent 0
    refine (hQ0.congr_left ?_).congr_right (Eventually.of_forall (fun n => ?_))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      simp [T_zero_eq n hn]
    · simp [α]
  | succ k =>
    set k' := k + 1
    have hk' : 1 ≤ k' := Nat.succ_le_succ (Nat.zero_le k)
    have hQ := factorial_mul_Q_isEquivalent k'
    have hQprev := factorial_mul_Q_isEquivalent k
    have hQprev_o :
        (fun n : ℕ => (k.factorial : ℝ) * Q k n) =o[atTop]
        (fun n : ℕ => (k'.factorial : ℝ) * Q k' n) := by
      have hratio : Tendsto (fun n : ℕ =>
          ((n.factorial : ℝ) * (n : ℝ) ^ k / (2 ^ (k + 1) * α ^ (n + k + 1))) /
          ((n.factorial : ℝ) * (n : ℝ) ^ k' / (2 ^ (k' + 1) * α ^ (n + k' + 1))))
          atTop (nhds 0) := by
        have h0 : Tendsto (fun n : ℕ => 2 * α / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hα0 : α ≠ 0 := ne_of_gt α_pos
        rw [show k' = k + 1 from rfl, pow_succ (n : ℝ) k, pow_succ (2 : ℝ) (k + 1),
            show n + (k + 1) + 1 = (n + k + 1) + 1 by omega, pow_succ α (n + k + 1)]
        field_simp [hn0, hnf, hα0]
      have ho_g : (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ k / (2 ^ (k + 1) * α ^ (n + k + 1))) =o[atTop]
          (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ k' / (2 ^ (k' + 1) * α ^ (n + k' + 1))) :=
        Asymptotics.isLittleO_iff_tendsto' (by
          filter_upwards [eventually_ge_atTop 1] with n hn h
          exfalso
          have h1 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
          have h2 : (0 : ℝ) < (n : ℝ) ^ k' := pow_pos (Nat.cast_pos.mpr (by omega)) _
          have h3 : (0 : ℝ) < 2 ^ (k' + 1) * α ^ (n + k' + 1) := by
            have := pow_pos α_pos (n + k' + 1); positivity
          have : (0 : ℝ) < (n.factorial : ℝ) * (n : ℝ) ^ k' / (2 ^ (k' + 1) * α ^ (n + k' + 1)) := by
            positivity
          linarith) |>.mpr hratio
      exact hQprev.trans_isLittleO (ho_g.trans_isEquivalent hQ.symm)
    -- Sandwich the inner sum
    have hchoose := choose_add_isEquivalent k'
    have htarget : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => ((n + k').choose n : ℝ) * ((k'.factorial : ℝ) * Q k' n))
        (fun n : ℕ => (n.factorial : ℝ) * (n : ℝ) ^ (2 * k') /
          (2 ^ (k' + 1) * (k'.factorial : ℝ) * Real.log 2 ^ (n + k' + 1))) := by
      refine (hchoose.mul hQ).congr_right (Eventually.of_forall (fun n => ?_))
      have hkf : (k'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k')
      have hpow : (n : ℝ) ^ k' * (n : ℝ) ^ k' = (n : ℝ) ^ (2 * k') := by
        rw [← pow_add, two_mul]
      simp only [Pi.mul_apply, α]
      field_simp [hkf]
      rw [← hpow]; ring
    have hlb_equiv : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => ((n + k').choose n : ℝ) *
          ((k'.factorial : ℝ) * Q k' n - ((k' + 3) ^ k' : ℝ) * ((k.factorial : ℝ) * Q k n)))
        (fun n : ℕ => ((n + k').choose n : ℝ) * ((k'.factorial : ℝ) * Q k' n)) := by
      apply Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl
      exact Asymptotics.IsEquivalent.sub_isLittleO Asymptotics.IsEquivalent.refl
        (hQprev_o.const_mul_left _)
    have hub_equiv : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => ((n + k').choose n : ℝ) *
          ((k'.factorial : ℝ) * Q k' n + (2 ^ (k' * k') : ℝ) * ((k.factorial : ℝ) * Q k n)))
        (fun n : ℕ => ((n + k').choose n : ℝ) * ((k'.factorial : ℝ) * Q k' n)) := by
      apply Asymptotics.IsEquivalent.mul Asymptotics.IsEquivalent.refl
      exact Asymptotics.IsEquivalent.add_isLittleO Asymptotics.IsEquivalent.refl
        (hQprev_o.const_mul_left _)
    have hmain_Q : Asymptotics.IsEquivalent atTop
        (fun n : ℕ => (OMA.S_oeis_a218103.T (n + k') n : ℝ))
        (fun n : ℕ => ((n + k').choose n : ℝ) * ((k'.factorial : ℝ) * Q k' n)) := by
      refine isEquivalent_of_squeeze ?_ ?_ hlb_equiv hub_equiv ?_
      · filter_upwards [eventually_ge_atTop 1] with n _
        have hlb_nat := T_lower_bound k' n
        have hlb_real : ((n + k').choose n : ℝ) *
            ∑ r ∈ Finset.Icc 3 n, ((r - 2 : ℕ) : ℝ) ^ k' * (surj n r : ℝ) ≤
            (OMA.S_oeis_a218103.T (n + k') n : ℝ) := by
          exact_mod_cast hlb_nat
        refine le_trans ?_ hlb_real
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        -- Compare k'! Q k' n - (k'+3)^k' * k! Q k n ≤ ∑ r ∈ Icc 3 n, (r - 2)^k' * surj n r
        have hsum_ineq : (k'.factorial : ℝ) * Q k' n ≤
            (∑ r ∈ Finset.Icc 3 n, ((r - 2 : ℕ) : ℝ) ^ k' * (surj n r : ℝ)) +
            ((k' + 3) ^ k' : ℝ) * ((k.factorial : ℝ) * Q k n) := by
          unfold Q
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          have hIcc : (∑ r ∈ Finset.Icc 3 n, ((r - 2 : ℕ) : ℝ) ^ k' * (surj n r : ℝ)) =
              ∑ r ∈ Finset.range (n + 1), (if 3 ≤ r then ((r - 2 : ℕ) : ℝ) ^ k' else 0) * (surj n r : ℝ) := by
            simp_rw [ite_mul, zero_mul]
            rw [← Finset.sum_filter]
            have hfilt : (Finset.range (n + 1)).filter (fun r => 3 ≤ r) = Finset.Icc 3 n := by
              ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
            rw [hfilt]
          rw [hIcc, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro r _
          have hpt_nat := factorial_mul_choose_le_shifted r k' hk'
          have hpt : (k'.factorial : ℝ) * ((r + k').choose k' : ℝ) ≤
              (if 3 ≤ r then ((r - 2 : ℕ) : ℝ) ^ k' else 0) +
              ((k' + 3) ^ k' : ℝ) * ((k.factorial : ℝ) * ((r + k).choose k : ℝ)) := by
            have := (Nat.cast_le (α := ℝ)).mpr hpt_nat
            by_cases hr3 : 3 ≤ r <;> simpa [k', hr3] using this
          calc (k'.factorial : ℝ) * (((r + k').choose k' : ℝ) * (surj n r : ℝ))
              = ((k'.factorial : ℝ) * ((r + k').choose k' : ℝ)) * (surj n r : ℝ) := by ring
            _ ≤ ((if 3 ≤ r then ((r - 2 : ℕ) : ℝ) ^ k' else 0) +
                ((k' + 3) ^ k' : ℝ) * ((k.factorial : ℝ) * ((r + k).choose k : ℝ))) * (surj n r : ℝ) := by
                gcongr
            _ = (if 3 ≤ r then ((r - 2 : ℕ) : ℝ) ^ k' else 0) * (surj n r : ℝ) +
                ((k' + 3) ^ k' : ℝ) * ((k.factorial : ℝ) * (((r + k).choose k : ℝ) * (surj n r : ℝ))) := by ring
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hub_nat := T_upper_bound k' n hk' hn
        have hub_real : (OMA.S_oeis_a218103.T (n + k') n : ℝ) ≤
            ((n + k').choose n : ℝ) *
              (∑ r ∈ Finset.range (n + 1), (r : ℝ) ^ k' * (surj n r : ℝ) +
                (2 ^ (k' * k') : ℝ) * ∑ r ∈ Finset.range (n + 1), (r : ℝ) ^ k * (surj n r : ℝ)) := by
          exact_mod_cast hub_nat
        refine le_trans hub_real ?_
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have h1 : ∑ r ∈ Finset.range (n + 1), (r : ℝ) ^ k' * (surj n r : ℝ) ≤
            (k'.factorial : ℝ) * Q k' n := by
          unfold Q; rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro r _
          have hle : (r : ℝ) ^ k' ≤ (k'.factorial : ℝ) * ((r + k').choose k' : ℝ) := by
            exact_mod_cast pow_le_factorial_mul_choose r k'
          calc (r : ℝ) ^ k' * (surj n r : ℝ)
              ≤ ((k'.factorial : ℝ) * ((r + k').choose k' : ℝ)) * (surj n r : ℝ) := by gcongr
            _ = (k'.factorial : ℝ) * (((r + k').choose k' : ℝ) * (surj n r : ℝ)) := by ring
        have h2 : ∑ r ∈ Finset.range (n + 1), (r : ℝ) ^ k * (surj n r : ℝ) ≤
            (k.factorial : ℝ) * Q k n := by
          unfold Q; rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro r _
          have hle : (r : ℝ) ^ k ≤ (k.factorial : ℝ) * ((r + k).choose k : ℝ) := by
            exact_mod_cast pow_le_factorial_mul_choose r k
          calc (r : ℝ) ^ k * (surj n r : ℝ)
              ≤ ((k.factorial : ℝ) * ((r + k).choose k : ℝ)) * (surj n r : ℝ) := by gcongr
            _ = (k.factorial : ℝ) * (((r + k).choose k : ℝ) * (surj n r : ℝ)) := by ring
        gcongr
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hc : (0 : ℝ) < ((n + k').choose n : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hkf : (0 : ℝ) < (k'.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k')
        have hQpos : (0 : ℝ) < Q k' n := by
          unfold Q
          have h1mem : 1 ∈ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
          have hterm_pos : (0 : ℝ) < ((1 + k').choose k' : ℝ) * (surj n 1 : ℝ) := by
            have hc1 : (0 : ℝ) < ((1 + k').choose k' : ℝ) :=
              Nat.cast_pos.mpr (Nat.choose_pos (by omega))
            have hs1 : 0 < surj n 1 := by
              unfold surj
              rw [Fintype.card_pos_iff]
              exact ⟨⟨fun _ => ⟨0, by omega⟩, fun ⟨j, hj⟩ => ⟨⟨0, hn⟩, Fin.ext (by omega)⟩⟩⟩
            positivity
          exact lt_of_lt_of_le hterm_pos
            (Finset.single_le_sum (f := fun r => ((r + k').choose k' : ℝ) * (surj n r : ℝ))
              (fun r _ => by positivity) h1mem)
        positivity
    exact hmain_Q.trans htarget

end OEIS_A218103_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a218103.main :=
  OEIS_A218103_Proof.main_proof
