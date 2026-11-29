import OMAStatements.S_oeis_a320586

open Finset Filter Asymptotics
open scoped Topology
namespace OMA.S_oeis_a320586

private noncomputable def p (n k : ℕ) : ℝ := (n.choose k : ℝ) / 2 ^ n

private theorem p_nonneg (n k : ℕ) : 0 ≤ p n k := by unfold p; positivity

private theorem p_sum (n : ℕ) : ∑ k ∈ range (n+1), p n k = 1 := by
  unfold p
  rw [← sum_div, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

private noncomputable def c (m : ℕ) : ℝ := (m.centralBinom : ℝ) / 4 ^ m

private theorem c_bound (m : ℕ) : c m ^ 2 * (m + 1 : ℝ) ≤ 1 := by
  induction m with
  | zero => norm_num [c]
  | succ m ih =>
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.succ_mul_centralBinom_succ m)
    push_cast at h
    have e : c (m+1) = ((2*(m:ℝ)+1)/(2*((m:ℝ)+1))) * c m := by
      unfold c
      rw [pow_succ]
      field_simp
      linarith
    rw [e, mul_pow]
    push_cast
    have hq : ((2*(m:ℝ)+1)/(2*((m:ℝ)+1))) ^ 2 * ((m:ℝ)+1+1) ≤ (m:ℝ)+1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc
      _ = (((2*(m:ℝ)+1)/(2*((m:ℝ)+1))) ^ 2 * ((m:ℝ)+1+1)) * c m ^ 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans (by simpa [mul_comm] using ih)

private theorem p_middle (n : ℕ) : p n (n/2) ≤ c (n/2) := by
  have h : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
  generalize n/2 = m at *
  rcases h with h|h
  · subst n
    simp [p, c, Nat.centralBinom_eq_two_mul_choose, pow_mul, show (2:ℝ)^2 = 4 by norm_num]
  · subst n
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq (2*m) m)
    rw [show 2*m+1-m=m+1 by omega] at h
    push_cast at h
    unfold p c
    rw [Nat.centralBinom_eq_two_mul_choose, pow_succ, pow_mul]
    norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ : ((2*m+1).choose m : ℝ) ≤ 2 * ((2*m).choose m : ℝ) := by
      apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ)+1 by positivity)
      nlinarith [show 0 ≤ ((2*m).choose m : ℝ) by positivity]
    exact (mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (4:ℝ)^m by positivity)).trans_eq (by ring)

private theorem p_variation (n : ℕ) :
    (∑ k ∈ range n, |p n (k+1) - p n k|) ≤ 2 * p n (n/2) := by
  have hle : n/2 ≤ n := Nat.div_le_self _ _
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have up (k : ℕ) (hk : k ∈ range (n/2)) : p n k ≤ p n (k+1) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.choose_le_succ_of_lt_half_left (mem_range.mp hk))
  have down (k : ℕ) (hk : k ∈ Ico (n/2) n) : p n (k+1) ≤ p n k := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (show n.choose (k+1) ≤ n.choose k from by
      apply Nat.le_of_mul_le_mul_right (c := k+1)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_le_mul_left _ (by have := (mem_Ico.mp hk).1; omega)
      omega)
  rw [sum_congr rfl (fun k hk => abs_of_nonneg (sub_nonneg.mpr (up k hk))),
      sum_congr rfl (fun k hk => abs_of_nonpos (sub_nonpos.mpr (down k hk)))]
  simp_rw [neg_sub]
  rw [sum_range_sub]
  have htel : (∑ k ∈ Ico (n/2) n, (p n (k+1) - p n k)) =
      p n n - p n (n/2) := by
    have hs := sum_range_add_sum_Ico (fun k => p n (k+1) - p n k) hle
    rw [sum_range_sub, sum_range_sub] at hs
    linarith
  have htel' := congrArg Neg.neg htel
  simp_rw [neg_sub, ← sum_neg_distrib, neg_sub] at htel'
  rw [htel']
  linarith [p_nonneg n 0, p_nonneg n n]

private noncomputable def per (m k : ℕ) : ℝ := if (k+1) % (2*m) = m then 1 else 0

-- The centered residue indicator telescopes as a difference of remainders.
private theorem per_partial (m : ℕ) (hm : 0 < m) (N : ℕ) :
    |∑ k ∈ range N, (per m k - 1 / (2*(m:ℝ)))| ≤ 1 := by
  let q := 2*m
  have hq : 0 < q := by dsimp [q]; omega
  have hqr : 0 < (q:ℝ) := by exact_mod_cast hq
  let t (k : ℕ) : ℝ := ((k+m)%q : ℕ)
  have ht (k : ℕ) : 0 ≤ t k ∧ t k < (q:ℝ) := by
    constructor
    · unfold t; positivity
    · dsimp [t]; exact_mod_cast Nat.mod_lt (k+m) hq
  have he (k : ℕ) : per m k - 1 / (2*(m:ℝ)) = (t k - t (k+1)) / (q:ℝ) := by
    have hr := Nat.mod_lt (k+1) hq
    have hm' : m < q := by dsimp [q]; omega
    have hsm : (k+1+m)%q = 0 ↔ (k+1)%q = m := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hm']
      by_cases h : (k+1)%q+m < q
      · rw [Nat.mod_eq_of_lt h]
        dsimp [q] at *; omega
      · have hh : (k+1)%q+m-q < q := by omega
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hh]
        dsimp [q] at *; omega
    have he' : (k+1+m)%q = (((k+m)%q)+1)%q := by
      rw [show k+1+m=k+m+1 by omega, Nat.add_mod]
      have : 1 < q := by dsimp [q]; omega
      rw [Nat.mod_eq_of_lt this]
    have hr' := Nat.mod_lt (k+m) hq
    have hc : (q:ℝ) = 2*(m:ℝ) := by simp [q]
    rw [← hc]
    unfold per t
    change (if (k+1)%q = m then (1:ℝ) else 0) - _ = _
    simp only [← hsm, he']
    by_cases h : (k+m)%q+1 < q
    · rw [Nat.mod_eq_of_lt h, if_neg (by omega)]
      push_cast
      ring
    · rw [show (k+m)%q+1=q by omega, Nat.mod_self, if_pos rfl]
      push_cast
      apply (eq_div_iff (ne_of_gt hqr)).2
      field_simp
      have hc' := congrArg (fun x : ℕ => (x : ℝ)) (show (k+m)%q+1=q by omega)
      simp only [Nat.cast_add, Nat.cast_one] at hc'
      linarith
  simp_rw [he]
  rw [← sum_div]
  have hs : (∑ k ∈ range N, (t k - t (k+1))) = t 0 - t N := by
    have h := sum_range_sub t N
    simp only [sum_sub_distrib] at h ⊢
    linarith
  rw [hs, abs_div, abs_of_pos hqr, div_le_iff₀ hqr, one_mul, abs_le]
  constructor <;> linarith [(ht 0).1, (ht 0).2, (ht N).1, (ht N).2]


-- Summation by parts bounds the residue error by the variation of the binomial weights.
private theorem per_weighted (n m : ℕ) (hm : 0 < m) :
    |(∑ k ∈ range (n+1), p n k * per m k) - 1 / (2*(m:ℝ))| ≤ 3 * c (n/2) := by
  let g (k : ℕ) : ℝ := per m k - 1 / (2*(m:ℝ))
  have h (N : ℕ) : |∑ k ∈ range N, g k| ≤ 1 := per_partial m hm N
  have e : (∑ k ∈ range (n+1), p n k * per m k) - 1 / (2*(m:ℝ)) =
      ∑ k ∈ range (n+1), p n k * g k := by
    simp_rw [g, mul_sub, sum_sub_distrib, ← sum_mul, p_sum, one_mul]
  rw [e]
  have hb := sum_range_by_parts (p n) g (n+1)
  simp only [Nat.add_sub_cancel, smul_eq_mul] at hb
  rw [hb]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_nonneg (p_nonneg n n)]
  have hp : p n n ≤ p n (n/2) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Nat.choose_le_middle n n
  have h1 : p n n * |∑ k ∈ range (n+1), g k| ≤ p n (n/2) := by
    simpa using (mul_le_mul_of_nonneg_left (h (n+1)) (p_nonneg n n)).trans (by simpa using hp)
  have h2 : |∑ i ∈ range n, (p n (i+1)-p n i) * ∑ k ∈ range (i+1), g k| ≤
      2 * p n (n/2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply le_trans _ (p_variation n)
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (h (i+1)) (abs_nonneg (p n (i+1)-p n i))
  linarith [p_middle n]


private theorem per_iff (m k : ℕ) :
    (k+1) % (2*m) = m ↔ ∃ d : ℕ, Odd d ∧ k+1 = m*d := by
  constructor
  · intro h
    refine ⟨2*((k+1)/(2*m))+1, ⟨_, rfl⟩, ?_⟩
    calc
      k+1 = (k+1)%(2*m) + (2*m)*((k+1)/(2*m)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [h]; ring
  · rintro ⟨d, hd, he⟩
    rw [he, mul_comm 2 m, Nat.mul_mod_mul_left, Nat.odd_iff.mp hd, mul_one]

-- Index the odd divisors by their complementary divisors.
private theorem divisor_weight (n k : ℕ) (hk : k ≤ n) :
    (oddDivSum (k+1) : ℝ) = (k+1 : ℝ) *
      ∑ m ∈ Icc 1 (n+1), per m k / (m:ℝ) := by
  classical
  let s := (Nat.divisors (k+1)).filter Odd
  let t := (Icc 1 (n+1)).filter (fun m => (k+1)%(2*m)=m)
  have hs (d : ℕ) (hd : d ∈ s) : d ∣ k+1 := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have he (d : ℕ) (hd : d ∈ s) : (k+1)/( (k+1)/d) = d :=
    Nat.div_div_self (hs d hd) (by omega)
  have mt (d : ℕ) (hd : d ∈ s) : (k+1)/d ∈ t := by
    have hmem := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hs d hd), show k+1 ≠ 0 by omega⟩
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hmem, (Nat.divisor_le hmem).trans (by omega)⟩, ?_⟩
    exact (per_iff _ _).2
      ⟨d, (mem_filter.mp hd).2, (Nat.div_mul_cancel (hs d hd)).symm⟩
  unfold oddDivSum
  rw [Nat.cast_sum, mul_sum]
  simp_rw [per, ite_div, zero_div, mul_ite, mul_zero, ← sum_filter]
  change (∑ d ∈ s, (d:ℝ)) = ∑ m ∈ t, (k+1 : ℝ) * (1/(m:ℝ))
  refine sum_bij (fun d _ => (k+1)/d) mt ?_ ?_ ?_
  · intro d hd e he' hde
    rw [← he d hd, ← he e he', hde]
  · intro m hm
    obtain ⟨d, hd, hkd⟩ := (per_iff m k).mp (mem_filter.mp hm).2
    have hdiv : d ∣ k+1 := ⟨m, by simpa [mul_comm] using hkd⟩
    have hpos : 0 < d := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hdiv, by omega⟩)
    refine ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by omega⟩, hd⟩, ?_⟩
    rw [hkd, Nat.mul_div_cancel _ hpos]
  · intro d hd
    have h := congrArg (fun x : ℕ => (x : ℝ)) (Nat.div_mul_cancel (hs d hd))
    have hpos : 0 < (k+1)/d := (mem_Icc.mp (mem_filter.mp (mt d hd)).1).1
    push_cast at h
    field_simp [show ((k+1)/d : ℕ) ≠ 0 by omega]
    nlinarith


private theorem sum_positive (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Icc 1 (n+1), f k = ∑ k ∈ range (n+1), f (k+1) := by
  rw [show Icc 1 (n+1) = Ico 1 (n+2) by ext k; simp; omega, sum_Ico_eq_sum_range]
  rw [show n+2-1=n+1 by omega]
  simp only [add_comm 1]

private noncomputable def avg (n m : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), p n k * per m k

-- The factor k in each divisor weight lowers the binomial row by one.
private theorem transform (n : ℕ) :
    (a (n+1) : ℝ) / (2^(n+1) * (n+1 : ℝ)) =
      (∑ m ∈ Icc 1 (n+1), avg n m / (m:ℝ)) / 2 := by
  unfold a
  push_cast
  rw [sum_positive]
  have he (k : ℕ) :
      ((n+1).choose (k+1) : ℝ) * (k+1 : ℝ) =
        (n+1 : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n k).symm
  have hs :
      (∑ k ∈ range (n+1), ((n+1).choose (k+1) : ℝ) * (oddDivSum (k+1) : ℝ)) =
        (n+1 : ℝ) * 2^n * ∑ k ∈ range (n+1),
          p n k * ∑ m ∈ Icc 1 (n+1), per m k / (m:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [divisor_weight n k (by simpa using Nat.le_of_lt_succ (mem_range.mp hk)), ← mul_assoc, he]
    unfold p
    field_simp
  rw [hs]
  simp_rw [mul_sum (Icc 1 (n+1)), ← mul_div_assoc]
  rw [sum_comm]
  simp_rw [← sum_div]
  change (n+1 : ℝ) * 2^n * (∑ m ∈ Icc 1 (n+1), avg n m / (m:ℝ)) / _ = _
  rw [pow_succ]
  field_simp

private theorem c_uniform (n : ℕ) : c (n/2) ≤ 2 / Real.sqrt (n+1 : ℝ) := by
  have hpos : 0 < (n+1 : ℝ) := by positivity
  have hc : 0 ≤ c (n/2) := by unfold c; positivity
  have hle : (n+1 : ℝ) ≤ 4 * ((n/2 : ℕ) + 1 : ℝ) := by
    exact_mod_cast (show n+1 ≤ 4*(n/2+1) by omega)
  have hs : c (n/2) ^ 2 ≤ 4 / (n+1 : ℝ) := by
    apply (le_div_iff₀ hpos).2
    calc
      _ ≤ c (n/2)^2 * (4 * ((n/2 : ℕ)+1 : ℝ)) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      _ = 4 * (c (n/2)^2 * ((n/2 : ℕ)+1 : ℝ)) := by ring
      _ ≤ 4 := by linarith [c_bound (n/2)]
  have h := (Real.le_sqrt hc (by positivity)).2 hs
  rwa [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num] at h

private theorem harmonic_error :
    Tendsto (fun n : ℕ => 6 * (1 + Real.log (n+1 : ℝ)) / Real.sqrt (n+1 : ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n+1 : ℝ)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).2 tendsto_natCast_atTop_atTop
  have hl := ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).tendsto_div_nhds_zero).comp h
  have hs := ((tendsto_rpow_atTop (by norm_num : 0 < (1/2 : ℝ))).comp h).inv_tendsto_atTop
  rw [show (0:ℝ) = 6 * (0+0) by ring]
  convert (hs.add hl).const_mul (6:ℝ) using 1
  ext n
  simp only [Function.comp_apply, Pi.inv_apply, Real.sqrt_eq_rpow]
  ring


private noncomputable def base (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (n+1), 1 / (2 * (m:ℝ)^2)

private noncomputable def total (n : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (n+1), avg n m / (m:ℝ)

private theorem total_error (n : ℕ) :
    |total n - base n| ≤ 6 * (1 + Real.log (n+1 : ℝ)) / Real.sqrt (n+1 : ℝ) := by
  classical
  have ha (m : ℕ) (hm : m ∈ Icc 1 (n+1)) :
      avg n m / (m:ℝ) - 1 / (2*(m:ℝ)^2) =
        (avg n m - 1 / (2*(m:ℝ))) / (m:ℝ) := by
    have h : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    field_simp
  have hb (m : ℕ) (hm : m ∈ Icc 1 (n+1)) :
      |avg n m / (m:ℝ) - 1 / (2*(m:ℝ)^2)| ≤ 3 * c (n/2) * (m:ℝ)⁻¹ := by
    have h : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    rw [ha m hm, abs_div, abs_of_pos h, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (per_weighted n m (mem_Icc.mp hm).1) h.le
  unfold total base
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum hb).trans
  rw [← mul_sum]
  have hh : (∑ m ∈ Icc 1 (n+1), (m:ℝ)⁻¹) ≤ 1 + Real.log (n+1 : ℝ) := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_succ] using harmonic_le_one_add_log (n+1)
  have hc : 0 ≤ c (n/2) := by unfold c; positivity
  have hl : 0 ≤ 1 + Real.log (n+1 : ℝ) := by
    linarith [Real.log_nonneg (show 1 ≤ (n+1 : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])]
  calc
    _ ≤ 3 * c (n/2) * (1 + Real.log (n+1 : ℝ)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (3 * (2 / Real.sqrt (n+1 : ℝ))) * (1 + Real.log (n+1 : ℝ)) := by
      gcongr
      exact c_uniform n
    _ = _ := by ring

private theorem base_limit : Tendsto base atTop (𝓝 (Real.pi^2/12)) := by
  have hz : HasSum (fun m : ℕ => 1 / ((m+1:ℝ)^2)) (Real.pi^2/6) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (hasSum_nat_add_iff (f := fun m : ℕ => 1 / (m:ℝ)^2) 1).2 (by simpa using hasSum_zeta_two)
  have hn := hz.tendsto_sum_nat.comp (show Tendsto (fun n : ℕ => n+1) atTop atTop from
    (tendsto_add_atTop_iff_nat 1).2 tendsto_id)
  convert hn.div_const (2:ℝ) using 1
  · ext n
    simp only [base, sum_positive, Function.comp_apply, Finset.sum_div, Nat.cast_succ]
    apply sum_congr rfl
    intro k _
    field_simp
  · ring_nf

private theorem total_limit : Tendsto total atTop (𝓝 (Real.pi^2/12)) := by
  have he : Tendsto (fun n => total n - base n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      simpa only [Real.norm_eq_abs] using total_error n) harmonic_error
  simpa only [sub_add_cancel, zero_add] using he.add base_limit

end OMA.S_oeis_a320586

theorem OMA.solution : type_of% @OMA.S_oeis_a320586.main := by
  open OMA.S_oeis_a320586 in
  apply isEquivalent_of_tendsto_one
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (total_limit.div_const 2).div_const (Real.pi^2/24)
  have hc : (Real.pi^2/12) / 2 / (Real.pi^2/24) = 1 := by
    field_simp [ne_of_gt Real.pi_pos]
    ring
  rw [hc] at h
  refine h.congr fun n => ?_
  simp only [Pi.div_apply, Nat.cast_succ]
  rw [show Real.pi^2/24 * 2^(n+1) * (n+1 : ℝ) =
      (2^(n+1) * (n+1 : ℝ)) * (Real.pi^2/24) by ring, ← div_div, transform]
  rfl
