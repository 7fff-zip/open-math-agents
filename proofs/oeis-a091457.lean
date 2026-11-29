import OMAStatements.S_oeis_a091457

namespace Proof_S_oeis_a091457

open OMA.S_oeis_a091457
open Finset

private noncomputable def prefixSum (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x i
private noncomputable def prefixProd (x : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ range n, x i

@[simp] private lemma sum_zero (x : ℕ → ℝ) : prefixSum x 0 = 0 := rfl
@[simp] private lemma prod_zero (x : ℕ → ℝ) : prefixProd x 0 = 1 := rfl
private lemma sum_succ (x : ℕ → ℝ) (n : ℕ) :
    prefixSum x (n + 1) = prefixSum x n + x n := sum_range_succ ..
private lemma prod_succ (x : ℕ → ℝ) (n : ℕ) :
    prefixProd x (n + 1) = prefixProd x n * x n := prod_range_succ ..
private lemma prod_pos' {x : ℕ → ℝ} {n : ℕ} (hx : ∀ i < n, 0 < x i) :
    0 < prefixProd x n := Finset.prod_pos fun i hi => hx i (mem_range.mp hi)

-- Summation by parts with the increasing weights 1 / x i.
private lemma log_comparison {x y : ℕ → ℝ} (hx : Antitone x) (n : ℕ)
    (hxp : ∀ i < n, 0 < x i) (hyp : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, prefixSum x i ≤ prefixSum y i) :
    (prefixSum x n - prefixSum y n) / x (n - 1) ≤
      Real.log (prefixProd x n) - Real.log (prefixProd y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxn := hxp n (by omega)
    have hyn := hyp n (by omega)
    have hp := ih (fun i hi => hxp i (by omega)) (fun i hi => hyp i (by omega))
      (fun i hi => hs i (by omega))
    have hstep := Real.log_le_sub_one_of_pos (div_pos hyn hxn)
    rw [Real.log_div hyn.ne' hxn.ne'] at hstep
    have hstep' : (x n - y n) / x n ≤ Real.log (x n) - Real.log (y n) := by
      rw [sub_div, div_self hxn.ne']
      linarith
    have hprev : (prefixSum x n - prefixSum y n) / x n ≤
        (prefixSum x n - prefixSum y n) / x (n - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      apply mul_le_mul_of_nonpos_left
      · exact inv_anti₀ hxn (hx (by omega))
      · exact sub_nonpos.mpr (hs n (by omega))
    rw [sum_succ, sum_succ, prod_succ, prod_succ,
      Real.log_mul (prod_pos' (fun i hi => hxp i (by omega))).ne' hxn.ne',
      Real.log_mul (prod_pos' (fun i hi => hyp i (by omega))).ne' hyn.ne']
    simp only [Nat.add_sub_cancel]
    rw [show prefixSum x n + x n - (prefixSum y n + y n) =
      (prefixSum x n - prefixSum y n) + (x n - y n) by ring, add_div]
    linarith

private lemma prod_compare {x y : ℕ → ℝ} {n : ℕ} (hn : 0 < n)
    (hx : Antitone x) (hxp : ∀ i < n, 0 < x i) (hyp : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, prefixSum x i ≤ prefixSum y i)
    (ht : prefixSum y n ≤ prefixSum x n) : prefixProd y n ≤ prefixProd x n := by
  have h := log_comparison hx n hxp hyp hs
  have h0 : 0 ≤ (prefixSum x n - prefixSum y n) / x (n - 1) :=
    div_nonneg (sub_nonneg.mpr ht) (hxp _ (by omega)).le
  exact (Real.strictMonoOn_log.le_iff_le (prod_pos' hyp) (prod_pos' hxp)).mp (by linarith)

private noncomputable def unitFrac (d : ℕ → ℕ) (i : ℕ) : ℝ := 1 / (d i : ℝ)

private lemma unitFrac_pos {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (i : ℕ) :
    0 < unitFrac d i := by
  exact one_div_pos.mpr (by exact_mod_cast hd i)

private lemma unitFrac_anti {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d) :
    Antitone (unitFrac d) := by
  intro i j hij
  exact one_div_le_one_div_of_le (by exact_mod_cast hd i) (by exact_mod_cast hm hij)

private lemma common_denominator (d : ℕ → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∃ z : ℤ, (1 - ∑ i ∈ range n, (1 : ℚ) / d i) =
      (z : ℚ) * (∏ i ∈ range n, (1 : ℚ) / d i) := by
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z * d n - ∏ i ∈ range n, (d i : ℤ), ?_⟩
    have hp : (∏ i ∈ range n, (d i : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => by
        exact_mod_cast (hd i).ne'
    have hn : (d n : ℚ) ≠ 0 := by exact_mod_cast (hd n).ne'
    simp only [sum_range_succ, prod_range_succ, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_prod]
    rw [show 1 - ((∑ i ∈ range n, (1 : ℚ) / d i) + 1 / d n) =
      (1 - ∑ i ∈ range n, (1 : ℚ) / d i) - 1 / d n by ring, hz]
    simp only [one_div, Finset.prod_inv_distrib]
    field_simp

private lemma product_sum {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {n : ℕ}
    (hs : prefixSum (unitFrac d) n < 1) :
    prefixProd (unitFrac d) n ≤ 1 - prefixSum (unitFrac d) n := by
  obtain ⟨z, hz⟩ := common_denominator d hd n
  have hz' : 1 - prefixSum (unitFrac d) n = (z : ℝ) * prefixProd (unitFrac d) n := by
    simpa [prefixSum, prefixProd, unitFrac] using congrArg (fun a : ℚ => (a : ℝ)) hz
  have hp := prod_pos' (n := n) (fun i _ => unitFrac_pos hd i)
  have hzpos : (0 : ℝ) < z := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hp.le
    linarith
  have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z by exact_mod_cast hzpos)
  rw [hz']
  nlinarith

private def sylProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 => sylProduct n * (sylProduct n + 1)

private lemma sylProduct_pos (n : ℕ) : 0 < sylProduct n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos _)

private lemma sylProduct_mono : Monotone sylProduct := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [sylProduct]
  have := sylProduct_pos n
  nlinarith

private lemma syl_eq (n : ℕ) : sylvester n = sylProduct n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sylvester, ih, sylProduct]
    have he : (sylProduct n + 1)^2 = sylProduct n * (sylProduct n + 1) +
        (sylProduct n + 1) := by ring
    omega

private noncomputable def remainder (n : ℕ) : ℝ := 1 / (sylProduct n : ℝ)

private lemma remainder_pos (n : ℕ) : 0 < remainder n := by
  have := sylProduct_pos n
  unfold remainder
  positivity

private lemma remainder_zero : remainder 0 = 1 := by norm_num [remainder, sylProduct]

private lemma remainder_succ (n : ℕ) :
    remainder (n + 1) = remainder n ^ 2 / (1 + remainder n) := by
  have h : (0 : ℝ) < sylProduct n := by exact_mod_cast sylProduct_pos n
  simp only [remainder, sylProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma remainder_diff (n : ℕ) :
    remainder n - remainder (n + 1) = unitFrac sylvester n := by
  have h : (0 : ℝ) < sylProduct n := by exact_mod_cast sylProduct_pos n
  simp only [remainder, unitFrac, syl_eq, sylProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma syl_sum (n : ℕ) : prefixSum (unitFrac sylvester) n = 1 - remainder n := by
  induction n with
  | zero => simp [remainder_zero]
  | succ n ih => rw [sum_succ, ih, ← remainder_diff]; ring

private lemma syl_prod (n : ℕ) : prefixProd (unitFrac sylvester) n = remainder n := by
  induction n with
  | zero => simp [remainder_zero]
  | succ n ih =>
    rw [prod_succ, ih]
    simp only [remainder, unitFrac, syl_eq, sylProduct, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp [one_div, mul_inv_rev, mul_comm]

private lemma cap_step {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {y : ℕ → ℝ} {n : ℕ} (hn : 0 < n) (hy : ∀ i < n, 0 < y i)
    (hs : ∀ i < n, prefixSum (unitFrac d) i ≤ prefixSum y i)
    (ht : prefixSum (unitFrac d) n < 1)
    (hp : 1 - prefixSum y n ≤ prefixProd y n) :
    prefixSum (unitFrac d) n ≤ prefixSum y n := by
  by_contra! h
  have hprod := prod_compare hn (unitFrac_anti hd hm) (fun i _ => unitFrac_pos hd i) hy hs h.le
  have := product_sum hd ht
  linarith

private lemma syl_caps {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {n : ℕ} (ht : prefixSum (unitFrac d) n < 1) :
    prefixSum (unitFrac d) n ≤ 1 - remainder n := by
  rw [← syl_sum]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    apply cap_step hd hm (by omega) (fun i _ => unitFrac_pos (fun j => by rw [syl_eq]; omega) i)
    · intro i hi
      apply ih i hi
      apply lt_of_le_of_lt _ ht
      exact sum_le_sum_of_subset_of_nonneg (range_mono hi.le)
        (fun j _ _ => (unitFrac_pos hd j).le)
    · exact ht
    · rw [syl_sum, syl_prod]; linarith

private lemma prefixSum_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    Monotone (prefixSum x) := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _ => hx k)

private lemma sum_congr' {x y : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    prefixSum x n = prefixSum y n := sum_congr rfl fun i hi => h i (mem_range.mp hi)

private lemma prod_congr' {x y : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, x i = y i) :
    prefixProd x n = prefixProd y n := prod_congr rfl fun i hi => h i (mem_range.mp hi)

private noncomputable def extendRem (r p : ℝ) : ℕ → ℝ
  | 0 => r
  | j + 1 =>
    let u := extendRem r p j
    let v := if j = 0 then p else u
    u * v / (1 + v)

private lemma extendRem_pos {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    0 < extendRem r p j := by
  induction j with
  | zero => exact hr
  | succ j ih =>
    simp only [extendRem]
    split <;> positivity

private lemma extendRem_lt {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    extendRem r p (j + 1) < extendRem r p j := by
  have h := extendRem_pos hr hp j
  simp only [extendRem]
  split <;> apply (div_lt_iff₀ (by positivity)).mpr <;> nlinarith

private lemma extendRem_mul {r p : ℝ} (hr : 0 < r) (hp : 0 < p) (j : ℕ) :
    (if j = 0 then p else extendRem r p j) *
      (extendRem r p j - extendRem r p (j + 1)) = extendRem r p (j + 1) := by
  have h := extendRem_pos hr hp j
  conv_lhs => rhs; rhs; rw [extendRem]
  conv_rhs => rw [extendRem]
  split <;> field_simp <;> ring

private lemma extended_cap {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {a : ℕ → ℝ} {b l : ℕ}
    (ha : ∀ i < b, 0 < a i)
    (hc : ∀ i ≤ b, prefixSum (unitFrac d) i ≤ prefixSum a i)
    (hr : 0 < 1 - prefixSum a b)
    (ht : prefixSum (unitFrac d) (b + l) < 1) :
    prefixSum (unitFrac d) (b+l) ≤
      1 - extendRem (1 - prefixSum a b) (prefixProd a b) l := by
  let R := extendRem (1 - prefixSum a b) (prefixProd a b)
  have hP : 0 < prefixProd a b := prod_pos' ha
  let y : ℕ → ℝ := fun i => if i < b then a i else R (i-b) - R (i-b+1)
  have hy : ∀ i, i < b+l → 0 < y i := by
    intro i hi
    dsimp only [y]
    split
    · exact ha i (by assumption)
    · exact sub_pos.mpr (extendRem_lt hr hP _)
  have hybase : ∀ i ≤ b, prefixSum y i = prefixSum a i := by
    intro i hi
    exact sum_congr' (fun j hj => if_pos (by omega))
  have hpbase : prefixProd y b = prefixProd a b :=
    prod_congr' (fun j hj => if_pos hj)
  have hyat (j : ℕ) : y (b+j) = R j - R (j+1) := by simp [y]
  have hform (j : ℕ) : prefixSum y (b+j) = 1 - R j ∧
      prefixProd y (b+j) = if j = 0 then prefixProd a b else R j := by
    induction j with
    | zero => simp [hybase b le_rfl, hpbase, R, extendRem]
    | succ j ih =>
      rw [show b + (j+1) = b+j+1 by omega, sum_succ, prod_succ, hyat, ih.1, ih.2]
      exact ⟨by ring, by simpa only [Nat.succ_ne_zero, if_false] using extendRem_mul hr hP j⟩
  have hbound : ∀ i ≤ b+l, prefixSum (unitFrac d) i ≤ prefixSum y i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hib : i ≤ b
      · rw [hybase i hib]; exact hc i hib
      · have hidx : b + (i-b) = i := by omega
        have h := hform (i-b)
        rw [hidx] at h
        have hne : i-b ≠ 0 := by omega
        rw [if_neg hne] at h
        apply cap_step hd hm (by omega) (fun j hj => hy j (by omega))
        · exact fun j hj => ih j hj (by omega)
        · exact (prefixSum_mono (fun j => (unitFrac_pos hd j).le) hi).trans_lt ht
        · linarith [h.1, h.2]
  exact (hbound _ le_rfl).trans_eq (hform l).1

private lemma keep_gap {a b : ℝ} (hb : 0 < b) (h : (7/6 : ℝ) * b ≤ a) :
    (7/6 : ℝ) * (b^2 / (1+b)) ≤ a^2 / (1+a) := by
  have ha : 0 < a := by linarith
  have hba : b ≤ a := by linarith
  have h1 : b / (1+b) ≤ a / (1+a) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  calc
    (7/6 : ℝ) * (b^2 / (1+b)) = ((7/6 : ℝ)*b) * (b/(1+b)) := by ring
    _ ≤ a * (a/(1+a)) := mul_le_mul h h1 (by positivity) ha.le
    _ = a^2 / (1+a) := by ring

private lemma extend_gap {r p : ℝ} {b l : ℕ} {j : ℕ} (hj : j ≠ 0)
    (h : (7/6 : ℝ) * remainder (b+j) ≤ extendRem r p j) :
    (7/6 : ℝ) * remainder (b+j+l) ≤ extendRem r p (j+l) := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [show b+j+(l+1) = b+j+l+1 by omega, show j+(l+1)=j+l+1 by omega,
      remainder_succ, extendRem, if_neg (show j+l ≠ 0 by omega), pow_two]
    simpa [pow_two] using keep_gap (remainder_pos (b+j+l)) ih

private lemma deviation {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {j : ℕ}
    (he : ∀ i < j, d i = sylvester i) (hne : d j ≠ sylvester j)
    (hs : prefixSum (unitFrac d) (j+1) < 1) : sylProduct j + 2 ≤ d j := by
  have hsum := sum_congr' (n := j) (x := unitFrac d) (y := unitFrac sylvester)
    (fun i hi => by simp [unitFrac, he i hi])
  rw [sum_succ, hsum, syl_sum] at hs
  have hlt : unitFrac d j < remainder j := by linarith
  have hnat : sylProduct j < d j := by
    apply (Nat.cast_lt (α := ℝ)).mp
    exact (one_div_lt_one_div (by exact_mod_cast hd j)
      (by exact_mod_cast sylProduct_pos j)).mp hlt
  rw [syl_eq] at hne
  omega

private lemma positive_index_gap {j : ℕ} (hj : 0 < j) :
    let D : ℝ := sylProduct j
    let T := 1 / (D * (D+2))
    (7/6 : ℝ) * remainder (j+1) ≤ 2*T ∧
    (7/6 : ℝ) * remainder (j+2) ≤ extendRem (2*T) T 1 := by
  let D : ℝ := sylProduct j
  have hD : 2 ≤ D := by
    change (2 : ℝ) ≤ (sylProduct j : ℝ)
    exact_mod_cast (show 2 ≤ sylProduct j from sylProduct_mono (show 1 ≤ j by omega))
  let A := D*(D+1)
  let M := D*(D+2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  have eq₁ : remainder (j+1) = 1/A := by simp [remainder, sylProduct, A, D]
  have eq₂ : remainder (j+2) = 1/(A*(A+1)) := by
    simp [remainder, sylProduct, A, D]
  have hAM : 3*M ≤ 4*A := by
    dsimp [M, A]
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (show 0 ≤ D-2 by linarith)]
  have hAM' : 7*(M+1) ≤ 9*(A+1) := by
    dsimp [M, A]
    nlinarith [mul_nonneg (show 0 ≤ D-2 by linarith) (show 0 ≤ 2*D-1 by linarith)]
  change (7/6 : ℝ) * remainder (j+1) ≤ 2*(1/M) ∧
    (7/6 : ℝ) * remainder (j+2) ≤ extendRem (2*(1/M)) (1/M) 1
  constructor
  · rw [eq₁]
    field_simp
    linarith
  · rw [eq₂]
    have ht : extendRem (2*(1/M)) (1/M) 1 = 2/(M*(M+1)) := by
      simp only [extendRem, if_true]
      field_simp
    rw [ht]
    have hmul := mul_le_mul hAM hAM' (by positivity) (by positivity)
    field_simp
    nlinarith

-- A deviation gives a quantitative gap that survives every subsequent step.
private lemma syl_gap {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k : ℕ} (hk : 3 ≤ k) (ht : prefixSum (unitFrac d) k < 1)
    (hbad : ∃ i < k, d i ≠ sylvester i) :
    prefixSum (unitFrac d) k ≤ 1 - (7/6 : ℝ) * remainder k := by
  let j := Nat.find hbad
  have hj : j < k := (Nat.find_spec hbad).1
  have hne : d j ≠ sylvester j := (Nat.find_spec hbad).2
  have he (i : ℕ) (hi : i < j) : d i = sylvester i := by
    by_contra h
    exact Nat.find_min hbad hi ⟨by omega, h⟩
  have hpre : ∀ i ≤ k, prefixSum (unitFrac d) i < 1 :=
    fun i hi => (prefixSum_mono (fun a => (unitFrac_pos hd a).le) hi).trans_lt ht
  have hjd := deviation hd he hne (hpre _ (by omega))
  by_cases h0 : j = 0
  · have hd0 : 3 ≤ d 0 := by
      rw [h0] at hjd
      exact hjd
    let a : ℕ → ℝ := fun _ => 1/3
    have hc : ∀ i ≤ 2, prefixSum (unitFrac d) i ≤ prefixSum a i := by
      intro i hi
      apply sum_le_sum
      intro v hv
      exact one_div_le_one_div_of_le (by norm_num) (by
        exact_mod_cast hd0.trans (hm (Nat.zero_le v)))
    have hcut : 1 - prefixSum a 2 = 1/3 := by norm_num [a, prefixSum, sum_range_succ]
    have hp : prefixProd a 2 = 1/9 := by norm_num [a, prefixProd, prod_range_succ]
    have h := extended_cap (b := 2) (l := k-2) hd hm
      (a := a) (fun _ _ => by norm_num [a]) hc (by rw [hcut]; norm_num)
      (by simpa [show 2+(k-2)=k by omega] using ht)
    have hg : (7/6 : ℝ) * remainder (2+1) ≤ extendRem (1/3) (1/9) 1 := by
      norm_num [remainder, sylProduct, extendRem]
    have hg' := extend_gap (b := 2) (l := k-3) (by decide : (1 : ℕ) ≠ 0) hg
    rw [hcut, hp, show 2+(k-2)=k by omega, show k-2=1+(k-3) by omega] at h
    rw [show 2+1+(k-3)=k by omega] at hg'
    linarith
  · let D : ℝ := sylProduct j
    let T : ℝ := 1/(D*(D+2))
    have hD : 0 < D := Nat.cast_pos.mpr (sylProduct_pos j)
    let a : ℕ → ℝ := fun i => if i < j then unitFrac sylvester i else 1/(D+2)
    have hae : ∀ i < j, a i = unitFrac sylvester i := fun i hi => if_pos hi
    have haj : a j = 1/(D+2) := if_neg (lt_irrefl _)
    have hsum : prefixSum a j = 1-remainder j := (sum_congr' hae).trans (syl_sum j)
    have hprod : prefixProd a j = remainder j := (prod_congr' hae).trans (syl_prod j)
    have hr : 1 - prefixSum a (j+1) = 2*T := by
      rw [sum_succ, haj, hsum]
      change 1-(1-1/D+1/(D+2)) = 2*(1/(D*(D+2)))
      field_simp
      ring
    have hp : prefixProd a (j+1) = T := by
      rw [prod_succ, haj, hprod]
      exact (one_div_mul_one_div _ _)
    have hc : ∀ i ≤ j+1, prefixSum (unitFrac d) i ≤ prefixSum a i := by
      intro i hi
      apply sum_le_sum
      intro v hv
      have hvi := mem_range.mp hv
      by_cases hvj : v < j
      · simp [a, hvj, unitFrac, he v hvj]
      · have hvj' : v = j := by omega
        subst v
        rw [haj]
        apply one_div_le_one_div_of_le (by positivity)
        dsimp [D]
        exact_mod_cast hjd
    have ha : ∀ i < j+1, 0 < a i := by
      intro i hi
      dsimp [a]
      split
      · exact unitFrac_pos (fun i => by rw [syl_eq]; omega) i
      · positivity
    obtain ⟨hg₀, hg₁⟩ := positive_index_gap (j := j) (by omega)
    change (7/6 : ℝ) * remainder (j+1) ≤ 2*T at hg₀
    change (7/6 : ℝ) * remainder (j+2) ≤ extendRem (2*T) T 1 at hg₁
    by_cases hjk : k = j+1
    · rw [hjk]
      linarith [hc (j+1) le_rfl]
    · have h := extended_cap (b := j+1) (l := k-(j+1)) hd hm ha hc
        (by rw [hr]; positivity) (by simpa [show j+1+(k-(j+1))=k by omega] using ht)
      have hg' := extend_gap (b := j+1) (l := k-(j+2)) (by decide : (1 : ℕ) ≠ 0) hg₁
      rw [hr, hp, show j+1+(k-(j+1))=k by omega, show k-(j+1)=1+(k-(j+2)) by omega] at h
      rw [show j+1+1+(k-(j+2))=k by omega] at hg'
      linarith

private lemma sum_tail_ge {x : ℕ → ℝ} {i m : ℕ} (him : i ≤ m) {t : ℝ}
    (ht : ∀ j < m, t ≤ x j) :
    prefixSum x i + ((m-i : ℕ) : ℝ)*t ≤ prefixSum x m := by
  have hs : prefixSum x m = prefixSum x i + ∑ j ∈ range (m-i), x (i+j) := by
    unfold prefixSum
    conv_lhs => rw [← Nat.add_sub_of_le him, sum_range_add]
  rw [hs]
  have h : (∑ j ∈ range (m-i), t) ≤ ∑ j ∈ range (m-i), x (i+j) := by
    apply sum_le_sum
    intro j hj
    apply ht
    have := mem_range.mp hj
    omega
  simpa only [sum_const, card_range, nsmul_eq_mul] using add_le_add_right h (prefixSum x i)

private lemma affine_power_min {r c a b t L : ℝ} {e : ℕ}
    (ha : 0 < a) (hc : 0 ≤ c) (hb : 0 < r - c*b) (ht : t ∈ Set.Icc a b)
    (hL : 0 < L)
    (h₁ : L ≤ (r-c*a)*a^e) (h₂ : L ≤ (r-c*b)*b^e) :
    L ≤ (r-c*t)*t^e := by
  have hb0 := ha.trans_le (ht.1.trans ht.2)
  have hpos (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < r-c*x :=
    hb.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 hc) _)
  let f := fun x : ℝ => Real.log (r-c*x) + (e:ℝ)*Real.log x
  have hf : ConcaveOn ℝ (Set.Icc a b) f := by
    refine ⟨convex_Icc a b, ?_⟩
    intro x hx y hy u v hu hv huv
    have hi := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (hpos x hx)) (Set.mem_Ioi.mpr (hpos y hy)) hu hv huv
    have hj := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (ha.trans_le hx.1)) (Set.mem_Ioi.mpr (ha.trans_le hy.1)) hu hv huv
    simp only [smul_eq_mul] at hi hj ⊢
    have heq : u*(r-c*x)+v*(r-c*y) = r-c*(u*x+v*y) := by
      linear_combination r * huv
    rw [heq] at hi
    dsimp [f]
    nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ (e:ℝ) by positivity)]
  have hamin : a ∈ Set.Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hbmin : b ∈ Set.Icc a b := ⟨ht.1.trans ht.2, le_rfl⟩
  have hlog (x : ℝ) (hx : x ∈ Set.Icc a b) :
      Real.log ((r-c*x)*x^e) = f x := by
    rw [Real.log_mul (hpos x hx).ne' (pow_ne_zero _ (ha.trans_le hx.1).ne'), Real.log_pow]
  have hla : Real.log L ≤ f a := by
    rw [← hlog a hamin]
    exact (Real.strictMonoOn_log.le_iff_le hL (hL.trans_le h₁)).mpr h₁
  have hlb : Real.log L ≤ f b := by
    rw [← hlog b hbmin]
    exact (Real.strictMonoOn_log.le_iff_le hL (hL.trans_le h₂)).mpr h₂
  apply (Real.strictMonoOn_log.le_iff_le hL (mul_pos (hpos t ht) (pow_pos (ha.trans_le ht.1) _))).mp
  rw [hlog t ht]
  exact (le_min hla hlb).trans (hf.min_le_of_mem_Icc hamin hbmin ht)

private lemma rem_sum {R : ℕ → ℝ} (R0 : R 0 = 1) (i : ℕ) :
    prefixSum (fun j => R j - R (j+1)) i = 1-R i := by
  induction i with
  | zero => simp [R0]
  | succ i ih => rw [sum_succ, ih]; ring

-- At fixed last coordinate, saturate the prefix caps and then fill the tail
-- with that coordinate. The product is bounded below by one of the endpoints.
private lemma plateau_bound {x R : ℕ → ℝ} {k : ℕ} {L : ℝ}
    (hx : Antitone x) (hpos : ∀ i, 0 < x i)
    (R0 : R 0 = 1) (hR : ∀ j ≤ k, 0 < R j)
    (hdec : ∀ j < k, R (j+1) < R j) (hL : 0 < L)
    (hcap : ∀ j ≤ k, prefixSum x j ≤ 1-R j)
    (hsum : prefixSum x k + 3*x k = 1)
    (hend : ∀ j ≤ k, L ≤ prefixProd (fun i => R i-R (i+1)) j *
      (R j / ((k-j : ℕ) + 3 : ℝ))^(k+1-j)) :
    L ≤ prefixProd x (k+1) := by
  let t := x k
  let a : ℕ → ℝ := fun i => R i - R (i+1)
  let b : ℕ → ℝ := fun j => R j / ((k-j : ℕ) + 3 : ℝ)
  have ht : 0 < t := hpos _
  have hb (j : ℕ) (hj : j ≤ k) : 0 < b j := div_pos (hR j hj) (by positivity)
  have hlow : b k ≤ t := by
    dsimp [b, t]
    simp only [Nat.sub_self, Nat.cast_zero, zero_add]
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
    linarith [hcap k le_rfl]
  have hfloor : ∀ i < k+1, t ≤ x i := fun i hi => hx (by omega)
  have hhigh : t ≤ b 0 := by
    have h := sum_tail_ge (i := 0) (m := k) (Nat.zero_le _) (fun i hi => hfloor i (by omega))
    simp only [sum_zero, Nat.sub_zero, zero_add] at h
    dsimp [b]
    rw [R0]
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [t] at h ⊢
    nlinarith
  by_cases h0 : b 0 ≤ t
  · have h := hend 0 (Nat.zero_le _)
    simp only [prod_zero, one_mul, Nat.sub_zero] at h
    refine h.trans ?_
    have hp : (∏ i ∈ range (k+1), b 0) ≤ prefixProd x (k+1) :=
      Finset.prod_le_prod (fun _ _ => (hb 0 (by omega)).le)
        (fun i hi => h0.trans (hfloor i (mem_range.mp hi)))
    change b 0 ^ (k+1) ≤ prefixProd x (k+1)
    simpa only [Finset.prod_const, card_range] using hp
  have hex : ∃ j, b j ≤ t := ⟨k, hlow⟩
  let v := Nat.find hex
  have hv : v ≤ k := Nat.find_min' hex hlow
  have hv0 : v ≠ 0 := fun he => h0 (he ▸ Nat.find_spec hex)
  let j := v-1
  have hj : j < k := by omega
  have hjv : j+1 = v := by omega
  have hlo : b (j+1) ≤ t := hjv ▸ Nat.find_spec hex
  have hhi : t ≤ b j := le_of_lt (lt_of_not_ge (Nat.find_min hex (by omega : j < v)))
  let c : ℝ := (k-j : ℕ) + 2
  let B := fun u : ℝ => R j-c*u
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hBj : B (b j) = b j := by
    dsimp [B, b, c]
    field_simp
    ring
  have hBj' : B (b (j+1)) = a j := by
    have he : (k-j : ℕ) = (k-(j+1)) + 1 := by omega
    dsimp [B, b, c, a]
    rw [he, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hBt : 0 < B t :=
    (hb j hj.le).trans_le (hBj ▸ sub_le_sub_left (mul_le_mul_of_nonneg_left hhi hc) (R j))
  let z : ℕ → ℝ := fun i => if i < j then a i else if i = j then B t else t
  have hzbase : ∀ i ≤ j, prefixSum z i = 1-R i := by
    intro i hi
    exact (sum_congr' (fun v hv => if_pos (by omega : v < j))).trans (rem_sum R0 i)
  have hpbase : prefixProd z j = prefixProd a j := prod_congr' (fun i hi => if_pos hi)
  have hzj : z j = B t := by simp [z]
  have hzafter (i : ℕ) (hi : j < i) : z i = t := by
    simp [z, not_lt.mpr hi.le, hi.ne']
  have hzform (l : ℕ) : prefixSum z (j+1+l) = 1-R j+B t+(l:ℝ)*t ∧
      prefixProd z (j+1+l) = prefixProd a j * B t * t^l := by
    induction l with
    | zero => simp [sum_succ, prod_succ, hzbase j le_rfl, hpbase, hzj]
    | succ l ih =>
      rw [show j+1+(l+1)=j+1+l+1 by omega, sum_succ, prod_succ, hzafter _ (by omega),
        ih.1, ih.2, Nat.cast_succ, pow_succ]
      exact ⟨by ring, by ring⟩
  have hzsum (i : ℕ) (hji : j < i) (hik : i ≤ k+1) :
      prefixSum z i = 1-2*t-((k+1-i : ℕ):ℝ)*t := by
    have he : j+1+(i-(j+1)) = i := by omega
    have h := (hzform (i-(j+1))).1
    rw [he] at h
    rw [h]
    have he' : (k-j : ℕ) = (i-(j+1)) + (k+1-i) := by omega
    dsimp [B, c]
    rw [he', Nat.cast_add]
    ring
  have hxt : prefixSum x (k+1) = 1-2*t := by rw [sum_succ]; dsimp [t]; linarith
  have hprod := prod_compare (n := k+1) (by omega) hx (fun i _ => hpos i)
    (y := z) (by
      intro i hi
      dsimp only [z]
      split
      · exact sub_pos.mpr (hdec i (by omega))
      · split <;> assumption)
    (by
      intro i hi
      by_cases hij : i ≤ j
      · rw [hzbase i hij]; exact hcap i (by omega)
      · rw [hzsum i (by omega) (by omega)]
        linarith [sum_tail_ge (show i ≤ k+1 by omega) hfloor])
    (by rw [hzsum (k+1) (by omega) le_rfl, hxt]; simp)
  have hzf := (hzform (k-j)).2
  rw [show j+1+(k-j)=k+1 by omega] at hzf
  rw [hzf] at hprod
  have hap : 0 < prefixProd a j :=
    prod_pos' (fun i hi => sub_pos.mpr (hdec i (by omega)))
  apply le_trans _ hprod
  rw [mul_assoc, mul_comm (prefixProd a j), ← div_le_iff₀ hap]
  apply affine_power_min (r := R j) (c := c) (a := b (j+1)) (b := b j)
    (hb _ (by omega)) hc (by change 0 < B (b j); rw [hBj]; exact hb _ (by omega))
    ⟨hlo, hhi⟩ (div_pos hL hap)
  · change L / prefixProd a j ≤ B (b (j+1)) * b (j+1)^(k-j)
    rw [hBj', div_le_iff₀ hap, mul_comm _ (prefixProd a j), ← mul_assoc, ← prod_succ]
    have he : k+1-(j+1)=k-j := by omega
    simpa only [he] using hend (j+1) (by omega)
  · change L / prefixProd a j ≤ B (b j) * b j^(k-j)
    rw [hBj, div_le_iff₀ hap, mul_comm _ (prefixProd a j), ← pow_succ', show k-j+1=k+1-j by omega]
    exact hend j (by omega)

private noncomputable def capRem (k i : ℕ) : ℝ :=
  if i = k then (7/6 : ℝ)*remainder i else remainder i

private noncomputable def capFrac (k i : ℕ) : ℝ := capRem k i - capRem k (i+1)

private lemma sylProduct_ge {a b : ℕ} (hab : a ≤ b) :
    (sylProduct a : ℝ) ≤ sylProduct b := by exact_mod_cast sylProduct_mono hab

private lemma cap_rem_early {j k : ℕ} (hj : j < k) : capRem k j = remainder j :=
  if_neg hj.ne

private lemma cap_rem_last (k : ℕ) : capRem k k = (7/6 : ℝ)*remainder k := if_pos rfl

private lemma remainder_small {j : ℕ} (hj : 2 ≤ j) : remainder j ≤ 1/6 := by
  have h : (6:ℝ) ≤ sylProduct j := by
    exact_mod_cast (show 6 ≤ sylProduct j from sylProduct_mono hj)
  exact one_div_le_one_div_of_le (by norm_num) h

private lemma cap_prod_early {j k : ℕ} (hj : j < k) :
    prefixProd (capFrac k) j = remainder j := by
  rw [← syl_prod j]
  apply prod_congr'
  intro i hi
  rw [capFrac, cap_rem_early (by omega), cap_rem_early (by omega), remainder_diff]

private lemma cap_prod_last {k : ℕ} (hk : 0 < k) :
    prefixProd (capFrac k) k = remainder k * (1 - remainder (k-1)/6) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
  rw [prod_succ, cap_prod_early (by omega), capFrac, cap_rem_early (by omega), cap_rem_last]
  have h := remainder_pos j
  simp only [Nat.add_sub_cancel]
  rw [remainder_succ]
  field_simp
  ring

private lemma cap_rem_pos (k i : ℕ) : 0 < capRem k i := by
  have h := remainder_pos i
  unfold capRem
  split <;> positivity

private lemma cap_rem_dec {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j < k) :
    capRem k (j+1) < capRem k j := by
  rw [cap_rem_early hj]
  by_cases h : j+1 = k
  · have hsmall := remainder_small (show 2 ≤ j by omega)
    rw [h, cap_rem_last, ← h, remainder_succ]
    have hp := remainder_pos j
    field_simp
    nlinarith [mul_nonneg hp.le (show 0 ≤ 1-remainder j/6 by linarith)]
  · rw [cap_rem_early (by omega), ← sub_pos]
    rw [remainder_diff]
    exact unitFrac_pos (fun i => by rw [syl_eq]; omega) j

private lemma exponential_bound {k : ℕ} (hk : 4 ≤ k) :
    ((k:ℝ)+4)*2^(k+1) ≤ (sylProduct k:ℝ)+1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [sylProduct]
  | succ k hk ih =>
    have hD : (42:ℝ) ≤ sylProduct k := by
      exact_mod_cast (show 42 ≤ sylProduct k from sylProduct_mono (show 3 ≤ k by omega))
    have hk0 : (0:ℝ) ≤ k := by positivity
    have h2 : ((k:ℝ)+1+4) ≤ 2*((k:ℝ)+4) := by linarith
    have h := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (2:ℝ)^(k+1) by positivity)
    have hg : 4*((sylProduct k:ℝ)+1) ≤ (sylProduct k:ℝ)*((sylProduct k:ℝ)+1)+1 := by
      nlinarith [mul_nonneg (show 0 ≤ (sylProduct k:ℝ)-4 by linarith)
        (show 0 ≤ (sylProduct k:ℝ)+1 by linarith)]
    simp only [Nat.cast_succ, pow_succ (2:ℝ) (k+1), sylProduct, Nat.cast_mul]
    linarith

private noncomputable def plateauValue (j r : ℕ) : ℝ :=
  ((r:ℝ)+3)^(r+1) * (sylProduct j:ℝ)^(r+2)

private lemma plateau_value_bound {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j < k) :
    plateauValue j (k-j) ≤ 2*(sylProduct k:ℝ)^2 := by
  induction k, hk using Nat.le_induction generalizing j with
  | base =>
    interval_cases j <;> norm_num [plateauValue, sylProduct]
  | succ k hk ih =>
    by_cases hk3 : k = 3
    · subst k
      interval_cases j <;> norm_num [plateauValue, sylProduct]
    have hDpos : 0 < (sylProduct k:ℝ) := Nat.cast_pos.mpr (sylProduct_pos k)
    have hD : (6:ℝ) ≤ sylProduct k := by
      exact_mod_cast (show 6 ≤ sylProduct k from sylProduct_mono (show 2 ≤ k by omega))
    by_cases hjk : j = k
    · subst j
      rw [show k+1-k=1 by omega]
      norm_num [plateauValue, sylProduct]
      have h : 8*(sylProduct k:ℝ) ≤ ((sylProduct k:ℝ)+1)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ (sylProduct k:ℝ)-6 by linarith)
          (show 0 ≤ (sylProduct k:ℝ) by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(sylProduct k:ℝ)^2 by positivity)]
    let r := k-j
    have hr : r ≤ k := Nat.sub_le .. 
    have h₀ := ih (j := j) (by omega)
    have h₁ : plateauValue j (r+1) ≤
        plateauValue j r * (((r:ℝ)+4)*2^(r+1)*(sylProduct j:ℝ)) := by
      have h := pow_le_pow_left₀ (show 0 ≤ (r:ℝ)+4 by positivity)
        (show (r:ℝ)+4 ≤ 2*((r:ℝ)+3) by linarith [show (0:ℝ) ≤ r by positivity]) (r+1)
      rw [mul_pow] at h
      unfold plateauValue
      simp only [Nat.cast_succ, pow_succ _ (r+1+1)]
      have hbase : (r:ℝ)+1+3 = (r:ℝ)+4 := by ring
      rw [hbase, pow_succ ((r:ℝ)+4) (r+1)]
      have hmul := mul_le_mul_of_nonneg_right h
        (show 0 ≤ ((r:ℝ)+4)*((sylProduct j:ℝ)^(r+2)*(sylProduct j:ℝ)) by positivity)
      nlinarith only [hmul]
    have h₂ : ((r:ℝ)+4)*2^(r+1)*(sylProduct j:ℝ) ≤ ((sylProduct k:ℝ)+1)^2 := by
      have hkr : (r:ℝ) ≤ k := by exact_mod_cast hr
      have hpow : (2:ℝ)^(r+1) ≤ 2^(k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hleft := mul_le_mul (show (r:ℝ)+4 ≤ (k:ℝ)+4 by linarith) hpow
        (by positivity) (by positivity)
      have hm := hleft.trans (exponential_bound (by omega : 4 ≤ k))
      have hdj := sylProduct_ge (show j ≤ k by omega)
      have ht := mul_le_mul hm (show (sylProduct j:ℝ) ≤ (sylProduct k:ℝ)+1 by linarith)
        (by positivity) (by positivity)
      simpa [pow_two] using ht
    rw [show k+1-j=r+1 by dsimp [r]; omega]
    refine h₁.trans ((mul_le_mul h₀ h₂ (by positivity) (by positivity)).trans_eq ?_)
    push_cast [sylProduct]
    ring

private lemma endpoint_bound {k : ℕ} (hk : 3 ≤ k) {j : ℕ} (hj : j ≤ k) :
    (3/8 : ℝ)*remainder k^2 ≤ prefixProd (capFrac k) j *
      (capRem k j / ((k-j : ℕ)+3 : ℝ))^(k+1-j) := by
  rcases eq_or_lt_of_le hj with heq | hlt
  · subst j
    rw [cap_prod_last (by omega), cap_rem_last,
      show k+1-k=1 by omega, Nat.sub_self, pow_one]
    push_cast
    have hp := remainder_pos k
    have hs := remainder_small (show 2 ≤ k-1 by omega)
    have hedge : 0 ≤ 7/18*(1-remainder (k-1)/6) - (3/8 : ℝ) := by linarith
    nlinarith [mul_nonneg hedge (sq_nonneg (remainder k))]
  · rw [cap_prod_early hlt, cap_rem_early hlt, show k+1-j=(k-j)+1 by omega]
    let r := k-j
    have hD : 0 < (sylProduct k:ℝ) := Nat.cast_pos.mpr (sylProduct_pos k)
    have he : remainder j * (remainder j / ((r:ℝ)+3))^(r+1) = 1 / plateauValue j r := by
      simp only [remainder, plateauValue, div_pow, one_pow]
      rw [div_div, one_div_mul_one_div, pow_succ (sylProduct j:ℝ) (r+1)]
      ring
    change (3/8 : ℝ)*remainder k^2 ≤ remainder j * (remainder j / ((r:ℝ)+3))^(r+1)
    rw [he]
    have hb := plateau_value_bound hk hlt
    refine le_trans ?_ (one_div_le_one_div_of_le (by
      unfold plateauValue
      have := sylProduct_pos j
      positivity) hb)
    rw [remainder, div_pow, one_pow]
    field_simp
    nlinarith

private def qsum (d : ℕ → ℕ) (m : ℕ) : ℚ := ∑ i ∈ range m, 1 / (d i : ℚ)

private lemma real_sum (d : ℕ → ℕ) (m : ℕ) :
    (qsum d m : ℝ) = prefixSum (unitFrac d) m := by
  simp [qsum, prefixSum, unitFrac]

private lemma numerator_eq {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q) :
    ((p:ℚ)/q).num = p := by
  simpa using Rat.num_div_eq_of_coprime (a := (p:ℤ)) (b := (q:ℤ))
    (by exact_mod_cast hq) (by simpa using hc)

private lemma numerator_bound {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {k p q : ℕ}
    (hq : 0 < q) (hp : 0 < p) (hc : p.Coprime q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1)) :
    (p:ℝ) * prefixProd (unitFrac d) (k+1) ≤ 1 := by
  let m := k+2
  let D : ℕ := ∏ i ∈ range m, d i
  have hD : 0 < D := Finset.prod_pos (fun i _ => hd i)
  obtain ⟨z, hz⟩ := common_denominator d hd m
  have hz' : (p:ℚ)/q = (z:ℚ)/(D:ℚ) := by
    change 1-qsum d m = (z:ℚ) * ∏ i ∈ range m, (1:ℚ)/d i at hz
    rw [show (p:ℚ)/q = 1-qsum d m by linarith [he], hz, div_eq_mul_inv]
    congr 1
    simp [D, one_div, prod_inv_distrib]
  have hdiv : q ∣ D := by
    have hn := Rat.den_dvd z (D:ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← hz'] at hn
    have hden : (((p:ℚ)/q).den : ℤ) = q := by
      simpa using Rat.den_div_eq_of_coprime (a := (p:ℤ)) (b := (q:ℤ))
        (by exact_mod_cast hq) (by simpa using hc)
    rw [hden] at hn
    exact_mod_cast hn
  have hqD : (q:ℝ) ≤ D := by exact_mod_cast Nat.le_of_dvd hD hdiv
  have hP : prefixProd (unitFrac d) m = 1/(D:ℝ) := by
    simp [prefixProd, unitFrac, D, one_div, prod_inv_distrib]
  have hrr : (p:ℝ)/q ≤ unitFrac d (k+1) := by
    simpa [unitFrac] using (Rat.cast_le (K := ℝ)).mpr hr
  have hpq : 0 ≤ (p:ℝ)/q := by positivity
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hD0 : (0:ℝ) < D := by exact_mod_cast hD
  have hlast := unitFrac_pos hd (k+1)
  have h : (p:ℝ) * prefixProd (unitFrac d) m ≤ unitFrac d (k+1) := by
    rw [hP, mul_one_div]
    calc
      (p:ℝ)/D ≤ (p:ℝ)/q := div_le_div_of_nonneg_left (by positivity) hq0 hqD
      _ ≤ _ := hrr
  rw [show m = k+1+1 by rfl, prod_succ, ← mul_assoc] at h
  apply (mul_le_mul_iff_right₀ hlast).mp
  rw [mul_one, mul_comm]
  exact h

private lemma weighted_tail {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k p q : ℕ} (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1)) :
    1 ≤ prefixSum (unitFrac d) k + 3*unitFrac d k := by
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [real_sum, show k+2=k+1+1 by rfl, sum_succ, sum_succ] at he'
  have hr' : (p:ℝ)/q ≤ unitFrac d (k+1) := by
    simpa [unitFrac] using (Rat.cast_le (K := ℝ)).mpr hr
  have hstep := unitFrac_anti hd hm (show k ≤ k+1 by omega)
  linarith

private lemma partial_lt {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) {k p q : ℕ}
    (hp : 0 < p) (hq : 0 < q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) {j : ℕ} (hj : j ≤ k+2) :
    prefixSum (unitFrac d) j < 1 := by
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [real_sum] at he'
  have hpos : (0:ℝ) < (p:ℝ)/q := by positivity
  have hm := prefixSum_mono (fun i => (unitFrac_pos hd i).le) hj
  linarith

private lemma bad_upper {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {k p q : ℕ} (hk : 3 ≤ k) (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1))
    (hbad : ∃ i < k, d i ≠ sylvester i) :
    (p:ℝ) ≤ (8/3 : ℝ)*(sylProduct k:ℝ)^2 := by
  let W := prefixSum (unitFrac d) k + 3*unitFrac d k
  have hW : 1 ≤ W := weighted_tail hd hm he hr
  have hW0 : 0 < W := by linarith
  let x := fun i => unitFrac d i / W
  have hx : ∀ i, x i ≤ unitFrac d i := by
    intro i
    apply (div_le_iff₀ hW0).mpr
    simpa using mul_le_mul_of_nonneg_left hW (unitFrac_pos hd i).le
  have hsum : prefixSum x k + 3*x k = 1 := by
    have hs : prefixSum x k = prefixSum (unitFrac d) k / W := by
      unfold prefixSum x
      simp only [Finset.sum_div]
    rw [hs]
    dsimp [x]
    rw [show prefixSum (unitFrac d) k / W + 3*(unitFrac d k/W) = W/W by
      dsimp only [W]; ring]
    exact div_self hW0.ne'
  have hpos : ∀ i, 0 < x i := fun i => div_pos (unitFrac_pos hd i) hW0
  have hlower : (3/8 : ℝ)*remainder k^2 ≤ prefixProd x (k+1) := by
    apply plateau_bound (R := capRem k) (fun i j hij =>
      div_le_div_of_nonneg_right (unitFrac_anti hd hm hij) hW0.le) hpos
    · rw [cap_rem_early (by omega), remainder_zero]
    · exact fun i _ => cap_rem_pos k i
    · exact fun i hi => cap_rem_dec hk hi
    · have := remainder_pos k
      positivity
    · intro j hj
      have h := partial_lt hd hp hq he (j := j) (by omega)
      refine (sum_le_sum (fun i _ => hx i)).trans ?_
      rcases eq_or_lt_of_le hj with rfl | hj
      · rw [cap_rem_last]; exact syl_gap hd hm hk h hbad
      · rw [cap_rem_early hj]; exact syl_caps hd hm h
    · exact hsum
    · exact fun j hj => endpoint_bound hk hj
  have hprod : prefixProd x (k+1) ≤ prefixProd (unitFrac d) (k+1) :=
    Finset.prod_le_prod (fun i _ => (hpos i).le) (fun i _ => hx i)
  have hu := numerator_bound hd hq hp hc he hr
  have hp0 : (0:ℝ) ≤ p := by positivity
  have hh := (mul_le_mul_of_nonneg_left (hlower.trans hprod) hp0).trans hu
  have hD : (0:ℝ) < sylProduct k := Nat.cast_pos.mpr (sylProduct_pos k)
  rw [remainder] at hh
  field_simp at hh ⊢
  nlinarith

private def candidateDen (k a b : ℕ) (i : ℕ) : ℕ :=
  if i < k then sylvester i else if i = k then a else b

private lemma syl_mono : Monotone sylvester := by
  intro i j hij
  rw [syl_eq, syl_eq]
  exact Nat.add_le_add_right (sylProduct_mono hij) 1

private lemma candidate {k a b p q : ℕ} (ha : sylProduct k+1 ≤ a) (hb : a ≤ b)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hr : (p:ℝ)/q ≤ 1/(b:ℝ))
    (he : 1/(a:ℝ) + 1/(b:ℝ) + (p:ℝ)/q = remainder k) :
    IsExpansion (k+3) (fun i => candidateDen k a b i) p q := by
  let d := candidateDen k a b
  have ha0 : 0 < a := by omega
  have hd : ∀ i, 0 < d i := by
    intro i
    dsimp [d, candidateDen]
    split
    · rw [syl_eq]; omega
    · split <;> omega
  have hm : Monotone d := by
    intro i j hij
    dsimp [d, candidateDen]
    split <;> rename_i hi
    · split <;> rename_i hj
      · exact syl_mono hij
      · have h := (syl_mono hi.le).trans (by simpa [syl_eq] using ha)
        split <;> omega
    · rw [if_neg (by omega : ¬ j < k)]
      split <;> split <;> omega
  have hlast : (p:ℚ)/q ≤ 1 / (d (k+1) : ℚ) := by
    have h : d (k+1) = b := by simp [d, candidateDen]
    rw [h]
    exact (Rat.cast_le (K := ℝ)).mp (by simpa using hr)
  have hs : prefixSum (unitFrac d) k = 1-remainder k := by
    refine (sum_congr' (y := unitFrac sylvester) (fun i hi => ?_)).trans (syl_sum k)
    simp [unitFrac, d, candidateDen, hi]
  have hsum : qsum d (k+2) + (p:ℚ)/q = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    rw [real_sum, show k+2=k+1+1 by rfl, sum_succ, sum_succ, hs]
    have e₁ : unitFrac d k = 1/(a:ℝ) := by simp [unitFrac, d, candidateDen]
    have e₂ : unitFrac d (k+1) = 1/(b:ℝ) := by simp [unitFrac, d, candidateDen]
    rw [e₁, e₂]
    linarith
  refine ⟨fun i => hd _, fun _ _ hi => hm hi, hp, hq, hc, ?_, ?_⟩
  · intro i
    apply hlast.trans
    apply one_div_le_one_div_of_le (by exact_mod_cast hd i)
    exact_mod_cast hm (show (i:ℕ) ≤ k+1 by have := i.isLt; omega)
  · rw [Fin.sum_univ_eq_sum_range (fun i => (1:ℚ)/d i)]
    exact hsum

private lemma syl_mod_five (k : ℕ) : sylProduct k % 5 = 1 ∨ sylProduct k % 5 = 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sylProduct, Nat.mul_mod, Nat.add_mod]
    rcases ih with h | h <;> simp [h]

private lemma syl_six_dvd {k : ℕ} (hk : 2 ≤ k) : 6 ∣ sylProduct k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih => exact dvd_mul_of_dvd_left ih _

private lemma frac_coprime {D a b : ℤ} (hDa : IsCoprime D a) (hDb : IsCoprime D b)
    (hab : IsCoprime a b) : IsCoprime (a*b-D*(a+b)) (D*a*b) := by
  have hD : IsCoprime (a*b-D*(a+b)) D := by
    simpa only [IsCoprime.sub_mul_left_left_iff] using hDa.symm.mul_left hDb.symm
  have ha : IsCoprime (a*b-D*(a+b)) a := by
    rw [show a*b-D*(a+b) = -(D*b)+a*(b-D) by ring]
    exact (hDa.mul_left hab.symm).neg_left.add_mul_left_left _
  have hb : IsCoprime (a*b-D*(a+b)) b := by
    rw [show a*b-D*(a+b) = -(D*a)+b*(a-D) by ring]
    exact (hDb.mul_left hab).neg_left.add_mul_left_left _
  exact (hD.mul_right ha).mul_right hb

private lemma large_candidate {k : ℕ} (hk : 3 ≤ k) :
    ∃ (y : Fin (k+2) → ℕ) (p q : ℕ), IsExpansion (k+3) y p q ∧
      (8/3 : ℝ)*(sylProduct k:ℝ)^2 < (p:ℝ) := by
  let D : ℕ := sylProduct k
  let a : ℕ := 3*D-5
  let b : ℕ := 3*D+1
  let p : ℕ := 3*D^2-8*D-5
  let q : ℕ := D*a*b
  have hD : 42 ≤ D := sylProduct_mono hk
  have hDr : (42:ℝ) ≤ D := by exact_mod_cast hD
  have hDi : (42:ℤ) ≤ D := by exact_mod_cast hD
  have ha : D+1 ≤ a := by dsimp [a]; omega
  have hb : a ≤ b := by dsimp [a, b]; omega
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hp0 : 0 < p := by
    dsimp [p]
    have h := Nat.mul_le_mul_right D hD
    have he : D^2 = 42*D + (D-42)*D := by
      rw [← add_mul, Nat.add_sub_of_le hD, pow_two]
    rw [he]
    omega
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hai : (a:ℤ) = 3*(D:ℤ)-5 := by
    dsimp [a]; push_cast [show 5 ≤ 3*D by omega]; ring
  have hbi : (b:ℤ) = 3*(D:ℤ)+1 := by simp [b]
  have hpi : (p:ℤ) = 3*(D:ℤ)^2-8*(D:ℤ)-5 := by
    have h₁ : 8*D ≤ 3*D^2 := by nlinarith [Nat.mul_le_mul_right D hD]
    have h₂ : 5 ≤ 3*D^2-8*D := by omega
    dsimp [p]
    push_cast [h₁, h₂]
    ring
  have hqi : (q:ℤ) = (D:ℤ)*(a:ℤ)*(b:ℤ) := by simp [q]
  have hDa : IsCoprime (D:ℤ) (a:ℤ) := by
    rw [hai, IsCoprime.mul_sub_right_right_iff, Int.isCoprime_iff_nat_coprime]
    change D.Coprime 5
    have hm := syl_mod_five k
    change D % 5 = 1 ∨ D % 5 = 2 at hm
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]
    rcases hm with h | h <;> rw [h] <;> decide
  have hDb : IsCoprime (D:ℤ) (b:ℤ) := by
    rw [hbi, IsCoprime.mul_add_right_right_iff]
    exact isCoprime_one_right
  have hab : IsCoprime (a:ℤ) (b:ℤ) := by
    have h₆ : 6 ∣ D := syl_six_dvd (by omega)
    obtain ⟨z, hz⟩ := h₆
    have hz' : (D:ℤ) = 6*(z:ℤ) := by exact_mod_cast hz
    have h : IsCoprime (a:ℤ) (6:ℤ) := by
      refine ⟨1, 1-3*(z:ℤ), ?_⟩
      rw [hai, hz']
      ring
    have he : (b:ℤ) = 6+(a:ℤ)*1 := by rw [hai, hbi]; ring
    exact he ▸ h.add_mul_left_right 1
  have hc : p.Coprime q := by
    have hh := frac_coprime hDa hDb hab
    have hh' : (p:ℤ) = (a:ℤ)*(b:ℤ)-(D:ℤ)*((a:ℤ)+(b:ℤ)) := by
      rw [hai, hbi, hpi]; ring
    rw [← hh', ← hqi, Int.isCoprime_iff_nat_coprime] at hh
    simpa using hh
  have har : (a:ℝ) = 3*(D:ℝ)-5 := by exact_mod_cast hai
  have hbr : (b:ℝ) = 3*(D:ℝ)+1 := by exact_mod_cast hbi
  have hpr : (p:ℝ) = 3*(D:ℝ)^2-8*(D:ℝ)-5 := by exact_mod_cast hpi
  have hqr : (q:ℝ) = (D:ℝ)*(a:ℝ)*(b:ℝ) := by simp [q]
  have hprod : (p:ℝ) = (a:ℝ)*(b:ℝ)-(D:ℝ)*((a:ℝ)+(b:ℝ)) := by
    rw [har, hbr, hpr]; ring
  have hDr0 : (0:ℝ) < D := by linarith
  have har0 : (0:ℝ) < a := by exact_mod_cast ha0
  have hbr0 : (0:ℝ) < b := by exact_mod_cast hb0
  have hqr0 : (0:ℝ) < q := by exact_mod_cast hq0
  refine ⟨fun i => candidateDen k a b i, p, q, candidate ha hb hp0 hq0 hc ?_ ?_, ?_⟩
  · apply (div_le_div_iff₀ hqr0 hbr0).mpr
    rw [hqr, one_mul]
    apply mul_le_mul_of_nonneg_right _ hbr0.le
    rw [hpr, har]
    nlinarith
  · change 1/(a:ℝ) + 1/(b:ℝ) + (p:ℝ)/q = 1/(D:ℝ)
    rw [hqr, hprod]
    field_simp
    ring
  · change (8/3 : ℝ)*(D:ℝ)^2 < (p:ℝ)
    rw [hpr]
    nlinarith [mul_nonneg (show 0 ≤ (D:ℝ)-42 by linarith) hDr0.le]

private lemma denominator_bound {d : ℕ → ℕ} (hd : ∀ j, 0 < d j) (hm : Monotone d)
    {k p q i B : ℕ} {c : ℝ} (hi : i < k+2) (hc : 0 < c)
    (he : qsum d (k+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (k+1))
    (hR : c ≤ 1-prefixSum (unitFrac d) i) (hB : ((k+3-i : ℕ):ℝ) ≤ c*B) :
    d i ≤ B := by
  let x := unitFrac d
  have htail : prefixSum x (k+2) ≤ prefixSum x i + ((k+2-i : ℕ):ℝ)*x i := by
    have hsum : prefixSum x (k+2) = prefixSum x i + ∑ j ∈ range (k+2-i), x (i+j) := by
      unfold prefixSum
      conv_lhs => rw [← Nat.add_sub_of_le hi.le, sum_range_add]
    rw [hsum]
    have ht : (∑ j ∈ range (k+2-i), x (i+j)) ≤ ∑ j ∈ range (k+2-i), x i := by
      apply sum_le_sum
      intro j _
      exact unitFrac_anti hd hm (by omega)
    simpa only [sum_const, card_range, nsmul_eq_mul] using add_le_add_right ht (prefixSum x i)
  have he' := congrArg (fun a : ℚ => (a : ℝ)) he
  push_cast at he'
  rw [real_sum] at he'
  have hr' : (p:ℝ)/q ≤ unitFrac d (k+1) := by
    simpa [unitFrac] using (Rat.cast_le (K := ℝ)).mpr hr
  have hlast := unitFrac_anti hd hm (show i ≤ k+1 by omega)
  have hcast : ((k+3-i : ℕ):ℝ) = ((k+2-i : ℕ):ℝ)+1 := by
    rw [show k+3-i=(k+2-i)+1 by omega, Nat.cast_add, Nat.cast_one]
  have hcd : c ≤ ((k+3-i : ℕ):ℝ)/(d i:ℝ) := by
    rw [hcast, add_div, ← unitFrac, ← mul_one_div, ← unitFrac]
    change c ≤ ((k+2-i : ℕ):ℝ)*x i + x i
    linarith
  have hdi : (0:ℝ) < d i := by exact_mod_cast hd i
  have hmul := ((le_div_iff₀ hdi).mp hcd).trans hB
  have hh : (d i : ℝ) ≤ (B : ℝ) := (mul_le_mul_iff_right₀ hc).mp hmul
  exact_mod_cast hh

private lemma reciprocal_le {d : ℕ → ℕ} {a i : ℕ} (ha : 0 < a) (h : a ≤ d i) :
    unitFrac d i ≤ 1/(a:ℝ) :=
  one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma first_ge_two {d : ℕ → ℕ} (hd : ∀ i, 0 < d i)
    (h : prefixSum (unitFrac d) 1 < 1) : 2 ≤ d 0 := by
  by_contra! hn
  have he : d 0 = 1 := by have := hd 0; omega
  norm_num [sum_succ, unitFrac, he] at h

private def remFour (a b c : ℕ) : ℚ :=
  1 - (1/(a:ℚ)+1/(b:ℚ)+1/(c:ℚ))

private def remFive (a b c e : ℕ) : ℚ :=
  1 - (1/(a:ℚ)+1/(b:ℚ)+1/(c:ℚ)+1/(e:ℚ))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private lemma four_check : ∀ (a : Fin 5) (b c : Fin 7),
    3 ≤ a.val → a.val ≤ b.val → b.val ≤ c.val →
    0 < remFour a b c → remFour a b c ≤ 1/(c.val:ℚ) →
    (remFour a b c).num < 5 := by
  decide +kernel

private def fourDen (a b c e : ℕ) : ℕ := a*b*c*e

private def fourSub (a b c e : ℕ) : ℕ := b*c*e+a*c*e+a*b*e+a*b*c

private def checkFive (a b c e : ℕ) : Bool :=
  if 2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ e ∧ (a ≠ 2 ∨ b ≠ 3) then
    let D := fourDen a b c e
    let N := D-fourSub a b c e
    if 0 < N ∧ N*e ≤ D then decide (N / D.gcd N < 59) else true
  else true

private def checkRow (a b : ℕ) : Bool :=
  (List.range 13).all fun c => (List.range 41).all (checkFive a b c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private lemma check_rows (a : Fin 6) (b : Fin 9) : checkRow a b = true := by
  fin_cases a <;> fin_cases b <;> decide +kernel

private lemma five_check (a : Fin 6) (b : Fin 9) (c : Fin 13) (e : Fin 41)
    (h₀ : 2 ≤ a.val) (h₁ : a.val ≤ b.val) (h₂ : b.val ≤ c.val)
    (h₃ : c.val ≤ e.val) (hb : a.val ≠ 2 ∨ b.val ≠ 3)
    (hr : 0 < remFive a b c e) (hs : remFive a b c e ≤ 1/(e.val:ℚ)) :
    (remFive a b c e).num < 59 := by
  let D := fourDen a b c e
  let S := fourSub a b c e
  let N := D-S
  have ha : (0:ℚ) < (a.val:ℚ) := by exact_mod_cast (show 0 < a.val by omega)
  have hb₀ : (0:ℚ) < (b.val:ℚ) := by exact_mod_cast (show 0 < b.val by omega)
  have hc : (0:ℚ) < (c.val:ℚ) := by exact_mod_cast (show 0 < c.val by omega)
  have he : (0:ℚ) < (e.val:ℚ) := by exact_mod_cast (show 0 < e.val by omega)
  have hD : 0 < D := by
    dsimp [D, fourDen]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hDq : (0:ℚ) < D := Nat.cast_pos.mpr hD
  have hrem : remFive a b c e = ((D:ℚ)-(S:ℚ))/(D:ℚ) := by
    simp only [remFive, D, S, fourDen, fourSub, Nat.cast_add, Nat.cast_mul]
    field_simp
  have hsD : S < D := by
    rw [hrem] at hr
    have h := (lt_div_iff₀ hDq).mp hr
    have hh : (S:ℚ) < D := by linarith
    exact_mod_cast hh
  have hrem' : remFive a b c e = (N:ℚ)/D := by
    rw [hrem]
    simp [N, Nat.cast_sub hsD.le]
  have hN : 0 < N := Nat.sub_pos_of_lt hsD
  have hNe : N*e.val ≤ D := by
    rw [hrem'] at hs
    have h := (div_le_div_iff₀ hDq he).mp hs
    have hh : (N:ℚ)*(e.val:ℚ) ≤ D := by simpa using h
    exact_mod_cast hh
  have hbool := List.all_eq_true.mp (check_rows a b) c.val (List.mem_range.mpr c.isLt)
  have hbool' := List.all_eq_true.mp hbool e.val (List.mem_range.mpr e.isLt)
  have hn : N / D.gcd N < 59 := by
    simp only [checkFive, h₀, h₁, h₂, h₃, hb, and_self, if_true] at hbool'
    change (if 0 < N ∧ N*e.val ≤ D then decide (N / D.gcd N < 59) else true) = true at hbool'
    simpa [hN, hNe] using hbool'
  rw [hrem']
  have hnum : ((N:ℚ)/(D:ℚ)).num = ((N / D.gcd N : ℕ):ℤ) := by
    rw [show (N:ℚ)/(D:ℚ) = Rat.divInt (N:ℤ) (D:ℤ) by simp [Rat.divInt_eq_div],
      Rat.divInt_ofNat, Rat.num_mkRat, if_neg hD.ne']
    simp
  rw [hnum]
  exact_mod_cast hn

private lemma small_four {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (1+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (1+1))
    (hbad : ∃ i < 1, d i ≠ sylvester i) :
    p < 5 := by
  have hd0 := first_ge_two hd (partial_lt hd hp hq he (j := 1) (by decide))
  have hd0' : 3 ≤ d 0 := by
    obtain ⟨i, hi, hb⟩ := hbad
    have h : i = 0 := by omega
    subst i
    change d 0 ≠ 2 at hb
    omega
  have ht (i : ℕ) : unitFrac d i ≤ 1/3 :=
    reciprocal_le (by decide : 0 < 3) (hd0'.trans (hm (Nat.zero_le i)))
  have h0 : d 0 ≤ 4 := denominator_bound hd hm (i := 0) (c := 1)
    (by decide) (by norm_num) he hr (by simp) (by norm_num)
  have h1 : d 1 ≤ 6 := denominator_bound hd hm (i := 1) (c := 1/2)
    (by decide) (by norm_num) he hr (by rw [sum_succ]; simp only [sum_zero]; linarith [ht 0]) (by norm_num)
  have h2 : d 2 ≤ 6 := denominator_bound hd hm (i := 2) (c := 1/3)
    (by decide) (by norm_num) he hr
    (by rw [sum_succ, sum_succ]; simp only [sum_zero]; linarith [ht 0, ht 1])
    (by norm_num)
  have hrem : remFour (d 0) (d 1) (d 2) = (p:ℚ)/q := by
    simp only [qsum, sum_range_succ, range_zero, sum_empty, zero_add] at he
    unfold remFour
    linarith
  have h := four_check ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩
    hd0' (hm (by decide)) (hm (by decide))
    (by rw [hrem]; positivity) (by rw [hrem]; exact hr)
  change (remFour (d 0) (d 1) (d 2)).num < 5 at h
  rw [hrem, numerator_eq hq hc] at h
  exact_mod_cast h

private lemma small_five {d : ℕ → ℕ} (hd : ∀ i, 0 < d i) (hm : Monotone d)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (he : qsum d (2+2) + (p:ℚ)/q = 1) (hr : (p:ℚ)/q ≤ 1/d (2+1))
    (hbad : ∃ i < 2, d i ≠ sylvester i) :
    p < 59 := by
  have ht (i : ℕ) (hi : i ≤ 4) : prefixSum (unitFrac d) i < 1 :=
    partial_lt hd hp hq he hi
  have hd0 := first_ge_two hd (ht 1 (by decide))
  have hd01 : d 0 ≠ 2 ∨ d 1 ≠ 3 := by
    by_contra! hh
    obtain ⟨i, hi, hb⟩ := hbad
    interval_cases i
    · exact hb hh.1
    · exact hb hh.2
  have h0 : d 0 ≤ 5 := denominator_bound hd hm (i := 0) (c := 1)
    (by decide) (by norm_num) he hr (by simp) (by norm_num)
  have h1 : d 1 ≤ 8 := denominator_bound hd hm (i := 1) (c := 1/2)
    (by decide) (by norm_num) he hr
    (by rw [sum_succ]; simp only [sum_zero]; linarith [reciprocal_le (by decide : 0 < 2) hd0])
    (by norm_num)
  have hR : 1/4 ≤ 1-prefixSum (unitFrac d) 2 ∧ 1/20 ≤ 1-prefixSum (unitFrac d) 3 := by
    by_cases hfirst : d 0 = 2
    · have hsecond : 4 ≤ d 1 := by
        have hbad' : d 1 ≠ sylvester 1 := hd01.resolve_left (not_not_intro hfirst)
        exact deviation hd (fun i hi => by
          have : i=0 := by omega
          subst i; exact hfirst) hbad' (ht 2 (by decide))
      have hthird : 5 ≤ d 2 := by
        by_contra! hf
        have h' : d 1 = 4 ∧ d 2 = 4 := by have := hm (show 1 ≤ 2 by decide); omega
        have hu := ht 3 (by decide)
        norm_num [sum_succ, unitFrac, hfirst, h'.1, h'.2] at hu
      have ha : unitFrac d 0 = 1/2 := by norm_num [unitFrac, hfirst]
      have hb := reciprocal_le (by decide : 0 < 4) hsecond
      have hc := reciprocal_le (by decide : 0 < 5) hthird
      constructor <;> simp only [sum_succ, sum_zero, zero_add] <;> norm_num at * <;> linarith
    · have hfirst' : 3 ≤ d 0 := by omega
      have hthird : 4 ≤ d 2 := by
        by_contra! hf
        have h' : d 0 = 3 ∧ d 1 = 3 ∧ d 2 = 3 := by
          have := hm (show 0 ≤ 1 by decide)
          have := hm (show 1 ≤ 2 by decide)
          omega
        have hu := ht 3 (by decide)
        norm_num [sum_succ, unitFrac, h'.1, h'.2.1, h'.2.2] at hu
      have ha := reciprocal_le (by decide : 0 < 3) hfirst'
      have hb := reciprocal_le (by decide : 0 < 3) (hfirst'.trans (hm (show 0 ≤ 1 by decide)))
      have hc := reciprocal_le (by decide : 0 < 4) hthird
      constructor <;> simp only [sum_succ, sum_zero, zero_add] <;> norm_num at * <;> linarith
  have h2 : d 2 ≤ 12 := denominator_bound hd hm (i := 2) (c := 1/4)
    (by decide) (by norm_num) he hr hR.1 (by norm_num)
  have h3 : d 3 ≤ 40 := denominator_bound hd hm (i := 3) (c := 1/20)
    (by decide) (by norm_num) he hr hR.2 (by norm_num)
  have hrem : remFive (d 0) (d 1) (d 2) (d 3) = (p:ℚ)/q := by
    simp only [qsum, sum_range_succ, range_zero, sum_empty, zero_add] at he
    unfold remFive
    linarith
  have h := five_check ⟨d 0, by omega⟩ ⟨d 1, by omega⟩ ⟨d 2, by omega⟩ ⟨d 3, by omega⟩
    hd0 (hm (by decide)) (hm (by decide)) (hm (by decide)) hd01
    (by rw [hrem]; positivity) (by rw [hrem]; exact hr)
  change (remFive (d 0) (d 1) (d 2) (d 3)).num < 59 at h
  rw [hrem, numerator_eq hq hc] at h
  exact_mod_cast h

private lemma solve {k : ℕ} (hk : 1 ≤ k) (x : Fin (k+2) → ℕ) (p q : ℕ)
    (hx : IsExpansion (k+3) x p q)
    (hmax : ∀ (y : Fin (k+2) → ℕ) (p' q' : ℕ), IsExpansion (k+3) y p' q' → p' ≤ p)
    (i : Fin (k+2)) (hi : i.val < k) : x i = sylvester i.val := by
  obtain ⟨hpos, hmono, hp, hq, hc, hlast, hsum⟩ := hx
  let d (j : ℕ) := x ⟨min j (k+1), by have := min_le_right j (k+1); omega⟩
  have hd : ∀ j, 0 < d j := fun j => hpos _
  have hm : Monotone d := fun _ _ h => hmono (min_le_min_right (k+1) h)
  have hdx (j : Fin (k+2)) : d j = x j := by
    unfold d
    congr 1
    apply Fin.ext
    exact min_eq_left (by have := j.isLt; omega)
  have he : qsum d (k+2) + (p:ℚ)/q = 1 := by
    unfold qsum
    rw [← Fin.sum_univ_eq_sum_range (fun j => (1:ℚ)/d j)]
    convert hsum using 2
    exact Finset.sum_congr rfl fun j _ => congrArg (fun z : ℕ => (1:ℚ)/z) (hdx j)
  have hr : (p:ℚ)/q ≤ 1/d (k+1) := by
    have h := hlast ⟨k+1, by omega⟩
    simpa [d] using h
  by_contra h
  have hbad : ∃ j < k, d j ≠ sylvester j := ⟨i, hi, by simpa only [hdx] using h⟩
  by_cases hk3 : 3 ≤ k
  · have hu := bad_upper hd hm hk3 hp hq hc he hr hbad
    obtain ⟨y, p', q', hy, hp'⟩ := large_candidate hk3
    have hle : (p':ℝ) ≤ p := by exact_mod_cast hmax y p' q' hy
    linarith
  · by_cases hk1 : k = 1
    · subst k
      have hu := small_four hd hm hp hq hc he hr hbad
      have hy := candidate (k := 1) (a := 3) (b := 11) (p := 5) (q := 66)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num [remainder, sylProduct])
      exact (not_le_of_gt hu) (hmax _ _ _ hy)
    · have hk2 : k = 2 := by omega
      subst k
      have hu := small_five hd hm hp hq hc he hr hbad
      have hy := candidate (k := 2) (a := 11) (b := 25) (p := 59) (q := 1650)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num [remainder, sylProduct])
      exact (not_le_of_gt hu) (hmax _ _ _ hy)

end Proof_S_oeis_a091457

theorem OMA.solution : type_of% @OMA.S_oeis_a091457.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k+3 := ⟨n-3, by omega⟩
  exact Proof_S_oeis_a091457.solve (by omega)
