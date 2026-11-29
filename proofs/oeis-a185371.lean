import OMAStatements.S_oeis_a185371

/-!
# Proof of OEIS A185371 Claims

We prove both parts of `OMA.S_oeis_a185371.main`:
1. For `n > 3`, `prime n / 2 < a n < prime n` in `ℚ`, using an explicit
   Chebyshev `12`-factorial identity for a prime gap in `(m, 15 * m / 8]`
   when `m ≥ 20736`, a verified prime chain covering `[19, 27259]`, and
   exact evaluation for `n = 4, 5, 6`.
2. Under Cramér's hypothesis `prime (n + 1) - prime n ≤ C * log (prime n) ^ 2`,
   we bound `prime (n + 1) ≤ (n + 1) ^ 2` for `n ≥ 400` via `Chebyshev.pi_ge`
   and deduce `prime n - a n ≤ (1 + 16 * C) * log n ^ 2`.
-/

namespace A185371Proof

open Chebyshev Finset OMA.S_oeis_a185371
open scoped ArithmeticFunction Nat.Prime

private noncomputable def T (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊, Real.log n

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 0 < d) :
    ⌊x / d⌋₊ = ⌊x⌋₊ / d := by
  rw [Nat.floor_eq_iff (div_nonneg hx (by positivity))]
  have h1 : (⌊x⌋₊ / d : ℕ) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
  have h2 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / d + 1) * d := by
    have hdiv := Nat.div_add_mod ⌊x⌋₊ d
    have hmod := Nat.mod_lt ⌊x⌋₊ hd
    rw [Nat.add_mul, one_mul, mul_comm (⌊x⌋₊ / d) d]
    omega
  have hdpos : (0 : ℝ) < d := by positivity
  constructor
  · rw [le_div_iff₀ hdpos]
    calc
      ((⌊x⌋₊ / d : ℕ) : ℝ) * d = (((⌊x⌋₊ / d * d : ℕ)) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ x := Nat.floor_le hx
  · rw [div_lt_iff₀ hdpos]
    calc
      x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      _ = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (((⌊x⌋₊ / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h2
      _ = ((⌊x⌋₊ / d : ℕ) + 1 : ℝ) * d := by push_cast; rfl

private lemma filter_dvd_Ioc {N d : ℕ} (hd : 0 < d) :
    (Ioc 0 N).filter (d ∣ ·) = (Ioc 0 (N / d)).image (d * ·) := by
  ext n
  simp only [mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨⟨hn0, hnN⟩, k, rfl⟩
    refine ⟨k, ⟨Nat.pos_of_ne_zero (fun hk => by simp [hk] at hn0), ?_⟩, rfl⟩
    rw [Nat.le_div_iff_mul_le hd, mul_comm]
    exact hnN
  · rintro ⟨k, ⟨hk0, hkN⟩, rfl⟩
    refine ⟨⟨Nat.mul_pos hd hk0, ?_⟩, k, rfl⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp hkN

private lemma T_eq_sum_vonMangoldt {x : ℝ} (hx : 0 ≤ x) :
    T x = ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * (⌊x / m⌋₊ : ℝ) := by
  unfold T
  have hlog : ∀ n ∈ Ioc 0 ⌊x⌋₊, Real.log n =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, if d ∣ n then Λ d else 0 := by
    intro n hn
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
    have hn0 : 0 < n := (mem_Ioc.mp hn).1
    have hnN : n ≤ ⌊x⌋₊ := (mem_Ioc.mp hn).2
    constructor
    · rintro ⟨hdn, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn0, (Nat.le_of_dvd hn0 hdn).trans hnN⟩, hdn⟩
    · rintro ⟨_, hdn⟩
      exact ⟨hdn, hn0.ne'⟩
  rw [Finset.sum_congr rfl hlog, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := (mem_Ioc.mp hm).1
  rw [← Finset.sum_filter, filter_dvd_Ioc hm0, Finset.sum_image]
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm, Nat.card_Ioc, Nat.sub_zero,
      floor_div_nat hx hm0]
  · intro a _ b _ hab
    exact mul_left_cancel₀ hm0.ne' hab

private noncomputable def S12 (x : ℝ) : ℝ :=
  T x + T (x / 12) - T (x / 2) - T (x / 3) - T (x / 4)

private lemma floor_div_le_floor {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    ⌊x / d⌋₊ ≤ ⌊x⌋₊ :=
  Nat.floor_mono (div_le_self hx (by exact_mod_cast hd))

private lemma T_div_eq_sum_Ioc {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    T (x / d) = ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * ((⌊x / m⌋₊ / d : ℕ) : ℝ) := by
  rw [T_eq_sum_vonMangoldt (div_nonneg hx (by positivity))]
  have hsub : Ioc 0 ⌊x / d⌋₊ ⊆ Ioc 0 ⌊x⌋₊ :=
    Ioc_subset_Ioc_right (floor_div_le_floor hx hd)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hdiv : ⌊x / d / m⌋₊ = ⌊x / m⌋₊ / d := by
      rw [div_div, mul_comm (d : ℝ) (m : ℝ), ← div_div]
      exact floor_div_nat (div_nonneg hx (by positivity)) hd
    rw [hdiv]
  · intro m hm hmnot
    have hmgt : ⌊x / d⌋₊ < m := by
      rw [mem_Ioc] at hm hmnot
      omega
    have hzero : ⌊x / m⌋₊ / d = 0 := by
      rw [← floor_div_nat (div_nonneg hx (by positivity)) hd]
      have hmpos : (0 : ℝ) < m := by
        rw [mem_Ioc] at hm
        exact_mod_cast hm.1
      have hdpos : (0 : ℝ) < d := by positivity
      have hdiv_lt : x / m / d < 1 := by
        rw [div_div, mul_comm (m : ℝ) (d : ℝ), ← div_div, div_lt_one hmpos]
        exact (Nat.lt_floor_add_one (x / d)).trans_le (by exact_mod_cast hmgt)
      exact Nat.floor_eq_zero.mpr hdiv_lt
    simp [hzero]

private noncomputable def g12 (q : ℕ) : ℝ :=
  (q : ℝ) + ((q / 12 : ℕ) : ℝ) - ((q / 2 : ℕ) : ℝ) - ((q / 3 : ℕ) : ℝ) - ((q / 4 : ℕ) : ℝ)

private lemma g12_bounds (q : ℕ) : 0 ≤ g12 q ∧ g12 q ≤ 1 := by
  unfold g12
  have h1 : q / 2 + q / 3 + q / 4 ≤ q + q / 12 := by omega
  have h2 : q + q / 12 ≤ q / 2 + q / 3 + q / 4 + 1 := by omega
  have hr1 : ((q / 2 + q / 3 + q / 4 : ℕ) : ℝ) ≤ (q + q / 12 : ℕ) := by exact_mod_cast h1
  have hr2 : ((q + q / 12 : ℕ) : ℝ) ≤ (q / 2 + q / 3 + q / 4 + 1 : ℕ) := by exact_mod_cast h2
  push_cast at hr1 hr2
  constructor <;> linarith

private lemma g12_eq_one {q : ℕ} (hq1 : 1 ≤ q) (hq4 : q < 4) : g12 q = 1 := by
  unfold g12
  have h : q + q / 12 = q / 2 + q / 3 + q / 4 + 1 := by omega
  have hr : ((q + q / 12 : ℕ) : ℝ) = (q / 2 + q / 3 + q / 4 + 1 : ℕ) := by exact_mod_cast h
  push_cast at hr
  linarith

private lemma S12_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    S12 x = ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * g12 ⌊x / m⌋₊ := by
  unfold S12 g12
  have h1 := T_div_eq_sum_Ioc hx (d := 1) le_rfl
  have h12 := T_div_eq_sum_Ioc hx (d := 12) (by norm_num)
  have h2 := T_div_eq_sum_Ioc hx (d := 2) (by norm_num)
  have h3 := T_div_eq_sum_Ioc hx (d := 3) (by norm_num)
  have h4 := T_div_eq_sum_Ioc hx (d := 4) (by norm_num)
  norm_num at h1 h12 h2 h3 h4
  rw [h1, h12, h2, h3, h4]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private lemma sum_Ioc_split {M N : ℕ} (hMN : M ≤ N) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc 0 N, f m = ∑ m ∈ Ioc 0 M, f m + ∑ m ∈ Ioc M N, f m := by
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le M) hMN, Finset.sum_union]
  refine Finset.disjoint_left.mpr fun m h1 h2 => ?_
  simp only [mem_Ioc] at h1 h2
  omega

private lemma S12_bounds {x : ℝ} (hx : 0 ≤ x) :
    ψ x - ψ (x / 4) ≤ S12 x ∧ S12 x ≤ ψ x := by
  rw [S12_eq_sum hx]
  constructor
  · have hsub : ⌊x / 4⌋₊ ≤ ⌊x⌋₊ := floor_div_le_floor hx (by norm_num)
    have hsplit : ψ x = ψ (x / 4) + ∑ m ∈ Ioc ⌊x / 4⌋₊ ⌊x⌋₊, Λ m := by
      unfold Chebyshev.psi
      exact sum_Ioc_split hsub _
    rw [hsplit, add_sub_cancel_left]
    calc
      ∑ m ∈ Ioc ⌊x / 4⌋₊ ⌊x⌋₊, Λ m = 0 + ∑ m ∈ Ioc ⌊x / 4⌋₊ ⌊x⌋₊, Λ m := (zero_add _).symm
      _ ≤ ∑ m ∈ Ioc 0 ⌊x / 4⌋₊, Λ m * g12 ⌊x / m⌋₊ +
            ∑ m ∈ Ioc ⌊x / 4⌋₊ ⌊x⌋₊, Λ m * g12 ⌊x / m⌋₊ := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_nonneg fun m _ =>
              mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (g12_bounds ⌊x / m⌋₊).1
          · refine Finset.sum_le_sum fun m hm => ?_
            rw [mem_Ioc] at hm
            have hq1 : 1 ≤ ⌊x / m⌋₊ := by
              rw [Nat.le_floor_iff (by positivity), Nat.cast_one,
                one_le_div (by exact_mod_cast (by omega : 0 < m))]
              exact (by exact_mod_cast hm.2 : (m : ℝ) ≤ ⌊x⌋₊).trans (Nat.floor_le hx)
            have hq4 : ⌊x / m⌋₊ < 4 := by
              rw [Nat.floor_lt (by positivity), div_lt_iff₀ (by exact_mod_cast (by omega : 0 < m))]
              have hmgt : x / 4 < m := by
                have : (⌊x / 4⌋₊ + 1 : ℕ) ≤ m := hm.1
                exact (Nat.lt_floor_add_one (x / 4)).trans_le (by exact_mod_cast this)
              push_cast
              linarith
            rw [g12_eq_one hq1 hq4]
            simp
      _ = ∑ m ∈ Ioc 0 ⌊x⌋₊, Λ m * g12 ⌊x / m⌋₊ := (sum_Ioc_split hsub _).symm
  · unfold Chebyshev.psi
    refine Finset.sum_le_sum fun m _ => ?_
    nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := m), (g12_bounds ⌊x / m⌋₊).2]

private noncomputable def uFun (x : ℝ) : ℝ := x * Real.log x - x

private lemma uFun_step_le (N : ℕ) : uFun (N + 1) - uFun N ≤ Real.log (N + 1) := by
  unfold uFun
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hlog : Real.log ((N + 1 : ℝ) / N) ≤ (N + 1 : ℝ) / N - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by positivity) hNpos.ne'] at hlog
  have hmul : (N : ℝ) * (Real.log (N + 1) - Real.log N) ≤ 1 := by
    calc
      (N : ℝ) * (Real.log (N + 1) - Real.log N) ≤ N * ((N + 1 : ℝ) / N - 1) :=
        mul_le_mul_of_nonneg_left hlog hNpos.le
      _ = 1 := by field_simp; ring
  linarith

private lemma le_uFun_step (N : ℕ) : Real.log (N + 1) ≤ uFun (N + 2) - uFun (N + 1) := by
  unfold uFun
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hN2 : (0 : ℝ) < N + 2 := by positivity
  have hlog : Real.log ((N + 1 : ℝ) / (N + 2)) ≤ (N + 1 : ℝ) / (N + 2) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hN1.ne' hN2.ne'] at hlog
  have hmul : (1 : ℝ) ≤ (N + 2 : ℝ) * (Real.log (N + 2) - Real.log (N + 1)) := by
    have hcalc : (N + 2 : ℝ) * (Real.log (N + 1) - Real.log (N + 2)) ≤ -1 := by
      calc
        (N + 2 : ℝ) * (Real.log (N + 1) - Real.log (N + 2))
            ≤ (N + 2 : ℝ) * ((N + 1 : ℝ) / (N + 2) - 1) :=
          mul_le_mul_of_nonneg_left hlog hN2.le
        _ = -1 := by field_simp; ring
    linarith
  linarith

private lemma T_nat_bounds (N : ℕ) : uFun N ≤ T N ∧ T N ≤ uFun (N + 1) + 1 := by
  induction N with
  | zero => simp [uFun, T]
  | succ N ih =>
    have hT : T ((N + 1 : ℕ) : ℝ) = T N + Real.log (N + 1) := by
      unfold T
      rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Ioc_succ_top (Nat.zero_le _)]
      push_cast
      rfl
    constructor
    · have h1 := uFun_step_le N
      push_cast at hT ⊢
      linarith [ih.1]
    · have h2 := le_uFun_step N
      push_cast at hT ⊢
      have heq : ((N : ℝ) + 1 + 1) = (N : ℝ) + 2 := by ring
      rw [heq]
      linarith [ih.2]

private lemma uFun_mono_one_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : uFun a ≤ uFun b := by
  unfold uFun
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div ha0.ne' hb0.ne'] at hlog
  have hmul : b - a ≤ b * (Real.log b - Real.log a) := by
    have hcalc : b * (Real.log a - Real.log b) ≤ a - b := by
      calc
        b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
          mul_le_mul_of_nonneg_left hlog hb0.le
        _ = a - b := by field_simp
    linarith
  have hba : 0 ≤ (b - a) * Real.log a := mul_nonneg (by linarith) (Real.log_nonneg ha)
  linarith

private lemma T_bounds {x : ℝ} (hx : 0 ≤ x) :
    uFun x - Real.log (x + 1) ≤ T x ∧ T x ≤ uFun x + Real.log (x + 1) + 1 := by
  by_cases hx1 : x < 1
  · have hfloor : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    have hT : T x = 0 := by unfold T; rw [hfloor]; simp
    rw [hT]
    rcases eq_or_lt_of_le hx with rfl | hx0
    · simp [uFun]
    · constructor
      · have hux : uFun x ≤ 0 := by
          unfold uFun
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hx0.le (Real.log_nonpos hx0.le hx1.le)]
        have hlogx1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        linarith
      · have hinv : Real.log x⁻¹ ≤ x⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_inv] at hinv
        have hmul : x * (-Real.log x) ≤ 1 - x := by
          calc
            x * (-Real.log x) ≤ x * (x⁻¹ - 1) := mul_le_mul_of_nonneg_left hinv hx
            _ = 1 - x := by field_simp
        have hux1 : 0 ≤ uFun x + 1 := by unfold uFun; linarith
        have hlogx1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        linarith
  · push Not at hx1
    set N := ⌊x⌋₊
    have hN1 : (1 : ℝ) ≤ N := by
      have hle : 1 ≤ N := (Nat.le_floor_iff hx).mpr (by exact_mod_cast hx1)
      exact_mod_cast hle
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx
    have hxN1 : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hTN : T x = T N := by unfold T; rw [Nat.floor_natCast]
    have hnat := T_nat_bounds N
    have hstep : uFun (N + 1) - uFun N ≤ Real.log (x + 1) := by
      have h1 := uFun_step_le N
      have h2 : Real.log (N + 1) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
    have hu1 : uFun N ≤ uFun x := uFun_mono_one_le hN1 hNx
    have hu2 : uFun x ≤ uFun (N + 1) := uFun_mono_one_le (by linarith) hxN1
    rw [hTN]
    constructor <;> linarith

private noncomputable def A12 : ℝ := 5 / 6 * Real.log 2 + 1 / 4 * Real.log 3

private lemma uFun_S12_eq {x : ℝ} (hx : 0 ≤ x) :
    uFun x + uFun (x / 12) - uFun (x / 2) - uFun (x / 3) - uFun (x / 4) = A12 * x := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · simp [uFun]
  unfold uFun A12
  rw [Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num),
    Real.log_div hx0.ne' (by norm_num), Real.log_div hx0.ne' (by norm_num)]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 4 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), hlog4]
  rw [hlog4, hlog12]
  ring

private lemma A12_bounds : (0.852 : ℝ) ≤ A12 ∧ A12 ≤ 0.854 := by
  unfold A12
  have h2a := Real.log_two_gt_d9
  have h2b := Real.log_two_lt_d9
  have h3 := abs_le.mp Real.log_three_near_10
  constructor <;> linarith

private lemma S12_approx_bounds {x : ℝ} (hx : 0 ≤ x) :
    (0.852 : ℝ) * x - (5 * Real.log (x + 1) + 3) ≤ S12 x ∧
      S12 x ≤ (0.854 : ℝ) * x + (5 * Real.log (x + 1) + 2) := by
  have b1 := T_bounds hx
  have b12 := T_bounds (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 12))
  have b2 := T_bounds (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 2))
  have b3 := T_bounds (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 3))
  have b4 := T_bounds (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 4))
  have hl12 : Real.log (x / 12 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl2 : Real.log (x / 2 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl3 : Real.log (x / 3 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl4 : Real.log (x / 4 + 1) ≤ Real.log (x + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hA := A12_bounds
  have hu := uFun_S12_eq hx
  unfold S12
  constructor
  · nlinarith [hA.1, b1.1, b12.1, b2.2, b3.2, b4.2]
  · nlinarith [hA.2, b1.2, b12.2, b2.1, b3.1, b4.1]

private lemma psi_ge_A12 {x : ℝ} (hx : 0 ≤ x) :
    (0.852 : ℝ) * x - (5 * Real.log (x + 1) + 3) ≤ ψ x :=
  (S12_approx_bounds hx).1.trans (S12_bounds hx).2

private lemma psi_le_A12_aux :
    ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ ≤ n →
      ψ x ≤ 1.14 * x + (4 * Real.log (x + 1) ^ 2 + 6 * Real.log (x + 1) + 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx hxn
    by_cases hx8 : x < 8
    · have hpsi4 : ψ (x / 4) = 0 := psi_eq_zero_of_lt_two (by linarith)
      have hs1 := (S12_bounds hx).1
      have hs2 := (S12_approx_bounds hx).2
      rw [hpsi4, sub_zero] at hs1
      have hlog0 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      nlinarith [sq_nonneg (Real.log (x + 1))]
    · push Not at hx8
      have hfloor_lt : ⌊x / 4⌋₊ < ⌊x⌋₊ := by
        have h1 : (⌊x / 4⌋₊ : ℝ) ≤ x / 4 := Nat.floor_le (by positivity)
        have h2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
        exact_mod_cast (by linarith : (⌊x / 4⌋₊ : ℝ) < ⌊x⌋₊)
      have ih4 := ih ⌊x / 4⌋₊ (hfloor_lt.trans_le hxn) (x / 4) (by positivity) le_rfl
      have hs1 := (S12_bounds hx).1
      have hs2 := (S12_approx_bounds hx).2
      have hlog_sub : Real.log (x / 4 + 1) ≤ Real.log (x + 1) - 0.69 := by
        have hdiv : x / 4 + 1 ≤ (x + 1) / 2 := by linarith
        have h1 : Real.log (x / 4 + 1) ≤ Real.log ((x + 1) / 2) :=
          Real.log_le_log (by positivity) hdiv
        rw [Real.log_div (by linarith) (by norm_num)] at h1
        linarith [Real.log_two_gt_d9]
      have hlog4_0 : 0 ≤ Real.log (x / 4 + 1) := Real.log_nonneg (by linarith)
      have hlog1_0 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      have hsq : Real.log (x / 4 + 1) ^ 2 ≤ (Real.log (x + 1) - 0.69) ^ 2 := by
        gcongr
      nlinarith

private lemma psi_le_A12 {x : ℝ} (hx : 0 ≤ x) :
    ψ x ≤ 1.14 * x + (4 * Real.log (x + 1) ^ 2 + 6 * Real.log (x + 1) + 2) :=
  psi_le_A12_aux ⌊x⌋₊ x hx le_rfl

private lemma log_le_quarter_root_add {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ t ^ ((1 : ℝ) / 4) / 4 + 11.2 := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log (t / 65536) ≤ 4 * (t / 65536) ^ ((1 : ℝ) / 4) := by
    have := Real.log_le_rpow_div (x := t / 65536) (ε := (1 : ℝ) / 4)
      (by positivity) (by norm_num)
    linarith
  have hdiv : (t / 65536 : ℝ) ^ ((1 : ℝ) / 4) = t ^ ((1 : ℝ) / 4) / 16 := by
    rw [Real.div_rpow ht0.le (by norm_num)]
    have h16 : (65536 : ℝ) ^ ((1 : ℝ) / 4) = 16 := by
      rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast 16 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16]
  have hlog_pow : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
    rw [show (65536 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div ht0.ne' (by norm_num), hlog_pow, hdiv] at h1
  linarith [Real.log_two_lt_d9]

private lemma log_add_one_le_quarter_root_add {t : ℝ} (ht : 1 ≤ t) :
    Real.log (t + 1) ≤ t ^ ((1 : ℝ) / 4) / 4 + 12 := by
  have h1 : Real.log (t + 1) ≤ Real.log (2 * t) :=
    Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  linarith [Real.log_two_lt_d9, log_le_quarter_root_add ht]

private lemma theta_gap_large {m : ℕ} (hm : 20736 ≤ m) :
    ∃ p, p.Prime ∧ m < p ∧ 8 * p ≤ 15 * m := by
  set x : ℝ := (m : ℝ)
  set z : ℝ := (15 / 8 : ℝ) * x
  set u : ℝ := x ^ ((1 : ℝ) / 4)
  have hx1 : (1 : ℝ) ≤ x := by change (1 : ℝ) ≤ (m : ℝ); exact_mod_cast (by omega : 1 ≤ m)
  have hx20736 : (20736 : ℝ) ≤ x := by
    change (20736 : ℝ) ≤ (m : ℝ); exact_mod_cast hm
  have hz1 : (1 : ℝ) ≤ z := by dsimp [z]; linarith
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by positivity) _
  have hu12 : 12 ≤ u := by
    have h12 : (12 : ℝ) = ((12 : ℝ) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast 12 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h12]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [show (12 : ℝ) ^ 4 = 20736 by norm_num])
      (by norm_num)
  have hu4 : u ^ 4 = x := by
    dsimp [u]
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt_x : √x = u ^ 2 := by
    rw [Real.sqrt_eq_rpow]
    dsimp [u]
    rw [← Real.rpow_natCast (x ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt_z : √z ≤ 1.5 * u ^ 2 := by
    have h1 : z ≤ (1.5 : ℝ) ^ 2 * x := by dsimp [z]; nlinarith
    have h2 : √z ≤ √((1.5 : ℝ) ^ 2 * x) := Real.sqrt_le_sqrt h1
    have h15 : √((1.5 : ℝ) ^ 2 * x) = 1.5 * √x := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    linarith [h2, h15, hsqrt_x]
  have hz_qroot : z ^ ((1 : ℝ) / 4) ≤ 1.25 * u := by
    have h1 : z ≤ (1.25 : ℝ) ^ (4 : ℕ) * x := by dsimp [z]; nlinarith
    have h2 : z ^ ((1 : ℝ) / 4) ≤ ((1.25 : ℝ) ^ (4 : ℕ) * x) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h125 : ((1.25 : ℝ) ^ (4 : ℕ) * x) ^ ((1 : ℝ) / 4) = 1.25 * u := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast 1.25 4,
        ← Real.rpow_mul (by norm_num)]
      norm_num
      rfl
    linarith
  have hlogz : Real.log z ≤ 0.4 * u + 12 := by
    have := log_le_quarter_root_add hz1
    linarith
  have hlogz1 : Real.log (z + 1) ≤ 0.4 * u + 12 := by
    have := log_add_one_le_quarter_root_add hz1
    linarith
  have hlogx1 : Real.log (x + 1) ≤ 0.25 * u + 12 := by
    linarith [log_add_one_le_quarter_root_add hx1]
  have hlogz_nonneg : 0 ≤ Real.log z := Real.log_nonneg hz1
  have hlogx1_nonneg : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
  have hsqrt_log_z : √z * Real.log z ≤ 1.5 * u ^ 2 * (0.4 * u + 12) :=
    mul_le_mul hsqrt_z hlogz hlogz_nonneg (by positivity)
  have hsq_x1 : Real.log (x + 1) ^ 2 ≤ (0.25 * u + 12) ^ 2 := by gcongr
  have hpsi_z := psi_ge_A12 (by positivity : 0 ≤ z)
  have htheta_z : ψ z - θ z ≤ 2 * √z * Real.log z := psi_sub_theta_le hz1
  have hpsi_x := psi_le_A12 (by positivity : 0 ≤ x)
  have htheta_x : θ x ≤ ψ x := theta_le_psi x
  have hdiff : 0 < θ z - θ x := by
    set d : ℝ := u - 12
    have hd : 0 ≤ d := by linarith
    have hud : u = d + 12 := by ring
    have hpoly : 0 < 0.4575 * u ^ 4 - 1.2 * u ^ 3 - 36.25 * u ^ 2 - 27.5 * u - 713 := by
      rw [hud]
      have hpos : 0 ≤ 0.4575 * d ^ 4 + 20.76 * d ^ 3 + 315.83 * d ^ 2 + 1746.34 * d := by
        positivity
      linarith [show 0.4575 * (d + 12) ^ 4 - 1.2 * (d + 12) ^ 3 - 36.25 * (d + 12) ^ 2 -
          27.5 * (d + 12) - 713 =
          0.4575 * d ^ 4 + 20.76 * d ^ 3 + 315.83 * d ^ 2 + 1746.34 * d + 1150.12 by ring]
    dsimp [z] at hpsi_z htheta_z hsqrt_log_z hlogz1
    nlinarith
  by_contra! hnone
  have hle : θ z ≤ θ x := by
    rw [theta_eq_sum_primesLE, theta_eq_sum_primesLE]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => Real.log_natCast_nonneg p)
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hpz : (p : ℝ) ≤ z := (by exact_mod_cast hp.1 : (p : ℝ) ≤ ⌊z⌋₊).trans (Nat.floor_le (by positivity))
    have h8p : 8 * p ≤ 15 * m := by
      dsimp [z, x] at hpz
      exact_mod_cast (by linarith : (8 : ℝ) * p ≤ 15 * m)
    by_contra! hmp
    have hmp' : m < p := by
      dsimp [x] at hmp
      rwa [Nat.floor_natCast] at hmp
    exact (hnone p hp.2 hmp').not_ge h8p
  linarith

private lemma exists_prime_gap_of_chain :
    ∀ (t : List ℕ) (a : ℕ),
      (a :: t).IsChain (fun u v => u < v ∧ 8 * v ≤ 15 * u) →
      (∀ p ∈ (a :: t), p.Prime) →
      ∀ m, a ≤ m → m < (a :: t).getLast (by simp) →
      ∃ p, p.Prime ∧ m < p ∧ 8 * p ≤ 15 * m := by
  intro t
  induction t with
  | nil =>
    intro a _ _ m hma hm_last
    simp only [List.getLast_singleton] at hm_last
    omega
  | cons b bs ih =>
    intro a hch hpr m hma hm_last
    have hhead : a < b ∧ 8 * b ≤ 15 * a := (List.isChain_cons_cons.mp hch).1
    have hch_tail : (b :: bs).IsChain (fun u v => u < v ∧ 8 * v ≤ 15 * u) :=
      (List.isChain_cons_cons.mp hch).2
    have hpr_tail : ∀ p ∈ (b :: bs), p.Prime := fun p hp => hpr p (by simp [hp])
    by_cases hmb : m < b
    · refine ⟨b, hpr b (by simp), hmb, ?_⟩
      nlinarith
    · push Not at hmb
      have hm_last' : m < (b :: bs).getLast (by simp) := by
        simpa [List.getLast_cons (List.cons_ne_nil b bs)] using hm_last
      exact ih b hch_tail hpr_tail m hmb hm_last'

private def primeChain : List ℕ :=
  [19, 31, 53, 97, 181, 337, 631, 1181, 2213, 4139, 7759, 14543, 27259]

private lemma primeChain_primes : ∀ p ∈ primeChain, p.Prime := by
  intro p hp
  simp only [primeChain, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private lemma prime_gap_ge_19 {m : ℕ} (hm : 19 ≤ m) :
    ∃ p, p.Prime ∧ m < p ∧ 8 * p ≤ 15 * m := by
  by_cases hbig : 20736 ≤ m
  · exact theta_gap_large hbig
  · push Not at hbig
    have hch : primeChain.IsChain (fun a b => a < b ∧ 8 * b ≤ 15 * a) := by decide
    have hlast : m < primeChain.getLast (by simp [primeChain]) := by
      have : primeChain.getLast (by simp [primeChain]) = 27259 := by decide
      omega
    exact exists_prime_gap_of_chain
      [31, 53, 97, 181, 337, 631, 1181, 2213, 4139, 7759, 14543, 27259]
      19 hch primeChain_primes m hm hlast

private lemma prime_4_eq : prime 4 = 7 := by
  simp [prime]

private lemma prime_5_eq : prime 5 = 11 := by
  simp [prime]

private lemma prime_6_eq : prime 6 = 13 := by
  change Nat.nth Nat.Prime 5 = 13
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [← hc, Nat.nth_count (by decide)]

private lemma prime_7_eq : prime 7 = 17 := by
  change Nat.nth Nat.Prime 6 = 17
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  rw [← hc, Nat.nth_count (by decide)]

private lemma prime_8_eq : prime 8 = 19 := by
  change Nat.nth Nat.Prime 7 = 19
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  rw [← hc, Nat.nth_count (by decide)]

lemma part1 (n : ℕ) (hn : 3 < n) :
    (prime n : ℚ) / 2 < a n ∧ (a n : ℚ) < prime n := by
  have hlt_succ : ∀ k : ℕ, 1 ≤ k → prime k < prime (k + 1) := by
    intro k hk
    dsimp [prime]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have ha_lt : a n < prime n := by
    have hpn_pos : 0 < prime n := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
    have hmul : prime n * prime (n + 1) < prime n * prime (n + 2) :=
      Nat.mul_lt_mul_of_pos_left (hlt_succ (n + 1) (by omega)) hpn_pos
    exact Nat.div_lt_of_lt_mul (by linarith)
  refine ⟨?_, by exact_mod_cast ha_lt⟩
  have hhalf : prime n < 2 * a n := by
    by_cases hn7 : n < 7
    · interval_cases n
      · have hval : a 4 = 5 := by simp [a, prime_4_eq, prime_5_eq, prime_6_eq]
        rw [prime_4_eq, hval]; norm_num
      · have hval : a 5 = 8 := by simp [a, prime_5_eq, prime_6_eq, prime_7_eq]
        rw [prime_5_eq, hval]; norm_num
      · have hval : a 6 = 11 := by simp [a, prime_6_eq, prime_7_eq, prime_8_eq]
        rw [prime_6_eq, hval]; norm_num
    · push Not at hn7
      have hpn17 : 17 ≤ prime n := by
        rw [← prime_7_eq]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      have hpn1_19 : 19 ≤ prime (n + 1) := by
        rw [← prime_8_eq]
        exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      obtain ⟨p, hp, hlt_p, h8p⟩ := prime_gap_ge_19 hpn1_19
      have hpn2_le_p : prime (n + 2) ≤ p := by
        have hleast := Nat.isLeast_nth_of_infinite Nat.infinite_setOfPred_prime (n + 1)
        refine hleast.2 ⟨hp, fun k hk => ?_⟩
        have hkle : k ≤ n := Nat.lt_succ_iff.mp hk
        exact (Nat.nth_monotone Nat.infinite_setOfPred_prime hkle).trans_lt hlt_p
      have h8pn2 : 8 * prime (n + 2) ≤ 15 * prime (n + 1) := by nlinarith
      have h15pn : 15 * (prime n + 1) ≤ 16 * prime n := by omega
      have hcross : (prime n + 1) * prime (n + 2) ≤ 2 * prime n * prime (n + 1) := by
        nlinarith
      have hpn2_pos : 0 < prime (n + 2) :=
        (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
      have hdiv : prime n * prime (n + 1) < (a n + 1) * prime (n + 2) := by
        dsimp [a]
        have := Nat.div_add_mod (prime n * prime (n + 1)) (prime (n + 2))
        have := Nat.mod_lt (prime n * prime (n + 1)) hpn2_pos
        nlinarith
      have hle_2a : prime n ≤ 2 * a n := by
        have : (prime n + 1) * prime (n + 2) < 2 * (a n + 1) * prime (n + 2) := by nlinarith
        have hlt_mul : prime n + 1 < 2 * (a n + 1) :=
          lt_of_mul_lt_mul_right this (by positivity)
        omega
      have hodd : prime n % 2 = 1 := by
        have hpr : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
        rcases hpr.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      omega
  have hq : (prime n : ℚ) < 2 * (a n : ℚ) := by exact_mod_cast hhalf
  linarith

private lemma prime_succ_le_sq {n : ℕ} (hn : 400 ≤ n) : prime (n + 1) ≤ (n + 1) ^ 2 := by
  set k : ℕ := n + 1
  set m : ℕ := k ^ 2
  have hk401 : 401 ≤ k := by omega
  have hm1 : 1 < m := by dsimp [m]; nlinarith
  have hpi := Chebyshev.pi_ge m
  have hk_le_bound : (k : ℝ) ≤ (m * Real.log 2 - Real.log (m + 1)) / Real.log m := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm1)
    rw [le_div_iff₀ hlogm_pos]
    have hlogm_eq : Real.log m = 2 * Real.log k := by
      dsimp [m]
      push_cast
      rw [Real.log_pow]
      norm_num
    have hlogm1 : Real.log (m + 1) ≤ Real.log 2 + 2 * Real.log k := by
      have hle : (m : ℝ) + 1 ≤ 2 * m := by exact_mod_cast (by omega : m + 1 ≤ 2 * m)
      calc
        Real.log (m + 1) ≤ Real.log (2 * m) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + Real.log m := Real.log_mul (by norm_num) hm_pos.ne'
        _ = Real.log 2 + 2 * Real.log k := by rw [hlogm_eq]
    have hlogk : Real.log k ≤ 2 * √k := by
      have := Real.log_le_rpow_div (x := (k : ℝ)) (ε := (1 : ℝ) / 2)
        (by positivity) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    set s : ℝ := √k
    have hs20 : 20 ≤ s := by
      dsimp [s]
      rw [show (20 : ℝ) = √400 by norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 400 ≤ k))
    have hs2 : s ^ 2 = k := Real.sq_sqrt (by positivity)
    have hm_eq : (m : ℝ) = s ^ 4 := by
      dsimp [m]
      push_cast
      rw [← hs2]
      ring
    have hlogk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have h2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    have h2lo : 0.69 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    set d : ℝ := s - 20
    have hd : 0 ≤ d := by linarith
    have hsd : s = d + 20 := by ring
    have hpoly : 0 ≤ 0.69 * s ^ 4 - (2 * s ^ 2 + 1) * (4 * s) - 0.7 := by
      rw [hsd]
      have hpos : 0 ≤ 0.69 * d ^ 4 + 47.2 * d ^ 3 + 1176 * d ^ 2 + 12476 * d := by positivity
      linarith [show 0.69 * (d + 20) ^ 4 - (2 * (d + 20) ^ 2 + 1) * (4 * (d + 20)) - 0.7 =
          0.69 * d ^ 4 + 47.2 * d ^ 3 + 1176 * d ^ 2 + 12476 * d + 46319.3 by ring]
    have h_mul_log : (2 * (k : ℝ) + 2) * Real.log k ≤ (2 * s ^ 2 + 1) * (4 * s) := by
      have h1 : (2 * (k : ℝ) + 2) * Real.log k ≤ (2 * (k : ℝ) + 2) * (2 * s) :=
        mul_le_mul_of_nonneg_left hlogk (by positivity)
      have h2' : (2 * (k : ℝ) + 2) * (2 * s) = 4 * s ^ 3 + 4 * s := by
        rw [← hs2]; ring
      have h3' : (2 * s ^ 2 + 1) * (4 * s) = 8 * s ^ 3 + 4 * s := by ring
      have hpos : (0 : ℝ) ≤ 4 * s ^ 3 := by positivity
      linarith
    have h_rhs : (0.69 : ℝ) * s ^ 4 ≤ m * Real.log 2 := by
      rw [hm_eq]
      have hs4 : 0 ≤ s ^ 4 := pow_nonneg (Real.sqrt_nonneg _) 4
      linarith [mul_le_mul_of_nonneg_right h2lo hs4]
    rw [hlogm_eq]
    linarith
  have hk_le_pi : k ≤ π m := by exact_mod_cast hk_le_bound.trans hpi
  dsimp [prime]
  rw [Nat.add_sub_cancel]
  by_contra! hlt
  have hcount : π m ≤ n := by
    rw [Nat.primeCounting, Nat.primeCounting']
    have hmono : Nat.count Nat.Prime (m + 1) ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime n) :=
      Nat.count_monotone Nat.Prime hlt
    rwa [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hmono
  omega

lemma part2 :
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
        (prime (n + 1) : ℝ) - prime n ≤ C * Real.log (prime n) ^ 2) →
      ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (prime n : ℝ) - a n ≤ C * Real.log n ^ 2 := by
  rintro ⟨C₀, hC₀⟩
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h1 := hC₀ 1 le_rfl
    have hdiff : (0 : ℝ) ≤ (prime 2 : ℝ) - prime 1 := by
      have : (prime 1 : ℕ) ≤ prime 2 := Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
      exact sub_nonneg.mpr (by exact_mod_cast this)
    have hlog_pos : 0 < Real.log (prime 1) ^ 2 := by
      have hp1 : prime 1 = 2 := by simp [prime]
      rw [hp1]
      positivity [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    nlinarith
  refine ⟨1 + 16 * C₀, 400, fun n hn => ?_⟩
  have hpn_le_pn2 : prime n ≤ prime (n + 2) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hpn1_le_pn2 : prime (n + 1) ≤ prime (n + 2) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  have hpn2_pos : (0 : ℝ) < prime (n + 2) := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
  have ha_nat : prime n * prime (n + 1) < (a n + 1) * prime (n + 2) := by
    dsimp [a]
    have hpos : 0 < prime (n + 2) :=
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).pos
    have := Nat.div_add_mod (prime n * prime (n + 1)) (prime (n + 2))
    have := Nat.mod_lt (prime n * prime (n + 1)) hpos
    nlinarith
  have ha_real : ((prime n : ℝ) * prime (n + 1)) < ((a n : ℝ) + 1) * prime (n + 2) := by
    exact_mod_cast ha_nat
  have hdiff_mul : ((prime n : ℝ) - (a n : ℝ) - 1) * prime (n + 2) ≤
      ((prime (n + 2) : ℝ) - prime (n + 1)) * (prime (n + 2) : ℝ) := by
    have h1 : ((prime n : ℝ) - (a n : ℝ) - 1) * prime (n + 2) ≤
        (prime n : ℝ) * ((prime (n + 2) : ℝ) - prime (n + 1)) := by
      nlinarith
    have h2 : (prime n : ℝ) * ((prime (n + 2) : ℝ) - prime (n + 1)) ≤
        (prime (n + 2) : ℝ) * ((prime (n + 2) : ℝ) - prime (n + 1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hpn_le_pn2)
        (sub_nonneg.mpr (by exact_mod_cast hpn1_le_pn2))
    linarith [h1, h2, show (prime (n + 2) : ℝ) * ((prime (n + 2) : ℝ) - prime (n + 1)) =
      ((prime (n + 2) : ℝ) - prime (n + 1)) * (prime (n + 2) : ℝ) by ring]
  have hstep1 : (prime n : ℝ) - a n ≤ 1 + ((prime (n + 2) : ℝ) - prime (n + 1)) := by
    have hcancel := le_of_mul_le_mul_right hdiff_mul hpn2_pos
    linarith
  have hgap : (prime (n + 2) : ℝ) - prime (n + 1) ≤ C₀ * Real.log (prime (n + 1)) ^ 2 :=
    hC₀ (n + 1) (by omega)
  have hpn1_sq : prime (n + 1) ≤ (n + 1) ^ 2 := prime_succ_le_sq hn
  have hpn1_four : (prime (n + 1) : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h1 : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
    have h2 : 4 ≤ n ^ 2 := by nlinarith
    have h3 : 4 * n ^ 2 ≤ n ^ 4 := by
      rw [show n ^ 4 = n ^ 2 * n ^ 2 by ring]
      exact Nat.mul_le_mul_right _ h2
    have h4 : prime (n + 1) ≤ n ^ 4 := hpn1_sq.trans (h1.trans h3)
    exact_mod_cast h4
  have hpn1_ge2 : (2 : ℝ) ≤ prime (n + 1) := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _).two_le
  have hlog_pn1 : Real.log (prime (n + 1)) ≤ 4 * Real.log n := by
    calc
      Real.log (prime (n + 1)) ≤ Real.log ((n : ℝ) ^ 4) :=
        Real.log_le_log (by linarith) hpn1_four
      _ = 4 * Real.log n := by rw [Real.log_pow]; norm_num
  have hlog_pn1_sq : Real.log (prime (n + 1)) ^ 2 ≤ 16 * Real.log n ^ 2 := by
    have h0 : 0 ≤ Real.log (prime (n + 1)) := Real.log_nonneg (by linarith)
    nlinarith
  have hlog_n_ge1 : 1 ≤ Real.log n := by
    have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    have h3 : 1 < Real.log 3 := by
      have := abs_le.mp Real.log_three_near_10
      linarith
    exact h3.le.trans (Real.log_le_log (by norm_num) hn3)
  have h1_le_logn_sq : (1 : ℝ) ≤ Real.log n ^ 2 := by nlinarith
  have hC : C₀ * Real.log (prime (n + 1)) ^ 2 ≤ 16 * C₀ * Real.log n ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hlog_pn1_sq hC₀_nonneg]
  linarith

end A185371Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a185371.main :=
  ⟨A185371Proof.part1, A185371Proof.part2⟩
