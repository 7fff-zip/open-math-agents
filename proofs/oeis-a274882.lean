import OMAStatements.S_oeis_a274882

namespace OMA.S_oeis_a274882

open Polynomial Finset Filter Topology MeasureTheory Complex Asymptotics

/-! ### Part 1: Algebraic identities for Gaussian binomials and q-Catalan polynomials -/

private lemma qb_zero_of_lt {m k : ℕ} (h : m < k) : qb m k = 0 := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => simp [qb]
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      dsimp [qb]
      rw [ih (by omega), ih (by omega)]
      simp

private lemma one_sub_X_pow_ne_zero {j : ℕ} (hj : 1 ≤ j) :
    (1 - (X : ℤ[X]) ^ j) ≠ 0 := by
  intro h
  have hc : ((1 - (X : ℤ[X]) ^ j).coeff j) = 0 := by rw [h]; simp
  simp only [coeff_sub, coeff_one, coeff_X_pow] at hc
  have hj0 : j ≠ 0 := by omega
  simp [hj0] at hc

private lemma qfac_ne_zero (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (i + 1))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => one_sub_X_pow_ne_zero (by omega)

private lemma qb_prod (m k : ℕ) (hkm : k ≤ m) :
    qb m k * (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (i + 1))) =
      ∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i)) := by
  induction m generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk
    simp [qb]
  | succ m ih =>
    cases k with
    | zero => simp [qb]
    | succ k =>
      by_cases hkm' : k = m
      · subst hkm'
        dsimp [qb]
        rw [qb_zero_of_lt (Nat.lt_succ_self k), mul_zero, add_zero]
        rw [Finset.prod_range_succ, Finset.prod_range_succ']
        have hih := ih k le_rfl
        have hsh : (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (k + 1 - (i + 1)))) =
            ∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (k - i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 2
          omega
        rw [hsh, Nat.sub_zero, ← hih]
        ring
      · have hk1 : k + 1 ≤ m := by omega
        have hk0 : k ≤ m := by omega
        dsimp [qb]
        have ih0 := ih k hk0
        have ih1 := ih (k + 1) hk1
        have hstep : (qb m k + X ^ (k + 1) * qb m (k + 1)) *
            (∏ i ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (i + 1))) =
            (qb m k * (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (i + 1)))) *
              (1 - (X : ℤ[X]) ^ (k + 1)) +
            X ^ (k + 1) * (qb m (k + 1) *
              (∏ i ∈ Finset.range (k + 1), (1 - (X : ℤ[X]) ^ (i + 1)))) := by
          rw [Finset.prod_range_succ]
          ring
        rw [hstep, ih0, ih1, Finset.prod_range_succ, Finset.prod_range_succ']
        have hpow : X ^ (k + 1) * X ^ (m - k) = (X : ℤ[X]) ^ (m + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hsh : (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 - (i + 1)))) =
            ∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i)) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          congr 2
          omega
        rw [hsh, Nat.sub_zero]
        calc
          (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) * (1 - X ^ (k + 1)) +
              X ^ (k + 1) * ((∏ i ∈ Finset.range k, (1 - X ^ (m - i))) * (1 - X ^ (m - k)))
              = (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) *
                  ((1 - X ^ (k + 1)) + X ^ (k + 1) - X ^ (k + 1) * X ^ (m - k)) := by ring
          _ = (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) * (1 - X ^ (m + 1)) := by
              rw [hpow]; ring

private lemma qb_succ_alt (m k : ℕ) (hkm : k ≤ m) :
    qb (m + 1) (k + 1) = X ^ (m - k) * qb m k + qb m (k + 1) := by
  apply mul_right_cancel₀ (qfac_ne_zero (k + 1))
  rw [qb_prod (m + 1) (k + 1) (by omega), add_mul, mul_assoc,
    Finset.prod_range_succ (fun i => 1 - (X : ℤ[X]) ^ (i + 1)),
    ← mul_assoc (qb m k), qb_prod m k hkm]
  by_cases hkm' : k = m
  · subst hkm'
    rw [qb_zero_of_lt (Nat.lt_succ_self k), zero_mul, add_zero, Nat.sub_self, pow_zero, one_mul,
      Finset.prod_range_succ']
    have hsh : (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (k + 1 - (i + 1)))) =
        ∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (k - i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      omega
    rw [hsh, Nat.sub_zero]
  · have hk1 : k + 1 ≤ m := by omega
    have hprod2 : qb m (k + 1) *
        ((∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (i + 1))) * (1 - X ^ (k + 1))) =
        (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) * (1 - X ^ (m - k)) := by
      rw [← Finset.prod_range_succ (fun i => 1 - (X : ℤ[X]) ^ (i + 1)), qb_prod m (k + 1) hk1,
        Finset.prod_range_succ]
    rw [hprod2, Finset.prod_range_succ']
    have hpow : X ^ (m - k) * X ^ (k + 1) = (X : ℤ[X]) ^ (m + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hsh : (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m + 1 - (i + 1)))) =
        ∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 2
      omega
    rw [hsh, Nat.sub_zero]
    calc
      (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) * (1 - X ^ (m + 1)) =
          (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) *
            (X ^ (m - k) * (1 - X ^ (k + 1)) + (1 - X ^ (m - k))) := by
        have : (1 : ℤ[X]) - X ^ (m + 1) =
            X ^ (m - k) * (1 - X ^ (k + 1)) + (1 - X ^ (m - k)) := by
          calc
            (1 : ℤ[X]) - X ^ (m + 1) = 1 - X ^ (m - k) * X ^ (k + 1) := by rw [hpow]
            _ = X ^ (m - k) * (1 - X ^ (k + 1)) + (1 - X ^ (m - k)) := by ring
        rw [this]
      _ = X ^ (m - k) * ((∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) *
            (1 - X ^ (k + 1))) +
          (∏ i ∈ Finset.range k, (1 - (X : ℤ[X]) ^ (m - i))) * (1 - X ^ (m - k)) := by ring

private noncomputable def qden (n : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (n + 1), (X : ℤ[X]) ^ i

private lemma one_sub_X_mul_qden (n : ℕ) :
    (1 - (X : ℤ[X])) * qden n = 1 - (X : ℤ[X]) ^ (n + 1) := by
  dsimp [qden]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma qden_monic (n : ℕ) : (qden n).Monic := by
  dsimp [qden]
  rw [Finset.sum_range_succ]
  have hdeg : (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i).degree < ((X : ℤ[X]) ^ n).degree := by
    rw [degree_X_pow]
    refine (degree_sum_le _ _).trans_lt ?_
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro i hi
    rw [Finset.mem_range] at hi
    rw [degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hi
  exact (monic_X_pow n).add_of_right hdeg

private lemma qCat_mul_qden (n : ℕ) (hn : 1 ≤ n) :
    qden n * (qb (2 * n) n - X * qb (2 * n) (n - 1)) = qb (2 * n) n := by
  apply mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero le_rfl) (qfac_ne_zero n))
  have hm1 : n = (n - 1) + 1 := by omega
  have hq1 : qb (2 * n) n * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) =
      (∏ i ∈ Finset.range (n - 1), (1 - (X : ℤ[X]) ^ (2 * n - i))) *
        (1 - (X : ℤ[X]) ^ (n + 1)) := by
    rw [qb_prod (2 * n) n (by omega)]
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1
    rw [hr, Finset.prod_range_succ, show 2 * n - (n - 1) = n + 1 by omega]
  have hq2 : qb (2 * n) (n - 1) * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) =
      (∏ i ∈ Finset.range (n - 1), (1 - (X : ℤ[X]) ^ (2 * n - i))) *
        (1 - (X : ℤ[X]) ^ n) := by
    have hr : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1
    rw [hr, Finset.prod_range_succ, ← mul_assoc, qb_prod (2 * n) (n - 1) (by omega), ← hm1]
  have h12 : (qb (2 * n) n - X * qb (2 * n) (n - 1)) *
      (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) =
      (∏ i ∈ Finset.range (n - 1), (1 - (X : ℤ[X]) ^ (2 * n - i))) *
        ((1 - X ^ (n + 1)) - X * (1 - X ^ n)) := by
    rw [sub_mul, hq1, mul_assoc, hq2]
    ring
  have hsimp : (1 - (X : ℤ[X]) ^ (n + 1)) - X * (1 - X ^ n) = 1 - X := by ring
  calc
    (1 - X ^ 1) * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) *
        (qden n * (qb (2 * n) n - X * qb (2 * n) (n - 1)))
        = ((1 - X) * qden n) * ((qb (2 * n) n - X * qb (2 * n) (n - 1)) *
            (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1)))) := by
          rw [pow_one]; ring
    _ = (1 - X ^ (n + 1)) *
          ((∏ i ∈ Finset.range (n - 1), (1 - (X : ℤ[X]) ^ (2 * n - i))) * (1 - X)) := by
        rw [one_sub_X_mul_qden, h12, hsimp]
    _ = (1 - X) * ((∏ i ∈ Finset.range (n - 1), (1 - (X : ℤ[X]) ^ (2 * n - i))) *
          (1 - X ^ (n + 1))) := by ring
    _ = (1 - X ^ 1) * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) * qb (2 * n) n := by
        rw [← hq1, pow_one]; ring

private lemma qCat_eq (n : ℕ) (hn : 1 ≤ n) :
    qCat n = qb (2 * n) n - X * qb (2 * n) (n - 1) := by
  have hdvd := qCat_mul_qden n hn
  dsimp [qCat]
  change qb (2 * n) n /ₘ qden n = qb (2 * n) n - X * qb (2 * n) (n - 1)
  conv_lhs => rw [← hdvd]
  exact mul_divByMonic_cancel_left _ (qden_monic n)

private lemma qCat_prod_Icc (n : ℕ) (hn : 1 ≤ n) :
    qCat n * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ j)) =
      ∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ (n + j)) := by
  have hdvd := qCat_mul_qden n hn
  rw [← qCat_eq n hn] at hdvd
  apply mul_left_cancel₀ (mul_ne_zero (one_sub_X_pow_ne_zero le_rfl)
    (one_sub_X_pow_ne_zero (by omega : 1 ≤ n + 1)))
  have h1 : (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1))) =
      (1 - X) * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ j)) := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨n', rfl⟩
    rw [Finset.prod_range_succ']
    have hbij : (∏ i ∈ Finset.range n', (1 - (X : ℤ[X]) ^ (i + 1 + 1))) =
        ∏ j ∈ Finset.Icc 2 (n' + 1), (1 - (X : ℤ[X]) ^ j) := by
      refine Finset.prod_bij (fun i _ => i + 2) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨j - 2, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hbij]
    ring
  have h2 : (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (2 * n - i))) =
      (1 - X ^ (n + 1)) * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ (n + j))) := by
    have hbij : (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (2 * n - i))) =
        ∏ j ∈ Finset.Icc 1 n, (1 - (X : ℤ[X]) ^ (n + j)) := by
      refine Finset.prod_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
      · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
      · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; rw [Finset.mem_range] at hi; congr 2; omega
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hbij, hIcc, Finset.prod_insert (by simp)]
  calc
    (1 - X ^ 1) * (1 - X ^ (n + 1)) * (qCat n * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ j)))
        = (1 - X ^ (n + 1)) * (qCat n * ((1 - X) * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ j)))) := by
          rw [pow_one]; ring
    _ = ((1 - X) * qden n) * (qCat n * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1)))) := by
          rw [one_sub_X_mul_qden, h1]
    _ = (1 - X) * ((qden n * qCat n) * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1)))) := by
          ring
    _ = (1 - X) * (qb (2 * n) n * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (i + 1)))) := by
          rw [hdvd]
    _ = (1 - X) * (∏ i ∈ Finset.range n, (1 - (X : ℤ[X]) ^ (2 * n - i))) := by
          rw [qb_prod (2 * n) n (by omega)]
    _ = (1 - X ^ 1) * (1 - X ^ (n + 1)) * (∏ j ∈ Finset.Icc 2 n, (1 - (X : ℤ[X]) ^ (n + j))) := by
          rw [h2, pow_one]; ring

private lemma qb_zero (m : ℕ) : qb m 0 = 1 := by
  cases m <;> rfl

private lemma q_binom_coeff (q : ℂ) (m k : ℕ) :
    ((∏ j ∈ Finset.range m, ((1 : ℂ[X]) + C (q ^ j) * X)).coeff k) =
      q ^ (k * (k - 1) / 2) * aeval q (qb m k) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [qb]
    | succ k => simp [coeff_one, qb]
  | succ m ih =>
    rw [Finset.prod_range_succ, mul_comm _ ((1 : ℂ[X]) + C (q ^ m) * X), add_mul, one_mul]
    cases k with
    | zero =>
      have h0 : ((C (q ^ m) * X) *
          ∏ j ∈ Finset.range m, ((1 : ℂ[X]) + C (q ^ j) * X)).coeff 0 = 0 := by
        rw [mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero]
      rw [coeff_add, h0, add_zero, ih 0, qb_zero, qb_zero]
    | succ k =>
      rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, ih (k + 1), ih k]
      by_cases hkm : k ≤ m
      · rw [qb_succ_alt m k hkm, map_add, map_mul, map_pow, aeval_X]
        have htri : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
          have hk2 : (k + 1) * k = k * (k - 1) + 2 * k := by
            cases k with
            | zero => simp
            | succ k =>
              simp only [Nat.add_sub_cancel]
              ring
          omega
        have hexp : m + k * (k - 1) / 2 = (k + 1) * k / 2 + (m - k) := by omega
        calc
          q ^ ((k + 1) * k / 2) * aeval q (qb m (k + 1)) +
              q ^ m * (q ^ (k * (k - 1) / 2) * aeval q (qb m k))
              = q ^ ((k + 1) * k / 2) * aeval q (qb m (k + 1)) +
                  q ^ (m + k * (k - 1) / 2) * aeval q (qb m k) := by rw [pow_add]; ring
          _ = q ^ ((k + 1) * k / 2) * aeval q (qb m (k + 1)) +
                  q ^ ((k + 1) * k / 2 + (m - k)) * aeval q (qb m k) := by rw [hexp]
          _ = q ^ ((k + 1) * k / 2) *
                (q ^ (m - k) * aeval q (qb m k) + aeval q (qb m (k + 1))) := by
              rw [pow_add]; ring
      · have hm0 : m < k := by omega
        have hm1 : m < k + 1 := by omega
        have hm2 : m + 1 < k + 1 := by omega
        rw [qb_zero_of_lt hm0, qb_zero_of_lt hm1, qb_zero_of_lt hm2]
        simp

private lemma qb_eval_one (m k : ℕ) : (qb m k).eval 1 = (m.choose k : ℤ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [qb]
    | succ k => simp [qb]
  | succ m ih =>
    cases k with
    | zero => simp [qb]
    | succ k =>
      dsimp [qb]
      rw [eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, ih k, ih (k + 1),
        Nat.choose_succ_succ]
      push_cast
      ring

private lemma aeval_one_int (P : ℤ[X]) :
    aeval (1 : ℂ) P = ((P.eval (1 : ℤ) : ℤ) : ℂ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq, Int.cast_add]
  | monomial n a =>
    simp [aeval_monomial]

private lemma qCat_eval_one (n : ℕ) :
    (((qCat n).eval (1 : ℤ) : ℤ) : ℝ) = ((2 * n).choose n : ℝ) / (n + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (qCat 0).eval (1 : ℤ) = 1 := by
      dsimp [qCat, qb]
      simp
    rw [h0]
    norm_num
  · have hn1 : 1 ≤ n := by omega
    have hmul := qCat_mul_qden n hn1
    rw [← qCat_eq n hn1] at hmul
    have hev := congrArg (eval (1 : ℤ)) hmul
    rw [eval_mul] at hev
    have hden1 : (qden n).eval (1 : ℤ) = (n : ℤ) + 1 := by
      dsimp [qden]
      simp [eval_finsetSum]
    rw [hden1, qb_eval_one] at hev
    have hevR : ((n : ℝ) + 1) * (((qCat n).eval (1 : ℤ) : ℤ) : ℝ) = ((2 * n).choose n : ℝ) := by
      exact_mod_cast hev
    have hnR : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [eq_div_iff hnR]
    linarith

private lemma prod_shift_factorial (m k : ℕ) :
    (∏ i ∈ Finset.range k, ((m + i + 1 : ℕ) : ℝ)) * (Nat.factorial m : ℝ) =
      (Nat.factorial (m + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_comm _ (((m + k + 1 : ℕ) : ℝ)), mul_assoc, ih,
      show m + (k + 1) = (m + k) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring

private lemma prod_Icc_eq_catalan (n : ℕ) (hn : 1 ≤ n) :
    (∏ j ∈ Finset.Icc 2 n, ((n + j : ℝ) / (j : ℝ))) = ((2 * n).choose n : ℝ) / (n + 1) := by
  have hprod_den : (∏ j ∈ Finset.Icc 1 n, (j : ℝ)) = (Nat.factorial n : ℝ) := by
    have h := prod_shift_factorial 0 n
    rw [Nat.factorial_zero, Nat.cast_one, mul_one, zero_add] at h
    rw [← h]
    refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi; refine ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  have hprod_num : (∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ)) * (Nat.factorial n : ℝ) =
      (Nat.factorial (2 * n) : ℝ) := by
    have h := prod_shift_factorial n n
    rw [show n + n = 2 * n by omega] at h
    rw [← h]
    congr 1
    refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro a ha b hb h; rw [Finset.mem_Icc] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi; refine ⟨i + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; congr 1; omega
  have hIcc1 : (∏ j ∈ Finset.Icc 1 n, ((n + j : ℝ) / (j : ℝ))) =
      ((n : ℝ) + 1) * (∏ j ∈ Finset.Icc 2 n, ((n + j : ℝ) / (j : ℝ))) := by
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x; simp [Finset.mem_Icc]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    simp
  have hdiv : (∏ j ∈ Finset.Icc 1 n, ((n + j : ℝ) / (j : ℝ))) = ((2 * n).choose n : ℝ) := by
    rw [Finset.prod_div_distrib]
    have hnum_eq : (∏ j ∈ Finset.Icc 1 n, ((n : ℝ) + (j : ℝ))) =
        ∏ j ∈ Finset.Icc 1 n, ((n + j : ℕ) : ℝ) := by
      refine Finset.prod_congr rfl fun j _ => by push_cast; rfl
    rw [hnum_eq, hprod_den]
    have hfac : ((2 * n).choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [show 2 * n - n = n by omega] at this
      exact_mod_cast this
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [div_eq_iff hfac_pos.ne']
    apply mul_right_cancel₀ hfac_pos.ne'
    linarith [hprod_num, hfac]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hIcc1] at hdiv
  rw [eq_div_iff hn1]
  linarith

/-! ### Part 2: Fourier coefficient formulas and unit-circle norms -/

private lemma fourier_integral_cexp_two (m : ℤ) :
    ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        Complex.exp (2 * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then (Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const]
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  · set c : ℂ := 2 * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        volume (-Real.pi / 2) (Real.pi / 2) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * ((Real.pi / 2 : ℝ) : ℂ)) =
        Complex.exp (c * ((-Real.pi / 2 : ℝ) : ℂ)) := by
      have hdiff : c * ((Real.pi / 2 : ℝ) : ℂ) =
          c * ((-Real.pi / 2 : ℝ) : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]
        push_cast
        ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

private lemma poly_coeff_eq_fourier (P : ℂ[X]) (k : ℕ) :
    (Real.pi : ℂ) * P.coeff k =
      ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        P.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
          Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ)) := by
  conv_rhs =>
    arg 1; ext t
    rw [P.as_sum_range_C_mul_X_pow, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hcon : ∀ j ∈ Finset.range (P.natDegree + 1),
        (∫ t in (-Real.pi / 2)..(Real.pi / 2),
            P.coeff j * Complex.exp (2 * Complex.I * (t : ℂ)) ^ j *
              Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ))) =
          if j = k then (Real.pi : ℂ) * P.coeff k else 0 := by
      intro j _
      have hexp : ∫ t in (-Real.pi / 2)..(Real.pi / 2),
            P.coeff j * Complex.exp (2 * Complex.I * (t : ℂ)) ^ j *
              Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ)) =
          ∫ t in (-Real.pi / 2)..(Real.pi / 2),
            P.coeff j * Complex.exp (2 * Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (t : ℂ)) := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hexp, intervalIntegral.integral_const_mul, fourier_integral_cexp_two ((j : ℤ) - k)]
      split_ifs with hjk hjk'
      · subst hjk'; ring
      · omega
      · omega
      · simp
    calc
      (Real.pi : ℂ) * P.coeff k =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            if j = k then (Real.pi : ℂ) * P.coeff k else 0 := by
        by_cases hk : k < P.natDegree + 1
        · rw [Finset.sum_ite_eq' _ k _]
          simp [Finset.mem_range.mpr hk]
        · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hk0, mul_zero]
          symm
          exact Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)
      _ = ∑ j ∈ Finset.range (P.natDegree + 1),
            ∫ t in (-Real.pi / 2)..(Real.pi / 2),
              P.coeff j * Complex.exp (2 * Complex.I * (t : ℂ)) ^ j *
                Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ)) :=
        Finset.sum_congr rfl fun j hj => (hcon j hj).symm
  · intro j _
    refine (Continuous.mul (continuous_const.mul ?_) ?_).intervalIntegrable _ _
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow j
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma fourier_integral_cexp_zero_two_pi (m : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero]
    rw [Complex.real_smul, mul_one]
    push_cast
    rfl
  · set c : ℂ := Complex.I * (m : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (φ : ℂ))) φ := fun φ _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c φ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using (h1.cexp).div_const c
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        volume (0 : ℝ) (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * (2 * (Real.pi : ℂ))) = 1 := by
      have hdiff : c * (2 * (Real.pi : ℂ)) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; ring
      rw [hdiff, Complex.exp_int_mul_two_pi_mul_I]
    push_cast
    rw [hper]
    simp

private lemma poly_coeff_eq_fourier_zero_two_pi (P : ℂ[X]) (k : ℕ) :
    (2 * Real.pi : ℂ) * P.coeff k =
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        P.eval (Complex.exp (Complex.I * (φ : ℂ))) *
          Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) := by
  conv_rhs =>
    arg 1; ext φ
    rw [P.as_sum_range_C_mul_X_pow, eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hcon : ∀ j ∈ Finset.range (P.natDegree + 1),
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            P.coeff j * Complex.exp (Complex.I * (φ : ℂ)) ^ j *
              Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))) =
          if j = k then (2 * Real.pi : ℂ) * P.coeff k else 0 := by
      intro j _
      have hexp : ∫ φ in (0 : ℝ)..(2 * Real.pi),
            P.coeff j * Complex.exp (Complex.I * (φ : ℂ)) ^ j *
              Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) =
          ∫ φ in (0 : ℝ)..(2 * Real.pi),
            P.coeff j * Complex.exp (Complex.I * (((j : ℤ) - k : ℤ) : ℂ) * (φ : ℂ)) := by
        refine intervalIntegral.integral_congr fun φ _ => ?_
        rw [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hexp, intervalIntegral.integral_const_mul, fourier_integral_cexp_zero_two_pi ((j : ℤ) - k)]
      split_ifs with hjk hjk'
      · subst hjk'; ring
      · omega
      · omega
      · simp
    calc
      (2 * Real.pi : ℂ) * P.coeff k =
          ∑ j ∈ Finset.range (P.natDegree + 1),
            if j = k then (2 * Real.pi : ℂ) * P.coeff k else 0 := by
        by_cases hk : k < P.natDegree + 1
        · rw [Finset.sum_ite_eq' _ k _]
          simp [Finset.mem_range.mpr hk]
        · have hk0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hk0, mul_zero]
          symm
          exact Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)
      _ = ∑ j ∈ Finset.range (P.natDegree + 1),
            ∫ φ in (0 : ℝ)..(2 * Real.pi),
              P.coeff j * Complex.exp (Complex.I * (φ : ℂ)) ^ j *
                Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ)) :=
        Finset.sum_congr rfl fun j hj => (hcon j hj).symm
  · intro j _
    refine (Continuous.mul (continuous_const.mul ?_) ?_).intervalIntegrable _ _
    · exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).pow j
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma norm_one_add_cexp (ψ : ℝ) :
    ‖1 + Complex.exp (Complex.I * (ψ : ℂ))‖ = 2 * |Real.cos (ψ / 2)| := by
  have h : 1 + Complex.exp (Complex.I * (ψ : ℂ)) =
      Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) * ((2 * Real.cos (ψ / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
    have hmul : Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * ((Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) +
          Complex.exp (-((ψ / 2 : ℝ) : ℂ) * Complex.I)) / 2)) =
        Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) +
        Complex.exp (((ψ / 2 : ℝ) : ℂ) * Complex.I) * Complex.exp (-((ψ / 2 : ℝ) : ℂ) * Complex.I) := by
      ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add,
      show ((ψ / 2 : ℝ) : ℂ) * Complex.I + ((ψ / 2 : ℝ) : ℂ) * Complex.I =
        Complex.I * (ψ : ℂ) by push_cast; ring,
      show ((ψ / 2 : ℝ) : ℂ) * Complex.I + -((ψ / 2 : ℝ) : ℂ) * Complex.I = 0 by ring,
      Complex.exp_zero, add_comm]
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma aeval_star_int_poly (P : ℤ[X]) (z : ℂ) :
    aeval (star z) P = star (aeval z P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, star_add, hp, hq]
  | monomial n a =>
    simp only [aeval_monomial, star_mul, star_pow]
    have ha : star ((algebraMap ℤ ℂ) a) = (algebraMap ℤ ℂ) a := by simp
    rw [ha, mul_comm]

/-! ### Part 3: Exponential tail bound on π / (2n) ≤ |t| ≤ π / 2 -/

private lemma exists_k_cos_bound {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hlo : Real.pi / (2 * n) ≤ α) (hhi : α ≤ Real.pi / 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ Real.pi / 4 ≤ (k : ℝ) * α ∧ (k : ℝ) * α ≤ 3 * Real.pi / 4 := by
  by_cases ha : Real.pi / 4 ≤ α
  · exact ⟨1, le_rfl, hn, by simpa using ha, by linarith [Real.pi_pos]⟩
  · push Not at ha
    let S : Finset ℕ := (Finset.Icc 1 n).filter (fun k => Real.pi / 4 ≤ (k : ℝ) * α)
    have hnS : n ∈ S := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hn, le_rfl⟩, ?_⟩
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      calc
        Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
        _ = (n : ℝ) * (Real.pi / (2 * n)) := by field_simp [hnR.ne']
        _ ≤ (n : ℝ) * α := mul_le_mul_of_nonneg_left hlo hnR.le
    let k := S.min' ⟨n, hnS⟩
    have hkS : k ∈ S := Finset.min'_mem S ⟨n, hnS⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hkS
    rcases hkS with ⟨⟨hk1, hkn⟩, hkα⟩
    have hk_ne : k ≠ 1 := by
      intro heq
      rw [heq, Nat.cast_one, one_mul] at hkα
      linarith
    have hk_sub : k - 1 ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    have hk_not : k - 1 ∉ S := fun hm =>
      not_le_of_gt (Nat.sub_lt hk1 zero_lt_one) (Finset.min'_le S (k - 1) hm)
    rw [Finset.mem_filter] at hk_not
    have hk_lt : ((k - 1 : ℕ) : ℝ) * α < Real.pi / 4 := by
      by_contra hge
      exact hk_not ⟨hk_sub, not_lt.mp hge⟩
    have hkm : ((k : ℝ) - 1) * α < Real.pi / 4 := by
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; norm_num
      rwa [← this]
    exact ⟨k, hk1, hkn, hkα, by linarith [Real.pi_pos]⟩

private lemma abs_cos_pair_le {x δ : ℝ} (hd1 : Real.pi / 4 ≤ δ) (hd2 : δ ≤ 3 * Real.pi / 4) :
    |Real.cos x * Real.cos (x + δ)| ≤ 7 / 8 := by
  have hcos_ub : Real.cos δ ≤ 3 / 4 := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) hd1
    rw [Real.cos_pi_div_four] at hle
    have hsq : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have hcos_lb : -(3 / 4 : ℝ) ≤ Real.cos δ := by
    have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]) hd2
    have hc3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    rw [hc3] at hle
    have hsq : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  have habs_δ : |Real.cos δ| ≤ 3 / 4 := abs_le.mpr ⟨hcos_lb, hcos_ub⟩
  have htrig : 2 * (Real.cos x * Real.cos (x + δ)) = Real.cos (2 * x + δ) + Real.cos δ := by
    have := Real.cos_add_cos (2 * x + δ) δ
    have ha : (2 * x + δ + δ) / 2 = x + δ := by ring
    have hb : (2 * x + δ - δ) / 2 = x := by ring
    rw [ha, hb] at this
    linarith
  have h2 : |2 * (Real.cos x * Real.cos (x + δ))| ≤ 1 + 3 / 4 := by
    rw [htrig]
    exact (abs_add_le _ _).trans (add_le_add (Real.abs_cos_le_one _) habs_δ)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  linarith

private lemma cos_prod_tail_bound {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hlo : Real.pi / (2 * n) ≤ α) (hhi : α ≤ Real.pi / 2) (φ : ℝ) :
    (∏ j ∈ Finset.range (2 * n), (2 * |Real.cos (φ / 2 + (j : ℝ) * α)|)) ≤
      (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by
  obtain ⟨k, hk1, hkn, hkd1, hkd2⟩ := exists_k_cos_bound hn hlo hhi
  let S₁ : Finset ℕ :=
    (Finset.range (2 * n)).filter (fun j => j % (2 * k) < k ∧ j + k < 2 * n)
  let S₂ : Finset ℕ := S₁.image (· + k)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_filter] at hj1
    rw [Finset.mem_image] at hj2
    rcases hj2 with ⟨a, ha1, rfl⟩
    rw [Finset.mem_filter] at ha1
    have hmod : a % (2 * k) < k := ha1.2.1
    have hplus : (a + k) % (2 * k) = a % (2 * k) + k := by
      have h1 : a + k = (a % (2 * k) + k) + 2 * k * (a / (2 * k)) := by
        have := Nat.div_add_mod a (2 * k); omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  have hsub1 : S₁ ⊆ Finset.range (2 * n) := Finset.filter_subset _ _
  have hsub2 : S₂ ⊆ Finset.range (2 * n) := by
    intro j hj
    rw [Finset.mem_image] at hj
    rcases hj with ⟨a, ha, rfl⟩
    rw [Finset.mem_filter] at ha
    rw [Finset.mem_range]
    exact ha.2.2
  have hcard : n / 2 ≤ S₁.card := by
    have hcomp : (Finset.range (2 * n) \ (S₁ ∪ S₂)) ⊆ Finset.Ico (2 * n - k) (2 * n) := by
      intro j hj
      rw [Finset.mem_Ico]
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_union] at hj
      rcases hj with ⟨hjlt, hjnot⟩
      have hnot1 : ¬ (j % (2 * k) < k ∧ j + k < 2 * n) := fun h =>
        hjnot (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, h⟩))
      by_cases hmod : j % (2 * k) < k
      · have hge : 2 * n ≤ j + k := by
          by_contra hlt
          exact hnot1 ⟨hmod, not_le.mp hlt⟩
        exact ⟨by omega, hjlt⟩
      · have hk_le : k ≤ j := by
          by_contra hlt
          exact hmod (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have hja : j - k ∈ S₁ := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_, by omega⟩
          have hmod' : j % (2 * k) ≥ k := not_lt.mp hmod
          have hjk_eq : j - k = (j % (2 * k) - k) + 2 * k * (j / (2 * k)) := by
            have := Nat.div_add_mod j (2 * k); omega
          have hlt : j % (2 * k) < 2 * k := Nat.mod_lt j (by omega)
          rw [hjk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          omega
        exfalso
        apply hjnot
        exact Or.inr (Finset.mem_image.mpr ⟨j - k, hja, by omega⟩)
    have hcard_diff := Finset.card_le_card hcomp
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hsub1 hsub2), Finset.card_range,
      Nat.card_Ico, Finset.card_union_of_disjoint hdisj] at hcard_diff
    have hS2 : S₂.card = S₁.card :=
      Finset.card_image_of_injective S₁ (fun _ _ h => by omega)
    omega
  let R : Finset ℕ := Finset.range (2 * n) \ (S₁ ∪ S₂)
  have hpart : Finset.range (2 * n) = (S₁ ∪ S₂) ∪ R := by
    rw [Finset.union_sdiff_of_subset (Finset.union_subset hsub1 hsub2)]
  have hdisjR : Disjoint (S₁ ∪ S₂) R := disjoint_sdiff_self_right
  let f : ℕ → ℝ := fun j => |Real.cos (φ / 2 + (j : ℝ) * α)|
  have hf_le1 : ∀ j, 0 ≤ f j ∧ f j ≤ 1 := fun j => ⟨abs_nonneg _, Real.abs_cos_le_one _⟩
  have hpair : ∀ j ∈ S₁, f j * f (j + k) ≤ 7 / 8 := by
    intro j _
    dsimp [f]
    rw [← abs_mul]
    have heq : φ / 2 + ((j + k : ℕ) : ℝ) * α = (φ / 2 + (j : ℝ) * α) + (k : ℝ) * α := by
      push_cast; ring
    rw [heq]
    exact abs_cos_pair_le hkd1 hkd2
  have hprod_split : (∏ j ∈ Finset.range (2 * n), (2 * f j)) =
      (2 : ℝ) ^ (2 * n) * ∏ j ∈ Finset.range (2 * n), f j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hprod_f : (∏ j ∈ Finset.range (2 * n), f j) ≤ (7 / 8 : ℝ) ^ (n / 2) := by
    calc
      (∏ j ∈ Finset.range (2 * n), f j)
          = (∏ j ∈ S₁ ∪ S₂, f j) * (∏ j ∈ R, f j) := by
            conv_lhs => rw [hpart, Finset.prod_union hdisjR]
      _ ≤ (∏ j ∈ S₁ ∪ S₂, f j) * 1 := by
            apply mul_le_mul_of_nonneg_left
            · exact Finset.prod_le_one (fun j _ => (hf_le1 j).1) (fun j _ => (hf_le1 j).2)
            · exact Finset.prod_nonneg fun j _ => (hf_le1 j).1
      _ = (∏ j ∈ S₁, f j) * (∏ j ∈ S₂, f j) := by
            rw [mul_one, Finset.prod_union hdisj]
      _ = (∏ j ∈ S₁, f j) * (∏ j ∈ S₁, f (j + k)) := by
            congr 1
            exact Finset.prod_image (fun a _ b _ h => by omega)
      _ = ∏ j ∈ S₁, (f j * f (j + k)) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ _j ∈ S₁, (7 / 8 : ℝ) :=
            Finset.prod_le_prod (fun j _ => mul_nonneg (hf_le1 j).1 (hf_le1 (j + k)).1) hpair
      _ = (7 / 8 : ℝ) ^ S₁.card := Finset.prod_const _
      _ ≤ (7 / 8 : ℝ) ^ (n / 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  rw [hprod_split]
  exact mul_le_mul_of_nonneg_left hprod_f (by positivity)

private lemma norm_aeval_qb_tail {n k : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hlo : Real.pi / (2 * n) ≤ t) (hhi : t ≤ Real.pi / 2) :
    ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qb (2 * n) k)‖ ≤
      (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by
  set q : ℂ := Complex.exp (2 * Complex.I * (t : ℂ))
  have hqnorm : ‖q‖ = 1 := by
    have : 2 * Complex.I * (t : ℂ) = ((2 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show q = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) by dsimp [q]; rw [this]]
    exact Complex.norm_exp_ofReal_mul_I _
  let F : ℂ[X] := ∏ j ∈ Finset.range (2 * n), ((1 : ℂ[X]) + C (q ^ j) * X)
  have hcoeff := q_binom_coeff q (2 * n) k
  have hnorm_coeff : ‖F.coeff k‖ = ‖aeval q (qb (2 * n) k)‖ := by
    rw [hcoeff, norm_mul, norm_pow, hqnorm, one_pow, one_mul]
  rw [← hnorm_coeff]
  have hf := poly_coeff_eq_fourier_zero_two_pi F k
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_eq : ‖(2 * Real.pi : ℂ) * F.coeff k‖ = (2 * Real.pi) * ‖F.coeff k‖ := by
    rw [norm_mul, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2pi_pos]
  have hint_norm : IntervalIntegrable
      (fun φ : ℝ => ‖F.eval (Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))‖) volume 0 (2 * Real.pi) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact ((F.continuous.comp (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).norm
  have hle_int : ‖(2 * Real.pi : ℂ) * F.coeff k‖ ≤
      ∫ _φ in (0 : ℝ)..(2 * Real.pi), ((2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)) := by
    rw [hf]
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on h2pi_pos.le hint_norm
      (continuous_const.intervalIntegrable _ _) ?_
    intro φ _
    have hcexp_neg : ‖Complex.exp (-Complex.I * (k : ℂ) * (φ : ℂ))‖ = 1 := by
      have : -Complex.I * (k : ℂ) * (φ : ℂ) = ((-(k * φ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]
      exact Complex.norm_exp_ofReal_mul_I _
    have hterm : ∀ j ∈ Finset.range (2 * n),
        ‖eval (Complex.exp (Complex.I * (φ : ℂ))) ((1 : ℂ[X]) + C (q ^ j) * X)‖ =
          2 * |Real.cos (φ / 2 + (j : ℝ) * t)| := by
      intro j _
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
      have harg : q ^ j * Complex.exp (Complex.I * (φ : ℂ)) =
          Complex.exp (Complex.I * ((φ + 2 * (j : ℝ) * t : ℝ) : ℂ)) := by
        dsimp [q]
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [harg, norm_one_add_cexp]
      congr 2
      ring
    rw [norm_mul, hcexp_neg, mul_one]
    dsimp [F]
    rw [eval_prod, norm_prod]
    calc
      ∏ j ∈ Finset.range (2 * n),
          ‖eval (Complex.exp (Complex.I * (φ : ℂ))) ((1 : ℂ[X]) + C (q ^ j) * X)‖
          = ∏ j ∈ Finset.range (2 * n), (2 * |Real.cos (φ / 2 + (j : ℝ) * t)|) :=
            Finset.prod_congr rfl hterm
      _ ≤ (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) :=
            cos_prod_tail_bound hn hlo hhi φ
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, h2pi_eq] at hle_int
  exact le_of_mul_le_mul_left hle_int h2pi_pos

private lemma norm_aeval_qCat_tail {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hlo : Real.pi / (2 * n) ≤ |t|) (hhi : |t| ≤ Real.pi / 2) :
    ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖ ≤
      2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by
  have hpos_case : ∀ s : ℝ, Real.pi / (2 * n) ≤ s → s ≤ Real.pi / 2 →
      ‖aeval (Complex.exp (2 * Complex.I * (s : ℂ))) (qCat n)‖ ≤
        2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by
    intro s hs1 hs2
    rw [qCat_eq n hn, map_sub, map_mul, aeval_X]
    set q : ℂ := Complex.exp (2 * Complex.I * (s : ℂ))
    have hqn : ‖q‖ = 1 := by
      have : 2 * Complex.I * (s : ℂ) = ((2 * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [show q = Complex.exp (((2 * s : ℝ) : ℂ) * Complex.I) by dsimp [q]; rw [this]]
      exact Complex.norm_exp_ofReal_mul_I _
    calc
      ‖aeval q (qb (2 * n) n) - q * aeval q (qb (2 * n) (n - 1))‖
          ≤ ‖aeval q (qb (2 * n) n)‖ + ‖q * aeval q (qb (2 * n) (n - 1))‖ :=
            norm_sub_le _ _
      _ = ‖aeval q (qb (2 * n) n)‖ + ‖aeval q (qb (2 * n) (n - 1))‖ := by
            rw [norm_mul, hqn, one_mul]
      _ ≤ (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) +
            (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) :=
            add_le_add (norm_aeval_qb_tail hn hs1 hs2) (norm_aeval_qb_tail hn hs1 hs2)
      _ = 2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by ring
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hlo hhi
    exact hpos_case t hlo hhi
  · rw [abs_of_nonpos ht] at hlo hhi
    have hconj : Complex.exp (2 * Complex.I * (t : ℂ)) =
        star (Complex.exp (2 * Complex.I * ((-t : ℝ) : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hconj, aeval_star_int_poly, norm_star]
    exact hpos_case (-t) hlo hhi

/-! ### Part 4: Central trigonometric identities and bounds on [-π / (2n), π / (2n)] -/

private lemma sin_le_id {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x :=
  Real.sin_le hx

private lemma one_sub_sq_div_two_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 ≤ Real.cos x := by
  let g : ℝ → ℝ := fun u => Real.cos u - (1 - u ^ 2 / 2)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_cos).sub (continuous_const.sub ((continuous_pow 2).div_const 2))).continuousOn
    · exact ((Real.differentiable_cos).sub
        ((differentiable_const _).sub ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro u hu
      rw [interior_Ici] at hu
      have hd : HasDerivAt g (-Real.sin u + u) u := by
        have h1 := Real.hasDerivAt_cos u
        have h2 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / 2) (-u) u :=
          ((hasDerivAt_const u 1).sub ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv
            (by norm_num)
        exact (h1.sub h2).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [sin_le_id hu.le]
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  dsimp [g] at h0
  simp at h0
  linarith

private lemma sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun u => Real.sin u - (u - u ^ 3 / 6)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_sin).sub
        (continuous_id.sub ((continuous_pow 3).div_const 6))).continuousOn
    · exact ((Real.differentiable_sin).sub
        (differentiable_id.sub ((differentiable_pow 3).div_const 6))).differentiableOn
    · intro u hu
      rw [interior_Ici] at hu
      have hd : HasDerivAt g (Real.cos u - (1 - u ^ 2 / 2)) u := by
        have h1 := Real.hasDerivAt_sin u
        have h2 : HasDerivAt (fun t : ℝ => t - t ^ 3 / 6) (1 - u ^ 2 / 2) u :=
          ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).congr_deriv
            (by norm_num; ring)
        exact h1.sub h2
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos hu.le]
  have h0 : g 0 ≤ g x := hmono (by simp) hx hx
  dsimp [g] at h0
  simp at h0
  linarith

private lemma sin_sub_id_mul_cos_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    0 ≤ Real.sin u - u * Real.cos u := by
  let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hmono : MonotoneOn g (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) ?_ ?_ ?_
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (Real.differentiable_sin.sub
        (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt g (t * Real.sin t) t := by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
        exact (h1.sub h2).congr_deriv (by simp [id])
      rw [hd.deriv]
      exact mul_nonneg ht.1.le (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le)
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hupi⟩ hu0
  dsimp [g] at h0
  simp at h0
  linarith

private lemma id_mul_cos_le_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi) :
    u * Real.cos u ≤ (1 - u ^ 2 / 3) * Real.sin u := by
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 3) * Real.sin t - t * Real.cos t
  have hmono : MonotoneOn f (Set.Icc 0 Real.pi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) ?_ ?_ ?_
    · exact (((continuous_const.sub ((continuous_pow 2).div_const 3)).mul Real.continuous_sin).sub
        (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (((differentiable_const _).sub
        ((differentiable_pow 2).div_const 3)).mul Real.differentiable_sin |>.sub
        (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt f ((t / 3) * (Real.sin t - t * Real.cos t)) t := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2 / 3) (-(2 * t) / 3) t :=
          ((hasDerivAt_const t 1).sub ((hasDerivAt_pow 2 t).div_const 3)).congr_deriv
            (by norm_num; ring)
        have h12 := h1.mul (Real.hasDerivAt_sin t)
        have h3 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
        exact (h12.sub h3).congr_deriv (by simp [id]; ring)
      rw [hd.deriv]
      exact mul_nonneg (div_nonneg ht.1.le (by norm_num))
        (sin_sub_id_mul_cos_nonneg ht.1.le ht.2.le)
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0, hupi⟩ hu0
  dsimp [f] at h0
  simp at h0
  linarith

private lemma antitone_sin_div_mul_exp :
    AntitoneOn (fun u : ℝ => (Real.sin u / u) * Real.exp (u ^ 2 / 6)) (Set.Ioo 0 Real.pi) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 Real.pi) ?_ ?_ ?_
  · refine ContinuousOn.mul ?_ (Real.continuous_exp.comp ((continuous_pow 2).div_const 6)).continuousOn
    exact Real.continuous_sin.continuousOn.div continuousOn_id (fun u hu => ne_of_gt hu.1)
  · intro u hu
    rw [interior_Ioo] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    refine (((Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu0).mul
      (((hasDerivAt_pow 2 u).div_const 6).exp)).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have hdsin := (Real.hasDerivAt_sin u).div (hasDerivAt_id u) hu0
    have hdexp : HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 6))
        ((u / 3) * Real.exp (u ^ 2 / 6)) u :=
      (((hasDerivAt_pow 2 u).div_const 6).exp).congr_deriv (by norm_num; ring)
    have hprod : HasDerivAt (fun x : ℝ => Real.sin x / x * Real.exp (x ^ 2 / 6))
        ((Real.cos u * u - Real.sin u * 1) / u ^ 2 * Real.exp (u ^ 2 / 6) +
          Real.sin u / u * (u / 3 * Real.exp (u ^ 2 / 6))) u :=
      hdsin.mul hdexp
    have hd_eq : (Real.cos u * u - Real.sin u * 1) / u ^ 2 * Real.exp (u ^ 2 / 6) +
        Real.sin u / u * (u / 3 * Real.exp (u ^ 2 / 6)) =
        ((u * Real.cos u - (1 - u ^ 2 / 3) * Real.sin u) / u ^ 2) * Real.exp (u ^ 2 / 6) := by
      field_simp [hu0]
      ring
    rw [hprod.deriv, hd_eq]
    have hnum : u * Real.cos u - (1 - u ^ 2 / 3) * Real.sin u ≤ 0 := by
      linarith [id_mul_cos_le_sub_sq hu.1.le hu.2.le]
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg u)) (Real.exp_pos _).le

private lemma sin_div_le_exp_neg {y : ℝ} (hy0 : 0 < y) (hypi : y < Real.pi) :
    Real.sin y / y ≤ Real.exp (-(y ^ 2 / 6)) := by
  have htend : Tendsto (fun u : ℝ => (Real.sin u / u) * Real.exp (u ^ 2 / 6)) (𝓝[>] 0) (𝓝 1) := by
    have hs : Tendsto (slope Real.sin 0) (𝓝[≠] 0) (𝓝 (Real.cos 0)) :=
      hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
    have hs' : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
      have hsub := hs.mono_left (nhdsWithin_mono 0 fun x hx => ne_of_gt hx)
      rw [Real.cos_zero] at hsub
      exact hsub.congr fun u => by simp [slope_def_field]
    have he : Tendsto (fun u : ℝ => Real.exp (u ^ 2 / 6)) (𝓝[>] 0) (𝓝 1) := by
      have hcw : ContinuousWithinAt (fun u : ℝ => Real.exp (u ^ 2 / 6)) (Set.Ioi 0) 0 :=
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 6)).continuousWithinAt
      simpa using hcw.tendsto
    simpa using hs'.mul he
  have hle : (Real.sin y / y) * Real.exp (y ^ 2 / 6) ≤ 1 := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioo_mem_nhdsGT hy0] with u hu
    exact antitone_sin_div_mul_exp ⟨hu.1, hu.2.trans hypi⟩ ⟨hy0, hypi⟩ hu.2.le
  calc
    Real.sin y / y = ((Real.sin y / y) * Real.exp (y ^ 2 / 6)) * Real.exp (-(y ^ 2 / 6)) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(y ^ 2 / 6)) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (-(y ^ 2 / 6)) := one_mul _

private lemma one_sub_ge_exp {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    Real.exp (-δ - δ ^ 2) ≤ 1 - δ := by
  let g : ℝ → ℝ := fun u => (1 - u) * Real.exp (u + u ^ 2)
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ((continuous_const.sub continuous_id).mul
        (Real.continuous_exp.comp (continuous_id.add (continuous_pow 2)))).continuousOn
    · exact (((differentiable_const _).sub differentiable_id).mul
        ((differentiable_id.add (differentiable_pow 2)).exp)).differentiableOn
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt g (u * (1 - 2 * u) * Real.exp (u + u ^ 2)) u := by
        have h1' : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
          have := (hasDerivAt_id u).const_sub 1
          exact this.congr_deriv (by ring)
        have h2' : HasDerivAt (fun t : ℝ => Real.exp (t + t ^ 2))
            ((1 + 2 * u) * Real.exp (u + u ^ 2)) u :=
          (((hasDerivAt_id u).add (hasDerivAt_pow 2 u)).exp).congr_deriv (by norm_num; ring)
        exact (h1'.mul h2').congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_nonneg (mul_nonneg hu.1.le (by linarith [hu.2])) (Real.exp_pos _).le
  have hle : g 0 ≤ g δ := hmono ⟨le_rfl, by norm_num⟩ ⟨h0, h1⟩ h0
  dsimp [g] at hle
  simp at hle
  calc
    Real.exp (-δ - δ ^ 2) = 1 * Real.exp (-δ - δ ^ 2) := (one_mul _).symm
    _ ≤ ((1 - δ) * Real.exp (δ + δ ^ 2)) * Real.exp (-δ - δ ^ 2) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = 1 - δ := by
      rw [mul_assoc, ← Real.exp_add, show δ + δ ^ 2 + (-δ - δ ^ 2) = 0 by ring,
        Real.exp_zero, mul_one]

private lemma sum_Icc_linear_quad (n : ℕ) (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) ^ 2 + 2 * (n : ℝ) * (j : ℝ))) =
      2 * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have hsum_j : ∑ j ∈ Finset.Icc 2 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 - 1 := by
    have h1 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) = 1 + ∑ j ∈ Finset.Icc 2 n, (j : ℝ) := by
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext x; simp [Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simp
    have hnat : 2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
      have hrg : 2 * ∑ j ∈ Finset.range (n + 1), j = n * (n + 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two (n + 1)
      have h0 : ∑ j ∈ Finset.range (n + 1), j = ∑ j ∈ Finset.Icc 1 n, j := by
        rw [Finset.sum_range_succ']
        have : ∑ i ∈ Finset.range n, (i + 1) = ∑ j ∈ Finset.Icc 1 n, j := by
          refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Icc]; omega
          · intro a _ b _ h; omega
          · intro j hj; rw [Finset.mem_Icc] at hj; refine ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        simpa using this
      omega
    have hnatR : (∑ j ∈ Finset.Icc 1 n, (j : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have h2 : ((2 * ∑ j ∈ Finset.Icc 1 n, j : ℕ) : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h2
      linarith
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum, hsum_j]
  have hn_cast : ((n + 1 - 2 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [nsmul_eq_mul, hn_cast]
  ring

private lemma cexp_I_mul_ne_one {x : ℝ} (hx0 : 0 < x) (hx2pi : x < 2 * Real.pi) :
    Complex.exp (Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have him : x = (k : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa [mul_comm] using this
  have hpi : 0 < 2 * Real.pi := by positivity
  rcases le_or_gt k 0 with hk0 | hk1
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    nlinarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith

private lemma qCat_eval_sin {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht0 : 0 < t)
    (htpi : t ≤ Real.pi / (2 * n)) :
    aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
        Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
      ((∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * t) / Real.sin (j * t) : ℝ) : ℂ) := by
  set q : ℂ := Complex.exp (2 * Complex.I * (t : ℂ))
  have hprod := congrArg (aeval q) (qCat_prod_Icc n (by omega))
  rw [map_mul, map_prod, map_prod] at hprod
  have hsin_pos : ∀ j ∈ Finset.Icc 2 n, 0 < Real.sin (j * t) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjR : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hjt0 : 0 < (j : ℝ) * t := mul_pos hjR ht0
    have hjtpi : (j : ℝ) * t ≤ Real.pi / 2 := by
      have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.2
      calc
        (j : ℝ) * t ≤ (n : ℝ) * (Real.pi / (2 * n)) :=
          mul_le_mul hjn htpi ht0.le (by positivity)
        _ = Real.pi / 2 := by
          have hnR : (n : ℝ) ≠ 0 := by positivity
          field_simp [hnR]
    exact Real.sin_pos_of_pos_of_lt_pi hjt0 (lt_of_le_of_lt hjtpi (by linarith [Real.pi_pos]))
  have h1sub : ∀ m : ℕ, 1 - q ^ m =
      Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
        ((-2 * Complex.I) * (Real.sin ((m : ℝ) * t) : ℂ)) := by
    intro m
    have hexp : q ^ m = Complex.exp (2 * Complex.I * ((m : ℂ) * (t : ℂ))) := by
      dsimp [q]; rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hexp, Complex.ofReal_sin, Complex.sin]
    push_cast
    have h1 : Complex.I * ((m : ℂ) * (t : ℂ)) + Complex.I * ((m : ℂ) * (t : ℂ)) =
        2 * Complex.I * ((m : ℂ) * (t : ℂ)) := by ring
    have h2 : Complex.I * ((m : ℂ) * (t : ℂ)) + -(Complex.I * ((m : ℂ) * (t : ℂ))) = 0 := by ring
    have hmul : Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
        ((-2 * Complex.I) * ((Complex.exp (-((m : ℂ) * (t : ℂ)) * Complex.I) -
          Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) * Complex.I / 2)) =
        Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
          Complex.exp (-(Complex.I * ((m : ℂ) * (t : ℂ)))) -
        Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
          Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) := by
      have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc
        Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
            ((-2 * Complex.I) * ((Complex.exp (-((m : ℂ) * (t : ℂ)) * Complex.I) -
              Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I)) * Complex.I / 2))
            = Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
                ((-(Complex.I * Complex.I)) * (Complex.exp (-((m : ℂ) * (t : ℂ)) * Complex.I) -
                  Complex.exp ((m : ℂ) * (t : ℂ) * Complex.I))) := by ring
        _ = Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
              (Complex.exp (-(Complex.I * ((m : ℂ) * (t : ℂ)))) -
                Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ)))) := by
            rw [hi2]; norm_num; congr 2 <;> ring
        _ = Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
              Complex.exp (-(Complex.I * ((m : ℂ) * (t : ℂ)))) -
            Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) *
              Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ))) := by ring
    rw [hmul, ← Complex.exp_add, ← Complex.exp_add, h1, h2, Complex.exp_zero]
  have hlhs_prod : (∏ j ∈ Finset.Icc 2 n, aeval q (1 - (X : ℤ[X]) ^ j)) =
      (-2 * Complex.I) ^ (n - 1) *
        (∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
        ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ) := by
    have hcon : ∀ j ∈ Finset.Icc 2 n, aeval q (1 - (X : ℤ[X]) ^ j) =
        (-2 * Complex.I) * Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ))) *
          (Real.sin ((j : ℝ) * t) : ℂ) := by
      intro j _
      simp only [map_sub, map_one, map_pow, aeval_X]
      rw [h1sub j]
      ring
    rw [Finset.prod_congr rfl hcon, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Nat.card_Icc]
    have hcard : n + 1 - 2 = n - 1 := by omega
    rw [hcard]
    push_cast
    rfl
  have hrhs_prod : (∏ j ∈ Finset.Icc 2 n, aeval q (1 - (X : ℤ[X]) ^ (n + j))) =
      (-2 * Complex.I) ^ (n - 1) *
        Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
        (∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
        ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
    have hcon : ∀ j ∈ Finset.Icc 2 n, aeval q (1 - (X : ℤ[X]) ^ (n + j)) =
        ((-2 * Complex.I) * Complex.exp (Complex.I * ((n : ℂ) * (t : ℂ)))) *
          (Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ))) *
          (Real.sin (((n + j : ℕ) : ℝ) * t) : ℂ)) := by
      intro j _
      simp only [map_sub, map_one, map_pow, aeval_X]
      rw [h1sub (n + j)]
      have hexp : Complex.exp (Complex.I * (((n + j : ℕ) : ℂ) * (t : ℂ))) =
          Complex.exp (Complex.I * ((n : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hexp]
      ring
    rw [Finset.prod_congr rfl hcon, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_mul_distrib, Nat.card_Icc]
    have hcard : n + 1 - 2 = n - 1 := by omega
    rw [hcard, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring
  rw [hlhs_prod, hrhs_prod] at hprod
  have h2i_ne : (-2 * Complex.I : ℂ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  have hexp_ne : (∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => Complex.exp_ne_zero _
  have hsin_ne : ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j hj => (hsin_pos j hj).ne'
  have hprod_simp : aeval q (qCat n) *
      ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
        ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero h2i_ne hexp_ne)
    calc
      ((-2 * Complex.I) ^ (n - 1) *
          ∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
          (aeval q (qCat n) * ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ))
          = aeval q (qCat n) * ((-2 * Complex.I) ^ (n - 1) *
              (∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
              ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ)) := by ring
      _ = (-2 * Complex.I) ^ (n - 1) *
            Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
            (∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
            ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) := hprod
      _ = ((-2 * Complex.I) ^ (n - 1) *
              ∏ j ∈ Finset.Icc 2 n, Complex.exp (Complex.I * ((j : ℂ) * (t : ℂ)))) *
            (Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
              ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ)) := by ring
  have hmul_exp : Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
      Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ) +
      -Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ) = 0 by ring, Complex.exp_zero]
  have hprod_div : (∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * t) / Real.sin (j * t)) =
      (∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t)) /
        (∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t)) := by
    rw [Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hprod_div, Complex.ofReal_div]
  apply mul_right_cancel₀ hsin_ne
  calc
    aeval q (qCat n) * Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
        ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ)
        = (aeval q (qCat n) * ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) := by ring
    _ = Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
          ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) := by rw [hprod_simp]
    _ = ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))) := by ring
    _ = ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) := by
          rw [hmul_exp, mul_one]
    _ = ((∏ j ∈ Finset.Icc 2 n, Real.sin (((n + j : ℕ) : ℝ) * t) : ℝ) : ℂ) /
          ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ) *
          ((∏ j ∈ Finset.Icc 2 n, Real.sin ((j : ℝ) * t) : ℝ) : ℂ) :=
          (div_mul_cancel₀ _ hsin_ne).symm

private noncomputable def midVal (n : ℕ) (t : ℝ) : ℝ :=
  (aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
    Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))).re

private lemma midVal_spec {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : |t| ≤ Real.pi / (2 * n)) :
    aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
        Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
      (midVal n t : ℂ) ∧
    0 ≤ midVal n t ∧
    midVal n t ≤ (((2 * n).choose n : ℝ) / (n + 1)) *
      Real.exp (-(n : ℝ) * ((n : ℝ) ^ 2 - 1) * t ^ 2 / 3) := by
  have hpos_branch : ∀ s : ℝ, 0 < s → s ≤ Real.pi / (2 * n) →
      aeval (Complex.exp (2 * Complex.I * (s : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (s : ℂ)) =
        ((∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s) : ℝ) : ℂ) ∧
      0 ≤ (∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s)) ∧
      (∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s)) ≤
        (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.exp (-(n : ℝ) * ((n : ℝ) ^ 2 - 1) * s ^ 2 / 3) := by
    intro s hs0 hspi
    have hnpos0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    refine ⟨qCat_eval_sin hn hs0 hspi, ?_, ?_⟩
    · refine Finset.prod_nonneg fun j hj => div_nonneg ?_ ?_
      · rw [Finset.mem_Icc] at hj
        have h1 : 0 ≤ ((n : ℝ) + j) * s := by positivity
        have h2 : ((n : ℝ) + j) * s ≤ Real.pi := by
          have hj2 : (n : ℝ) + j ≤ 2 * n := by exact_mod_cast show n + j ≤ 2 * n by omega
          calc
            ((n : ℝ) + j) * s ≤ (2 * (n : ℝ)) * (Real.pi / (2 * n)) :=
              mul_le_mul hj2 hspi hs0.le (by positivity)
            _ = Real.pi := by field_simp [hnpos0.ne']
        exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      · rw [Finset.mem_Icc] at hj
        have h1 : 0 ≤ (j : ℝ) * s := by positivity
        have h2 : (j : ℝ) * s ≤ Real.pi := by
          have hj2 : (j : ℝ) ≤ 2 * n := by exact_mod_cast show j ≤ 2 * n by omega
          calc
            (j : ℝ) * s ≤ (2 * (n : ℝ)) * (Real.pi / (2 * n)) :=
              mul_le_mul hj2 hspi hs0.le (by positivity)
            _ = Real.pi := by field_simp [hnpos0.ne']
        exact Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
    · have hterm : ∀ j ∈ Finset.Icc 2 n,
          Real.sin ((n + j) * s) / Real.sin (j * s) ≤
            ((n + j : ℝ) / j) * Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
        have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hy0 : 0 < (j : ℝ) * s := mul_pos hjpos hs0
        have hx0 : 0 < ((n : ℝ) + j) * s := by positivity
        have hy_le : (j : ℝ) * s < Real.pi := by
          have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.2
          calc
            (j : ℝ) * s ≤ (n : ℝ) * (Real.pi / (2 * n)) :=
              mul_le_mul hjn hspi hs0.le (by positivity)
            _ = Real.pi / 2 := by field_simp [hnpos.ne']
            _ < Real.pi := by linarith [Real.pi_pos]
        have hsin_y : 0 < Real.sin ((j : ℝ) * s) :=
          Real.sin_pos_of_pos_of_lt_pi hy0 hy_le
        have hx_le : ((n : ℝ) + j) * s ≤ Real.pi := by
          have hj2 : (n : ℝ) + j ≤ 2 * n := by exact_mod_cast show n + j ≤ 2 * n by omega
          calc
            ((n : ℝ) + j) * s ≤ (2 * (n : ℝ)) * (Real.pi / (2 * n)) :=
              mul_le_mul hj2 hspi hs0.le (by positivity)
            _ = Real.pi := by field_simp [hnpos.ne']
        by_cases hxpi : ((n : ℝ) + j) * s = Real.pi
        · rw [hxpi, Real.sin_pi, zero_div]
          positivity
        · have hx_lt : ((n : ℝ) + j) * s < Real.pi := lt_of_le_of_ne hx_le hxpi
          have hxy : (j : ℝ) * s ≤ ((n : ℝ) + j) * s := by nlinarith
          have hant := antitone_sin_div_mul_exp ⟨hy0, hy_le⟩ ⟨hx0, hx_lt⟩ hxy
          have hsinx_div : Real.sin (((n : ℝ) + j) * s) / (((n : ℝ) + j) * s) ≤
              (Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by
            have hdiff : ((j : ℝ) * s) ^ 2 / 6 + -((((n : ℝ) + j) * s) ^ 2 / 6) =
                -(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) := by ring
            calc
              Real.sin (((n : ℝ) + j) * s) / (((n : ℝ) + j) * s)
                  = ((Real.sin (((n : ℝ) + j) * s) / (((n : ℝ) + j) * s)) *
                      Real.exp ((((n : ℝ) + j) * s) ^ 2 / 6)) *
                      Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6)) := by
                    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
              _ ≤ ((Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                      Real.exp (((j : ℝ) * s) ^ 2 / 6)) *
                      Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6)) :=
                    mul_le_mul_of_nonneg_right hant (Real.exp_pos _).le
              _ = (Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                    Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by
                    rw [mul_assoc, ← Real.exp_add, hdiff]
          have hmul_x : Real.sin (((n : ℝ) + j) * s) ≤
              (((n : ℝ) + j) * s) * (Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by
            calc
              Real.sin (((n : ℝ) + j) * s)
                  = (((n : ℝ) + j) * s) *
                      (Real.sin (((n : ℝ) + j) * s) / (((n : ℝ) + j) * s)) := by
                    field_simp [hx0.ne']
              _ ≤ (((n : ℝ) + j) * s) * ((Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                      Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6))) :=
                    mul_le_mul_of_nonneg_left hsinx_div hx0.le
              _ = (((n : ℝ) + j) * s) * (Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) *
                      Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by ring
          have hfrac : (((n : ℝ) + j) * s) * (Real.sin ((j : ℝ) * s) / ((j : ℝ) * s)) =
              ((n + j : ℝ) / j) * Real.sin ((j : ℝ) * s) := by
            field_simp [hs0.ne', hjpos.ne']
          rw [hfrac] at hmul_x
          rw [div_le_iff₀ hsin_y]
          linarith [hmul_x]
      have hterm_nonneg : ∀ j ∈ Finset.Icc 2 n, 0 ≤ Real.sin ((n + j) * s) / Real.sin (j * s) := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have h1 : 0 ≤ ((n : ℝ) + j) * s := by positivity
        have h2 : ((n : ℝ) + j) * s ≤ Real.pi := by
          have hj2 : (n : ℝ) + j ≤ 2 * n := by exact_mod_cast show n + j ≤ 2 * n by omega
          calc
            ((n : ℝ) + j) * s ≤ (2 * (n : ℝ)) * (Real.pi / (2 * n)) :=
              mul_le_mul hj2 hspi hs0.le (by positivity)
            _ = Real.pi := by field_simp [hnpos0.ne']
        have h3 : 0 ≤ (j : ℝ) * s := by positivity
        have h4 : (j : ℝ) * s ≤ Real.pi := by
          have hj2 : (j : ℝ) ≤ 2 * n := by exact_mod_cast show j ≤ 2 * n by omega
          calc
            (j : ℝ) * s ≤ (2 * (n : ℝ)) * (Real.pi / (2 * n)) :=
              mul_le_mul hj2 hspi hs0.le (by positivity)
            _ = Real.pi := by field_simp [hnpos0.ne']
        exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
          (Real.sin_nonneg_of_nonneg_of_le_pi h3 h4)
      calc
        ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s)
            ≤ ∏ j ∈ Finset.Icc 2 n,
                (((n + j : ℝ) / j) * Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6))) :=
              Finset.prod_le_prod hterm_nonneg hterm
        _ = (∏ j ∈ Finset.Icc 2 n, ((n + j : ℝ) / j)) *
              (∏ j ∈ Finset.Icc 2 n, Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6))) :=
              Finset.prod_mul_distrib
        _ = (((2 * n).choose n : ℝ) / (n + 1)) *
              Real.exp (∑ j ∈ Finset.Icc 2 n, -(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6)) := by
              rw [prod_Icc_eq_catalan n (by omega), ← Real.exp_sum]
        _ = (((2 * n).choose n : ℝ) / (n + 1)) *
              Real.exp (-(n : ℝ) * ((n : ℝ) ^ 2 - 1) * s ^ 2 / 3) := by
              congr 2
              rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.sum_mul,
                sum_Icc_linear_quad n hn]
              ring
  rcases lt_trichotomy 0 t with ht0 | rfl | ht0
  · rw [abs_of_pos ht0] at ht
    obtain ⟨heq, h0, hle⟩ := hpos_branch t ht0 ht
    have hre : midVal n t = ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * t) / Real.sin (j * t) := by
      dsimp [midVal]; rw [heq, Complex.ofReal_re]
    rw [hre]
    exact ⟨heq, h0, hle⟩
  · have hev : aeval (Complex.exp (2 * Complex.I * ((0 : ℝ) : ℂ))) (qCat n) *
        Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) =
        Complex.ofReal (((2 * n).choose n : ℝ) / (n + 1)) := by
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      rw [aeval_one_int (qCat n)]
      have hq : (((qCat n).eval (1 : ℤ) : ℤ) : ℂ) =
          Complex.ofReal (((qCat n).eval (1 : ℤ) : ℤ) : ℝ) := by norm_cast
      rw [hq, qCat_eval_one]
    have hre : midVal n 0 = ((2 * n).choose n : ℝ) / (n + 1) := by
      dsimp [midVal]
      have hc := congrArg Complex.re hev
      rw [Complex.ofReal_re] at hc
      simpa only [Complex.ofReal_zero] using hc
    rw [hre]
    refine ⟨?_, by positivity, ?_⟩
    · simpa only [Complex.ofReal_zero] using hev
    · simp
  · rw [abs_of_neg ht0] at ht
    obtain ⟨heq, h0, hle⟩ := hpos_branch (-t) (by linarith) ht
    have hconj : aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
        Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
        star (aeval (Complex.exp (2 * Complex.I * ((-t : ℝ) : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((-t : ℝ) : ℂ))) := by
      have hc1 : Complex.exp (2 * Complex.I * (t : ℂ)) =
          star (Complex.exp (2 * Complex.I * ((-t : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
        push_cast; ring
      have hc2 : Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
          star (Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((-t : ℝ) : ℂ))) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast]
        push_cast; ring
      rw [hc1, hc2, aeval_star_int_poly, star_mul']
    rw [heq, Complex.star_def, Complex.conj_ofReal] at hconj
    have hre : midVal n t = ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * (-t)) / Real.sin (j * (-t)) := by
      dsimp [midVal]; rw [hconj, Complex.ofReal_re]
    rw [hre]
    refine ⟨hconj, h0, ?_⟩
    simpa [neg_sq] using hle

private lemma midVal_lower_bound {n : ℕ} (hn : 2 ≤ n) {A t : ℝ} (hA : 0 < A)
    (ht : |t| ≤ A / ((n : ℝ) * Real.sqrt n))
    (hsmall : 2 * A / Real.sqrt n ≤ 1) :
    (((2 * n).choose n : ℝ) / (n + 1)) *
        Real.exp (-(n : ℝ) ^ 3 * t ^ 2 / 3 - A ^ 4 / (n : ℝ)) ≤
      midVal n t := by
  have hpi_le : A / ((n : ℝ) * Real.sqrt n) ≤ Real.pi / (2 * n) := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
    have h1 : A / ((n : ℝ) * Real.sqrt n) ≤ 1 / (2 * n) := by
      have : 2 * A ≤ Real.sqrt n := by
        rwa [div_le_one hsq] at hsmall
      rw [div_le_div_iff₀ (mul_pos hnR hsq) (by positivity)]
      nlinarith
    calc
      A / ((n : ℝ) * Real.sqrt n) ≤ 1 / (2 * n) := h1
      _ ≤ Real.pi / (2 * n) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith [Real.two_le_pi]
  have hsp := (midVal_spec hn (ht.trans hpi_le)).1
  have hpos_branch : ∀ s : ℝ, 0 < s → s ≤ A / ((n : ℝ) * Real.sqrt n) →
      (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.exp (-(n : ℝ) ^ 3 * s ^ 2 / 3 - A ^ 4 / (n : ℝ)) ≤
        ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s) := by
    intro s hs0 hsA
    have h2ns : 2 * (n : ℝ) * s ≤ 1 := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
      calc
        2 * (n : ℝ) * s ≤ 2 * (n : ℝ) * (A / ((n : ℝ) * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left hsA (by positivity)
        _ = 2 * A / Real.sqrt n := by field_simp [hnR.ne']
        _ ≤ 1 := hsmall
    have hterm : ∀ j ∈ Finset.Icc 2 n,
        ((n + j : ℝ) / j) *
            Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
              (((n : ℝ) + j) * s) ^ 4 / 36) ≤
          Real.sin ((n + j) * s) / Real.sin (j * s) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hjpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hx_pos : 0 < ((n : ℝ) + j) * s := by positivity
      have hx_le1 : ((n : ℝ) + j) * s ≤ 1 := by
        have hj2 : (n : ℝ) + j ≤ 2 * n := by exact_mod_cast show n + j ≤ 2 * n by omega
        calc
          ((n : ℝ) + j) * s ≤ (2 * (n : ℝ)) * s := mul_le_mul_of_nonneg_right hj2 hs0.le
          _ = 2 * (n : ℝ) * s := by ring
          _ ≤ 1 := h2ns
      have hy_pos : 0 < (j : ℝ) * s := mul_pos hjpos hs0
      have hy_lt : (j : ℝ) * s < Real.pi := by
        calc
          (j : ℝ) * s ≤ ((n : ℝ) + j) * s := by nlinarith
          _ ≤ 1 := hx_le1
          _ < Real.pi := by linarith [Real.two_le_pi]
      have hsin_x : (((n : ℝ) + j) * s) *
          Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6) - ((((n : ℝ) + j) * s) ^ 4 / 36)) ≤
          Real.sin (((n : ℝ) + j) * s) := by
        have hsub := sub_cube_div_six_le_sin hx_pos.le
        set x := ((n : ℝ) + j) * s
        have hδ0 : 0 ≤ x ^ 2 / 6 := by positivity
        have hδ1 : x ^ 2 / 6 ≤ 1 / 2 := by nlinarith [hx_le1]
        have hexp := one_sub_ge_exp hδ0 hδ1
        have hpow4 : (x ^ 2 / 6) ^ 2 = x ^ 4 / 36 := by ring
        rw [hpow4] at hexp
        calc
          x * Real.exp (-(x ^ 2 / 6) - x ^ 4 / 36) ≤ x * (1 - x ^ 2 / 6) :=
            mul_le_mul_of_nonneg_left hexp hx_pos.le
          _ = x - x ^ 3 / 6 := by ring
          _ ≤ Real.sin x := hsub
      have hsin_y_ub : Real.sin ((j : ℝ) * s) ≤
          ((j : ℝ) * s) * Real.exp (-(((j : ℝ) * s) ^ 2 / 6)) := by
        have hsin_y_div := sin_div_le_exp_neg hy_pos hy_lt
        rwa [div_le_iff₀ hy_pos, mul_comm (Real.exp _)] at hsin_y_div
      have hsin_y_pos : 0 < Real.sin ((j : ℝ) * s) := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_lt
      have hLHS : ((n + j : ℝ) / j) *
          Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) - (((n : ℝ) + j) * s) ^ 4 / 36) =
          ((((n : ℝ) + j) * s) *
            Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6) - ((((n : ℝ) + j) * s) ^ 4 / 36))) /
          (((j : ℝ) * s) * Real.exp (-(((j : ℝ) * s) ^ 2 / 6))) := by
        have hexp_ne : Real.exp (-(((j : ℝ) * s) ^ 2 / 6)) ≠ 0 := (Real.exp_pos _).ne'
        rw [eq_div_iff (mul_ne_zero hy_pos.ne' hexp_ne)]
        have hexp_mul : Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
              (((n : ℝ) + j) * s) ^ 4 / 36) *
            Real.exp (-(((j : ℝ) * s) ^ 2 / 6)) =
            Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6) - ((((n : ℝ) + j) * s) ^ 4 / 36)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc
          ((n + j : ℝ) / j) *
              Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
                (((n : ℝ) + j) * s) ^ 4 / 36) *
              (((j : ℝ) * s) * Real.exp (-(((j : ℝ) * s) ^ 2 / 6)))
              = (((n + j : ℝ) / j) * ((j : ℝ) * s)) *
                  (Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
                    (((n : ℝ) + j) * s) ^ 4 / 36) *
                    Real.exp (-(((j : ℝ) * s) ^ 2 / 6))) := by ring
          _ = (((n : ℝ) + j) * s) *
                Real.exp (-((((n : ℝ) + j) * s) ^ 2 / 6) -
                  ((((n : ℝ) + j) * s) ^ 4 / 36)) := by
              rw [hexp_mul]
              congr 1
              field_simp [hjpos.ne']
      rw [hLHS]
      have hsin_x_nn : 0 ≤ Real.sin (((n : ℝ) + j) * s) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hx_pos.le (hx_le1.trans (by linarith [Real.two_le_pi]))
      exact div_le_div₀ hsin_x_nn hsin_x hsin_y_pos hsin_y_ub
    have hprod_ge : ∏ j ∈ Finset.Icc 2 n,
        (((n + j : ℝ) / j) *
          Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
            (((n : ℝ) + j) * s) ^ 4 / 36)) ≤
        ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * s) / Real.sin (j * s) :=
      Finset.prod_le_prod (fun j _ => by positivity) hterm
    have hprod_simp : ∏ j ∈ Finset.Icc 2 n,
        (((n + j : ℝ) / j) *
          Real.exp (-(((n : ℝ) ^ 2 + 2 * n * j) * s ^ 2 / 6) -
            (((n : ℝ) + j) * s) ^ 4 / 36)) =
        (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.exp (-(n : ℝ) * ((n : ℝ) ^ 2 - 1) * s ^ 2 / 3 -
            ∑ j ∈ Finset.Icc 2 n, (((n : ℝ) + j) * s) ^ 4 / 36) := by
      rw [Finset.prod_mul_distrib, prod_Icc_eq_catalan n (by omega), ← Real.exp_sum]
      congr 2
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_Icc_linear_quad n hn]
      ring
    have hsum4_bound : ∑ j ∈ Finset.Icc 2 n, (((n : ℝ) + j) * s) ^ 4 / 36 ≤ A ^ 4 / (n : ℝ) := by
      have hterm4 : ∀ j ∈ Finset.Icc 2 n,
          (((n : ℝ) + j) * s) ^ 4 / 36 ≤ (16 : ℝ) / 36 * (n : ℝ) ^ 4 * s ^ 4 := by
        intro j hj
        rw [Finset.mem_Icc] at hj
        have hj2 : (n : ℝ) + j ≤ 2 * n := by exact_mod_cast show n + j ≤ 2 * n by omega
        have h1 : (((n : ℝ) + j) * s) ^ 4 ≤ (2 * (n : ℝ) * s) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hj2 hs0.le) 4
        calc
          (((n : ℝ) + j) * s) ^ 4 / 36 ≤ (2 * (n : ℝ) * s) ^ 4 / 36 :=
            div_le_div_of_nonneg_right h1 (by norm_num)
          _ = (16 : ℝ) / 36 * (n : ℝ) ^ 4 * s ^ 4 := by ring
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast show n + 1 - 2 ≤ n by omega
      have hs4 : s ^ 4 ≤ A ^ 4 / (n : ℝ) ^ 6 := by
        have hpow : s ^ 4 ≤ (A / ((n : ℝ) * Real.sqrt n)) ^ 4 :=
          pow_le_pow_left₀ hs0.le hsA 4
        have hsq : (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hnR.le]
        rw [div_pow, mul_pow, hsq, show (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 by ring] at hpow
        exact hpow
      calc
        ∑ j ∈ Finset.Icc 2 n, (((n : ℝ) + j) * s) ^ 4 / 36
            ≤ ∑ _j ∈ Finset.Icc 2 n, ((16 : ℝ) / 36 * (n : ℝ) ^ 4 * s ^ 4) :=
              Finset.sum_le_sum hterm4
        _ = ((Finset.Icc 2 n).card : ℝ) * ((16 : ℝ) / 36 * (n : ℝ) ^ 4 * s ^ 4) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (1 * (n : ℝ) ^ 4 * (A ^ 4 / (n : ℝ) ^ 6)) := by
              refine mul_le_mul hcard ?_ (by positivity) hnR.le
              refine mul_le_mul (by nlinarith [pow_nonneg hs0.le 4]) hs4 (by positivity) (by positivity)
        _ = A ^ 4 / (n : ℝ) := by field_simp [hnR.ne']
    have hexp_le : -(n : ℝ) ^ 3 * s ^ 2 / 3 - A ^ 4 / (n : ℝ) ≤
        -(n : ℝ) * ((n : ℝ) ^ 2 - 1) * s ^ 2 / 3 -
          ∑ j ∈ Finset.Icc 2 n, (((n : ℝ) + j) * s) ^ 4 / 36 := by
      have hn3 : -(n : ℝ) ^ 3 * s ^ 2 / 3 ≤ -(n : ℝ) * ((n : ℝ) ^ 2 - 1) * s ^ 2 / 3 := by
        have : 0 ≤ (n : ℝ) * s ^ 2 / 3 := by positivity
        linarith
      linarith
    rw [hprod_simp] at hprod_ge
    refine le_trans ?_ hprod_ge
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
  rcases lt_trichotomy 0 t with ht0 | rfl | ht0
  · rw [abs_of_pos ht0] at ht
    have hre : midVal n t = ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * t) / Real.sin (j * t) := by
      have := qCat_eval_sin hn ht0 (ht.trans hpi_le)
      dsimp [midVal]
      rw [this, Complex.ofReal_re]
    rw [hre]
    exact hpos_branch t ht0 ht
  · have hre : midVal n 0 = ((2 * n).choose n : ℝ) / (n + 1) := by
      have hev : aeval (Complex.exp (2 * Complex.I * ((0 : ℝ) : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((0 : ℝ) : ℂ)) =
          Complex.ofReal (((2 * n).choose n : ℝ) / (n + 1)) := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        rw [aeval_one_int (qCat n)]
        have hq : (((qCat n).eval (1 : ℤ) : ℤ) : ℂ) =
            Complex.ofReal (((qCat n).eval (1 : ℤ) : ℤ) : ℝ) := by norm_cast
        rw [hq, qCat_eval_one]
      dsimp [midVal]
      have hc := congrArg Complex.re hev
      rw [Complex.ofReal_re] at hc
      simpa only [Complex.ofReal_zero] using hc
    rw [hre]
    have hexp : Real.exp (-(n : ℝ) ^ 3 * 0 ^ 2 / 3 - A ^ 4 / (n : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ A ^ 4 / (n : ℝ) := by positivity
      linarith
    calc
      (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.exp (-(n : ℝ) ^ 3 * 0 ^ 2 / 3 - A ^ 4 / (n : ℝ))
          ≤ (((2 * n).choose n : ℝ) / (n + 1)) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((2 * n).choose n : ℝ) / (n + 1) := mul_one _
  · rw [abs_of_neg ht0] at ht
    have hre : midVal n t = midVal n (-t) := by
      dsimp [midVal]
      have hconj : aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
          star (aeval (Complex.exp (2 * Complex.I * ((-t : ℝ) : ℂ))) (qCat n) *
            Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((-t : ℝ) : ℂ))) := by
        have hc1 : Complex.exp (2 * Complex.I * (t : ℂ)) =
            star (Complex.exp (2 * Complex.I * ((-t : ℝ) : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
        have hc2 : Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ)) =
            star (Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * ((-t : ℝ) : ℂ))) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1; simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_natCast]
          push_cast; ring
        rw [hc1, hc2, aeval_star_int_poly, star_mul']
      rw [hconj, Complex.star_def, Complex.conj_re]
    have hre' : midVal n (-t) = ∏ j ∈ Finset.Icc 2 n, Real.sin ((n + j) * (-t)) / Real.sin (j * (-t)) := by
      have := qCat_eval_sin hn (by linarith) (ht.trans hpi_le)
      dsimp [midVal]
      rw [this, Complex.ofReal_re]
    rw [hre, hre']
    simpa [neg_sq] using hpos_branch (-t) (by linarith) ht

/-! ### Part 5: Asymptotic equivalence via Gaussian integral and Stirling's formula -/

private lemma catalan_isEquivalent :
    (fun n : ℕ => ((2 * n).choose n : ℝ) / ((n : ℝ) + 1)) ~[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (2 * n) / (Real.sqrt Real.pi * ((n : ℝ) * Real.sqrt n))) := by
  have hf1 := Stirling.factorial_isEquivalent_stirling
  have hf2 := Stirling.factorial_isEquivalent_stirling.comp_tendsto
    (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩ :
      Tendsto (fun n : ℕ => 2 * n) atTop atTop)
  have hsq : (fun n : ℕ => (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) ~[atTop]
      (fun n : ℕ => (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) :=
    hf1.mul hf1
  have hden : (fun n : ℕ => ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) * ((n : ℝ) + 1)) ~[atTop]
      (fun n : ℕ => ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) * ((n : ℝ) + 1)) :=
    hsq.mul Asymptotics.IsEquivalent.refl
  have hfn : (fun n : ℕ => (Nat.factorial (2 * n) : ℝ) /
        (((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) * ((n : ℝ) + 1))) ~[atTop]
      (fun n : ℕ => (Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) *
          (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) /
        (((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
          (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) * ((n : ℝ) + 1))) :=
    hf2.div hden
  have hlhs : (fun n : ℕ => ((2 * n).choose n : ℝ) / ((n : ℝ) + 1)) =ᶠ[atTop]
      (fun n : ℕ => (Nat.factorial (2 * n) : ℝ) /
        (((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) * ((n : ℝ) + 1))) := by
    filter_upwards with n
    have hch : ((2 * n).choose n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial n : ℝ)) =
        (Nat.factorial (2 * n) : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rw [show 2 * n - n = n by omega] at this
      rw [← mul_assoc]
      exact_mod_cast this
    rw [div_eq_div_iff (by positivity) (by positivity), ← mul_assoc, hch]
  have hrhs : (fun n : ℕ => (Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) *
          (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) /
        (((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
          (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) * ((n : ℝ) + 1))) ~[atTop]
      (fun n : ℕ => (2 : ℝ) ^ (2 * n) / (Real.sqrt Real.pi * ((n : ℝ) * Real.sqrt n))) := by
    rw [Asymptotics.isEquivalent_iff_tendsto_one]
    · have hsimp : (fun n : ℕ => ((Real.sqrt (2 * ((2 * n : ℕ) : ℝ) * Real.pi) *
            (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n)) /
          (((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) *
            (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n)) * ((n : ℝ) + 1))) /
          ((2 : ℝ) ^ (2 * n) / (Real.sqrt Real.pi * ((n : ℝ) * Real.sqrt n)))) =ᶠ[atTop]
          (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsqrt_n : Real.sqrt (2 * (n : ℝ) * Real.pi) ^ 2 = 2 * (n : ℝ) * Real.pi :=
          Real.sq_sqrt (by positivity)
        have hsn_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hnR.le
        have hspi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
        have hsqrt_num : Real.sqrt (2 * (2 * (n : ℝ)) * Real.pi) =
            2 * Real.sqrt (n : ℝ) * Real.sqrt Real.pi := by
          rw [show 2 * (2 * (n : ℝ)) * Real.pi = 4 * ((n : ℝ) * Real.pi) by ring,
            Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num), Real.sqrt_mul hnR.le]
          ring
        have hexp_pow : ((2 * (n : ℝ)) / Real.exp 1) ^ (2 * n) =
            (2 : ℝ) ^ (2 * n) * ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
          rw [mul_div_assoc, mul_pow]
        have hpow_sq : (((n : ℝ) / Real.exp 1) ^ n) ^ 2 = ((n : ℝ) / Real.exp 1) ^ (2 * n) := by
          rw [← pow_mul, mul_comm]
        have hne : ((n : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0 := by positivity
        have hcast2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
        rw [hcast2, ← sq (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n),
          mul_pow, hsqrt_n, hsqrt_num, hexp_pow, hpow_sq]
        field_simp [hnR.ne', Real.sqrt_pos.mpr Real.pi_pos |>.ne', Real.sqrt_pos.mpr hnR |>.ne', hne]
        rw [hsn_sq, hspi_sq]
      have hn_lim : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have hrew : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) =ᶠ[atTop]
            (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) := by
          filter_upwards [eventually_ge_atTop 1] with n hn
          have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          field_simp [hnR.ne']
        rw [tendsto_congr' hrew]
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hdiv_lim : Tendsto (fun n : ℕ => 1 / (1 + 1 / (n : ℝ))) atTop (𝓝 (1 / (1 + 0))) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := (1 : ℝ))).add h0) (by norm_num)
        simpa using hdiv_lim
      exact hn_lim.congr' hsimp.symm
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
  exact hlhs.trans_isEquivalent (hfn.trans hrhs)

private lemma nat_cast_sup_le {α : Type*} (s : Finset α) (f : α → ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, (f i : ℝ) ≤ B) :
    ((s.sup f : ℕ) : ℝ) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert x s _ ih =>
    rw [Finset.sup_insert, Nat.cast_max]
    exact max_le (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma a_coeff_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    (a n : ℝ) ≤ ((((2 * n).choose n : ℝ) / (n + 1)) / Real.pi) *
        Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) +
      2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) := by
  have ha_le : (a n : ℝ) ≤
      (1 / Real.pi) * ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖ := by
    dsimp [a]
    have hnonneg : 0 ≤ (1 / Real.pi) * ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖ :=
      mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => norm_nonneg _)
    refine nat_cast_sup_le _ _ hnonneg fun k _ => ?_
    have hc_le : (((qCat n).coeff k).toNat : ℝ) ≤ |((qCat n).coeff k : ℝ)| := by
      by_cases hz : 0 ≤ (qCat n).coeff k
      · rw [abs_of_nonneg (by exact_mod_cast hz : (0 : ℝ) ≤ _)]
        exact_mod_cast (Int.toNat_of_nonneg hz).le
      · rw [Int.toNat_of_nonpos (by omega : (qCat n).coeff k ≤ 0), Nat.cast_zero]
        exact abs_nonneg _
    refine hc_le.trans ?_
    let Pℂ : ℂ[X] := (qCat n).map (Int.castRingHom ℂ)
    have hP : ∀ z : ℂ, Pℂ.eval z = aeval z (qCat n) := fun z => by
      dsimp [Pℂ]
      rw [aeval_def, eval₂_eq_eval_map]
      rfl
    have hcoeff : ‖(Real.pi : ℂ) * Pℂ.coeff k‖ = Real.pi * |((qCat n).coeff k : ℝ)| := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      congr 1
      dsimp [Pℂ]
      simp [Complex.norm_intCast]
    have hf := poly_coeff_eq_fourier Pℂ k
    have hle_int := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (a := -Real.pi / 2) (b := Real.pi / 2) (by linarith [Real.pi_pos])
      (f := fun t : ℝ => Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
        Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ)))
    rw [← hf, hcoeff] at hle_int
    have hcon : ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        ‖Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
          Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ))‖ =
        ∫ t in (-Real.pi / 2)..(Real.pi / 2),
          ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖ := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [norm_mul, hP]
      have hexp : ‖Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ))‖ = 1 := by
        have : -2 * Complex.I * (k : ℂ) * (t : ℂ) = ((-(2 * k * t) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp, mul_one]
    rw [hcon] at hle_int
    calc
      |((qCat n).coeff k : ℝ)| = (1 / Real.pi) * (Real.pi * |((qCat n).coeff k : ℝ)|) := by
        field_simp [Real.pi_pos.ne']
      _ ≤ (1 / Real.pi) * ∫ t in (-Real.pi / 2)..(Real.pi / 2),
            ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖ :=
        mul_le_mul_of_nonneg_left hle_int (by positivity)
  -- Split [-π/2, π/2] into [-π/2, -π/(2n)], [-π/(2n), π/(2n)], [π/(2n), π/2]
  have hpi_le : Real.pi / (2 * n) ≤ Real.pi / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  let g : ℝ → ℝ := fun t => ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖
  have hg_cont : Continuous g := by
    refine Continuous.norm ?_
    have hev : (fun t : ℝ => aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)) =
        fun t : ℝ => ((qCat n).map (Int.castRingHom ℂ)).eval
          (Complex.exp (2 * Complex.I * (t : ℂ))) := by
      ext t; rw [aeval_def, eval₂_eq_eval_map]; rfl
    rw [hev]
    exact Continuous.comp ((qCat n).map (Int.castRingHom ℂ)).continuous
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hsplit : ∫ t in (-Real.pi / 2)..(Real.pi / 2), g t =
      (∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), g t) +
      (∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), g t) +
      (∫ t in (Real.pi / (2 * n))..(Real.pi / 2), g t) := by
    have hi1 := (hg_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-(Real.pi / (2 * n))))
    have hi2 := (hg_cont.intervalIntegrable (μ := volume) (-(Real.pi / (2 * n))) (Real.pi / (2 * n)))
    have hi3 := (hg_cont.intervalIntegrable (μ := volume) (Real.pi / (2 * n)) (Real.pi / 2))
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  set M := 2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)
  have htail1 : ∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), g t ≤
      (Real.pi / 2 - Real.pi / (2 * n)) * M := by
    have hle_pt : ∀ t ∈ Set.Icc (-Real.pi / 2) (-(Real.pi / (2 * n))), g t ≤ M := by
      intro t ht
      have habs1 : Real.pi / (2 * n) ≤ |t| := by
        rw [abs_of_nonpos (by linarith [ht.2, show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])]
        linarith [ht.2]
      have habs2 : |t| ≤ Real.pi / 2 := by
        rw [abs_of_nonpos (by linarith [ht.2, show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])]
        linarith [ht.1]
      exact norm_aeval_qCat_tail (by omega) habs1 habs2
    calc
      ∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), g t
          ≤ ∫ _t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), M :=
        intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) hle_pt
      _ = (Real.pi / 2 - Real.pi / (2 * n)) * M := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
  have htail2 : ∫ t in (Real.pi / (2 * n))..(Real.pi / 2), g t ≤
      (Real.pi / 2 - Real.pi / (2 * n)) * M := by
    have hle_pt : ∀ t ∈ Set.Icc (Real.pi / (2 * n)) (Real.pi / 2), g t ≤ M := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
      rw [← abs_of_nonneg ht0] at ht
      exact norm_aeval_qCat_tail (by omega) ht.1 ht.2
    calc
      ∫ t in (Real.pi / (2 * n))..(Real.pi / 2), g t
          ≤ ∫ _t in (Real.pi / (2 * n))..(Real.pi / 2), M :=
        intervalIntegral.integral_mono_on hpi_le (hg_cont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) hle_pt
      _ = (Real.pi / 2 - Real.pi / (2 * n)) * M := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
  set b : ℝ := (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 3
  have hb_pos : 0 < b := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [b]
    nlinarith
  have hmid : ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), g t ≤
      (((2 * n).choose n : ℝ) / (n + 1)) * Real.sqrt (Real.pi / b) := by
    have hpt : ∀ t ∈ Set.Icc (-(Real.pi / (2 * n))) (Real.pi / (2 * n)),
        g t ≤ (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-b * t ^ 2) := by
      intro t ht
      have habs : |t| ≤ Real.pi / (2 * n) := abs_le.mpr ht
      obtain ⟨heq, h0, hle⟩ := midVal_spec hn habs
      have hnorm : g t = midVal n t := by
        dsimp [g]
        have hexp1 : ‖Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ = 1 := by
          have : -Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ) =
              ((-((n * (n - 1) : ℕ) * t) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [this]
          exact Complex.norm_exp_ofReal_mul_I _
        calc
          ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)‖
              = ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
                  Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ := by
                rw [norm_mul, hexp1, mul_one]
          _ = ‖(midVal n t : ℂ)‖ := by rw [heq]
          _ = midVal n t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      have hb_eq : -b * t ^ 2 = -(n : ℝ) * ((n : ℝ) ^ 2 - 1) * t ^ 2 / 3 := by
        dsimp [b]; ring
      rw [hnorm, hb_eq]
      exact hle
    have hcont_rhs : Continuous (fun t : ℝ => (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-b * t ^ 2)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    have hle1 : ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), g t ≤
        (((2 * n).choose n : ℝ) / (n + 1)) *
          ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), Real.exp (-b * t ^ 2) := by
      calc
        ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), g t
            ≤ ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)),
                (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-b * t ^ 2) :=
          intervalIntegral.integral_mono_on (by linarith [show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])
            (hg_cont.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) hpt
        _ = (((2 * n).choose n : ℝ) / (n + 1)) *
              ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), Real.exp (-b * t ^ 2) :=
          intervalIntegral.integral_const_mul _ _
    have hle2 : ∫ t in (-(Real.pi / (2 * n)))..(Real.pi / (2 * n)), Real.exp (-b * t ^ 2) ≤
        Real.sqrt (Real.pi / b) := by
      rw [intervalIntegral.integral_of_le (by linarith [show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])]
      calc
        ∫ t in Set.Ioc (-(Real.pi / (2 * n))) (Real.pi / (2 * n)), Real.exp (-b * t ^ 2)
            ≤ ∫ t : ℝ, Real.exp (-b * t ^ 2) :=
          setIntegral_le_integral (integrable_exp_neg_mul_sq hb_pos)
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        _ = Real.sqrt (Real.pi / b) := integral_gaussian b
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (by positivity))
  have hsqrt_eq : Real.sqrt (Real.pi / b) =
      Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) := by
    congr 1; dsimp [b]; field_simp
  rw [hsqrt_eq] at hmid
  have hsum_all : ∫ t in (-Real.pi / 2)..(Real.pi / 2), g t ≤
      (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) +
        Real.pi * M := by
    rw [hsplit]
    have hM : 0 ≤ Real.pi / (2 * n) * M := by positivity
    linarith [htail1, htail2, hmid]
  calc
    (a n : ℝ) ≤ (1 / Real.pi) * ∫ t in (-Real.pi / 2)..(Real.pi / 2), g t := ha_le
    _ ≤ (1 / Real.pi) * ((((2 * n).choose n : ℝ) / (n + 1)) *
          Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) +
          Real.pi * M) := mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ = ((((2 * n).choose n : ℝ) / (n + 1)) / Real.pi) *
          Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) + M := by
        field_simp [Real.pi_pos.ne']

private lemma a_mid_lower_bound {n : ℕ} (hn : 2 ≤ n) {A : ℝ} (hA : 0 < A)
    (hsmall : 2 * A / Real.sqrt n ≤ 1) :
    ((((2 * n).choose n : ℝ) / (n + 1)) / (Real.pi * ((n : ℝ) * Real.sqrt n))) *
        Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) -
      2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2) ≤
      (a n : ℝ) := by
  set k := n * (n - 1) / 2
  have hk2 : 2 * k = n * (n - 1) := by
    have hev : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · exact ⟨m * (2 * m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by simp; ring⟩
    exact Nat.mul_div_cancel' hev
  have hk_le_a : (((qCat n).coeff k : ℝ)) ≤ (a n : ℝ) := by
    by_cases hpos : 0 < (qCat n).coeff k
    · have hmem : k ∈ (qCat n).support := Polynomial.mem_support_iff.mpr hpos.ne'
      have hsup : ((qCat n).coeff k).toNat ≤ a n := Finset.le_sup (f := fun i => ((qCat n).coeff i).toNat) hmem
      have hle_int : (qCat n).coeff k ≤ (((qCat n).coeff k).toNat : ℤ) := by omega
      have h1 : ((qCat n).coeff k : ℝ) ≤ (((qCat n).coeff k).toNat : ℝ) := by exact_mod_cast hle_int
      have h2 : (((qCat n).coeff k).toNat : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hsup
      exact h1.trans h2
    · have hle0 : ((qCat n).coeff k : ℝ) ≤ 0 := by exact_mod_cast not_lt.mp hpos
      exact hle0.trans (Nat.cast_nonneg _)
  -- Rewrite coeff k via Fourier integral and take .re
  let Pℂ : ℂ[X] := (qCat n).map (Int.castRingHom ℂ)
  have hf := poly_coeff_eq_fourier Pℂ k
  have hP : ∀ z : ℂ, Pℂ.eval z = aeval z (qCat n) := fun z => by
    dsimp [Pℂ]; rw [aeval_def, eval₂_eq_eval_map]; rfl
  have hre : Real.pi * ((qCat n).coeff k : ℝ) =
      ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        (aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))).re := by
    have hf_re := congrArg Complex.re hf
    have hlhs : ((Real.pi : ℂ) * Pℂ.coeff k).re = Real.pi * ((qCat n).coeff k : ℝ) := by
      dsimp [Pℂ]
      simp
    rw [hlhs] at hf_re
    have hcon_re : ∫ t in (-Real.pi / 2)..(Real.pi / 2),
        (Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
          Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ))).re =
        (∫ t in (-Real.pi / 2)..(Real.pi / 2),
          Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ))).re := by
      have hint : IntervalIntegrable (fun t : ℝ =>
          Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) *
            Complex.exp (-2 * Complex.I * (k : ℂ) * (t : ℂ)))
          volume (-Real.pi / 2) (Real.pi / 2) := by
        refine (Continuous.mul (Pℂ.continuous.comp ?_) ?_).intervalIntegrable _ _
        · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
        · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc := Complex.reCLM.intervalIntegral_comp_comm hint
      simp only [Complex.reCLM_apply] at hc
      exact hc
    rw [hf_re, ← hcon_re]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hP]
    congr 2
    have hk_eq : (2 : ℂ) * (k : ℂ) = ((n * (n - 1) : ℕ) : ℂ) := by exact_mod_cast hk2
    rw [show -2 * Complex.I * (k : ℂ) * (t : ℂ) = -Complex.I * ((2 : ℂ) * (k : ℂ)) * (t : ℂ) by ring,
      hk_eq]
  set f : ℝ → ℝ := fun t =>
    (aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
      Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))).re
  have hf_cont : Continuous f := by
    refine Complex.continuous_re.comp (Continuous.mul ?_ ?_)
    · have hev : (fun t : ℝ => aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n)) =
          fun t : ℝ => Pℂ.eval (Complex.exp (2 * Complex.I * (t : ℂ))) := by ext t; exact (hP _).symm
      rw [hev]
      exact Pℂ.continuous.comp (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hpi_le : Real.pi / (2 * n) ≤ Real.pi / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  set L : ℝ := A / ((n : ℝ) * Real.sqrt n)
  have hL_pos : 0 < L := by positivity
  have hL_le_pi : L ≤ Real.pi / (2 * n) := by
    have h1 : L ≤ 1 / (2 * n) := by
      have : 2 * A ≤ Real.sqrt n := by rwa [div_le_one hsq] at hsmall
      dsimp [L]
      rw [div_le_div_iff₀ (mul_pos hnR hsq) (by positivity)]
      nlinarith
    calc
      L ≤ 1 / (2 * n) := h1
      _ ≤ Real.pi / (2 * n) := div_le_div_of_nonneg_right (by linarith [Real.two_le_pi]) (by positivity)
  have hsplit5 : ∫ t in (-Real.pi / 2)..(Real.pi / 2), f t =
      (∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), f t) +
      (∫ t in (-(Real.pi / (2 * n)))..(-L), f t) +
      (∫ t in (-L)..L, f t) +
      (∫ t in L..(Real.pi / (2 * n)), f t) +
      (∫ t in (Real.pi / (2 * n))..(Real.pi / 2), f t) := by
    have i1 := hf_cont.intervalIntegrable (μ := volume) (-Real.pi / 2) (-(Real.pi / (2 * n)))
    have i2 := hf_cont.intervalIntegrable (μ := volume) (-(Real.pi / (2 * n))) (-L)
    have i3 := hf_cont.intervalIntegrable (μ := volume) (-L) L
    have i4 := hf_cont.intervalIntegrable (μ := volume) L (Real.pi / (2 * n))
    have i5 := hf_cont.intervalIntegrable (μ := volume) (Real.pi / (2 * n)) (Real.pi / 2)
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4,
      intervalIntegral.integral_add_adjacent_intervals (((i1.trans i2).trans i3).trans i4) i5]
  set M := 2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)
  have hf_bound_neg : -((Real.pi / 2 - Real.pi / (2 * n)) * M) ≤
      ∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), f t := by
    have hpt : ∀ t ∈ Set.Icc (-Real.pi / 2) (-(Real.pi / (2 * n))), -M ≤ f t := by
      intro t ht
      have habs1 : Real.pi / (2 * n) ≤ |t| := by
        rw [abs_of_nonpos (by linarith [ht.2, show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])]
        linarith [ht.2]
      have habs2 : |t| ≤ Real.pi / 2 := by
        rw [abs_of_nonpos (by linarith [ht.2, show (0 : ℝ) ≤ Real.pi / (2 * n) by positivity])]
        linarith [ht.1]
      have hnrm : ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ ≤ M := by
        rw [norm_mul]
        have h1 : ‖Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ = 1 := by
          have : -Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ) =
              ((-((n * (n - 1) : ℕ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [h1, mul_one]
        exact norm_aeval_qCat_tail (by omega) habs1 habs2
      have habs_f : |f t| ≤ M := (Complex.abs_re_le_norm _).trans hnrm
      exact (abs_le.mp habs_f).1
    calc
      -((Real.pi / 2 - Real.pi / (2 * n)) * M)
          = ∫ _t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), -M := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (-Real.pi / 2)..(-(Real.pi / (2 * n))), f t :=
            intervalIntegral.integral_mono_on (by linarith)
              (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _) hpt
  have hf_bound_pos : -((Real.pi / 2 - Real.pi / (2 * n)) * M) ≤
      ∫ t in (Real.pi / (2 * n))..(Real.pi / 2), f t := by
    have hpt : ∀ t ∈ Set.Icc (Real.pi / (2 * n)) (Real.pi / 2), -M ≤ f t := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
      rw [← abs_of_nonneg ht0] at ht
      have hnrm : ‖aeval (Complex.exp (2 * Complex.I * (t : ℂ))) (qCat n) *
          Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ ≤ M := by
        rw [norm_mul]
        have h1 : ‖Complex.exp (-Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ))‖ = 1 := by
          have : -Complex.I * ((n * (n - 1) : ℕ) : ℂ) * (t : ℂ) =
              ((-((n * (n - 1) : ℕ) * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [h1, mul_one]
        exact norm_aeval_qCat_tail (by omega) ht.1 ht.2
      exact (abs_le.mp ((Complex.abs_re_le_norm _).trans hnrm)).1
    calc
      -((Real.pi / 2 - Real.pi / (2 * n)) * M)
          = ∫ _t in (Real.pi / (2 * n))..(Real.pi / 2), -M := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ t in (Real.pi / (2 * n))..(Real.pi / 2), f t :=
            intervalIntegral.integral_mono_on hpi_le
              (continuous_const.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _) hpt
  have hmid_neg_nn : 0 ≤ ∫ t in (-(Real.pi / (2 * n)))..(-L), f t :=
    intervalIntegral.integral_nonneg (by linarith) fun t ht =>
      (midVal_spec hn (abs_le.mpr ⟨ht.1, ht.2.trans (by linarith [hL_pos])⟩)).2.1
  have hmid_pos_nn : 0 ≤ ∫ t in L..(Real.pi / (2 * n)), f t :=
    intervalIntegral.integral_nonneg hL_le_pi fun t ht =>
      (midVal_spec hn (abs_le.mpr ⟨by linarith [hL_pos, ht.1], ht.2⟩)).2.1
  have hcenter_ge :
      ((((2 * n).choose n : ℝ) / (n + 1)) / ((n : ℝ) * Real.sqrt n)) *
        Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) ≤
      ∫ t in (-L)..L, f t := by
    have hpt : ∀ t ∈ Set.Icc (-L) L,
        (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-A ^ 4 / (n : ℝ)) *
            Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3) ≤
          f t := by
      intro t ht
      have hsq_eq : ((n : ℝ) * Real.sqrt n * t) ^ 2 = (n : ℝ) ^ 3 * t ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le]
        ring
      have h1 : (((2 * n).choose n : ℝ) / (n + 1)) *
          Real.exp (-(n : ℝ) ^ 3 * t ^ 2 / 3 - A ^ 4 / (n : ℝ)) ≤ midVal n t :=
        midVal_lower_bound hn hA (abs_le.mpr ht) hsmall
      have heq_exp : Real.exp (-(n : ℝ) ^ 3 * t ^ 2 / 3 - A ^ 4 / (n : ℝ)) =
          Real.exp (-A ^ 4 / (n : ℝ)) * Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3) := by
        rw [← Real.exp_add, hsq_eq]
        congr 1
        ring
      rw [heq_exp] at h1
      simpa [f, midVal, mul_assoc] using h1
    have hcont_l : Continuous (fun t : ℝ =>
        (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-A ^ 4 / (n : ℝ)) *
          Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3)) := by
      continuity
    have hch_var : ∫ t in (-L)..L, Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3) =
        (1 / ((n : ℝ) * Real.sqrt n)) * ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3) := by
      have hc_ne : ((n : ℝ) * Real.sqrt n) ≠ 0 := by positivity
      have hsub := intervalIntegral.integral_comp_mul_left
        (a := -L) (b := L) (c := (n : ℝ) * Real.sqrt n)
        (fun u : ℝ => Real.exp (-u ^ 2 / 3)) hc_ne
      have ha : (n : ℝ) * Real.sqrt n * (-L) = -A := by dsimp [L]; field_simp [hc_ne]
      have hb : (n : ℝ) * Real.sqrt n * L = A := by dsimp [L]; field_simp [hc_ne]
      rw [ha, hb, smul_eq_mul, inv_eq_one_div] at hsub
      exact hsub
    calc
      ((((2 * n).choose n : ℝ) / (n + 1)) / ((n : ℝ) * Real.sqrt n)) *
          Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3))
          = ((((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-A ^ 4 / (n : ℝ))) *
              ((1 / ((n : ℝ) * Real.sqrt n)) * ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) := by ring
      _ = ((((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-A ^ 4 / (n : ℝ))) *
            ∫ t in (-L)..L, Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3) := by rw [hch_var]
      _ = ∫ t in (-L)..L, (((2 * n).choose n : ℝ) / (n + 1)) * Real.exp (-A ^ 4 / (n : ℝ)) *
            Real.exp (-((n : ℝ) * Real.sqrt n * t) ^ 2 / 3) := by
            rw [← intervalIntegral.integral_const_mul]
      _ ≤ ∫ t in (-L)..L, f t :=
            intervalIntegral.integral_mono_on (by linarith [hL_pos])
              (hcont_l.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _) hpt
  have hpi_comb : Real.pi * ((qCat n).coeff k : ℝ) ≥
      ((((2 * n).choose n : ℝ) / (n + 1)) / ((n : ℝ) * Real.sqrt n)) *
          Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) -
        Real.pi * M := by
    have hM_nn : 0 ≤ Real.pi / (2 * n) * M := by positivity
    linarith [hre, hsplit5, hf_bound_neg, hf_bound_pos, hmid_neg_nn, hmid_pos_nn, hcenter_ge]
  have hdiv_pi :
      ((((2 * n).choose n : ℝ) / (n + 1)) / (Real.pi * ((n : ℝ) * Real.sqrt n))) *
          Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) - M ≤
        ((qCat n).coeff k : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hpi_comb Real.pi_pos.le
    calc
      ((((2 * n).choose n : ℝ) / (n + 1)) / (Real.pi * ((n : ℝ) * Real.sqrt n))) *
          Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) - M
          = (((((2 * n).choose n : ℝ) / (n + 1)) / ((n : ℝ) * Real.sqrt n)) *
              Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) -
              Real.pi * M) / Real.pi := by field_simp [Real.pi_pos.ne']
      _ ≤ (Real.pi * ((qCat n).coeff k : ℝ)) / Real.pi := h1
      _ = ((qCat n).coeff k : ℝ) := by field_simp [Real.pi_pos.ne']
  exact hdiv_pi.trans hk_le_a

private lemma pow_four_le_exp_base (m : ℕ) :
    (m : ℝ) ^ 4 ≤ (40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 40
    · have h1 : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ (40 : ℝ) ^ 4 := by
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast show m + 1 ≤ 40 by omega) 4
      have h2 : (1 : ℝ) ≤ (8 / 7 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    · have hm40 : (40 : ℝ) ≤ m := by exact_mod_cast not_lt.mp hm
      have hstep : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ (8 / 7 : ℝ) * (m : ℝ) ^ 4 := by
        have h1 : ((m + 1 : ℕ) : ℝ) ≤ (41 / 40 : ℝ) * (m : ℝ) := by
          push_cast
          linarith
        have h2 : ((m + 1 : ℕ) : ℝ) ^ 4 ≤ ((41 / 40 : ℝ) * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (41 / 40 : ℝ) ^ 4 ≤ 8 / 7 := by norm_num
        rw [mul_pow] at h2
        exact h2.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
      calc
        ((m + 1 : ℕ) : ℝ) ^ 4 ≤ (8 / 7 : ℝ) * (m : ℝ) ^ 4 := hstep
        _ ≤ (8 / 7 : ℝ) * ((40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma tail_div_target_tendsto_zero :
    Tendsto (fun n : ℕ =>
      (2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)) /
        (Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3)))
      atTop (𝓝 0) := by
  have heq : (fun n : ℕ =>
      (2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)) /
        (Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3))) =ᶠ[atTop]
      (fun n : ℕ => (2 * Real.pi / Real.sqrt 3) * ((n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ (n / 2))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h2 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    have hs3 : Real.sqrt 3 ≠ 0 := by positivity
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h2, hs3, hnR]
  rw [tendsto_congr' heq]
  set C : ℝ := (2 * Real.pi / Real.sqrt 3) * (81 * (40 : ℝ) ^ 4)
  have hrhs : Tendsto (fun n : ℕ => C / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hrhs
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_ge : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by
    exact_mod_cast show n ≤ 3 * (n / 2) by omega
  have h1 : (n : ℝ) ^ 4 ≤ 81 * ((n / 2 : ℕ) : ℝ) ^ 4 := by
    have hpow := pow_le_pow_left₀ hnR.le hm_ge 4
    calc
      (n : ℝ) ^ 4 ≤ (3 * ((n / 2 : ℕ) : ℝ)) ^ 4 := hpow
      _ = 81 * ((n / 2 : ℕ) : ℝ) ^ 4 := by ring
  have h2 : ((n / 2 : ℕ) : ℝ) ^ 4 ≤ (40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ (n / 2) :=
    pow_four_le_exp_base (n / 2)
  have hpow_mul : (8 / 7 : ℝ) ^ (n / 2) * (7 / 8 : ℝ) ^ (n / 2) = 1 := by
    rw [← mul_pow]
    norm_num
  have hn4 : (n : ℝ) ^ 4 * (7 / 8 : ℝ) ^ (n / 2) ≤ 81 * (40 : ℝ) ^ 4 := by
    have hbig : (n : ℝ) ^ 4 ≤ 81 * (40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ (n / 2) := by linarith
    calc
      (n : ℝ) ^ 4 * (7 / 8 : ℝ) ^ (n / 2)
          ≤ (81 * (40 : ℝ) ^ 4 * (8 / 7 : ℝ) ^ (n / 2)) * (7 / 8 : ℝ) ^ (n / 2) :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = 81 * (40 : ℝ) ^ 4 * ((8 / 7 : ℝ) ^ (n / 2) * (7 / 8 : ℝ) ^ (n / 2)) := by ring
      _ = 81 * (40 : ℝ) ^ 4 := by rw [hpow_mul, mul_one]
  have h3 : (n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ (n / 2) ≤ 81 * (40 : ℝ) ^ 4 / (n : ℝ) := by
    rw [le_div_iff₀ hnR]
    calc
      (n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ (n / 2) * (n : ℝ) = (n : ℝ) ^ 4 * (7 / 8 : ℝ) ^ (n / 2) := by
        ring
      _ ≤ 81 * (40 : ℝ) ^ 4 := hn4
  dsimp [C]
  calc
    (2 * Real.pi / Real.sqrt 3) * ((n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ (n / 2))
        ≤ (2 * Real.pi / Real.sqrt 3) * (81 * (40 : ℝ) ^ 4 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * Real.pi / Real.sqrt 3) * (81 * (40 : ℝ) ^ 4) / (n : ℝ) := by ring

theorem main_proved :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  let target : ℕ → ℝ := fun n => Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3)
  let cat : ℕ → ℝ := fun n => ((2 * n).choose n : ℝ) / ((n : ℝ) + 1)
  let catAsymp : ℕ → ℝ := fun n => (2 : ℝ) ^ (2 * n) / (Real.sqrt Real.pi * ((n : ℝ) * Real.sqrt n))
  let R_cat : ℕ → ℝ := fun n => cat n / catAsymp n
  let U_fac : ℕ → ℝ := fun n => 1 / Real.sqrt (1 - 1 / (n : ℝ) ^ 2)
  let T_err : ℕ → ℝ := fun n => (2 * (2 : ℝ) ^ (2 * n) * (7 / 8 : ℝ) ^ (n / 2)) / target n
  have hcat_lim : Tendsto R_cat atTop (𝓝 1) := by
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp catalan_isEquivalent
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hUfac_lim : Tendsto U_fac atTop (𝓝 1) := by
    have hinv2 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    have hsub : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv2
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (1 - 1 / (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      have h := (Real.continuous_sqrt.tendsto 1).comp hsub
      simpa only [Function.comp_def, Real.sqrt_one] using h
    have hinv_sq : Tendsto (fun n : ℕ => (Real.sqrt (1 - 1 / (n : ℝ) ^ 2))⁻¹) atTop (𝓝 1) := by
      have h := hsq.inv₀ (by norm_num)
      simpa only [inv_one] using h
    simpa only [U_fac, one_div] using hinv_sq
  have hTerr_lim : Tendsto T_err atTop (𝓝 0) := tail_div_target_tendsto_zero
  have hUpper_lim : Tendsto (fun n => R_cat n * U_fac n + T_err n) atTop (𝓝 1) := by
    simpa using (hcat_lim.mul hUfac_lim).add hTerr_lim
  have hgauss_tendsto :
      Tendsto (fun A : ℝ => (1 / Real.sqrt (3 * Real.pi)) * ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3))
        atTop (𝓝 1) := by
    have hint : Integrable (fun u : ℝ => Real.exp (-(1 / 3 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 3)
    have hlim : Tendsto (fun A : ℝ => ∫ u in (-A)..A, Real.exp (-(1 / 3 : ℝ) * u ^ 2))
        atTop (𝓝 (∫ u : ℝ, Real.exp (-(1 / 3 : ℝ) * u ^ 2))) :=
      intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
    have hval : (∫ u : ℝ, Real.exp (-(1 / 3 : ℝ) * u ^ 2)) = Real.sqrt (3 * Real.pi) := by
      rw [integral_gaussian (1 / 3)]
      congr 1
      ring
    have heq : (fun A : ℝ => ∫ u in (-A)..A, Real.exp (-(1 / 3 : ℝ) * u ^ 2)) =
        fun A : ℝ => ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3) := by
      ext A; refine intervalIntegral.integral_congr fun u _ => by congr 1; ring
    rw [heq, hval] at hlim
    have hsne : Real.sqrt (3 * Real.pi) ≠ 0 := by positivity
    have hmul := (tendsto_const_nhds (x := 1 / Real.sqrt (3 * Real.pi))).mul hlim
    rwa [one_div_mul_cancel hsne] at hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, hA_mem⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hgauss_tendsto (Metric.ball_mem_nhds 1 (by linarith : 0 < ε / 4)))).exists
  have hA1 : 1 ≤ A := hA_mem.1
  have hA_pos : 0 < A := by linarith
  have hI_ball : dist ((1 / Real.sqrt (3 * Real.pi)) * ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)) 1 < ε / 4 :=
    hA_mem.2
  set I_A : ℝ := (1 / Real.sqrt (3 * Real.pi)) * ∫ u in (-A)..A, Real.exp (-u ^ 2 / 3)
  have hI_gt : 1 - ε / 4 < I_A := by
    rw [Real.dist_eq, abs_lt] at hI_ball
    linarith
  have hsmall_tendsto : Tendsto (fun n : ℕ => 2 * A / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hexp_tendsto : Tendsto (fun n : ℕ => Real.exp (-A ^ 4 / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ => -A ^ 4 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun n : ℕ => Real.exp (-A ^ 4 / (n : ℝ))) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h0
    rwa [Real.exp_zero] at h1
  have hLower_lim : Tendsto (fun n : ℕ => R_cat n * Real.exp (-A ^ 4 / (n : ℝ)) * I_A - T_err n)
      atTop (𝓝 I_A) := by
    simpa using ((hcat_lim.mul hexp_tendsto).mul tendsto_const_nhds).sub hTerr_lim
  have hf_n2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n := eventually_ge_atTop 2
  have hf_small : ∀ᶠ n : ℕ in atTop, 2 * A / Real.sqrt n ≤ 1 :=
    hsmall_tendsto (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hf_up : ∀ᶠ n : ℕ in atTop, R_cat n * U_fac n + T_err n < 1 + ε :=
    hUpper_lim (Iio_mem_nhds (by linarith))
  have hf_lo : ∀ᶠ n : ℕ in atTop, I_A - ε / 4 < R_cat n * Real.exp (-A ^ 4 / (n : ℝ)) * I_A - T_err n :=
    hLower_lim (Ioi_mem_nhds (by linarith))
  refine Filter.eventually_atTop.mp ?_
  filter_upwards [hf_n2, hf_small, hf_up, hf_lo] with n hn hsm hup hlo
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have htgt_pos : 0 < target n := by dsimp [target]; positivity
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hspi_pos : 0 < Real.sqrt Real.pi := by positivity
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have h2n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hup_a : (a n : ℝ) / target n ≤ R_cat n * U_fac n + T_err n := by
    have ha_ub := a_coeff_upper_bound hn
    have hdiv := div_le_div_of_nonneg_right ha_ub htgt_pos.le
    have hid : (cat n / Real.pi) * Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) /
        target n = R_cat n * U_fac n := by
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hn2_1 : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
      have h1sub : 0 < 1 - 1 / (n : ℝ) ^ 2 := by
        rw [sub_pos, div_lt_one (pow_pos hnR 2)]
        nlinarith
      have hsqrt_div : Real.sqrt (3 * Real.pi / ((n : ℝ) * ((n : ℝ) ^ 2 - 1))) =
          (Real.sqrt 3 * Real.sqrt Real.pi) /
            ((n : ℝ) * Real.sqrt n * Real.sqrt (1 - 1 / (n : ℝ) ^ 2)) := by
        have hden_eq : (n : ℝ) * ((n : ℝ) ^ 2 - 1) =
            ((n : ℝ) * Real.sqrt n) ^ 2 * (1 - 1 / (n : ℝ) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hnR.le]
          field_simp [hnR.ne']
        have hnum_sqrt : Real.sqrt (3 * Real.pi) = Real.sqrt 3 * Real.sqrt Real.pi :=
          Real.sqrt_mul (by norm_num) _
        have hden_sqrt : Real.sqrt ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) =
            (n : ℝ) * Real.sqrt n * Real.sqrt (1 - 1 / (n : ℝ) ^ 2) := by
          rw [hden_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos hnR hsn_pos).le]
        rw [Real.sqrt_div (by positivity), hnum_sqrt, hden_sqrt]
      dsimp [R_cat, U_fac, cat, catAsymp, target]
      rw [hsqrt_div]
      have hsden : Real.sqrt (1 - 1 / (n : ℝ) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1sub).ne'
      field_simp [hpi_pos.ne', hs3_pos.ne', hspi_pos.ne', hnR.ne', hsn_pos.ne', h2n_ne, hsden]
      rw [Real.sq_sqrt hnR.le]
    rw [add_div] at hdiv
    rwa [← hid]
  have hlo_a : R_cat n * Real.exp (-A ^ 4 / (n : ℝ)) * I_A - T_err n ≤ (a n : ℝ) / target n := by
    have ha_lb := a_mid_lower_bound hn hA_pos hsm
    have hdiv := div_le_div_of_nonneg_right ha_lb htgt_pos.le
    have hid : ((cat n / (Real.pi * ((n : ℝ) * Real.sqrt n))) *
        Real.exp (-A ^ 4 / (n : ℝ)) * (∫ u in (-A)..A, Real.exp (-u ^ 2 / 3))) / target n =
        R_cat n * Real.exp (-A ^ 4 / (n : ℝ)) * I_A := by
      have hs3pi : Real.sqrt (3 * Real.pi) = Real.sqrt 3 * Real.sqrt Real.pi :=
        Real.sqrt_mul (by norm_num) _
      dsimp [R_cat, cat, catAsymp, I_A, target]
      rw [hs3pi]
      field_simp [hpi_pos.ne', hs3_pos.ne', hspi_pos.ne', hnR.ne', hsn_pos.ne', h2n_ne]
      rw [Real.sq_sqrt hnR.le]
    rw [sub_div] at hdiv
    rwa [← hid]
  have hgoal_eq : ((fun n : ℕ => (a n : ℝ)) / fun n : ℕ =>
      Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3)) n = (a n : ℝ) / target n := rfl
  rw [Real.dist_eq, abs_lt, hgoal_eq]
  constructor <;> linarith

end OMA.S_oeis_a274882

theorem OMA.solution : type_of% @OMA.S_oeis_a274882.main :=
  OMA.S_oeis_a274882.main_proved
