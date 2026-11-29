import OMAStatements.S_oeis_a153006

namespace A153006Aux

open PowerSeries OMA.S_oeis_a153006

theorem lt_pow (j : ℕ) : j < 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ k ih =>
    have h : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

theorem coeff_ratio (n : ℕ) :
    PowerSeries.coeff n ratio = if n = 0 then 1 else 2 := by
  first
    | exact PowerSeries.coeff_mk n _
    | simp [OMA.S_oeis_a153006.ratio, PowerSeries.coeff_mk]

theorem factor_eq (k : ℕ) :
    factor k = 1 + X ^ (2 ^ k - 1) + (X ^ (2 ^ k) + X ^ (2 ^ k)) := by
  have h : factor k = 1 + X ^ (2 ^ k - 1) + 2 * X ^ (2 ^ k) := rfl
  rw [h]
  first
    | (rw [two_mul]; done)
    | ring

theorem cXpow (A : PowerSeries ℕ) (p n : ℕ) :
    PowerSeries.coeff n (A * X ^ p)
      = if p ≤ n then PowerSeries.coeff (n - p) A else 0 := by
  first
    | exact PowerSeries.coeff_mul_X_pow' A p n
    | (simp [PowerSeries.coeff_mul_X_pow']; done)

theorem coeff_mul_factor (A : PowerSeries ℕ) (k n : ℕ) :
    PowerSeries.coeff n (A * factor k)
      = PowerSeries.coeff n A
        + (if 2 ^ k - 1 ≤ n then PowerSeries.coeff (n - (2 ^ k - 1)) A else 0)
        + ((if 2 ^ k ≤ n then PowerSeries.coeff (n - 2 ^ k) A else 0)
          + (if 2 ^ k ≤ n then PowerSeries.coeff (n - 2 ^ k) A else 0)) := by
  rw [factor_eq]
  first
    | (simp only [mul_add, mul_one, map_add, cXpow]; done)
    | (rw [mul_add, mul_add, mul_add, mul_one, map_add, map_add, map_add, cXpow, cXpow]; done)
    | (simp [mul_add, cXpow]; done)
    | (simp [mul_add, cXpow]; ring)

theorem trunc1 (A : PowerSeries ℕ) (k m : ℕ) (h : m < 2 ^ k - 1) :
    PowerSeries.coeff m (A * factor k) = PowerSeries.coeff m A := by
  have h1 : ¬ (2 ^ k - 1 ≤ m) := by omega
  have h2 : ¬ (2 ^ k ≤ m) := by omega
  first
    | (simp only [coeff_mul_factor, if_neg h1, if_neg h2, add_zero]; done)
    | (rw [coeff_mul_factor]; simp [h1, h2]; done)

theorem step_formula (A : PowerSeries ℕ) (k n : ℕ) (h : 2 ^ k ≤ n) :
    PowerSeries.coeff n (A * factor k)
      = PowerSeries.coeff n A + PowerSeries.coeff (n - (2 ^ k - 1)) A
        + (PowerSeries.coeff (n - 2 ^ k) A + PowerSeries.coeff (n - 2 ^ k) A) := by
  have h1 : 2 ^ k - 1 ≤ n := by omega
  first
    | (simp only [coeff_mul_factor, if_pos h1, if_pos h]; done)
    | (rw [coeff_mul_factor]; simp [h1, h]; done)

theorem prodstep (b : ℕ) :
    ∏ k ∈ Finset.Icc 1 (b + 1), factor k
      = (∏ k ∈ Finset.Icc 1 b, factor k) * factor (b + 1) := by
  first
    | exact Finset.prod_Icc_succ_top (by omega) _
    | (have hs : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
         ext x
         simp only [Finset.mem_insert, Finset.mem_Icc]
         omega
       have hni : (b + 1) ∉ Finset.Icc 1 b := by
         simp only [Finset.mem_Icc]
         omega
       rw [hs, Finset.prod_insert hni, mul_comm])

theorem trunc (A : PowerSeries ℕ) (j d m : ℕ) (h : m < 2 ^ (j + 1) - 1) :
    PowerSeries.coeff m (A * ∏ k ∈ Finset.Icc 1 (j + d), factor k)
      = PowerSeries.coeff m (A * ∏ k ∈ Finset.Icc 1 j, factor k) := by
  induction d with
  | zero =>
    first
      | rfl
      | simp
  | succ d ih =>
    show PowerSeries.coeff m (A * ∏ k ∈ Finset.Icc 1 (j + d + 1), factor k) = _
    have hle : (2 : ℕ) ^ (j + 1) ≤ 2 ^ (j + d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt : m < 2 ^ (j + d + 1) - 1 := by omega
    rw [prodstep (j + d), ← mul_assoc, trunc1 _ _ _ hlt]
    exact ih

theorem icc_empty : Finset.Icc 1 0 = (∅ : Finset ℕ) := by
  first
    | exact Finset.Icc_eq_empty (by norm_num)
    | exact Finset.Icc_eq_empty_of_lt (by norm_num)
    | decide
    | rfl
    | (ext x; simp)

theorem inv (j : ℕ) :
    (PowerSeries.coeff (2 ^ (j + 1) - 2) (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) + 2 ^ j
        = 2 * 4 ^ j) ∧
    (∀ n : ℕ, 2 ^ (j + 1) - 2 < n →
      PowerSeries.coeff n (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) = 2 * 4 ^ j) := by
  induction j with
  | zero =>
    have hR : ratio * ∏ k ∈ Finset.Icc 1 0, factor k = ratio := by
      rw [icc_empty, Finset.prod_empty, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hR]
      first
        | (simp [coeff_ratio]; done)
        | (rw [coeff_ratio]; norm_num; done)
        | (rw [coeff_ratio]; decide)
    · intro n hn
      have hpos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
      have hn0 : n ≠ 0 := by omega
      rw [hR]
      first
        | (simp [coeff_ratio, hn0]; done)
        | (rw [coeff_ratio, if_neg hn0]; norm_num; done)
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hj1 : 0 < (2 : ℕ) ^ j := by positivity
    have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
    have hpp : (2 : ℕ) ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    have h4 : (4 : ℕ) ^ (j + 1) = 4 * 4 ^ j := by ring
    have hprod : ratio * ∏ k ∈ Finset.Icc 1 (j + 1), factor k
        = (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) * factor (j + 1) := by
      rw [prodstep j]
      exact (mul_assoc _ _ _).symm
    refine ⟨?_, ?_⟩
    · have hle : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + 1) - 2 := by omega
      have g1 : 2 ^ (j + 1) - 2 < 2 ^ (j + 1 + 1) - 2 := by omega
      have g2 : 2 ^ (j + 1) - 2 < 2 ^ (j + 1 + 1) - 2 - (2 ^ (j + 1) - 1) := by omega
      have e3 : 2 ^ (j + 1 + 1) - 2 - 2 ^ (j + 1) = 2 ^ (j + 1) - 2 := by omega
      have f1 := ih2 _ g1
      have f2 := ih2 _ g2
      rw [hprod, step_formula _ (j + 1) (2 ^ (j + 1 + 1) - 2) hle, f1, f2, e3]
      omega
    · intro n hn
      have hle : 2 ^ (j + 1) ≤ n := by omega
      have g1 : 2 ^ (j + 1) - 2 < n := by omega
      have g2 : 2 ^ (j + 1) - 2 < n - (2 ^ (j + 1) - 1) := by omega
      have g3 : 2 ^ (j + 1) - 2 < n - 2 ^ (j + 1) := by omega
      have f1 := ih2 _ g1
      have f2 := ih2 _ g2
      have f3 := ih2 _ g3
      rw [hprod, step_formula _ (j + 1) n hle, f1, f2, f3]
      omega

theorem a_zero : a 0 = 0 := by
  change PowerSeries.coeff 0 (X * ratio * ∏ k ∈ Finset.Icc 1 0, factor k) = 0
  rw [mul_assoc]
  first
    | exact PowerSeries.coeff_zero_X_mul _
    | simp

theorem a_eq (n N j d : ℕ) (h1 : n = N + 1) (h2 : n = j + d) (h3 : N < 2 ^ (j + 1) - 1) :
    a n = PowerSeries.coeff N (ratio * ∏ k ∈ Finset.Icc 1 j, factor k) := by
  subst h2
  change PowerSeries.coeff (j + d) (X * ratio * ∏ k ∈ Finset.Icc 1 (j + d), factor k) = _
  have key : ∀ f : PowerSeries ℕ,
      PowerSeries.coeff (j + d) (X * f) = PowerSeries.coeff N f := by
    intro f
    rw [h1]
    first
      | exact PowerSeries.coeff_succ_X_mul N f
      | exact PowerSeries.coeff_succ_X_mul _ _
      | simp [PowerSeries.coeff_succ_X_mul]
  rw [mul_assoc, key]
  exact trunc _ j d N h3

theorem arith (t c : ℕ) (ht : 0 < t) (h : c + t = 2 * (t * t)) : c = t * (2 * t - 1) := by
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have e : 2 * (u + 1) - 1 = 2 * u + 1 := by omega
  rw [e]
  have h5 : (u + 1) * (2 * u + 1) + (u + 1) = 2 * ((u + 1) * (u + 1)) := by ring
  first
    | exact Nat.add_right_cancel (h.trans h5.symm)
    | omega
    | nlinarith

theorem val (j : ℕ) : a (2 ^ (j + 1) - 1) = 2 ^ j * (2 ^ (j + 1) - 1) := by
  have hj := lt_pow j
  have hj1 : 0 < (2 : ℕ) ^ j := by positivity
  have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have hsq : (4 : ℕ) ^ j = 2 ^ j * 2 ^ j :=
    calc (4 : ℕ) ^ j = (2 * 2) ^ j := by norm_num
      _ = 2 ^ j * 2 ^ j := mul_pow 2 2 j
  obtain ⟨d, hd⟩ : ∃ d, 2 ^ (j + 1) - 1 = j + d := ⟨2 ^ (j + 1) - 1 - j, by omega⟩
  have hN : 2 ^ (j + 1) - 1 = (2 ^ (j + 1) - 2) + 1 := by omega
  have h3 : 2 ^ (j + 1) - 2 < 2 ^ (j + 1) - 1 := by omega
  rw [a_eq (2 ^ (j + 1) - 1) (2 ^ (j + 1) - 2) j d hN hd h3]
  have hi := (inv j).1
  rw [hsq] at hi
  have r := arith (2 ^ j) _ hj1 hi
  rw [← hp] at r
  exact r

theorem half (t M : ℕ) : 2 * t * M / 2 = t * M := by
  rw [mul_assoc]
  first
    | exact Nat.mul_div_cancel_left _ (by norm_num)
    | omega

theorem closed (j : ℕ) :
    2 ^ j * (2 ^ (j + 1) - 1) = 2 ^ (j + 1) * (2 ^ (j + 1) - 1) / 2 := by
  have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
  have h := half (2 ^ j) (2 ^ (j + 1) - 1)
  rw [← hp] at h
  exact h.symm

theorem pow_zero_sub : (2 : ℕ) ^ 0 - 1 = 0 := by norm_num

theorem sigma_two_pow (k : ℕ) : ArithmeticFunction.sigma 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [ArithmeticFunction.sigma_one_apply, mersenne, ← one_add_one_eq_two,
    ← geom_sum_mul_add 1 (k + 1)]
  norm_num

theorem perfectM (k : ℕ) (pr : (mersenne (k + 1)).Prime) :
    Nat.Perfect (2 ^ k * mersenne (k + 1)) := by
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul, ← mul_assoc, ← pow_succ',
    ← ArithmeticFunction.sigma_one_apply, mul_comm,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      ((Odd.coprime_two_right (by simp)).pow_right _),
    sigma_two_pow]
  · simp [pr, ArithmeticFunction.sigma_one_apply]
  · positivity

end A153006Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a153006.main := by
  refine ⟨?_, ?_⟩
  · intro i
    cases i with
    | zero =>
      first
        | (simp [A153006Aux.a_zero]; done)
        | (rw [A153006Aux.pow_zero_sub, A153006Aux.a_zero]; done)
        | (rw [A153006Aux.pow_zero_sub, A153006Aux.a_zero]; simp)
    | succ j =>
      rw [A153006Aux.val j]
      exact A153006Aux.closed j
  · intro m hm
    cases m with
    | zero =>
      exfalso
      rw [A153006Aux.pow_zero_sub] at hm
      exact Nat.not_prime_zero hm
    | succ j =>
      have hj1 : 0 < (2 : ℕ) ^ j := by positivity
      have hp : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
      have hv := A153006Aux.val j
      refine ⟨?_, ?_⟩
      · have e : 2 ^ (j + 1) - 1 + 1 = 2 ^ (j + 1) := by omega
        rw [hv, e, mul_comm (2 ^ (j + 1) - 1) (2 ^ (j + 1))]
        exact A153006Aux.closed j
      · rw [hv]
        first
          | exact A153006Aux.perfectM j hm
          | exact A153006Aux.perfectM _ hm
          | (have hq := A153006Aux.perfectM j hm
             simpa [mersenne] using hq)
