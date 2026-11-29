import OMAStatements.S_mo_217506

open Polynomial ArithmeticFunction

namespace OMA.P_mo_217506

open OMA.S_mo_217506

theorem r_sq_dvd {n : ℕ} (hn : n ≠ 0) : sqrtLargestSquare n ^ 2 ∣ n :=
  Nat.findGreatest_spec (P := fun k => k ^ 2 ∣ n) (m := 1) (Nat.one_le_iff_ne_zero.mpr hn)
    (by simp)

theorem le_r {n k : ℕ} (hn : n ≠ 0) (hk : k ^ 2 ∣ n) : k ≤ sqrtLargestSquare n :=
  Nat.le_findGreatest (P := fun k => k ^ 2 ∣ n)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) ((dvd_pow_self k two_ne_zero).trans hk)) hk

theorem r_pos {n : ℕ} (hn : n ≠ 0) : 0 < sqrtLargestSquare n := le_r hn (by simp)

theorem r_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    sqrtLargestSquare (m * n) = sqrtLargestSquare m * sqrtLargestSquare n := by
  apply le_antisymm
  · set k := sqrtLargestSquare (m * n)
    have hk : k ^ 2 ∣ m * n := r_sq_dvd (mul_ne_zero hm hn)
    have hkd : k ∣ m * n := (dvd_pow_self k two_ne_zero).trans hk
    have hsplit : k = k.gcd m * k.gcd n := by rw [← Nat.Coprime.gcd_mul k h, Nat.gcd_eq_left hkd]
    have ha : (k.gcd m) ^ 2 ∣ m := by
      have h1 : (k.gcd m) ^ 2 ∣ m * n := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left k m) 2).trans hk
      have h2 : ((k.gcd m) ^ 2).Coprime n :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right k m) h)
      exact h2.dvd_of_dvd_mul_right h1
    have hb : (k.gcd n) ^ 2 ∣ n := by
      have h1 : (k.gcd n) ^ 2 ∣ m * n := (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left k n) 2).trans hk
      have h2 : ((k.gcd n) ^ 2).Coprime m :=
        Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right k n) h.symm)
      exact h2.dvd_of_dvd_mul_left h1
    rw [hsplit]
    exact Nat.mul_le_mul (le_r hm ha) (le_r hn hb)
  · apply le_r (mul_ne_zero hm hn)
    rw [mul_pow]
    exact mul_dvd_mul (r_sq_dvd hm) (r_sq_dvd hn)

theorem r_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : sqrtLargestSquare (p ^ i) = p ^ (i / 2) := by
  have hne : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  apply le_antisymm
  · obtain ⟨j, -, hjeq⟩ :=
      (Nat.dvd_prime_pow hp).1 ((dvd_pow_self _ two_ne_zero).trans (r_sq_dvd hne))
    have h2 := r_sq_dvd hne
    rw [hjeq, ← pow_mul, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h2
    rw [hjeq]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  · apply le_r hne
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (by omega)

theorem isSquare_iff_r {n : ℕ} (hn : n ≠ 0) : IsSquare n ↔ sqrtLargestSquare n ^ 2 = n := by
  constructor
  · rintro ⟨k, rfl⟩
    have h1 : k ≤ sqrtLargestSquare (k * k) := le_r hn ⟨1, by ring⟩
    have h2 : sqrtLargestSquare (k * k) ^ 2 ≤ k * k :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (r_sq_dvd hn)
    have h3 : sqrtLargestSquare (k * k) ≤ k := by nlinarith
    rw [le_antisymm h3 h1]
    ring
  · intro h
    exact ⟨_, h.symm.trans (sq _)⟩

theorem sqrt_eq_r {n : ℕ} (hn : n ≠ 0) (h : IsSquare n) : Nat.sqrt n = sqrtLargestSquare n := by
  rw [← Nat.sqrt_eq' (sqrtLargestSquare n), (isSquare_iff_r hn).1 h]

def Rf : ArithmeticFunction ℤ := ⟨fun n => (sqrtLargestSquare n : ℤ), by simp [sqrtLargestSquare]⟩

def S0 : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ IsSquare n then 1 else 0, by simp⟩

def T : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ IsSquare n then (Nat.sqrt n : ℤ) else 0, by simp⟩

def Phi : ArithmeticFunction ℤ := ⟨fun n => (n.totient : ℤ), by simp⟩

def I : ArithmeticFunction ℤ := ⟨fun n => (n : ℤ), by simp⟩

noncomputable def Af (P : ℕ → ℤ[X]) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (P n).eval 1, by simp⟩

noncomputable def Bf (P : ℕ → ℤ[X]) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (derivative (P n)).eval 1, by simp⟩

theorem Rf_apply (n : ℕ) : Rf n = (sqrtLargestSquare n : ℤ) := rfl
theorem S0_apply (n : ℕ) : S0 n = if n ≠ 0 ∧ IsSquare n then 1 else 0 := rfl
theorem T_apply (n : ℕ) : T n = if n ≠ 0 ∧ IsSquare n then (Nat.sqrt n : ℤ) else 0 := rfl
theorem Phi_apply (n : ℕ) : Phi n = (n.totient : ℤ) := rfl
theorem I_apply (n : ℕ) : I n = (n : ℤ) := rfl
theorem Af_apply (P : ℕ → ℤ[X]) {n : ℕ} (hn : n ≠ 0) : Af P n = (P n).eval 1 := if_neg hn
theorem Bf_apply (P : ℕ → ℤ[X]) {n : ℕ} (hn : n ≠ 0) : Bf P n = (derivative (P n)).eval 1 :=
  if_neg hn

theorem sub_apply' (f g : ArithmeticFunction ℤ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, ← sub_eq_add_neg]

theorem S0_eq {n : ℕ} (hn : n ≠ 0) : S0 n = if sqrtLargestSquare n ^ 2 = n then 1 else 0 := by
  simp [S0_apply, hn, isSquare_iff_r hn]

theorem Rf_mult : Rf.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn h => ?_⟩
  · have := r_prime_pow Nat.prime_two 0
    simp only [pow_zero] at this
    simp [Rf_apply, this]
  · simp only [Rf_apply]
    rw [r_mul hm hn h]
    push_cast
    ring

theorem S0_mult : S0.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [S0_apply], fun {m n} hm hn h => ?_⟩
  rw [S0_eq (mul_ne_zero hm hn), S0_eq hm, S0_eq hn, r_mul hm hn h]
  have a1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (r_sq_dvd hm)
  have b1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (r_sq_dvd hn)
  have a0 : 0 < sqrtLargestSquare m ^ 2 := pow_pos (r_pos hm) 2
  have b0 : 0 < sqrtLargestSquare n ^ 2 := pow_pos (r_pos hn) 2
  have m0 : 0 < m := Nat.pos_of_ne_zero hm
  have n0 : 0 < n := Nat.pos_of_ne_zero hn
  by_cases hk : (sqrtLargestSquare m * sqrtLargestSquare n) ^ 2 = m * n
  · rw [mul_pow] at hk
    have h1 : sqrtLargestSquare m ^ 2 = m := by nlinarith
    have h2 : sqrtLargestSquare n ^ 2 = n := by nlinarith
    rw [mul_pow, if_pos hk, if_pos h1, if_pos h2, mul_one]
  · rw [if_neg hk]
    by_cases h1 : sqrtLargestSquare m ^ 2 = m
    · have h2 : ¬ sqrtLargestSquare n ^ 2 = n := fun h2 => hk (by rw [mul_pow, h1, h2])
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem T_eq : T = S0.pmul Rf := by
  ext n
  rw [pmul_apply, T_apply, S0_apply, Rf_apply]
  by_cases h : n ≠ 0 ∧ IsSquare n
  · rw [if_pos h, if_pos h, sqrt_eq_r h.1 h.2, one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

theorem alt_sum (q : ℤ) (k : ℕ) :
    (∑ j ∈ Finset.range (2 * k + 1), (-1 : ℤ) ^ j * q ^ (j / 2) = q ^ k) ∧
      ∑ j ∈ Finset.range (2 * k + 2), (-1 : ℤ) ^ j * q ^ (j / 2) = 0 := by
  induction k with
  | zero => simp [Finset.sum_range_succ]
  | succ k ih =>
    have e1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by ring
    have e2 : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by ring
    have h1 : (2 * k + 2) / 2 = k + 1 := by omega
    have h2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
    have ev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    have od : Odd (2 * k + 2 + 1) := ⟨k + 1, by ring⟩
    refine ⟨?_, ?_⟩
    · rw [e1, Finset.sum_range_succ, ih.2, h1, ev.neg_one_pow]
      ring
    · rw [e2, Finset.sum_range_succ, Finset.sum_range_succ, ih.2, h1, h2, ev.neg_one_pow,
        od.neg_one_pow]
      ring

theorem alt_sum' (q : ℤ) (i : ℕ) :
    ∑ j ∈ Finset.range (i + 1), (-1 : ℤ) ^ j * q ^ (j / 2) = if Even i then q ^ (i / 2) else 0 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [if_pos (even_two_mul k), show 2 * k / 2 = k by omega]
    exact (alt_sum q k).1
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    exact (alt_sum q k).2

theorem sq_prime_pow_iff {p : ℕ} (hp : p.Prime) (i : ℕ) : (p ^ (i / 2)) ^ 2 = p ^ i ↔ Even i := by
  rw [← pow_mul]
  constructor
  · intro h
    have := Nat.pow_right_injective hp.two_le h
    exact ⟨i / 2, by omega⟩
  · rintro ⟨s, hs⟩
    congr 1
    omega

theorem liouville_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) : liouville (p ^ j) = (-1) ^ j := by
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

theorem F1 : liouville * (zeta : ArithmeticFunction ℤ) = S0 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast)
    _ S0_mult).2 fun p i hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  have key := alt_sum' 1 i
  simp only [one_pow, mul_one] at key
  simp only [liouville_prime_pow hp, key, S0_eq (pow_ne_zero _ hp.ne_zero), r_prime_pow hp,
    sq_prime_pow_iff hp]

theorem F2 : (liouville.pmul Rf) * (zeta : ArithmeticFunction ℤ) = T := by
  rw [T_eq]
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((isMultiplicative_liouville.pmul Rf_mult).mul isMultiplicative_zeta.natCast)
    _ (S0_mult.pmul Rf_mult)).2 fun p i hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp only [pmul_apply, liouville_prime_pow hp, Rf_apply, r_prime_pow hp, Nat.cast_pow]
  rw [alt_sum', S0_eq (pow_ne_zero _ hp.ne_zero), r_prime_pow hp]
  simp only [sq_prime_pow_iff hp]
  by_cases he : Even i
  · rw [if_pos he, if_pos he, one_mul]
  · rw [if_neg he, if_neg he, zero_mul]

theorem F3 : Phi * (zeta : ArithmeticFunction ℤ) = I := by
  ext n
  rw [coe_mul_zeta_apply, I_apply]
  simp only [Phi_apply]
  exact_mod_cast Nat.sum_totient n

theorem hA (P : ℕ → ℤ[X]) (hP : ∀ n : ℕ, 0 < n →
    ∑ d ∈ n.divisors, X ^ (n / d - 1) * P d = if IsSquare n then X ^ Nat.sqrt n else 0) :
    Af P * (zeta : ArithmeticFunction ℤ) = S0 := by
  ext m
  rw [coe_mul_zeta_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := congrArg (Polynomial.eval 1) (hP m hm)
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, one_pow, one_mul] at h
    rw [Finset.sum_congr rfl fun d hd => Af_apply P (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)), h,
      S0_apply]
    by_cases hs : IsSquare m
    · simp [hs, hm.ne']
    · simp [hs]

theorem hB (P : ℕ → ℤ[X]) (hP : ∀ n : ℕ, 0 < n →
    ∑ d ∈ n.divisors, X ^ (n / d - 1) * P d = if IsSquare n then X ^ Nat.sqrt n else 0) :
    Bf P * (zeta : ArithmeticFunction ℤ) + Af P * I - Af P * (zeta : ArithmeticFunction ℤ) = T := by
  ext m
  rw [sub_apply', ArithmeticFunction.add_apply, coe_mul_zeta_apply, coe_mul_zeta_apply, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => Af P a * I b)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h := congrArg (fun q => (derivative q).eval 1) (hP m hm)
    simp only [derivative_sum, derivative_mul, derivative_X_pow, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, one_pow, mul_one, one_mul, eval_finsetSum] at h
    have hsum : ∑ d ∈ m.divisors, Bf P d + ∑ d ∈ m.divisors, Af P d * I (m / d) -
        ∑ d ∈ m.divisors, Af P d =
        ∑ d ∈ m.divisors, (((m / d - 1 : ℕ) : ℤ) * (P d).eval 1 + (derivative (P d)).eval 1) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
      have h1 : 1 ≤ m / d :=
        Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_ne_zero hd0)
      rw [Af_apply P hd0, Bf_apply P hd0, I_apply, Nat.cast_sub h1]
      push_cast
      ring
    rw [hsum, h, T_apply]
    by_cases hs : IsSquare m
    · simp [hs, hm.ne', derivative_X_pow]
    · simp [hs]

end OMA.P_mo_217506

open OMA.P_mo_217506 in
theorem OMA.solution : type_of% @OMA.S_mo_217506.main := by
  intro P hP n hn
  have hAL : Af P = liouville := by
    linear_combination (moebius : ArithmeticFunction ℤ) * hA P hP -
      (moebius : ArithmeticFunction ℤ) * F1 - (Af P - liouville) * coe_zeta_mul_moebius
  have hB' := hB P hP
  rw [hAL] at hB'
  have hBG : Bf P = liouville.pmul Rf + liouville - liouville * Phi := by
    linear_combination (moebius : ArithmeticFunction ℤ) * hB' -
      (moebius : ArithmeticFunction ℤ) * F2 + liouville * (moebius : ArithmeticFunction ℤ) * F3 -
      (Bf P - (liouville.pmul Rf + liouville - liouville * Phi)) * coe_zeta_mul_moebius
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have e := DFunLike.congr_fun hBG n
  rw [Bf_apply P hn0, sub_apply', ArithmeticFunction.add_apply, pmul_apply, Rf_apply,
    ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => liouville a * Phi b)] at e
  rw [e, ← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 1 < d)]
  have hone : n.divisors.filter (fun d => ¬ 1 < d) = {1} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, -⟩, hlt⟩
      have : d ≠ 0 := by rintro rfl; simp at hd; omega
      omega
    · rintro rfl
      exact ⟨⟨one_dvd n, hn0⟩, by omega⟩
  rw [hone, Finset.sum_singleton, Nat.div_one, Phi_apply, Nat.totient_one]
  simp only [Phi_apply]
  push_cast
  ring
