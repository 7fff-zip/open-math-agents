import OMAStatements.S_mo_442379
import Mathlib

/-!
Proof via generating functions. Let `e a = Σ a^N X^N / N!` (the series of `exp (a x)`) and
`D = cosh - 1 = (e(1/2) - e(-1/2))^2 / 2`. Then `D^k = 2^(-k) Σ_{m=0}^{2k} (-1)^m C(2k,m) e(k-m)`,
so `[X^N] D^k = 2^(-k) / N! · Σ_{m=0}^{2k} (-1)^m C(2k,m) (k-m)^N`; for even `N ≥ 2` the sum
is twice the sum over `m < k` (the terms `m` and `2k - m` agree, the term `m = k` vanishes).
Since `cosh = 1 + D`, `cosh⁻¹ = Σ_{k ≤ n} (-D)^k + (-D)^(n+1) cosh⁻¹`, and `X^2 ∣ D`, so
`[X^(2n)] cosh⁻¹ = Σ_{k=1}^{n} (-1)^k [X^(2n)] D^k`, which is the formula.
-/

open PowerSeries Finset OMA.S_mo_442379

namespace OMA.MO442379Proof

/-- `e a = Σ a^N X^N / N!`, the series of `exp (a x)`. -/
noncomputable def e (a : ℚ) : PowerSeries ℚ := rescale a (exp ℚ)

theorem coeff_e (a : ℚ) (N : ℕ) : coeff N (e a) = a ^ N / N.factorial := by
  simp [e, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem e_mul (a b : ℚ) : e a * e b = e (a + b) := by
  unfold e
  exact exp_mul_exp_eq_exp_add a b

theorem e_zero : e 0 = 1 := by
  ext N
  rw [coeff_e, coeff_one]
  cases N <;> simp

theorem e_pow (a : ℚ) (j : ℕ) : e a ^ j = e (j * a) := by
  induction j with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, e_zero]
  | succ j ih =>
    rw [pow_succ, ih, e_mul]
    congr 1
    push_cast
    ring

theorem D_eq : coshSeries - 1 = C (1 / 2 : ℚ) * (e (1 / 2) - e (-1 / 2)) ^ 2 := by
  have h1 : e (1 / 2) ^ 2 = e 1 := by rw [e_pow]; norm_num
  have h2 : e (-1 / 2) ^ 2 = e (-1) := by rw [e_pow]; norm_num
  have h3 : e (1 / 2) * e (-1 / 2) = 1 := by rw [e_mul]; norm_num [e_zero]
  have hsq : (e (1 / 2) - e (-1 / 2)) ^ 2 = e 1 + e (-1) - C 2 := by
    rw [map_ofNat C 2]
    linear_combination h1 + h2 - 2 * h3
  rw [hsq]
  ext N
  rw [map_sub, coeff_C_mul, map_sub, map_add, coeff_e, coeff_e, coeff_one, coeff_C]
  simp only [coshSeries, coeff_mk]
  rcases Nat.even_or_odd N with hN | hN
  · rw [if_pos hN, hN.neg_one_pow, one_pow]
    split_ifs with h0
    · subst h0
      norm_num
    · ring
  · have h0 : N ≠ 0 := by
      obtain ⟨r, hr⟩ := hN
      omega
    rw [if_neg (Nat.not_even_iff_odd.mpr hN), hN.neg_one_pow, one_pow, if_neg h0, if_neg h0]
    ring

theorem coeff_D_pow (k N : ℕ) : coeff N ((coshSeries - 1) ^ k) =
    (1 / 2 : ℚ) ^ k / N.factorial *
      ∑ m ∈ range (2 * k + 1), (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ N := by
  have hterm : ∀ m ∈ range (2 * k + 1),
      coeff N ((-e (-1 / 2)) ^ m * e (1 / 2) ^ (2 * k - m) * ((2 * k).choose m : PowerSeries ℚ)) =
        (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ N / N.factorial := by
    intro m hm
    have hm' : m ≤ 2 * k := by simp at hm; omega
    rw [neg_pow, e_pow, e_pow, ← map_natCast (C (R := ℚ)) ((2 * k).choose m)]
    rw [show (-1 : PowerSeries ℚ) ^ m * e (↑m * (-1 / 2)) * e (↑(2 * k - m) * (1 / 2)) *
        C (((2 * k).choose m : ℕ) : ℚ) =
        C ((-1 : ℚ) ^ m * (((2 * k).choose m : ℕ) : ℚ)) *
          (e (↑m * (-1 / 2)) * e (↑(2 * k - m) * (1 / 2))) by
      simp only [map_mul, map_pow, map_neg, map_one]
      ring]
    rw [coeff_C_mul, e_mul, coeff_e,
      show (m : ℚ) * (-1 / 2) + ((2 * k - m : ℕ) : ℚ) * (1 / 2) = (k : ℚ) - m by
        rw [Nat.cast_sub hm']
        push_cast
        ring]
    ring
  rw [D_eq, mul_pow, ← pow_mul, ← map_pow, coeff_C_mul,
    show e (1 / 2) - e (-1 / 2) = -e (-1 / 2) + e (1 / 2) by ring, add_pow, map_sum,
    sum_congr rfl hterm, mul_sum, mul_sum]
  apply sum_congr rfl
  intro m _
  ring

theorem sym_aux (f : ℕ → ℚ) (k : ℕ) (hmid : f k = 0)
    (hsym : ∀ x < k, f (k + 1 + x) = f (k - 1 - x)) :
    ∑ m ∈ range (2 * k + 1), f m = 2 * ∑ m ∈ range k, f m := by
  rw [show 2 * k + 1 = (k + 1) + k by ring, sum_range_add, sum_range_succ, hmid, add_zero]
  have h : ∑ x ∈ range k, f (k + 1 + x) = ∑ x ∈ range k, f x := by
    rw [← sum_range_reflect f k]
    exact sum_congr rfl (fun x hx => hsym x (by simpa using hx))
  rw [h]
  ring

theorem sym_sum (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N) (hNe : Even N) :
    ∑ m ∈ range (2 * k + 1), (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ N =
      2 * ∑ m ∈ range k, (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ N := by
  apply sym_aux (fun m => (-1 : ℚ) ^ m * ((2 * k).choose m : ℚ) * ((k : ℚ) - m) ^ N) k
  · show (-1 : ℚ) ^ k * ((2 * k).choose k : ℚ) * ((k : ℚ) - k) ^ N = 0
    rw [sub_self, zero_pow (by omega : N ≠ 0), mul_zero]
  · intro x hxk
    show (-1 : ℚ) ^ (k + 1 + x) * ((2 * k).choose (k + 1 + x) : ℚ) *
        ((k : ℚ) - ((k + 1 + x : ℕ) : ℚ)) ^ N =
      (-1 : ℚ) ^ (k - 1 - x) * ((2 * k).choose (k - 1 - x) : ℚ) *
        ((k : ℚ) - ((k - 1 - x : ℕ) : ℚ)) ^ N
    have hc : (2 * k).choose (k + 1 + x) = (2 * k).choose (k - 1 - x) := by
      rw [← Nat.choose_symm (by omega : k - 1 - x ≤ 2 * k)]
      congr 1
      omega
    have hp : (-1 : ℚ) ^ (k + 1 + x) = (-1) ^ (k - 1 - x) := by
      rw [show k + 1 + x = (k - 1 - x) + 2 * (x + 1) by omega, pow_add, pow_mul]
      norm_num
    rw [hc, hp, Nat.cast_sub (by omega : x ≤ k - 1), Nat.cast_sub hk]
    push_cast
    rw [show ((k : ℚ) - (k + 1 + x)) = -((k : ℚ) - (k - 1 - x)) by ring, hNe.neg_pow]

end OMA.MO442379Proof

open OMA.MO442379Proof in
theorem OMA.solution : type_of% @OMA.S_mo_442379.main := by
  intro n hn
  have hc0 : constantCoeff coshSeries ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [coshSeries]
  have hinv : coshSeries * coshSeries⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hc0
  have hgeom := geom_sum_mul_neg (-(coshSeries - 1)) (n + 1)
  rw [show (1 : PowerSeries ℚ) - -(coshSeries - 1) = coshSeries by ring] at hgeom
  have hS : coshSeries⁻¹ = ∑ i ∈ range (n + 1), (-(coshSeries - 1)) ^ i +
      (-(coshSeries - 1)) ^ (n + 1) * coshSeries⁻¹ := by
    have h : (∑ i ∈ range (n + 1), (-(coshSeries - 1)) ^ i) * coshSeries * coshSeries⁻¹ =
        (1 - (-(coshSeries - 1)) ^ (n + 1)) * coshSeries⁻¹ := by
      rw [hgeom]
    rw [mul_assoc, hinv, mul_one, sub_mul, one_mul] at h
    rw [h]
    ring
  have hX2 : (X : PowerSeries ℚ) ^ 2 ∣ -(coshSeries - 1) := by
    rw [dvd_neg, X_pow_dvd_iff]
    intro m hm
    interval_cases m <;> simp [coshSeries, coeff_one]
  have hvan : coeff (2 * n) ((-(coshSeries - 1)) ^ (n + 1) * coshSeries⁻¹) = 0 := by
    have hdvd : (X : PowerSeries ℚ) ^ (2 * (n + 1)) ∣
        (-(coshSeries - 1)) ^ (n + 1) * coshSeries⁻¹ := by
      rw [pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX2 _) _
    exact (X_pow_dvd_iff.mp hdvd) (2 * n) (by omega)
  have hneg : ∀ j : ℕ, coeff (2 * n) ((-(coshSeries - 1)) ^ j) =
      (-1 : ℚ) ^ j * coeff (2 * n) ((coshSeries - 1) ^ j) := by
    intro j
    rw [neg_pow, show ((-1 : PowerSeries ℚ)) ^ j = C ((-1 : ℚ) ^ j) by simp, coeff_C_mul]
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := by positivity
  unfold euler
  rw [hS, map_add, hvan, add_zero, map_sum, sum_range_succ', pow_zero, coeff_one,
    if_neg (by omega), add_zero, mul_sum, ← Finset.Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
  apply sum_congr rfl
  intro i _
  rw [hneg, coeff_D_pow, sym_sum (i + 1) (2 * n) (by omega) (by omega) (even_two_mul n),
    show 1 + i = i + 1 by ring, show i + 1 - 1 = i by omega, one_div_pow]
  field_simp
  ring
