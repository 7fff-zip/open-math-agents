import OMAStatements.S_oeis_a026004
import Mathlib

namespace OMA.A026004Proof

open scoped BigOperators PowerSeries Topology
open Finset

/-! ### 1. Formal power series `F = 1 + X * F ^ 3` -/

def fCoeff : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
      (if _hi : i ≤ n then fCoeff i else 0) *
        (if _hj : j ≤ n then fCoeff j else 0) *
        (if _hk : n - i - j ≤ n then fCoeff (n - i - j) else 0)

noncomputable def F : PowerSeries ℚ := PowerSeries.mk fCoeff

@[simp]
lemma coeff_F (n : ℕ) : PowerSeries.coeff n F = fCoeff n := PowerSeries.coeff_mk n fCoeff

@[simp]
lemma fCoeff_zero : fCoeff 0 = 1 := by rw [fCoeff]

lemma fCoeff_succ (n : ℕ) :
    fCoeff (n + 1) =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
        fCoeff i * fCoeff j * fCoeff (n - i - j) := by
  rw [fCoeff]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]

@[simp]
lemma constantCoeff_F : PowerSeries.constantCoeff F = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_F, fCoeff_zero]

lemma F_eq : F = 1 + PowerSeries.X * F ^ 3 := by
  ext n
  cases n with
  | zero =>
    simp [fCoeff_zero]
  | succ n =>
    rw [coeff_F, fCoeff_succ, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n),
      zero_add, mul_comm PowerSeries.X (F ^ 3), PowerSeries.coeff_succ_mul_X,
      show F ^ 3 = F * (F * F) by ring, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i b => PowerSeries.coeff i F * PowerSeries.coeff b (F * F)) n]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => PowerSeries.coeff j F * PowerSeries.coeff k F) (n - i),
      mul_sum]
    have hsub : n - i + 1 = n + 1 - i := by omega
    rw [Nat.succ_eq_add_one, hsub]
    refine sum_congr rfl fun j _ => ?_
    simp only [coeff_F]
    ring

/-! ### 2. Formal derivative on `LaurentSeries ℚ` and Lagrange-Burmann extraction -/

lemma laurent_deriv_coeff (f : LaurentSeries ℚ) (n : ℤ) :
    (LaurentSeries.derivative ℚ f).coeff n = ((n + 1 : ℤ) : ℚ) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

lemma laurent_deriv_coeff_neg_one (f : LaurentSeries ℚ) :
    (LaurentSeries.derivative ℚ f).coeff (-1) = 0 := by
  rw [laurent_deriv_coeff]
  norm_num

lemma laurent_deriv_single (m : ℤ) (r : ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single m r) =
      HahnSeries.single (m - 1) ((m : ℚ) * r) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
  simp [zsmul_eq_mul]

lemma laurent_deriv_one : LaurentSeries.derivative ℚ (1 : LaurentSeries ℚ) = 0 := by
  rw [← HahnSeries.single_zero_one, laurent_deriv_single]
  simp

lemma coeff_ofPowerSeries_neg (p : PowerSeries ℚ) {n : ℤ} (hn : n < 0) :
    (p : LaurentSeries ℚ).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]
  rintro ⟨a, _, ha⟩
  simp only [Nat.castOrderEmbedding_apply] at ha
  omega

lemma laurent_deriv_ofPowerSeries (p : PowerSeries ℚ) :
    LaurentSeries.derivative ℚ (p : LaurentSeries ℚ) =
      ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ) := by
  ext n
  rw [laurent_deriv_coeff]
  by_cases hn : (0 : ℤ) ≤ n
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_derivative]
    push_cast
    ring
  · have hlt : n < 0 := by omega
    rw [coeff_ofPowerSeries_neg _ hlt]
    by_cases hn1 : n = -1
    · subst hn1
      norm_num
    · have hlt1 : n + 1 < 0 := by omega
      rw [coeff_ofPowerSeries_neg _ hlt1, mul_zero]

lemma laurent_deriv_single_mul_powerSeries (m : ℤ) (p : PowerSeries ℚ) :
    LaurentSeries.derivative ℚ (HahnSeries.single m (1 : ℚ) * (p : LaurentSeries ℚ)) =
      (m : ℚ) • HahnSeries.single (m - 1) (1 : ℚ) * (p : LaurentSeries ℚ) +
        HahnSeries.single m (1 : ℚ) *
          ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ) := by
  ext n
  rw [laurent_deriv_coeff, HahnSeries.coeff_add', Pi.add_apply, smul_mul_assoc, HahnSeries.coeff_smul,
    show (HahnSeries.single m (1 : ℚ) * (p : LaurentSeries ℚ)).coeff (n + 1) =
        (p : LaurentSeries ℚ).coeff (n + 1 - m) by
      rw [← sub_add_cancel (n + 1) m, HahnSeries.coeff_single_mul_add, one_mul,
        add_sub_cancel_right],
    show (HahnSeries.single (m - 1) (1 : ℚ) * (p : LaurentSeries ℚ)).coeff n =
        (p : LaurentSeries ℚ).coeff (n - (m - 1)) by
      rw [← sub_add_cancel n (m - 1), HahnSeries.coeff_single_mul_add, one_mul,
        add_sub_cancel_right],
    show (HahnSeries.single m (1 : ℚ) *
        ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ)).coeff n =
        ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ).coeff (n - m) by
      rw [← sub_add_cancel n m, HahnSeries.coeff_single_mul_add, one_mul, add_sub_cancel_right]]
  have h1 : n + 1 - m = n - (m - 1) := by ring
  rw [← h1]
  by_cases hn : 0 ≤ n + 1 - m
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn
    rw [hk, LaurentSeries.coeff_coe_powerSeries]
    cases k with
    | zero =>
      have hnm : n - m = -1 := by omega
      have c0 : ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ).coeff (n - m) = 0 :=
        coeff_ofPowerSeries_neg _ (by omega)
      rw [c0, add_zero, smul_eq_mul]
      have hn1 : (n + 1 : ℤ) = m := by omega
      rw [hn1]
    | succ k =>
      have hnm : n - m = (k : ℤ) := by omega
      rw [hnm, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative]
      simp only [smul_eq_mul]
      have hn1 : ((n + 1 : ℤ) : ℚ) = (m : ℚ) + ((k : ℚ) + 1) := by
        have : n + 1 = m + (k + 1) := by omega
        exact_mod_cast this
      rw [hn1]
      ring
  · have c1 : (p : LaurentSeries ℚ).coeff (n + 1 - m) = 0 :=
      coeff_ofPowerSeries_neg _ (by omega)
    have c2 : ((PowerSeries.derivative ℚ p : PowerSeries ℚ) : LaurentSeries ℚ).coeff (n - m) = 0 :=
      coeff_ofPowerSeries_neg _ (by omega)
    rw [c1, c2]
    simp

lemma laurent_deriv_mul (f g : LaurentSeries ℚ) :
    LaurentSeries.derivative ℚ (f * g) =
      LaurentSeries.derivative ℚ f * g + f * LaurentSeries.derivative ℚ g := by
  have hf := LaurentSeries.single_order_mul_powerSeriesPart f
  have hg := LaurentSeries.single_order_mul_powerSeriesPart g
  set a := f.order
  set b := g.order
  set p := f.powerSeriesPart
  set q := g.powerSeriesPart
  conv_lhs => rw [← hf, ← hg]
  have hmul :
      (HahnSeries.single a (1 : ℚ) * (p : LaurentSeries ℚ)) *
          (HahnSeries.single b (1 : ℚ) * (q : LaurentSeries ℚ)) =
        HahnSeries.single (a + b) (1 : ℚ) * ((p * q : PowerSeries ℚ) : LaurentSeries ℚ) := by
    rw [mul_mul_mul_comm, HahnSeries.single_mul_single, one_mul,
      ← (HahnSeries.ofPowerSeries ℤ ℚ).map_mul]
  rw [hmul, laurent_deriv_single_mul_powerSeries, Derivation.leibniz]
  simp only [smul_eq_mul, (HahnSeries.ofPowerSeries ℤ ℚ).map_add,
    (HahnSeries.ofPowerSeries ℤ ℚ).map_mul]
  conv_rhs => rw [← hf, ← hg, laurent_deriv_single_mul_powerSeries,
    laurent_deriv_single_mul_powerSeries]
  have hs1 : ((a + b : ℤ) : ℚ) • HahnSeries.single (a + b - 1) (1 : ℚ) =
      (a : ℚ) • (HahnSeries.single (a - 1) (1 : ℚ) * HahnSeries.single b (1 : ℚ)) +
        (b : ℚ) • (HahnSeries.single a (1 : ℚ) * HahnSeries.single (b - 1) (1 : ℚ)) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul,
      show a - 1 + b = a + b - 1 by ring, show a + (b - 1) = a + b - 1 by ring,
      ← add_smul]
    push_cast
    rfl
  rw [hs1, ← show HahnSeries.single b (1 : ℚ) * HahnSeries.single a 1 = HahnSeries.single (a + b) 1 by
    rw [HahnSeries.single_mul_single, one_mul, add_comm]]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
  ring

lemma laurent_deriv_pow (f : LaurentSeries ℚ) (k : ℕ) :
    LaurentSeries.derivative ℚ (f ^ k) =
      (k : ℚ) • f ^ (k - 1) * LaurentSeries.derivative ℚ f := by
  induction k with
  | zero =>
    rw [pow_zero, laurent_deriv_one]
    simp
  | succ k ih =>
    rw [pow_succ', laurent_deriv_mul, ih]
    cases k with
    | zero =>
      rw [pow_zero]
      simp
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_smul, one_smul, pow_succ',
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
      rw [mul_comm (LaurentSeries.derivative ℚ f) (f * f ^ k),
        mul_assoc f (f ^ k) (LaurentSeries.derivative ℚ f)]
      abel

lemma laurent_deriv_inv {f : LaurentSeries ℚ} (hf : f ≠ 0) :
    LaurentSeries.derivative ℚ f⁻¹ =
      (-1 : ℚ) • (f ^ (-2 : ℤ) * LaurentSeries.derivative ℚ f) := by
  have h1 : LaurentSeries.derivative ℚ (f * f⁻¹) = 0 := by
    rw [mul_inv_cancel₀ hf, laurent_deriv_one]
  rw [laurent_deriv_mul] at h1
  have h2 : f * LaurentSeries.derivative ℚ f⁻¹ =
      -(LaurentSeries.derivative ℚ f * f⁻¹) := eq_neg_of_add_eq_zero_right h1
  have h3 := congrArg (f⁻¹ * ·) h2
  rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul] at h3
  rw [h3, zpow_neg, zpow_two, mul_inv]
  simp only [neg_one_smul]
  ring

lemma laurent_deriv_zpow {f : LaurentSeries ℚ} (hf : f ≠ 0) (m : ℤ) :
    LaurentSeries.derivative ℚ (f ^ m) =
      (m : ℚ) • f ^ (m - 1) * LaurentSeries.derivative ℚ f := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, laurent_deriv_pow]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, add_sub_cancel_right,
        ← zpow_natCast, Int.cast_add, Int.cast_natCast, Int.cast_one]
  | negSucc k =>
    have hpow : f ^ Int.negSucc k = (f⁻¹) ^ (k + 1) := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast, ← inv_pow]
    rw [hpow, laurent_deriv_pow, laurent_deriv_inv hf]
    have hzm : (Int.negSucc k : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by omega
    have hf2 : f ^ (-2 : ℤ) = f⁻¹ * f⁻¹ := by
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, ← inv_pow, pow_two]
    rw [hzm, zpow_neg f ((k + 2 : ℕ) : ℤ), zpow_natCast, ← inv_pow, hf2]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Int.negSucc_eq, Int.cast_neg,
      smul_mul_assoc, neg_smul, one_smul]
    push_cast
    rw [show k + 2 = k + 1 + 1 by ring]
    simp only [mul_neg, smul_neg, pow_succ']
    rw [neg_mul, smul_mul_assoc]
    congr 2
    ring

lemma single_one_zpow (m : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ m = HahnSeries.single m 1 := by
  have hnat : ∀ k : ℕ, (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ k = HahnSeries.single (k : ℤ) 1 := by
    intro k
    induction k with
    | zero => simp [HahnSeries.single_zero_one]
    | succ k ih =>
      rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]
      push_cast
      ring_nf
  cases m with
  | ofNat k => simp [hnat k]
  | negSucc k =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_add_one, zpow_natCast, hnat (k + 1)]
    apply inv_eq_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single, one_mul]
    simp [HahnSeries.single_zero_one]

lemma coeff_F_pow (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (n : ℚ) * PowerSeries.coeff n (F ^ k) =
      (k : ℚ) * Nat.choose (3 * n + k - 1) (n - 1) := by
  set FL : LaurentSeries ℚ := (F : LaurentSeries ℚ)
  set XL : LaurentSeries ℚ := HahnSeries.single (1 : ℤ) (1 : ℚ)
  set T : LaurentSeries ℚ := FL - 1
  have hFL_eq : FL = 1 + XL * FL ^ 3 := by
    have := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) F_eq
    simpa [FL, XL] using this
  have hT_eq : T = XL * FL ^ 3 := by
    dsimp [T]; nth_rw 1 [hFL_eq]; ring
  have hFL_ne : FL ≠ 0 := by
    intro h
    have := congrArg (fun s : LaurentSeries ℚ => s.coeff 0) h
    dsimp only [FL] at this
    rw [← Nat.cast_zero, LaurentSeries.coeff_coe_powerSeries, coeff_F, fCoeff_zero] at this
    norm_num at this
  have hXL_ne : XL ≠ 0 := by
    intro h
    have := congrArg (fun s : LaurentSeries ℚ => s.coeff 1) h
    simp [XL] at this
  have hT_ne : T ≠ 0 := by
    rw [hT_eq]
    exact mul_ne_zero hXL_ne (pow_ne_zero 3 hFL_ne)
  have hLHS : (n : ℚ) * PowerSeries.coeff n (F ^ k) =
      (XL ^ (-(n : ℤ)) * LaurentSeries.derivative ℚ (FL ^ k)).coeff (-1) := by
    rw [single_one_zpow, show (-1 : ℤ) = ((n - 1 : ℕ) : ℤ) + (-(n : ℤ)) by omega,
      HahnSeries.coeff_single_mul_add, one_mul,
      ← (HahnSeries.ofPowerSeries ℤ ℚ).map_pow, laurent_deriv_ofPowerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_derivative,
      show n - 1 + 1 = n by omega, Nat.cast_sub hn]
    push_cast
    ring
  have hDT : LaurentSeries.derivative ℚ T = LaurentSeries.derivative ℚ FL := by
    dsimp [T]
    rw [LinearMap.map_sub, laurent_deriv_one, sub_zero]
  have hX_inv : XL⁻¹ = T⁻¹ * FL ^ 3 := by
    have : T * (FL ^ 3)⁻¹ = XL := by
      rw [hT_eq, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hFL_ne), mul_one]
    rw [← this, mul_inv, inv_inv, mul_comm]
  have hX_neg_n : XL ^ (-(n : ℤ)) = T ^ (-(n : ℤ)) * FL ^ (3 * n) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, hX_inv, mul_pow, zpow_neg, zpow_natCast,
      ← inv_pow, ← pow_mul, mul_comm 3 n]
  have hprod : XL ^ (-(n : ℤ)) * LaurentSeries.derivative ℚ (FL ^ k) =
      (k : ℚ) • (T ^ (-(n : ℤ)) * (1 + T) ^ (3 * n + k - 1) * LaurentSeries.derivative ℚ T) := by
    rw [hX_neg_n, laurent_deriv_pow, ← hDT, show (1 + T : LaurentSeries ℚ) = FL by dsimp [T]; ring]
    have hpow : FL ^ (3 * n) * FL ^ (k - 1) = FL ^ (3 * n + k - 1) := by
      rw [← pow_add, show 3 * n + (k - 1) = 3 * n + k - 1 by omega]
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    calc T ^ (-(n : ℤ)) * FL ^ (3 * n) * (FL ^ (k - 1) * LaurentSeries.derivative ℚ T)
        = T ^ (-(n : ℤ)) * (FL ^ (3 * n) * FL ^ (k - 1)) * LaurentSeries.derivative ℚ T := by ring
      _ = T ^ (-(n : ℤ)) * FL ^ (3 * n + k - 1) * LaurentSeries.derivative ℚ T := by rw [hpow]
  rw [hLHS, hprod, HahnSeries.coeff_smul, smul_eq_mul]
  congr 1
  rw [show (1 + T : LaurentSeries ℚ) ^ (3 * n + k - 1) =
      ∑ j ∈ range (3 * n + k), (Nat.choose (3 * n + k - 1) j : ℚ) • T ^ j by
    rw [add_comm 1 T, add_pow, show 3 * n + k - 1 + 1 = 3 * n + k by omega]
    refine sum_congr rfl fun j _ => ?_
    rw [one_pow, mul_one, mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [HahnSeries.coeff_sum]
  have hmem : n - 1 ∈ range (3 * n + k) := by
    rw [mem_range]
    omega
  rw [← add_sum_erase _ _ hmem]
  have hzero : ∀ j ∈ (range (3 * n + k)).erase (n - 1),
      ((Nat.choose (3 * n + k - 1) j : ℚ) •
        (T ^ (-(n : ℤ)) * T ^ j * LaurentSeries.derivative ℚ T)).coeff (-1) = 0 := by
    intro j hj
    rw [mem_erase, mem_range] at hj
    have hj_ne : (j : ℤ) - (n : ℤ) + 1 ≠ 0 := by omega
    have hzp : T ^ (-(n : ℤ)) * T ^ j = T ^ ((j : ℤ) - (n : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ hT_ne, add_comm]
      rfl
    have hd : T ^ ((j : ℤ) - (n : ℤ)) * LaurentSeries.derivative ℚ T =
        (((j : ℤ) - (n : ℤ) + 1 : ℤ) : ℚ)⁻¹ •
          LaurentSeries.derivative ℚ (T ^ ((j : ℤ) - (n : ℤ) + 1)) := by
      rw [laurent_deriv_zpow hT_ne ((j : ℤ) - (n : ℤ) + 1), ← smul_mul_assoc, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hj_ne), one_smul, add_sub_cancel_right]
    rw [hzp, hd, HahnSeries.coeff_smul, HahnSeries.coeff_smul,
      laurent_deriv_coeff_neg_one, smul_zero, smul_zero]
  rw [sum_eq_zero hzero, add_zero, HahnSeries.coeff_smul, smul_eq_mul]
  have hT_neg1 : (T ^ (-(n : ℤ)) * T ^ (n - 1) * LaurentSeries.derivative ℚ T).coeff (-1) = 1 := by
    have hzp : T ^ (-(n : ℤ)) * T ^ (n - 1) = T⁻¹ := by
      rw [← zpow_natCast, ← zpow_add₀ hT_ne, show -(n : ℤ) + ((n - 1 : ℕ) : ℤ) = -1 by omega,
        zpow_neg_one]
    rw [hzp]
    have hDT_eq : LaurentSeries.derivative ℚ T =
        FL ^ 3 + XL * LaurentSeries.derivative ℚ (FL ^ 3) := by
      rw [hT_eq, laurent_deriv_mul, show LaurentSeries.derivative ℚ XL = 1 by
        dsimp [XL]; rw [laurent_deriv_single]; simp [HahnSeries.single_zero_one], one_mul]
    have hT_inv : T⁻¹ = XL⁻¹ * FL ^ (-3 : ℤ) := by
      rw [hT_eq, mul_inv, zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, mul_comm]
    rw [hT_inv, hDT_eq, mul_add]
    have hpart1 : XL⁻¹ * FL ^ (-3 : ℤ) * FL ^ 3 = XL⁻¹ := by
      rw [mul_assoc, ← zpow_natCast FL 3, ← zpow_add₀ hFL_ne]
      simp
    have hpart2 : XL⁻¹ * FL ^ (-3 : ℤ) * (XL * LaurentSeries.derivative ℚ (FL ^ 3)) =
        FL ^ (-3 : ℤ) * LaurentSeries.derivative ℚ (FL ^ 3) := by
      have : XL⁻¹ * XL = 1 := inv_mul_cancel₀ hXL_ne
      calc XL⁻¹ * FL ^ (-3 : ℤ) * (XL * LaurentSeries.derivative ℚ (FL ^ 3))
          = (XL⁻¹ * XL) * (FL ^ (-3 : ℤ) * LaurentSeries.derivative ℚ (FL ^ 3)) := by ring
        _ = FL ^ (-3 : ℤ) * LaurentSeries.derivative ℚ (FL ^ 3) := by rw [this, one_mul]
    rw [hpart1, hpart2, HahnSeries.coeff_add', Pi.add_apply]
    have hc1 : XL⁻¹.coeff (-1) = 1 := by
      rw [← zpow_neg_one, single_one_zpow, HahnSeries.coeff_single_same]
    have hc2 : (FL ^ (-3 : ℤ) * LaurentSeries.derivative ℚ (FL ^ 3)).coeff (-1) = 0 := by
      let U : PowerSeries ℚ := PowerSeries.invOfUnit F 1
      have hFU : F * U = 1 := PowerSeries.mul_invOfUnit F 1 (by simp)
      have hUL : (U : LaurentSeries ℚ) = FL⁻¹ := by
        symm
        apply inv_eq_of_mul_eq_one_right
        rw [← (HahnSeries.ofPowerSeries ℤ ℚ).map_mul, hFU, map_one]
      have hFL3 : FL ^ (-3 : ℤ) = ((U ^ 3 : PowerSeries ℚ) : LaurentSeries ℚ) := by
        rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, ← inv_pow, ← hUL,
          (HahnSeries.ofPowerSeries ℤ ℚ).map_pow]
      rw [hFL3, ← (HahnSeries.ofPowerSeries ℤ ℚ).map_pow, laurent_deriv_ofPowerSeries,
        ← (HahnSeries.ofPowerSeries ℤ ℚ).map_mul, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_notin_image_support]
      rintro ⟨a, _, ha⟩
      simp only [Nat.castOrderEmbedding_apply] at ha
      omega
    rw [hc1, hc2, add_zero]
  rw [hT_neg1, mul_one]

lemma choose_mul_diag (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    n * Nat.choose m n = m * Nat.choose (m - 1) (n - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := Nat.add_one_mul_choose_eq m' n'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h ⊢
  linarith

lemma fCoeff_eq (n : ℕ) :
    fCoeff n = (Nat.choose (3 * n + 1) n : ℚ) / (3 * n + 1) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := coeff_F_pow 1 (n + 1) (by omega) (by omega)
    rw [pow_one, coeff_F, Nat.cast_one, one_mul] at h
    have hch := choose_mul_diag (3 * (n + 1) + 1) (n + 1) (by omega) (by omega)
    have hchq : ((n + 1 : ℕ) : ℚ) * Nat.choose (3 * (n + 1) + 1) (n + 1) =
        ((3 * (n + 1) + 1 : ℕ) : ℚ) * Nat.choose (3 * (n + 1) + 1 - 1) (n + 1 - 1) := by
      exact_mod_cast hch
    have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : (3 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
    push_cast at h hchq ⊢
    rw [eq_div_iff hne2]
    apply mul_left_cancel₀ hne1
    linear_combination (3 * ((n : ℚ) + 1) + 1) * h - hchq

lemma coeff_F_sq_eq (n : ℕ) :
    PowerSeries.coeff n (F ^ 2) = (Nat.choose (3 * n + 1) n : ℚ) / (n + 1) := by
  have hrel : (2 * (n + 1)) * Nat.choose (3 * n + 2) n = (3 * n + 2) * Nat.choose (3 * n + 1) n := by
    have h2 := Nat.add_one_mul_choose_eq (3 * n + 1) (2 * n + 1)
    rw [← Nat.choose_symm (by omega : 2 * n + 1 ≤ 3 * n + 1),
      ← Nat.choose_symm (by omega : 2 * n + 1 + 1 ≤ 3 * n + 1 + 1),
      show 3 * n + 1 - (2 * n + 1) = n by omega,
      show 3 * n + 1 + 1 - (2 * n + 1 + 1) = n by omega] at h2
    linarith
  cases n with
  | zero =>
    simp [pow_two, PowerSeries.coeff_mul]
  | succ n =>
    have h := coeff_F_pow 2 (n + 1) (by omega) (by omega)
    have hch := choose_mul_diag (3 * (n + 1) + 2) (n + 1) (by omega) (by omega)
    have hchq : ((n + 1 : ℕ) : ℚ) * Nat.choose (3 * (n + 1) + 2) (n + 1) =
        ((3 * (n + 1) + 2 : ℕ) : ℚ) * Nat.choose (3 * (n + 1) + 2 - 1) (n + 1 - 1) := by
      exact_mod_cast hch
    have hrelq : (2 * ((n + 1 : ℕ) : ℚ) + 2) * Nat.choose (3 * (n + 1) + 2) (n + 1) =
        (3 * ((n + 1 : ℕ) : ℚ) + 2) * Nat.choose (3 * (n + 1) + 1) (n + 1) := by
      exact_mod_cast hrel
    have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hne2 : ((n : ℚ) + 1 + 1) ≠ 0 := by positivity
    have hne3 : 3 * ((n : ℚ) + 1) + 2 ≠ 0 := by positivity
    push_cast at h hchq hrelq ⊢
    rw [eq_div_iff hne2]
    have hstep0 : ((n : ℚ) + 1) * PowerSeries.coeff (n + 1) (F ^ 2) *
        (3 * ((n : ℚ) + 1) + 2) = 2 * ((n : ℚ) + 1) * Nat.choose (3 * (n + 1) + 2) (n + 1) := by
      linear_combination (3 * ((n : ℚ) + 1) + 2) * h - 2 * hchq
    have hstep0' : (3 * ((n : ℚ) + 1) + 2) * PowerSeries.coeff (n + 1) (F ^ 2) =
        2 * Nat.choose (3 * (n + 1) + 2) (n + 1) := by
      apply mul_left_cancel₀ hne1
      linear_combination hstep0
    have hstep1 : ((n : ℚ) + 1 + 1) * (3 * ((n : ℚ) + 1) + 2) *
          PowerSeries.coeff (n + 1) (F ^ 2) =
        (3 * ((n : ℚ) + 1) + 2) * Nat.choose (3 * (n + 1) + 1) (n + 1) := by
      calc ((n : ℚ) + 1 + 1) * (3 * ((n : ℚ) + 1) + 2) *
            PowerSeries.coeff (n + 1) (F ^ 2)
          = ((n : ℚ) + 1 + 1) *
              ((3 * ((n : ℚ) + 1) + 2) * PowerSeries.coeff (n + 1) (F ^ 2)) := by ring
        _ = (2 * ((n : ℚ) + 1) + 2) * Nat.choose (3 * (n + 1) + 2) (n + 1) := by
            rw [hstep0']; ring
        _ = (3 * ((n : ℚ) + 1) + 2) * Nat.choose (3 * (n + 1) + 1) (n + 1) := hrelq
    apply mul_left_cancel₀ hne3
    linear_combination hstep1

noncomputable def BSeries : PowerSeries ℚ :=
  3 * PowerSeries.X * PowerSeries.derivative ℚ F + F

lemma B_series_eq :
    (1 - 3 * PowerSeries.X * F ^ 2) * BSeries = F := by
  dsimp [BSeries]
  have hd : PowerSeries.derivative ℚ F = F ^ 3 + 3 * PowerSeries.X * F ^ 2 * PowerSeries.derivative ℚ F := by
    conv_lhs => rw [F_eq]
    simp [Derivation.leibniz]
    ring
  have hd' : (1 - 3 * PowerSeries.X * F ^ 2) * PowerSeries.derivative ℚ F = F ^ 3 := by
    linear_combination hd
  calc (1 - 3 * PowerSeries.X * F ^ 2) * (3 * PowerSeries.X * PowerSeries.derivative ℚ F + F)
      = 3 * PowerSeries.X * ((1 - 3 * PowerSeries.X * F ^ 2) * PowerSeries.derivative ℚ F) +
          (1 - 3 * PowerSeries.X * F ^ 2) * F := by ring
    _ = 3 * PowerSeries.X * F ^ 3 + (1 - 3 * PowerSeries.X * F ^ 2) * F := by rw [hd']
    _ = F := by ring

lemma coeff_BSeries (n : ℕ) :
    PowerSeries.coeff n BSeries = (Nat.choose (3 * n + 1) n : ℚ) := by
  dsimp [BSeries]
  cases n with
  | zero =>
    simp [mul_assoc]
  | succ n =>
    rw [map_add, show 3 * PowerSeries.X * PowerSeries.derivative ℚ F =
        (PowerSeries.C (3 : ℚ) * PowerSeries.derivative ℚ F) * PowerSeries.X by
          rw [show PowerSeries.C (3 : ℚ) = 3 from rfl]; ring,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      coeff_F, fCoeff_eq (n + 1)]
    push_cast
    have hne : (3 * ((n : ℚ) + 1) + 1) ≠ 0 := by positivity
    field_simp [hne]

/-! ### 3. Analytic convergence and series evaluation on `(0, 4 / 27)` -/

lemma choose_3n_1_le (n : ℕ) : (Nat.choose (3 * n + 1) n : ℝ) ≤ (27 / 4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (n + 1) * Nat.choose (3 * n + 4) (n + 1) = (3 * n + 4) * Nat.choose (3 * n + 3) n := by
      have ha := Nat.add_one_mul_choose_eq (3 * n + 3) n
      linarith
    have h2 : (2 * n + 3) * Nat.choose (3 * n + 3) n = (3 * n + 3) * Nat.choose (3 * n + 2) n := by
      have ha := Nat.add_one_mul_choose_eq (3 * n + 2) (2 * n + 2)
      rw [← Nat.choose_symm (by omega : 2 * n + 2 ≤ 3 * n + 2),
        ← Nat.choose_symm (by omega : 2 * n + 2 + 1 ≤ 3 * n + 2 + 1),
        show 3 * n + 2 - (2 * n + 2) = n by omega,
        show 3 * n + 2 + 1 - (2 * n + 2 + 1) = n by omega] at ha
      linarith
    have h3 : (2 * n + 2) * Nat.choose (3 * n + 2) n = (3 * n + 2) * Nat.choose (3 * n + 1) n := by
      have ha := Nat.add_one_mul_choose_eq (3 * n + 1) (2 * n + 1)
      rw [← Nat.choose_symm (by omega : 2 * n + 1 ≤ 3 * n + 1),
        ← Nat.choose_symm (by omega : 2 * n + 1 + 1 ≤ 3 * n + 1 + 1),
        show 3 * n + 1 - (2 * n + 1) = n by omega,
        show 3 * n + 1 + 1 - (2 * n + 1 + 1) = n by omega] at ha
      linarith
    have hmul : (n + 1) * (2 * n + 3) * (2 * n + 2) * Nat.choose (3 * n + 4) (n + 1) =
        (3 * n + 4) * (3 * n + 3) * (3 * n + 2) * Nat.choose (3 * n + 1) n := by
      calc (n + 1) * (2 * n + 3) * (2 * n + 2) * Nat.choose (3 * n + 4) (n + 1)
          = (2 * n + 2) * ((2 * n + 3) * ((n + 1) * Nat.choose (3 * n + 4) (n + 1))) := by ring
        _ = (2 * n + 2) * ((2 * n + 3) * ((3 * n + 4) * Nat.choose (3 * n + 3) n)) := by rw [h1]
        _ = (3 * n + 4) * (2 * n + 2) * ((2 * n + 3) * Nat.choose (3 * n + 3) n) := by ring
        _ = (3 * n + 4) * (2 * n + 2) * ((3 * n + 3) * Nat.choose (3 * n + 2) n) := by rw [h2]
        _ = (3 * n + 4) * (3 * n + 3) * ((2 * n + 2) * Nat.choose (3 * n + 2) n) := by ring
        _ = (3 * n + 4) * (3 * n + 3) * ((3 * n + 2) * Nat.choose (3 * n + 1) n) := by rw [h3]
        _ = (3 * n + 4) * (3 * n + 3) * (3 * n + 2) * Nat.choose (3 * n + 1) n := by ring
    have hmul_r : ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2) * (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ) =
        (3 * n + 4) * (3 * n + 3) * (3 * n + 2) * (Nat.choose (3 * n + 1) n : ℝ) := by
      exact_mod_cast hmul
    have hineq : 4 * (3 * (n : ℝ) + 4) * (3 * n + 3) * (3 * n + 2) ≤
        27 * ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2) := by
      nlinarith
    have hpos : (0 : ℝ) < 4 * ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2) := by positivity
    have hstep : (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ) ≤
        (27 / 4 : ℝ) * (Nat.choose (3 * n + 1) n : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc (4 * ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2)) *
            (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ)
          = 4 * (((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2) *
              (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ)) := by ring
        _ = 4 * (3 * (n : ℝ) + 4) * (3 * n + 3) * (3 * n + 2) * (Nat.choose (3 * n + 1) n : ℝ) := by
            rw [hmul_r]; ring
        _ ≤ 27 * ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2) * (Nat.choose (3 * n + 1) n : ℝ) := by
            exact mul_le_mul_of_nonneg_right hineq (Nat.cast_nonneg _)
        _ = (4 * ((n : ℝ) + 1) * (2 * n + 3) * (2 * n + 2)) *
              ((27 / 4 : ℝ) * (Nat.choose (3 * n + 1) n : ℝ)) := by ring
    calc (Nat.choose (3 * (n + 1) + 1) (n + 1) : ℝ)
        ≤ (27 / 4 : ℝ) * (Nat.choose (3 * n + 1) n : ℝ) := hstep
      _ ≤ (27 / 4 : ℝ) * (27 / 4 : ℝ) ^ n := by gcongr
      _ = (27 / 4 : ℝ) ^ (n + 1) := by rw [pow_succ']

lemma summable_of_le_choose {c : ℕ → ℚ} (hc0 : ∀ n, 0 ≤ c n)
    (hc1 : ∀ n, (c n : ℝ) ≤ Nat.choose (3 * n + 1) n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    Summable (fun n => ‖(c n : ℝ) * x ^ n‖) := by
  have hgeom : Summable (fun n : ℕ => (27 / 4 * x) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  have hnonneg : 0 ≤ (c n : ℝ) * x ^ n := mul_nonneg (Rat.cast_nonneg.mpr (hc0 n)) (pow_nonneg hx0.le n)
  rw [Real.norm_of_nonneg hnonneg, mul_pow]
  exact mul_le_mul_of_nonneg_right ((hc1 n).trans (choose_3n_1_le n)) (pow_nonneg hx0.le n)

lemma tsum_powerSeries_mul {P Q : PowerSeries ℚ} {x : ℝ}
    (hP : Summable (fun n => ‖((PowerSeries.coeff n P : ℚ) : ℝ) * x ^ n‖))
    (hQ : Summable (fun n => ‖((PowerSeries.coeff n Q : ℚ) : ℝ) * x ^ n‖)) :
    (∑' n, ((PowerSeries.coeff n (P * Q) : ℚ) : ℝ) * x ^ n) =
      (∑' n, ((PowerSeries.coeff n P : ℚ) : ℝ) * x ^ n) *
        (∑' n, ((PowerSeries.coeff n Q : ℚ) : ℝ) * x ^ n) := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hP hQ]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Rat.cast_sum, sum_mul]
  refine sum_congr rfl fun kl hkl => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hkl
  rw [Rat.cast_mul, ← hkl, pow_add]
  ring

lemma fCoeff_nonneg (n : ℕ) : 0 ≤ fCoeff n := by
  rw [fCoeff_eq]
  positivity

lemma fCoeff_le_choose (n : ℕ) : (fCoeff n : ℝ) ≤ Nat.choose (3 * n + 1) n := by
  rw [fCoeff_eq]
  push_cast
  exact div_le_self (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

lemma coeff_F_sq_nonneg (n : ℕ) : 0 ≤ PowerSeries.coeff n (F ^ 2) := by
  rw [coeff_F_sq_eq]
  positivity

lemma coeff_F_sq_le_choose (n : ℕ) :
    ((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ) ≤ Nat.choose (3 * n + 1) n := by
  rw [coeff_F_sq_eq]
  push_cast
  exact div_le_self (Nat.cast_nonneg _) (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])

lemma f_partial_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) (N : ℕ) :
    ∑ n ∈ range N, (fCoeff n : ℝ) * x ^ n < 3 / 2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ', fCoeff_zero, Rat.cast_one, pow_zero, mul_one, add_comm]
    have hpow : ∑ n ∈ range N, (fCoeff (n + 1) : ℝ) * x ^ (n + 1) =
        x * ∑ n ∈ range N, (fCoeff (n + 1) : ℝ) * x ^ n := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [pow_succ']
      ring
    rw [hpow]
    have hle : ∑ n ∈ range N, (fCoeff (n + 1) : ℝ) * x ^ n ≤
        (∑ n ∈ range N, (fCoeff n : ℝ) * x ^ n) ^ 3 := by
      let g : ℕ → ℝ := fun i => (fCoeff i : ℝ) * x ^ i
      have hg : ∀ i, 0 ≤ g i := fun i =>
        mul_nonneg (Rat.cast_nonneg.mpr (fCoeff_nonneg i)) (pow_nonneg hx0.le i)
      have hsub : ∀ n ∈ range N, (fCoeff (n + 1) : ℝ) * x ^ n =
          ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i), g i * g j * g (n - i - j) := by
        intro n _
        have hf : fCoeff (n + 1) =
            ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
              fCoeff i * fCoeff j * fCoeff (n - i - j) := fCoeff_succ n
        rw [hf]
        simp only [Rat.cast_sum, Rat.cast_mul, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        have hijk : i + j + (n - i - j) = n := by omega
        dsimp [g]
        calc (fCoeff i : ℝ) * fCoeff j * fCoeff (n - i - j) * x ^ n
            = (fCoeff i : ℝ) * fCoeff j * fCoeff (n - i - j) * x ^ (i + j + (n - i - j)) := by
                rw [hijk]
          _ = ((fCoeff i : ℝ) * x ^ i) * ((fCoeff j : ℝ) * x ^ j) *
                ((fCoeff (n - i - j) : ℝ) * x ^ (n - i - j)) := by
                rw [pow_add, pow_add]; ring
      rw [sum_congr rfl hsub]
      have hcube : (∑ i ∈ range N, g i) ^ 3 =
          ∑ p ∈ range N ×ˢ (range N ×ˢ range N), g p.1 * g p.2.1 * g p.2.2 := by
        rw [pow_three, sum_mul]
        have h1 : (∑ i ∈ range N, g i * ((∑ i ∈ range N, g i) * (∑ i ∈ range N, g i))) =
            ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, g i * g j * g k := by
          refine sum_congr rfl fun i _ => ?_
          rw [show (∑ j ∈ range N, g j) * (∑ k ∈ range N, g k) =
              ∑ j ∈ range N, g j * (∑ k ∈ range N, g k) from sum_mul _ _ _, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [← mul_assoc, mul_sum]
        rw [h1]
        symm
        rw [Finset.sum_product]
        refine sum_congr rfl fun i _ => ?_
        rw [Finset.sum_product]
      rw [hcube]
      let Tset := (range N).sigma fun n => (range (n + 1)).sigma fun i => range (n + 1 - i)
      let φ : (Σ n : ℕ, Σ _i : ℕ, ℕ) → ℕ × ℕ × ℕ :=
        fun p => (p.2.1, p.2.2, p.1 - p.2.1 - p.2.2)
      have hT : ∑ n ∈ range N, ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1 - i),
            g i * g j * g (n - i - j) =
          ∑ p ∈ Tset, g (φ p).1 * g (φ p).2.1 * g (φ p).2.2 := by
        simp only [Tset, φ, sum_sigma']
      rw [hT]
      have hinj : Set.InjOn φ ↑Tset := by
        rintro ⟨n1, i1, j1⟩ h1 ⟨n2, i2, j2⟩ h2 heq
        simp only [Finset.mem_coe, Tset, mem_sigma, mem_range] at h1 h2
        simp only [φ, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, hk⟩
        have hn : n1 = n2 := by omega
        subst hn
        rfl
      rw [← sum_image (f := fun q : ℕ × ℕ × ℕ => g q.1 * g q.2.1 * g q.2.2) hinj]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
        mul_nonneg (mul_nonneg (hg _) (hg _)) (hg _))
      intro q hq
      rw [mem_image] at hq
      rcases hq with ⟨⟨n, i, j⟩, hp, rfl⟩
      simp only [Tset, mem_sigma, mem_range] at hp
      simp only [φ, mem_product, mem_range]
      omega
    have hnonneg : 0 ≤ ∑ n ∈ range N, (fCoeff n : ℝ) * x ^ n :=
      sum_nonneg fun n _ => mul_nonneg (Rat.cast_nonneg.mpr (fCoeff_nonneg n)) (pow_nonneg hx0.le n)
    have hcube_lt : (∑ n ∈ range N, (fCoeff n : ℝ) * x ^ n) ^ 3 < (3 / 2 : ℝ) ^ 3 := by
      gcongr
    calc 1 + x * ∑ n ∈ range N, (fCoeff (n + 1) : ℝ) * x ^ n
        ≤ 1 + x * (∑ n ∈ range N, (fCoeff n : ℝ) * x ^ n) ^ 3 := by gcongr
      _ < 1 + x * (3 / 2 : ℝ) ^ 3 := by gcongr
      _ < 1 + (4 / 27 : ℝ) * (3 / 2 : ℝ) ^ 3 := by gcongr
      _ = 3 / 2 := by norm_num

lemma a_eq_avg (n : ℕ) :
    (OMA.S_oeis_a026004.a n : ℝ) =
      ((Nat.choose (3 * n + 1) n : ℝ) + ((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ)) / 2 := by
  rw [coeff_F_sq_eq]
  push_cast
  cases n with
  | zero =>
    simp [OMA.S_oeis_a026004.a]
  | succ m =>
    simp only [OMA.S_oeis_a026004.a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Int.cast_sub, Int.cast_natCast]
    have hch : (m + 1) * Nat.choose (3 * (m + 1) + 1) (m + 1) =
        (2 * m + 4) * Nat.choose (3 * (m + 1) + 1) m := by
      have hb := Nat.add_one_mul_choose_eq (3 * m + 3) m
      have hc := Nat.add_one_mul_choose_eq (3 * m + 3) (2 * m + 3)
      rw [← Nat.choose_symm (by omega : 2 * m + 3 ≤ 3 * m + 3),
        show 3 * m + 3 - (2 * m + 3) = m by omega,
        ← Nat.choose_symm (by omega : 2 * m + 3 + 1 ≤ 3 * m + 3 + 1),
        show 3 * m + 3 + 1 - (2 * m + 3 + 1) = m by omega] at hc
      have hbc := hb.symm.trans hc
      rw [show 3 * m + 3 + 1 = 3 * (m + 1) + 1 by ring,
        show 2 * m + 3 + 1 = 2 * m + 4 by ring] at hbc
      linarith
    have hch_r : (Nat.choose (3 * (m + 1) + 1) m : ℝ) =
        ((m : ℝ) + 1) / (2 * (m : ℝ) + 4) * (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) := by
      have hq : ((m : ℝ) + 1) * (Nat.choose (3 * (m + 1) + 1) (m + 1) : ℝ) =
          (2 * (m : ℝ) + 4) * (Nat.choose (3 * (m + 1) + 1) m : ℝ) := by
        exact_mod_cast hch
      have hne24 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
      field_simp [hne24]
      linarith only [hq]
    rw [hch_r]
    have hm1 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have hne24 : (2 * (m : ℝ) + 4) ≠ 0 := by positivity
    field_simp [hm1, hne24]
    push_cast
    ring

/-! ### 4. Trigonometric parametrization and proof of `main` -/

lemma cubic_unique {x u v : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27)
    (hu0 : 0 ≤ u) (hu1 : u < 3 / 2) (hv0 : 0 ≤ v) (hv1 : v < 3 / 2)
    (heu : u = 1 + x * u ^ 3) (hev : v = 1 + x * v ^ 3) : u = v := by
  have hdiff : (u - v) * (1 - x * (u ^ 2 + u * v + v ^ 2)) = 0 := by
    linear_combination heu - hev
  have hpos : 0 < 1 - x * (u ^ 2 + u * v + v ^ 2) := by
    have hsum : u ^ 2 + u * v + v ^ 2 < 27 / 4 := by
      nlinarith only [hu0, hu1, hv0, hv1]
    nlinarith only [hx0, hx1, hsum]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos.ne')

lemma trig_identity {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    ∃ y : ℝ, 0 ≤ y ∧ y < 3 / 2 ∧ y = 1 + x * y ^ 3 ∧
      OMA.S_oeis_a026004.G x = y / (2 * (1 - 3 * x * y ^ 2)) + y ^ 2 / 2 := by
  set s : ℝ := 3 * Real.sqrt 3 * Real.sqrt x / 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 27 * x / 4 := by
    dsimp [s]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hx0.le]
    ring
  have hs_lt : s < 1 := by
    nlinarith only [hs_sq, hs_pos, hx1]
  set φ : ℝ := (1 / 3 : ℝ) * Real.arcsin s
  have h3φ_pos : 0 < 3 * φ := by
    dsimp [φ]; ring_nf; exact Real.arcsin_pos.mpr hs_pos
  have h3φ_lt : 3 * φ < Real.pi / 2 := by
    dsimp [φ]
    rw [show 3 * (1 / 3 * Real.arcsin s) = Real.arcsin s by ring]
    exact Real.arcsin_lt_pi_div_two.mpr hs_lt
  have hφ_pos : 0 < φ := by linarith only [h3φ_pos]
  have hφ_lt : φ < Real.pi / 6 := by linarith only [h3φ_lt]
  have hsin3 : Real.sin (3 * φ) = s := by
    have h3 : 3 * φ = Real.arcsin s := by dsimp [φ]; ring
    rw [h3, Real.sin_arcsin (by linarith only [hs_pos]) (by linarith only [hs_lt])]
  have hcos6 : Real.cos (6 * φ) = 1 - 27 * x / 2 := by
    rw [show 6 * φ = 2 * (3 * φ) by ring, Real.cos_two_mul', Real.cos_sq', hsin3, hs_sq]
    ring
  have harccos : Real.arccos (1 - 27 * x / 2) = 6 * φ := by
    rw [← hcos6, Real.arccos_cos (by linarith only [h3φ_pos]) (by linarith only [h3φ_lt])]
  have hcos3_pos : 0 < Real.cos (3 * φ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith only [h3φ_pos, Real.pi_pos], h3φ_lt⟩
  have hcos3_sq : Real.cos (3 * φ) ^ 2 = 3 / 4 * (4 / 3 - 9 * x) := by
    have h := Real.sin_sq_add_cos_sq (3 * φ)
    rw [hsin3, hs_sq] at h
    linarith only [h]
  have hsqrt43 : Real.sqrt (4 / 3 - 9 * x) = 2 / Real.sqrt 3 * Real.cos (3 * φ) := by
    have h1 : 4 / 3 - 9 * x = (2 / Real.sqrt 3 * Real.cos (3 * φ)) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), hcos3_sq]
      ring
    rw [h1, Real.sqrt_sq (by positivity)]
  set y : ℝ := 2 / Real.sqrt (3 * x) * Real.sin φ
  have hsinφ_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi hφ_pos (by linarith only [hφ_lt, Real.pi_pos])
  have hsinφ_lt : Real.sin φ < 1 / 2 := by
    have hsin_strict : Real.sin φ < Real.sin (Real.pi / 6) :=
      Real.strictMonoOn_sin
        ⟨by linarith only [hφ_pos, Real.pi_pos], by linarith only [hφ_lt, Real.pi_pos]⟩
        ⟨by linarith only [Real.pi_pos], by linarith only [Real.pi_pos]⟩
        hφ_lt
    simpa [Real.sin_pi_div_six] using hsin_strict
  have hy_pos : 0 < y := by positivity
  have hsqrt3x : Real.sqrt (3 * x) ≠ 0 := by positivity
  have hy_cubic : y = 1 + x * y ^ 3 := by
    have hsin3' : Real.sin (3 * φ) = 3 * Real.sin φ - 4 * Real.sin φ ^ 3 :=
      Real.sin_three_mul φ
    have hsinφ_eq : Real.sin φ = Real.sqrt (3 * x) / 2 * y := by
      dsimp [y]
      field_simp [hsqrt3x]
    rw [hsin3, hsinφ_eq] at hsin3'
    have hsq : Real.sqrt (3 * x) ^ 2 = 3 * x := Real.sq_sqrt (by positivity)
    have hs3 : Real.sqrt (3 * x) = Real.sqrt 3 * Real.sqrt x := Real.sqrt_mul (by norm_num) x
    have hy_diff : (y - (1 + x * y ^ 3)) * (3 * Real.sqrt 3 * Real.sqrt x / 2) = 0 := by
      have h1 : 3 * (Real.sqrt (3 * x) / 2 * y) - 4 * (Real.sqrt (3 * x) / 2 * y) ^ 3 =
          3 * Real.sqrt 3 * Real.sqrt x / 2 * (y - x * y ^ 3) := by
        rw [mul_pow, div_pow,
          show Real.sqrt (3 * x) ^ 3 = Real.sqrt (3 * x) ^ 2 * Real.sqrt (3 * x) by ring,
          hsq, hs3]
        ring
      rw [h1] at hsin3'
      dsimp [s] at hsin3'
      linarith only [hsin3']
    have hsne : (3 * Real.sqrt 3 * Real.sqrt x / 2) ≠ 0 := by positivity
    linarith only [(mul_eq_zero.mp hy_diff).resolve_right hsne]
  have h3xy2 : 3 * x * y ^ 2 = 4 * Real.sin φ ^ 2 := by
    dsimp [y]
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity)]
    have hxne : x ≠ 0 := hx0.ne'
    field_simp [hxne]
    ring
  have h3xy2_lt : 3 * x * y ^ 2 < 1 := by
    rw [h3xy2]
    nlinarith only [hsinφ_pos, hsinφ_lt]
  have hy_lt : y < 3 / 2 := by
    by_contra hge
    push Not at hge
    have hpos_f : 0 < 1 - x * (y ^ 2 + (3 / 2 : ℝ) * y + 9 / 4) := by
      have hbd : y ^ 2 + (3 / 2 : ℝ) * y + 9 / 4 ≤ 3 * y ^ 2 := by nlinarith only [hge]
      nlinarith only [hbd, h3xy2_lt, hx0]
    have hid : (y - 3 / 2) * (1 - x * (y ^ 2 + (3 / 2 : ℝ) * y + 9 / 4)) =
        (y - x * y ^ 3 - 1) - (3 / 2 - x * (3 / 2 : ℝ) ^ 3 - 1) := by ring
    have h1 : 0 ≤ (y - 3 / 2) * (1 - x * (y ^ 2 + (3 / 2 : ℝ) * y + 9 / 4)) :=
      mul_nonneg (by linarith only [hge]) hpos_f.le
    rw [hid] at h1
    have h2 : y - x * y ^ 3 - 1 = 0 := by linarith only [hy_cubic]
    rw [h2] at h1
    norm_num at h1
    linarith only [h1, hx1]
  have hG_eq : OMA.S_oeis_a026004.G x = y / (2 * (1 - 3 * x * y ^ 2)) + y ^ 2 / 2 := by
    dsimp [OMA.S_oeis_a026004.G]
    rw [show 2 / 3 * Real.arcsin (3 * Real.sqrt 3 * Real.sqrt x / 2) = 2 * φ by dsimp [φ, s]; ring,
      harccos, show 1 / 3 * (6 * φ) = 2 * φ by ring, hsqrt43]
    have hcosφ_pos : 0 < Real.cos φ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ_pos, Real.pi_pos], by linarith only [hφ_lt, Real.pi_pos]⟩
    have hcos_sq : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := Real.cos_sq' φ
    have hcos3_eq : Real.cos (3 * φ) = Real.cos φ * (1 - 3 * x * y ^ 2) := by
      rw [Real.cos_three_mul, show Real.cos φ ^ 3 = Real.cos φ * Real.cos φ ^ 2 by ring, hcos_sq, h3xy2]
      ring
    have hsin2_eq : Real.sin (2 * φ) = Real.sqrt (3 * x) * y * Real.cos φ := by
      rw [Real.sin_two_mul]
      have hsinφ_eq : Real.sin φ = Real.sqrt (3 * x) / 2 * y := by
        dsimp [y]; field_simp [hsqrt3x]
      rw [hsinφ_eq]
      ring
    have h1cos2 : 1 - Real.cos (2 * φ) = 3 * x * y ^ 2 / 2 := by
      rw [Real.cos_two_mul, hcos_sq, h3xy2]
      ring
    rw [hcos3_eq, hsin2_eq]
    have h1cos2' : -Real.cos (2 * φ) + 1 = 3 * x * y ^ 2 / 2 := by linarith only [h1cos2]
    have hsqx : Real.sqrt x * Real.sqrt (3 * x) = Real.sqrt 3 * x := by
      rw [Real.sqrt_mul (by norm_num) x, ← mul_assoc, mul_comm (Real.sqrt x) (Real.sqrt 3),
        mul_assoc, Real.mul_self_sqrt hx0.le]
    have h3ne : Real.sqrt 3 ≠ 0 := by positivity
    have hxne : x ≠ 0 := hx0.ne'
    have hcosφ_ne : Real.cos φ ≠ 0 := hcosφ_pos.ne'
    have h13_ne : 1 - 3 * x * y ^ 2 ≠ 0 := by linarith only [h3xy2_lt]
    have hlin : (Real.sqrt x * (Real.sqrt (3 * x) * y * Real.cos φ)) /
        (2 / Real.sqrt 3 * (Real.cos φ * (1 - 3 * x * y ^ 2))) - Real.cos (2 * φ) + 1 =
        (Real.sqrt 3 * x * y) / (2 / Real.sqrt 3 * (1 - 3 * x * y ^ 2)) + 3 * x * y ^ 2 / 2 := by
      calc (Real.sqrt x * (Real.sqrt (3 * x) * y * Real.cos φ)) /
            (2 / Real.sqrt 3 * (Real.cos φ * (1 - 3 * x * y ^ 2))) - Real.cos (2 * φ) + 1
          = (Real.sqrt x * Real.sqrt (3 * x) * y * Real.cos φ) /
              ((2 / Real.sqrt 3 * (1 - 3 * x * y ^ 2)) * Real.cos φ) + (-Real.cos (2 * φ) + 1) := by
              ring
        _ = (Real.sqrt 3 * x * y) / (2 / Real.sqrt 3 * (1 - 3 * x * y ^ 2)) + 3 * x * y ^ 2 / 2 := by
              rw [mul_div_mul_right _ _ hcosφ_ne, hsqx, h1cos2']
    rw [hlin]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hterm1 : (Real.sqrt 3 * x * y) / (2 / Real.sqrt 3 * (1 - 3 * x * y ^ 2)) =
        3 * x * y / (2 * (1 - 3 * x * y ^ 2)) := by
      field_simp [h3ne, h13_ne]
      rw [hsq3]
    rw [hterm1]
    field_simp [hxne, h13_ne]
  exact ⟨y, hy_pos.le, hy_lt, hy_cubic, hG_eq⟩

lemma hasSum_main {x : ℝ} (hx0 : 0 < x) (hx1 : x < 4 / 27) :
    HasSum (fun n : ℕ => (OMA.S_oeis_a026004.a n : ℝ) * x ^ n) (OMA.S_oeis_a026004.G x) := by
  have hF_sum : Summable (fun n => ‖((PowerSeries.coeff n F : ℚ) : ℝ) * x ^ n‖) := by
    simpa [coeff_F] using summable_of_le_choose fCoeff_nonneg fCoeff_le_choose hx0 hx1
  have hF2_sum : Summable (fun n => ‖((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ) * x ^ n‖) :=
    summable_of_le_choose coeff_F_sq_nonneg coeff_F_sq_le_choose hx0 hx1
  have hB_sum : Summable (fun n => ‖((PowerSeries.coeff n BSeries : ℚ) : ℝ) * x ^ n‖) := by
    have h0 : ∀ n, 0 ≤ PowerSeries.coeff n BSeries := fun n => by rw [coeff_BSeries]; positivity
    have h1 : ∀ n, ((PowerSeries.coeff n BSeries : ℚ) : ℝ) ≤ Nat.choose (3 * n + 1) n := fun n => by
      rw [coeff_BSeries]; push_cast; rfl
    exact summable_of_le_choose h0 h1 hx0 hx1
  set S : ℝ := ∑' n, (fCoeff n : ℝ) * x ^ n
  have hS_eq : S = ∑' n, ((PowerSeries.coeff n F : ℚ) : ℝ) * x ^ n := by
    simp [S, coeff_F]
  have hS2 : (∑' n, ((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ) * x ^ n) = S ^ 2 := by
    rw [pow_two, tsum_powerSeries_mul hF_sum hF_sum, ← hS_eq]
    ring
  have hS3 : (∑' n, ((PowerSeries.coeff n (F ^ 3) : ℚ) : ℝ) * x ^ n) = S ^ 3 := by
    rw [pow_succ', tsum_powerSeries_mul hF_sum hF2_sum, ← hS_eq, hS2]
    ring
  have hF_cubic : S = 1 + x * S ^ 3 := by
    have hS_sum : Summable (fun n => (fCoeff n : ℝ) * x ^ n) := by
      simpa [coeff_F] using hF_sum.of_norm
    have h0 : S = (fCoeff 0 : ℝ) * x ^ 0 + ∑' n, (fCoeff (n + 1) : ℝ) * x ^ (n + 1) :=
      hS_sum.tsum_eq_zero_add
    have hF3_coeff : ∀ n, fCoeff (n + 1) = PowerSeries.coeff n (F ^ 3) := fun n => by
      have := congrArg (PowerSeries.coeff (n + 1)) F_eq
      rw [map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), zero_add,
        mul_comm PowerSeries.X (F ^ 3), PowerSeries.coeff_succ_mul_X] at this
      simpa [coeff_F] using this
    have hsum_eq : ∑' n, (fCoeff (n + 1) : ℝ) * x ^ (n + 1) =
        x * ∑' n, ((PowerSeries.coeff n (F ^ 3) : ℚ) : ℝ) * x ^ n := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [hF3_coeff, pow_succ']
      ring
    nth_rw 1 [h0]
    rw [fCoeff_zero, Rat.cast_one, pow_zero, mul_one, hsum_eq, hS3]
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg (Rat.cast_nonneg.mpr (fCoeff_nonneg n)) (pow_nonneg hx0.le n)
  have hS_lt : S < 3 / 2 := by
    have hS_sum : Summable (fun n => (fCoeff n : ℝ) * x ^ n) := by
      simpa [coeff_F] using hF_sum.of_norm
    have hle : S ≤ 3 / 2 := le_of_tendsto hS_sum.hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun N => (f_partial_lt hx0 hx1 N).le)
    refine lt_of_le_of_ne hle ?_
    intro h
    rw [h] at hF_cubic
    linarith only [hF_cubic, hx1]
  -- Evaluate B = ∑ C(3n+1, n) x^n using (1 - 3 * X * F^2) * BSeries = F
  set K : PowerSeries ℚ := 1 - (PowerSeries.C 3 * F ^ 2) * PowerSeries.X
  have hK_eq : K = 1 - 3 * PowerSeries.X * F ^ 2 := by
    dsimp [K]
    rw [show PowerSeries.C (3 : ℚ) = 3 from rfl]
    ring
  have hK_sum : Summable (fun n => ‖((PowerSeries.coeff n K : ℚ) : ℝ) * x ^ n‖) := by
    have hK_coeff : ∀ n, ((PowerSeries.coeff n K : ℚ) : ℝ) * x ^ n =
        (if n = 0 then 1 else 0) - 3 * x * (if n = 0 then 0 else ((PowerSeries.coeff (n - 1) (F ^ 2) : ℚ) : ℝ) * x ^ (n - 1)) := by
      intro n
      cases n with
      | zero =>
        simp [K]
      | succ n =>
        simp only [K, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
          PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, Nat.add_sub_cancel,
          Rat.cast_neg, Rat.cast_mul, Rat.cast_ofNat, pow_succ']
        ring
    have hs1 : Summable (fun n : ℕ => ‖if n = 0 then (1 : ℝ) else 0‖) :=
      (summable_nat_add_iff 1).mp (by simp)
    have hs2 : Summable (fun n : ℕ =>
        ‖3 * x * (if n = 0 then (0 : ℝ) else ((PowerSeries.coeff (n - 1) (F ^ 2) : ℚ) : ℝ) * x ^ (n - 1))‖) := by
      rw [← summable_nat_add_iff 1]
      simpa [norm_mul] using (hF2_sum.mul_left ‖3 * x‖)
    refine (hs1.add hs2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    rw [hK_coeff n]
    exact norm_sub_le _ _
  have hK_tsum : (∑' n, ((PowerSeries.coeff n K : ℚ) : ℝ) * x ^ n) = 1 - 3 * x * S ^ 2 := by
    have hK_sum' : Summable (fun n => ((PowerSeries.coeff n K : ℚ) : ℝ) * x ^ n) := hK_sum.of_norm
    rw [hK_sum'.tsum_eq_zero_add]
    have hc0 : ((PowerSeries.coeff 0 K : ℚ) : ℝ) * x ^ 0 = 1 := by simp [K]
    have hcs : ∀ n, ((PowerSeries.coeff (n + 1) K : ℚ) : ℝ) * x ^ (n + 1) =
        (-3 * x) * (((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ) * x ^ n) := fun n => by
      simp only [K, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul, Rat.cast_neg, Rat.cast_mul,
        Rat.cast_ofNat, pow_succ']
      ring
    rw [hc0]
    simp_rw [hcs, tsum_mul_left, hS2]
    ring
  set B : ℝ := ∑' n, (Nat.choose (3 * n + 1) n : ℝ) * x ^ n
  have hB_eq : B = ∑' n, ((PowerSeries.coeff n BSeries : ℚ) : ℝ) * x ^ n := by
    refine tsum_congr fun n => ?_
    rw [coeff_BSeries]
    push_cast
    rfl
  have hKB : (1 - 3 * x * S ^ 2) * B = S := by
    rw [← hK_tsum, hB_eq, ← tsum_powerSeries_mul hK_sum hB_sum, hK_eq, B_series_eq, hS_eq]
  have h13xS : 0 < 1 - 3 * x * S ^ 2 := by
    nlinarith only [hx0, hx1, hS_nonneg, hS_lt]
  have hB_val : B = S / (1 - 3 * x * S ^ 2) :=
    eq_div_of_mul_eq h13xS.ne' (by linarith only [hKB])
  obtain ⟨y, hy0, hy_lt, hy_cubic, hG_eq⟩ := trig_identity hx0 hx1
  have hSy : S = y := cubic_unique hx0 hx1 hS_nonneg hS_lt hy0 hy_lt hF_cubic hy_cubic
  -- Combine B and S^2 via a_eq_avg
  have hB_has : HasSum (fun n => (Nat.choose (3 * n + 1) n : ℝ) * x ^ n) B := by
    have hs : Summable (fun n => (Nat.choose (3 * n + 1) n : ℝ) * x ^ n) := by
      have : Summable (fun n => ((PowerSeries.coeff n BSeries : ℚ) : ℝ) * x ^ n) := hB_sum.of_norm
      refine this.congr fun n => ?_
      rw [coeff_BSeries]
      push_cast
      rfl
    exact hs.hasSum
  have hF2_has : HasSum (fun n => ((PowerSeries.coeff n (F ^ 2) : ℚ) : ℝ) * x ^ n) (S ^ 2) := by
    rw [← hS2]
    exact hF2_sum.of_norm.hasSum
  have hsum : HasSum (fun n : ℕ => (OMA.S_oeis_a026004.a n : ℝ) * x ^ n) ((B + S ^ 2) / 2) := by
    have h1 := (hB_has.add hF2_has).div_const 2
    refine h1.congr_fun fun n => ?_
    rw [a_eq_avg]
    ring
  rw [hB_val, hSy] at hsum
  rw [hG_eq]
  have h13y : 1 - 3 * x * y ^ 2 ≠ 0 := by
    rw [← hSy]
    exact h13xS.ne'
  convert hsum using 1
  field_simp [h13y]

end OMA.A026004Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a026004.main :=
  fun _ hx0 hx1 => OMA.A026004Proof.hasSum_main hx0 hx1
