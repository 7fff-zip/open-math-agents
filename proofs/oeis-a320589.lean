import OMAStatements.S_oeis_a320589
import Mathlib

namespace OMA_320589

open OMA.S_oeis_a320589

section PowerSeriesPart

lemma coeff_eq_of_mul_coeff_eq_le {u f g : PowerSeries ℝ} (hu : PowerSeries.constantCoeff u ≠ 0)
    (n : ℕ) (h : ∀ m ≤ n, PowerSeries.coeff m (u * f) = PowerSeries.coeff m (u * g)) :
    ∀ m ≤ n, PowerSeries.coeff m f = PowerSeries.coeff m g := by
  have hdiff : ∀ m ≤ n, PowerSeries.coeff m (u * (f - g)) = 0 := by
    intro m hm
    rw [mul_sub, map_sub, h m hm, sub_self]
  have hzero : ∀ m, m ≤ n → PowerSeries.coeff m (f - g) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hmul := hdiff m hm
      rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
        (Finset.HasAntidiagonal.mem_antidiagonal (a := (0, m)).mpr (zero_add m))] at hmul
      have hrest : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
          PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 (f - g) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hp2_lt : p.2 < m := by
          by_contra hge
          have hp2_eq : p.2 = m := by omega
          have hp1_eq : p.1 = 0 := by omega
          exact hp.1 (Prod.ext hp1_eq hp2_eq)
        rw [ih p.2 hp2_lt (le_trans hp2_lt.le hm), mul_zero]
      rw [hrest, add_zero, PowerSeries.coeff_zero_eq_constantCoeff] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left hu
  intro m hm
  have := hzero m hm
  rw [map_sub, sub_eq_zero] at this
  exact this

noncomputable def negBinomSeries (D : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun m => (-1 : ℝ) ^ m * (Nat.choose (D + m) D : ℝ)

lemma one_add_X_pow_mul_negBinomSeries (D : ℕ) :
    (1 + PowerSeries.X) ^ (D + 1) * negBinomSeries D = 1 := by
  induction D with
  | zero =>
    rw [zero_add, pow_one]
    ext m
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
    rcases m with _ | m
    · simp [negBinomSeries]
    · have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
          PowerSeries.coeff p.1 (1 + PowerSeries.X : PowerSeries ℝ) *
            PowerSeries.coeff p.2 (negBinomSeries 0) =
          PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries ℝ) *
            PowerSeries.coeff (m + 1) (negBinomSeries 0) +
          PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℝ) *
            PowerSeries.coeff m (negBinomSeries 0) := by
        have hsub : ({(0, m + 1), (1, m)} : Finset (ℕ × ℕ)) ⊆
            Finset.HasAntidiagonal.antidiagonal (m + 1) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (by simp)]
        · intro p hp hpnot
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
          have hp1_ne0 : p.1 ≠ 0 := by
            intro h0; exact hpnot.1 (Prod.ext h0 (by omega))
          have hp1_ne1 : p.1 ≠ 1 := by
            intro h1; exact hpnot.2 (Prod.ext h1 (by omega))
          have hc : PowerSeries.coeff p.1 (1 + PowerSeries.X : PowerSeries ℝ) = 0 := by
            simp [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hp1_ne0, hp1_ne1]
          rw [hc, zero_mul]
      rw [hsum]
      simp [negBinomSeries, pow_succ]
  | succ D ih =>
    have hstep : (1 + PowerSeries.X : PowerSeries ℝ) * negBinomSeries (D + 1) =
        negBinomSeries D := by
      ext m
      rw [PowerSeries.coeff_mul]
      rcases m with _ | m
      · simp [negBinomSeries]
      · have hsub : ({(0, m + 1), (1, m)} : Finset (ℕ × ℕ)) ⊆
            Finset.HasAntidiagonal.antidiagonal (m + 1) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
        have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
            PowerSeries.coeff p.1 (1 + PowerSeries.X : PowerSeries ℝ) *
              PowerSeries.coeff p.2 (negBinomSeries (D + 1)) =
            PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries ℝ) *
              PowerSeries.coeff (m + 1) (negBinomSeries (D + 1)) +
            PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℝ) *
              PowerSeries.coeff m (negBinomSeries (D + 1)) := by
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_pair (by simp)]
          · intro p hp hpnot
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hpnot
            have hp1_ne0 : p.1 ≠ 0 := fun h0 => hpnot.1 (Prod.ext h0 (by omega))
            have hp1_ne1 : p.1 ≠ 1 := fun h1 => hpnot.2 (Prod.ext h1 (by omega))
            have hc : PowerSeries.coeff p.1 (1 + PowerSeries.X : PowerSeries ℝ) = 0 := by
              simp [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, hp1_ne0, hp1_ne1]
            rw [hc, zero_mul]
        rw [hsum]
        simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, negBinomSeries,
          PowerSeries.coeff_mk]
        norm_num
        have hpas : Nat.choose (D + 1 + (m + 1)) (D + 1) =
            Nat.choose (D + (m + 1)) D + Nat.choose (D + 1 + m) (D + 1) := by
          have h1 : D + 1 + (m + 1) = (D + m + 1) + 1 := by omega
          have h2 : D + (m + 1) = D + m + 1 := by omega
          have h3 : D + 1 + m = D + m + 1 := by omega
          rw [h1, h2, h3, Nat.choose_succ_succ]
        have hpasR : (Nat.choose (D + 1 + (m + 1)) (D + 1) : ℝ) =
            (Nat.choose (D + (m + 1)) D : ℝ) + (Nat.choose (D + 1 + m) (D + 1) : ℝ) := by
          exact_mod_cast hpas
        rw [hpasR, pow_succ]
        ring
    calc (1 + PowerSeries.X : PowerSeries ℝ) ^ (D + 1 + 1) * negBinomSeries (D + 1)
        = (1 + PowerSeries.X) ^ (D + 1) * ((1 + PowerSeries.X) * negBinomSeries (D + 1)) := by ring
      _ = (1 + PowerSeries.X) ^ (D + 1) * negBinomSeries D := by rw [hstep]
      _ = 1 := ih

lemma inv_one_add_X_pow_eq (D : ℕ) :
    ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (D + 1) = negBinomSeries D := by
  have h1 : PowerSeries.constantCoeff ((1 + PowerSeries.X : PowerSeries ℝ) ^ (D + 1)) ≠ 0 := by
    simp [map_pow, map_add, PowerSeries.constantCoeff_X]
  have hmul := one_add_X_pow_mul_negBinomSeries D
  calc ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (D + 1)
      = ((1 + PowerSeries.X)⁻¹ ^ (D + 1)) * ((1 + PowerSeries.X) ^ (D + 1) * negBinomSeries D) := by
        rw [hmul, mul_one]
    _ = (((1 + PowerSeries.X : PowerSeries ℝ)⁻¹ * (1 + PowerSeries.X)) ^ (D + 1)) *
          negBinomSeries D := by rw [← mul_assoc, ← mul_pow]
    _ = negBinomSeries D := by
        have h1x : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
          simp [map_add, PowerSeries.constantCoeff_X]
        rw [PowerSeries.inv_mul_cancel _ h1x, one_pow, one_mul]

lemma one_add_mul_geom_sum_neg {R : Type*} [CommRing R] (W : R) (n : ℕ) :
    (1 + W) * ∑ j ∈ Finset.range (n + 1), (-W) ^ j = 1 - (-W) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma coeff_summand (n k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff n
      ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹ *
        ((k : PowerSeries ℝ) * PowerSeries.X ^ k *
          (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)⁻¹)) =
    ∑ j ∈ Finset.range (n + 1),
      if k * (j + 1) ≤ n then
        (-1 : ℝ) ^ j * (k : ℝ) * (-1 : ℝ) ^ (n - k * (j + 1)) *
          (Nat.choose n (k * (j + 1)) : ℝ)
      else 0 := by
  have hk0 : k ≠ 0 := by omega
  have h1x_cc : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℝ) ≠ 0 := by
    simp [map_add, PowerSeries.constantCoeff_X]
  have hdenom_cc :
      PowerSeries.constantCoeff (PowerSeries.X ^ k + (1 + PowerSeries.X : PowerSeries ℝ) ^ k) ≠ 0 := by
    rw [map_add, map_pow, map_pow, map_add, map_one, PowerSeries.constantCoeff_X,
      zero_pow hk0]
    norm_num
  set u : PowerSeries ℝ := (1 + PowerSeries.X) * (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)
  have hu_cc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero h1x_cc hdenom_cc
  set W : PowerSeries ℝ := PowerSeries.X ^ k * ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ k
  have hfac : PowerSeries.X ^ k + (1 + PowerSeries.X : PowerSeries ℝ) ^ k =
      (1 + PowerSeries.X) ^ k * (1 + W) := by
    have hinv : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X)⁻¹ = 1 := by
      rw [mul_comm, PowerSeries.inv_mul_cancel _ h1x_cc]
    calc PowerSeries.X ^ k + (1 + PowerSeries.X : PowerSeries ℝ) ^ k
        = (1 + PowerSeries.X) ^ k +
            PowerSeries.X ^ k * ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ k := by
          rw [hinv, one_pow, mul_one, add_comm]
      _ = (1 + PowerSeries.X) ^ k * (1 + W) := by
          rw [mul_pow]; dsimp only [W]; ring
  set f : PowerSeries ℝ :=
    (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ *
      ((k : PowerSeries ℝ) * PowerSeries.X ^ k *
        (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)⁻¹)
  set Q : PowerSeries ℝ :=
    (k : PowerSeries ℝ) * PowerSeries.X ^ k * (1 + PowerSeries.X)⁻¹ *
      ((1 + PowerSeries.X)⁻¹) ^ k * ∑ j ∈ Finset.range (n + 1), (-W) ^ j
  have huf : u * f = (k : PowerSeries ℝ) * PowerSeries.X ^ k := by
    have hinv1 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X)⁻¹ = 1 := by
      rw [mul_comm, PowerSeries.inv_mul_cancel _ h1x_cc]
    have hinv2 : (PowerSeries.X ^ k + (1 + PowerSeries.X : PowerSeries ℝ) ^ k) *
        (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)⁻¹ = 1 := by
      rw [mul_comm, PowerSeries.inv_mul_cancel _ hdenom_cc]
    calc u * f
        = ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) *
            ((PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k) *
              (PowerSeries.X ^ k + (1 + PowerSeries.X) ^ k)⁻¹) *
            ((k : PowerSeries ℝ) * PowerSeries.X ^ k) := by
          dsimp only [u, f]; ring
      _ = (k : PowerSeries ℝ) * PowerSeries.X ^ k := by rw [hinv1, hinv2, one_mul, one_mul]
  have huQ : u * Q = (k : PowerSeries ℝ) * PowerSeries.X ^ k * (1 - (-W) ^ (n + 1)) := by
    have hinv1 : (1 + PowerSeries.X : PowerSeries ℝ) * (1 + PowerSeries.X)⁻¹ = 1 := by
      rw [mul_comm, PowerSeries.inv_mul_cancel _ h1x_cc]
    calc u * Q
        = ((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) *
            (((1 + PowerSeries.X) * (1 + PowerSeries.X)⁻¹) ^ k) *
            ((k : PowerSeries ℝ) * PowerSeries.X ^ k) *
            ((1 + W) * ∑ j ∈ Finset.range (n + 1), (-W) ^ j) := by
          dsimp only [u, Q]; rw [hfac, mul_pow]; ring
      _ = (k : PowerSeries ℝ) * PowerSeries.X ^ k * (1 - (-W) ^ (n + 1)) := by
          rw [hinv1, one_pow, one_mul, one_mul, one_add_mul_geom_sum_neg]
  have heq_le : ∀ m ≤ n, PowerSeries.coeff m (u * f) = PowerSeries.coeff m (u * Q) := by
    intro m hm
    rw [huf, huQ, mul_sub, mul_one, map_sub]
    have htail : PowerSeries.coeff m
        ((k : PowerSeries ℝ) * PowerSeries.X ^ k * (-W) ^ (n + 1)) = 0 := by
      have hpow : (-W) ^ (n + 1) =
          (-1 : PowerSeries ℝ) ^ (n + 1) * PowerSeries.X ^ (k * (n + 1)) *
            (((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (k * (n + 1))) := by
        rw [neg_eq_neg_one_mul, mul_pow]
        dsimp only [W]
        rw [mul_pow, ← pow_mul, ← pow_mul]
        ring
      have hexpr : (k : PowerSeries ℝ) * PowerSeries.X ^ k * (-W) ^ (n + 1) =
          PowerSeries.X ^ (k * (n + 2)) *
            ((k : PowerSeries ℝ) * (-1 : PowerSeries ℝ) ^ (n + 1) *
              (((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (k * (n + 1)))) := by
        rw [hpow]
        have hkpow : k + k * (n + 1) = k * (n + 2) := by ring
        rw [← hkpow, pow_add]
        ring
      rw [hexpr, PowerSeries.coeff_X_pow_mul']
      have hlt : m < k * (n + 2) := by nlinarith
      rw [if_neg (not_le_of_gt hlt)]
    rw [htail, sub_zero]
  have hcf := coeff_eq_of_mul_coeff_eq_le hu_cc n heq_le n le_rfl
  rw [hcf]
  have hQeq : Q = ∑ j ∈ Finset.range (n + 1),
      ((-1 : PowerSeries ℝ) ^ j * (k : PowerSeries ℝ)) *
        (PowerSeries.X ^ (k * (j + 1)) *
          ((1 + PowerSeries.X : PowerSeries ℝ)⁻¹) ^ (k * (j + 1) + 1)) := by
    dsimp only [Q]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    dsimp only [W]
    rw [mul_pow, ← pow_mul, ← pow_mul]
    have h1 : k + k * j = k * (j + 1) := by ring
    have h2 : 1 + k + k * j = k * (j + 1) + 1 := by ring
    calc (k : PowerSeries ℝ) * PowerSeries.X ^ k * (1 + PowerSeries.X)⁻¹ *
          ((1 + PowerSeries.X)⁻¹) ^ k *
          ((-1 : PowerSeries ℝ) ^ j * (PowerSeries.X ^ (k * j) *
            ((1 + PowerSeries.X)⁻¹) ^ (k * j)))
        = ((-1 : PowerSeries ℝ) ^ j * (k : PowerSeries ℝ)) *
            ((PowerSeries.X ^ k * PowerSeries.X ^ (k * j)) *
              ((1 + PowerSeries.X)⁻¹ * ((1 + PowerSeries.X)⁻¹) ^ k *
                ((1 + PowerSeries.X)⁻¹) ^ (k * j))) := by ring
      _ = ((-1 : PowerSeries ℝ) ^ j * (k : PowerSeries ℝ)) *
            (PowerSeries.X ^ (k * (j + 1)) *
              ((1 + PowerSeries.X)⁻¹) ^ (k * (j + 1) + 1)) := by
          have hp1 : (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ =
              (1 + PowerSeries.X : PowerSeries ℝ)⁻¹ ^ 1 := (pow_one _).symm
          nth_rewrite 1 [hp1]
          rw [← pow_add, ← pow_add, ← pow_add, h1, h2]
  rw [hQeq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsc : ((-1 : PowerSeries ℝ) ^ j * (k : PowerSeries ℝ)) =
      PowerSeries.C ((-1 : ℝ) ^ j * (k : ℝ)) := by simp
  rw [hsc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · rw [inv_one_add_X_pow_eq, negBinomSeries, PowerSeries.coeff_mk]
    have hadd : k * (j + 1) + (n - k * (j + 1)) = n := Nat.add_sub_cancel' hle
    rw [hadd]
    ring
  · rw [mul_zero]

noncomputable def S (n m : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (n / m),
    ((-1 : ℝ) ^ (r * m)) * (Nat.choose (n - 1) (r * m - 1) : ℝ)

lemma a_eq_sum_S (n : ℕ) (hn : 1 ≤ n) :
    (-1 : ℝ) ^ n * a n / ((n : ℝ) * (2 : ℝ) ^ n) =
      ∑ m ∈ Finset.Icc 1 n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2n0 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have ha_sum : a n =
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1),
        if k * (j + 1) ≤ n then
          (-1 : ℝ) ^ j * (k : ℝ) * (-1 : ℝ) ^ (n - k * (j + 1)) *
            (Nat.choose n (k * (j + 1)) : ℝ)
        else 0 := by
    rw [a, gfTrunc, mul_comm, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    rw [mul_comm, coeff_summand n k hk.1]
  have ha_sign : (-1 : ℝ) ^ n * a n =
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n + 1),
        if k * m ≤ n then
          (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (k * m) * (k : ℝ) *
            (Nat.choose n (k * m) : ℝ)
        else 0 := by
    rw [ha_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    have hbij : (∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ n *
          (if k * (j + 1) ≤ n then
            (-1 : ℝ) ^ j * (k : ℝ) * (-1 : ℝ) ^ (n - k * (j + 1)) *
              (Nat.choose n (k * (j + 1)) : ℝ)
          else 0)) =
        ∑ m ∈ Finset.Icc 1 (n + 1),
          if k * m ≤ n then
            (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (k * m) * (k : ℝ) *
              (Nat.choose n (k * m) : ℝ)
          else 0 := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        omega
      · intro j1 _ j2 _ h; omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _
        split_ifs with hle
        · have hneg : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k * (j + 1)) = (-1 : ℝ) ^ (k * (j + 1)) := by
            have h1 : (-1 : ℝ) ^ (n - k * (j + 1)) * (-1 : ℝ) ^ (k * (j + 1)) = (-1 : ℝ) ^ n := by
              rw [← pow_add, Nat.sub_add_cancel hle]
            calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k * (j + 1))
                = ((-1 : ℝ) ^ (n - k * (j + 1)) * (-1 : ℝ) ^ (k * (j + 1))) *
                    (-1 : ℝ) ^ (n - k * (j + 1)) := by rw [h1]
              _ = ((-1 : ℝ) ^ (n - k * (j + 1)) * (-1 : ℝ) ^ (n - k * (j + 1))) *
                    (-1 : ℝ) ^ (k * (j + 1)) := by ring
              _ = (((-1 : ℝ) ^ 2) ^ (n - k * (j + 1))) * (-1 : ℝ) ^ (k * (j + 1)) := by
                    rw [← pow_add, ← two_mul, pow_mul]
              _ = (-1 : ℝ) ^ (k * (j + 1)) := by norm_num
          simp only [Nat.add_sub_cancel]
          calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ j * (k : ℝ) * (-1 : ℝ) ^ (n - k * (j + 1)) *
                (Nat.choose n (k * (j + 1)) : ℝ))
              = (-1 : ℝ) ^ j * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - k * (j + 1))) * (k : ℝ) *
                  (Nat.choose n (k * (j + 1)) : ℝ) := by ring
            _ = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k * (j + 1)) * (k : ℝ) *
                  (Nat.choose n (k * (j + 1)) : ℝ) := by rw [hneg]
        · rw [mul_zero]
    exact hbij
  rw [ha_sign, Finset.sum_comm]
  have htop : (∑ m ∈ Finset.Icc 1 (n + 1), ∑ k ∈ Finset.Icc 1 n,
        if k * m ≤ n then
          (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (k * m) * (k : ℝ) * (Nat.choose n (k * m) : ℝ)
        else 0) =
      ∑ m ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        if k * m ≤ n then
          (-1 : ℝ) ^ (m - 1) * (-1 : ℝ) ^ (k * m) * (k : ℝ) * (Nat.choose n (k * m) : ℝ)
        else 0 := by
    have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc])]
    have hzero : (∑ k ∈ Finset.Icc 1 n,
        if k * (n + 1) ≤ n then
          (-1 : ℝ) ^ (n + 1 - 1) * (-1 : ℝ) ^ (k * (n + 1)) * (k : ℝ) *
            (Nat.choose n (k * (n + 1)) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      have hgt : n < k * (n + 1) := by nlinarith
      rw [if_neg (not_le_of_gt hgt)]
    rw [hzero, zero_add]
  rw [htop, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_Icc] at hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 n).filter (fun k => k * m ≤ n) = Finset.Icc 1 (n / m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨hk, hkm⟩
      exact ⟨hk.1, (Nat.le_div_iff_mul_le hm.1).mpr hkm⟩
    · intro ⟨hk1, hkd⟩
      have hkm : k * m ≤ n := (Nat.le_div_iff_mul_le hm.1).mp hkd
      have hk_le : k ≤ n := by nlinarith
      exact ⟨⟨hk1, hk_le⟩, hkm⟩
  rw [hfilt, Finset.sum_div, S, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hr
  have hrm_pos : 1 ≤ r * m := by nlinarith
  have hch_nat : n * Nat.choose (n - 1) (r * m - 1) = Nat.choose n (r * m) * (r * m) := by
    have := Nat.add_one_mul_choose_eq (n - 1) (r * m - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hrm_pos] at this
  have hch_real : (n : ℝ) * (Nat.choose (n - 1) (r * m - 1) : ℝ) =
      (Nat.choose n (r * m) : ℝ) * ((r : ℝ) * (m : ℝ)) := by
    exact_mod_cast hch_nat
  field_simp [hn0, hm0, h2n0]
  linear_combination -hch_real

end PowerSeriesPart

section RootsOfUnityPart

noncomputable def theta (m j : ℕ) : ℝ :=
  Real.pi * (2 * (j : ℝ) + ((m % 2 : ℕ) : ℝ)) / (m : ℝ)

noncomputable def omega (m j : ℕ) : ℂ :=
  Complex.exp ((theta m j : ℝ) * Complex.I)

lemma omega_pow_m (m j : ℕ) (hm : 0 < m) :
    omega m j ^ m = (-1 : ℂ) ^ m := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [omega, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * ((theta m j : ℝ) * Complex.I) =
      ((2 * j + m % 2 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    push_cast [theta]
    field_simp [hmC]
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  have hpar1 : (-1 : ℂ) ^ (2 * j + m % 2) = (-1 : ℂ) ^ (m % 2) := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hpar2 : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := by
    conv_lhs => rw [← Nat.div_add_mod m 2]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hpar1, hpar2]

lemma sum_omega_pow (n m : ℕ) (hm : 0 < m) :
    ∑ j ∈ Finset.range m, omega m j ^ (n + 1) =
      if m ∣ (n + 1) then (m : ℂ) * (-1 : ℂ) ^ (n + 1) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let eta0 : ℂ := Complex.exp ((Real.pi * ((m % 2 : ℕ) : ℝ) / (m : ℝ) : ℝ) * Complex.I)
  let zeta : ℂ := Complex.exp ((2 * Real.pi / (m : ℝ) : ℝ) * Complex.I)
  have homega : ∀ j : ℕ, omega m j = eta0 * zeta ^ j := by
    intro j
    dsimp only [omega, eta0, zeta, theta]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hm0]
    ring
  split_ifs with hdvd
  · rcases hdvd with ⟨r, hr⟩
    have hterm : ∀ j ∈ Finset.range m, omega m j ^ (n + 1) = (-1 : ℂ) ^ (n + 1) := by
      intro j _
      rw [hr, pow_mul, omega_pow_m m j hm, ← pow_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hsum_eq : ∑ j ∈ Finset.range m, omega m j ^ (n + 1) =
        eta0 ^ (n + 1) * ∑ j ∈ Finset.range m, (zeta ^ (n + 1)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [homega j, mul_pow, ← pow_mul, ← pow_mul, mul_comm j (n + 1)]
    rw [hsum_eq]
    have hzeta_ne1 : zeta ^ (n + 1) ≠ 1 := by
      intro h1
      dsimp only [zeta] at h1
      rw [← Complex.exp_nat_mul] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hre : ((n + 1 : ℕ) : ℝ) * (2 * Real.pi / (m : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simpa [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] using him
      have hdiv : ((n + 1 : ℕ) : ℝ) = (k : ℝ) * (m : ℝ) := by
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hm0, hpi0] at hre ⊢
        linarith
      have hz : ((n + 1 : ℕ) : ℤ) = k * (m : ℤ) := by
        exact_mod_cast hdiv
      have hdvdZ : (m : ℤ) ∣ ((n + 1 : ℕ) : ℤ) := ⟨k, by rw [hz, mul_comm]⟩
      exact hdvd (Int.natCast_dvd_natCast.mp hdvdZ)
    have hzeta_m : (zeta ^ (n + 1)) ^ m = 1 := by
      have hzm : zeta ^ m = 1 := by
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
        dsimp only [zeta]
        rw [← Complex.exp_nat_mul]
        have harg : (m : ℂ) * ((2 * Real.pi / (m : ℝ) : ℝ) * Complex.I) = 2 * Real.pi * Complex.I := by
          push_cast; field_simp [hmC]
        rw [harg, Complex.exp_two_pi_mul_I]
      rw [← pow_mul, mul_comm (n + 1) m, pow_mul, hzm, one_pow]
    have hgeom := geom_sum_mul (zeta ^ (n + 1)) m
    rw [hzeta_m, sub_self] at hgeom
    have hsum0 : ∑ j ∈ Finset.range m, (zeta ^ (n + 1)) ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hzeta_ne1)
    rw [hsum0, mul_zero]

lemma S_eq_roots_sum (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((S n m : ℝ) : ℂ) =
      (∑ j ∈ Finset.range m, omega m j * (1 + omega m j) ^ (n - 1)) / (m : ℂ) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∑ j ∈ Finset.range m, omega m j * (1 + omega m j) ^ (n - 1) =
      ∑ s ∈ Finset.range n, (Nat.choose (n - 1) s : ℂ) *
        ∑ j ∈ Finset.range m, omega m j ^ (s + 1) := by
    have hexp : ∀ j ∈ Finset.range m, omega m j * (1 + omega m j) ^ (n - 1) =
        ∑ s ∈ Finset.range n, (Nat.choose (n - 1) s : ℂ) * omega m j ^ (s + 1) := by
      intro j _
      rw [add_comm 1 (omega m j), add_pow, Nat.sub_add_cancel hn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [one_pow, mul_one, pow_succ]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
  rw [h1]
  have h2 : ∑ s ∈ Finset.range n, (Nat.choose (n - 1) s : ℂ) *
        ∑ j ∈ Finset.range m, omega m j ^ (s + 1) =
      (m : ℂ) * ∑ s ∈ (Finset.range n).filter (fun s => m ∣ (s + 1)),
        (-1 : ℂ) ^ (s + 1) * (Nat.choose (n - 1) s : ℂ) := by
    have hterm : ∀ s ∈ Finset.range n,
        (Nat.choose (n - 1) s : ℂ) * ∑ j ∈ Finset.range m, omega m j ^ (s + 1) =
          if m ∣ (s + 1) then
            (m : ℂ) * ((-1 : ℂ) ^ (s + 1) * (Nat.choose (n - 1) s : ℂ))
          else 0 := by
      intro s _
      rw [sum_omega_pow s m hm]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]
  rw [h2, mul_div_cancel_left₀ _ hm0, S]
  push_cast
  have hbij :
      (∑ r ∈ Finset.Icc 1 (n / m),
        (-1 : ℂ) ^ (r * m) * ((Nat.choose (n - 1) (r * m - 1) : ℕ) : ℂ)) =
      ∑ s ∈ (Finset.range n).filter (fun s => m ∣ (s + 1)),
        (-1 : ℂ) ^ (s + 1) * ((Nat.choose (n - 1) s : ℕ) : ℂ) := by
    refine Finset.sum_bij (fun r _ => r * m - 1) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_range]
      have hrm_le : r * m ≤ n := (Nat.le_div_iff_mul_le hm).mp hr.2
      have hrm_pos : 1 ≤ r * m := by nlinarith
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel hrm_pos]
      exact ⟨r, (mul_comm m r).symm⟩
    · intro r1 hr1 r2 hr2 h
      rw [Finset.mem_Icc] at hr1 hr2
      have h1p : 1 ≤ r1 * m := by nlinarith
      have h2p : 1 ≤ r2 * m := by nlinarith
      have hmul : r1 * m = r2 * m := by omega
      exact mul_right_cancel₀ (by omega : m ≠ 0) hmul
    · intro s hs
      rw [Finset.mem_filter, Finset.mem_range] at hs
      rcases hs.2 with ⟨r, hr⟩
      have hr1 : 1 ≤ r := by
        by_contra h0
        have : r = 0 := by omega
        subst this; simp at hr
      have hrm_le : r * m ≤ n := by rw [mul_comm] at hr; omega
      refine ⟨r, Finset.mem_Icc.mpr ⟨hr1, (Nat.le_div_iff_mul_le hm).mpr hrm_le⟩, ?_⟩
      rw [mul_comm] at hr
      omega
    · intro r hr
      rw [Finset.mem_Icc] at hr
      have hrm_pos : 1 ≤ r * m := by nlinarith
      rw [Nat.sub_add_cancel hrm_pos]
  exact hbij

lemma norm_one_add_omega_lt_two {m j : ℕ} (hm : 1 ≤ m) (hj : j < m)
    (hnot0 : ¬ (Even m ∧ j = 0)) :
    ‖1 + omega m j‖ < 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have htheta_pos : 0 < theta m j := by
    dsimp only [theta]
    apply div_pos _ hm_pos
    apply mul_pos Real.pi_pos
    by_cases hev : Even m
    · have hj1 : 1 ≤ j := by
        by_contra h0
        have : j = 0 := by omega
        exact hnot0 ⟨hev, this⟩
      have hmod : m % 2 = 0 := Nat.even_iff.mp hev
      rw [hmod]
      positivity
    · have hmod : m % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
      rw [hmod]
      positivity
  have htheta_lt : theta m j < 2 * Real.pi := by
    dsimp only [theta]
    rw [div_lt_iff₀ hm_pos]
    have hmod_le : m % 2 ≤ 1 := by omega
    have hj_le : 2 * j + m % 2 < 2 * m := by omega
    have hj_real : 2 * (j : ℝ) + ((m % 2 : ℕ) : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hj_le
    nlinarith [Real.pi_pos]
  have hcos_lt : Real.cos (theta m j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    intro hcos
    have h0 : theta m j = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) htheta_lt).mp hcos
    linarith
  have hsq : ‖1 + omega m j‖ ^ 2 = 2 + 2 * Real.cos (theta m j) := by
    dsimp only [omega]
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.cos_ofReal_re,
      Complex.sin_ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.one_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.mul_im]
    have hsc := Real.sin_sq_add_cos_sq (theta m j)
    nlinarith
  have hsq_lt : ‖1 + omega m j‖ ^ 2 < 2 ^ 2 := by linarith
  nlinarith [norm_nonneg (1 + omega m j)]

lemma tendsto_S_div_pow (m : ℕ) (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ => S n m / (2 : ℝ) ^ n) Filter.atTop
      (nhds (if Even m then 1 / (2 * (m : ℝ)) else 0)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let L : ℝ := if Even m then 1 / (2 * (m : ℝ)) else 0
  have hbound : ∀ n ≥ 1, |S n m / (2 : ℝ) ^ n - L| ≤
      (1 / (2 * (m : ℝ))) *
        ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          (‖1 + omega m j‖ / 2) ^ (n - 1) := by
    intro n hn
    have hS : ((S n m / (2 : ℝ) ^ n - L : ℝ) : ℂ) =
        (∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          omega m j * (1 + omega m j) ^ (n - 1)) / ((m : ℂ) * (2 : ℂ) ^ n) := by
      push_cast
      rw [S_eq_roots_sum n m hn hm]
      by_cases hev : Even m
      · have hL : (L : ℂ) = (2 : ℂ) ^ (n - 1) / ((m : ℂ) * (2 : ℂ) ^ n) := by
          dsimp only [L]
          rw [if_pos hev]
          push_cast
          have h2n : (2 : ℂ) ^ n = 2 * (2 : ℂ) ^ (n - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hn]
            rw [pow_add, pow_one, mul_comm]
          rw [h2n]
          have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have h2p : (2 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
          field_simp [hmC, h2p]
        have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm
        have hsplit : ∑ j ∈ Finset.range m, omega m j * (1 + omega m j) ^ (n - 1) =
            omega m 0 * (1 + omega m 0) ^ (n - 1) +
            ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
              omega m j * (1 + omega m j) ^ (n - 1) := by
          have hfilt : (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)) =
              (Finset.range m).erase 0 := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_erase, hev, true_and, and_comm]
          rw [hfilt]
          exact (Finset.add_sum_erase (Finset.range m)
            (fun j => omega m j * (1 + omega m j) ^ (n - 1)) h0_mem).symm
        have h0_val : omega m 0 * (1 + omega m 0) ^ (n - 1) = (2 : ℂ) ^ (n - 1) := by
          have hw0 : omega m 0 = 1 := by
            dsimp only [omega, theta]
            rw [Nat.even_iff.mp hev]
            simp
          rw [hw0, one_mul]
          norm_num
        rw [hsplit, h0_val, hL]
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2nC : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        field_simp [hmC, h2nC]
        ring
      · have hL : L = 0 := if_neg hev
        have hfilt : (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)) = Finset.range m := by
          ext j
          simp [hev]
        rw [hL, hfilt]
        push_cast
        rw [sub_zero, div_div]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hS, norm_div]
    have hden : ‖(m : ℂ) * (2 : ℂ) ^ n‖ = (m : ℝ) * (2 : ℝ) ^ n := by
      rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
    rw [hden]
    have htri : ‖∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          omega m j * (1 + omega m j) ^ (n - 1)‖ ≤
        ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          ‖1 + omega m j‖ ^ (n - 1) := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hw : ‖omega m j‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hw, one_mul, norm_pow]
    have hdiv : (∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          ‖1 + omega m j‖ ^ (n - 1)) / ((m : ℝ) * (2 : ℝ) ^ n) =
        (1 / (2 * (m : ℝ))) *
          ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
            (‖1 + omega m j‖ / 2) ^ (n - 1) := by
      have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn]
        rw [pow_add, pow_one, mul_comm]
      rw [h2n, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow]
      have h2p : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      field_simp [hm0, h2p]
    rw [← hdiv]
    exact div_le_div_of_nonneg_right htri (by positivity)
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ => (1 / (2 * (m : ℝ))) *
        ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          (‖1 + omega m j‖ / 2) ^ (n - 1))
      Filter.atTop (nhds 0) := by
    have hsum0 : Filter.Tendsto
        (fun n : ℕ => ∑ j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)),
          (‖1 + omega m j‖ / 2) ^ (n - 1))
        Filter.atTop (nhds 0) := by
      have hconst : (0 : ℝ) = ∑ _j ∈ (Finset.range m).filter (fun j => ¬ (Even m ∧ j = 0)), (0 : ℝ) := by
        simp
      rw [hconst]
      refine tendsto_finsetSum _ fun j hj => ?_
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hlt : ‖1 + omega m j‖ / 2 < 1 := by
        have := norm_one_add_omega_lt_two hm hj.1 hj.2
        linarith
      have hnn : 0 ≤ ‖1 + omega m j‖ / 2 := by positivity
      have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
      exact hpow.comp (Filter.tendsto_sub_atTop_nat 1)
    simpa using (tendsto_const_nhds (x := 1 / (2 * (m : ℝ)))).mul hsum0
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases (Metric.tendsto_atTop.mp htend_rhs) ε hε with ⟨N, hN⟩
  refine ⟨max N 1, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound n (le_trans (le_max_right N 1) hn)
  have h2 := hN n (le_trans (le_max_left N 1) hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith

end RootsOfUnityPart

section TailBoundPart

lemma choose_le_choose_of_le_half {N a b : ℕ} (hab : a ≤ b) (hb : b ≤ N / 2) :
    Nat.choose N a ≤ Nat.choose N b := by
  induction hab with
  | refl => exact le_rfl
  | @step c hbc ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma choose_ge_choose_of_half_lt {N a b : ℕ} (ha : N / 2 < a) (hab : a ≤ b) :
    Nat.choose N b ≤ Nat.choose N a := by
  induction hab with
  | refl => exact le_rfl
  | @step c hac ih =>
    have hc : N / 2 < c := ha.trans_le hac
    have hstep : Nat.choose N (c + 1) ≤ Nat.choose N c := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos c)
      rw [Nat.choose_succ_right_eq]
      refine Nat.mul_le_mul_left _ ?_
      omega
    exact hstep.trans ih

lemma sum_choose_mod_le (N m : ℕ) (hm : 1 ≤ m) :
    m * ∑ r ∈ Finset.Icc 1 ((N + 1) / m), Nat.choose N (r * m - 1) ≤
      2 ^ N + 2 * m * Nat.choose N (N / 2) := by
  let s := Finset.Icc 1 ((N + 1) / m)
  let sL := s.filter (fun r => r * m - 1 + m ≤ N / 2)
  let sR := s.filter (fun r => N / 2 < (r - 1) * m)
  let sM := s.filter (fun r => ¬ (r * m - 1 + m ≤ N / 2) ∧ ¬ (N / 2 < (r - 1) * m))
  have sum_union_le_nat : ∀ A B : Finset ℕ,
      ∑ x ∈ A ∪ B, Nat.choose N (x * m - 1) ≤
        (∑ x ∈ A, Nat.choose N (x * m - 1)) + ∑ x ∈ B, Nat.choose N (x * m - 1) := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => Nat.choose N (x * m - 1))
    omega
  have hs_split : ∑ r ∈ s, Nat.choose N (r * m - 1) ≤
      (∑ r ∈ sL, Nat.choose N (r * m - 1)) +
      (∑ r ∈ sR, Nat.choose N (r * m - 1)) +
      (∑ r ∈ sM, Nat.choose N (r * m - 1)) := by
    have hsub : s ⊆ sL ∪ (sR ∪ sM) := by
      intro r hr
      simp only [Finset.mem_union, sL, sR, sM, Finset.mem_filter]
      by_cases h1 : r * m - 1 + m ≤ N / 2
      · exact Or.inl ⟨hr, h1⟩
      · by_cases h2 : N / 2 < (r - 1) * m
        · exact Or.inr (Or.inl ⟨hr, h2⟩)
        · exact Or.inr (Or.inr ⟨hr, h1, h2⟩)
    calc ∑ r ∈ s, Nat.choose N (r * m - 1)
        ≤ ∑ r ∈ sL ∪ (sR ∪ sM), Nat.choose N (r * m - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
      _ ≤ (∑ r ∈ sL, Nat.choose N (r * m - 1)) +
            ∑ r ∈ sR ∪ sM, Nat.choose N (r * m - 1) := sum_union_le_nat sL (sR ∪ sM)
      _ ≤ (∑ r ∈ sL, Nat.choose N (r * m - 1)) +
            ((∑ r ∈ sR, Nat.choose N (r * m - 1)) + ∑ r ∈ sM, Nat.choose N (r * m - 1)) :=
          Nat.add_le_add_left (sum_union_le_nat sR sM) _
      _ = _ := by ring
  let BL (r : ℕ) : Finset ℕ := Finset.Ico (r * m - 1) (r * m - 1 + m)
  let BR (r : ℕ) : Finset ℕ := Finset.Ico ((r - 1) * m) (r * m)
  have hBL_sum : ∀ r ∈ sL,
      m * Nat.choose N (r * m - 1) ≤ ∑ j ∈ BL r, Nat.choose N j := by
    intro r hr
    rw [Finset.mem_filter] at hr
    have hle : ∀ j ∈ BL r, Nat.choose N (r * m - 1) ≤ Nat.choose N j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact choose_le_choose_of_le_half hj.1 (by omega)
    calc m * Nat.choose N (r * m - 1)
        = (BL r).card * Nat.choose N (r * m - 1) := by
          simp [BL]
      _ = ∑ _j ∈ BL r, Nat.choose N (r * m - 1) := (Finset.sum_const _).symm
      _ ≤ ∑ j ∈ BL r, Nat.choose N j := Finset.sum_le_sum hle
  have hBR_sum : ∀ r ∈ sR,
      m * Nat.choose N (r * m - 1) ≤ ∑ j ∈ BR r, Nat.choose N j := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    have hrm_eq : (r - 1) * m + m = r * m := by
      have : r = (r - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.add_mul, one_mul]
    have hle : ∀ j ∈ BR r, Nat.choose N (r * m - 1) ≤ Nat.choose N j := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      exact choose_ge_choose_of_half_lt (lt_of_lt_of_le hr.2 hj.1) (by omega)
    have hcard : (BR r).card = m := by
      simp only [BR, Nat.card_Ico]
      omega
    calc m * Nat.choose N (r * m - 1)
        = (BR r).card * Nat.choose N (r * m - 1) := by rw [hcard]
      _ = ∑ _j ∈ BR r, Nat.choose N (r * m - 1) := (Finset.sum_const _).symm
      _ ≤ ∑ j ∈ BR r, Nat.choose N j := Finset.sum_le_sum hle
  have hBL_disj : (sL : Set ℕ).PairwiseDisjoint BL := by
    intro r1 hr1 r2 hr2 hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1 hj2
    have hr1p : 1 ≤ r1 * m := by nlinarith
    have hr2p : 1 ≤ r2 * m := by nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r1 * m - 1 + m ≤ r2 * m - 1 := by
        have hstep : (r1 + 1) * m ≤ r2 * m := Nat.mul_le_mul_right m hlt
        rw [Nat.add_mul, one_mul] at hstep
        omega
      omega
    · have : r2 * m - 1 + m ≤ r1 * m - 1 := by
        have hstep : (r2 + 1) * m ≤ r1 * m := Nat.mul_le_mul_right m hgt
        rw [Nat.add_mul, one_mul] at hstep
        omega
      omega
  have hBR_disj : (sR : Set ℕ).PairwiseDisjoint BR := by
    intro r1 hr1 r2 hr2 hne
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hr1 hr2
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rw [Finset.mem_Ico] at hj1 hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : r1 * m ≤ (r2 - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
    · have : r2 * m ≤ (r1 - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega
  have hLR_disj : Disjoint (sL.biUnion BL) (sR.biUnion BR) := by
    rw [Finset.disjoint_left]
    intro j hjL hjR
    rw [Finset.mem_biUnion] at hjL hjR
    rcases hjL with ⟨r1, hr1, hjb1⟩
    rcases hjR with ⟨r2, hr2, hjb2⟩
    rw [Finset.mem_filter] at hr1 hr2
    rw [Finset.mem_Ico] at hjb1 hjb2
    omega
  have hL_sub : sL.biUnion BL ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_biUnion] at hj
    rcases hj with ⟨r, hr, hjb⟩
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_Ico] at hjb
    rw [Finset.mem_range]
    omega
  have hR_sub : sR.biUnion BR ⊆ Finset.range (N + 1) := by
    intro j hj
    rw [Finset.mem_biUnion] at hj
    rcases hj with ⟨r, hr, hjb⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_Ico] at hjb
    rw [Finset.mem_range]
    have hrm_le : r * m ≤ N + 1 := (Nat.le_div_iff_mul_le hm).mp hr.1.2
    omega
  have hLR_bound : m * ∑ r ∈ sL, Nat.choose N (r * m - 1) +
      m * ∑ r ∈ sR, Nat.choose N (r * m - 1) ≤ 2 ^ N := by
    calc m * ∑ r ∈ sL, Nat.choose N (r * m - 1) + m * ∑ r ∈ sR, Nat.choose N (r * m - 1)
        = (∑ r ∈ sL, m * Nat.choose N (r * m - 1)) +
            ∑ r ∈ sR, m * Nat.choose N (r * m - 1) := by rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ (∑ r ∈ sL, ∑ j ∈ BL r, Nat.choose N j) +
            ∑ r ∈ sR, ∑ j ∈ BR r, Nat.choose N j :=
          Nat.add_le_add (Finset.sum_le_sum hBL_sum) (Finset.sum_le_sum hBR_sum)
      _ = (∑ j ∈ sL.biUnion BL, Nat.choose N j) +
            ∑ j ∈ sR.biUnion BR, Nat.choose N j := by
          rw [← Finset.sum_biUnion hBL_disj, ← Finset.sum_biUnion hBR_disj]
      _ = ∑ j ∈ sL.biUnion BL ∪ sR.biUnion BR, Nat.choose N j :=
          (Finset.sum_union hLR_disj).symm
      _ ≤ ∑ j ∈ Finset.range (N + 1), Nat.choose N j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hL_sub hR_sub)
            fun _ _ _ => Nat.zero_le _
      _ = 2 ^ N := Nat.sum_range_choose N
  have hsM_card : sM.card ≤ 2 := by
    let q := (N / 2) / m
    have hsub : sM ⊆ {q, q + 1} := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_Icc] at hr
      have hq1 : q * m ≤ N / 2 := Nat.div_mul_le_self (N / 2) m
      have hq2 : N / 2 < (q + 1) * m := by
        simpa [Nat.add_mul, one_mul] using Nat.lt_div_mul_add (a := N / 2) hm
      have hr_lo : q ≤ r := by
        by_contra hlt
        have h1 : r + 1 ≤ q := by omega
        have h2 : (r + 1) * m ≤ q * m := Nat.mul_le_mul_right m h1
        have h3 : r * m - 1 + m ≤ (r + 1) * m - 1 := by
          have : 1 ≤ r * m := by nlinarith
          rw [Nat.add_mul, one_mul]
          omega
        omega
      have hr_hi : r ≤ q + 1 := by
        by_contra hgt
        have h1 : q + 1 ≤ r - 1 := by omega
        have h2 : (q + 1) * m ≤ (r - 1) * m := Nat.mul_le_mul_right m h1
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  have hsM_bound : ∑ r ∈ sM, Nat.choose N (r * m - 1) ≤ 2 * Nat.choose N (N / 2) := by
    calc ∑ r ∈ sM, Nat.choose N (r * m - 1)
        ≤ ∑ _r ∈ sM, Nat.choose N (N / 2) :=
          Finset.sum_le_sum fun r _ => Nat.choose_le_middle (r * m - 1) N
      _ = sM.card * Nat.choose N (N / 2) := Finset.sum_const _
      _ ≤ 2 * Nat.choose N (N / 2) := Nat.mul_le_mul_right _ hsM_card
  calc m * ∑ r ∈ s, Nat.choose N (r * m - 1)
      ≤ m * ((∑ r ∈ sL, Nat.choose N (r * m - 1)) +
          (∑ r ∈ sR, Nat.choose N (r * m - 1)) +
          ∑ r ∈ sM, Nat.choose N (r * m - 1)) := Nat.mul_le_mul_left m hs_split
    _ = (m * ∑ r ∈ sL, Nat.choose N (r * m - 1) +
          m * ∑ r ∈ sR, Nat.choose N (r * m - 1)) +
          m * ∑ r ∈ sM, Nat.choose N (r * m - 1) := by ring
    _ ≤ 2 ^ N + m * (2 * Nat.choose N (N / 2)) :=
        Nat.add_le_add hLR_bound (Nat.mul_le_mul_left m hsM_bound)
    _ = 2 ^ N + 2 * m * Nat.choose N (N / 2) := by ring

lemma centralBinom_sq_mul_le (k : ℕ) :
    (Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ 16 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : (2 * k + 2) * Nat.choose (2 * k + 1) k =
          Nat.choose (2 * k + 2) (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (2 * k + 1) k
      have h2 : (2 * k + 1) * Nat.choose (2 * k) k =
          Nat.choose (2 * k + 1) (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 1)]
        congr 1
        omega
      rw [hsym] at h2
      nlinarith
    have h16 : (k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1) ^ 2 * (2 * (k + 1) + 1)) ≤
        (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have hmul : (k + 1) ^ 2 * (Nat.choose (2 * (k + 1)) (k + 1) ^ 2 * (2 * (k + 1) + 1)) =
          ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) ^ 2 * (2 * k + 3) := by
        have h2k : 2 * (k + 1) = 2 * k + 2 := by ring
        rw [h2k]
        ring
      rw [hmul, hrec]
      have hpow : 16 ^ (k + 1) = 16 * 16 ^ k := by rw [pow_succ']
      rw [hpow]
      nlinarith [ih]
    exact Nat.le_of_mul_le_mul_left h16 (by positivity)

lemma middle_choose_div_pow_le (N : ℕ) (hN : 1 ≤ N) :
    (Nat.choose N (N / 2) : ℝ) / (2 : ℝ) ^ N ≤ 2 / Real.sqrt (N : ℝ) := by
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  rcases Nat.even_or_odd N with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk2 : N = 2 * k := by omega
    have hk_pos : 1 ≤ k := by omega
    rw [hk2, Nat.mul_div_right k (by omega : 0 < 2)]
    have hsq : (Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ)) ≤ ((4 : ℝ) ^ k) ^ 2 := by
      have hnat : (Nat.choose (2 * k) k) ^ 2 * (2 * k + 1) ≤ 16 ^ k := centralBinom_sq_mul_le k
      have hreal : (Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ) + 1) ≤ (16 : ℝ) ^ k := by
        exact_mod_cast hnat
      have h16 : (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 := by
        have : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        rw [this, ← pow_mul, mul_comm 2 k, pow_mul]
      rw [h16] at hreal
      nlinarith [sq_nonneg (Nat.choose (2 * k) k : ℝ)]
    have h2pow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [pow_mul]; norm_num
    rw [h2pow]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq1 : ((Nat.choose (2 * k) k : ℝ) * Real.sqrt (2 * (k : ℝ))) ^ 2 ≤
        ((4 : ℝ) ^ k) ^ 2 := by
      calc ((Nat.choose (2 * k) k : ℝ) * Real.sqrt (2 * (k : ℝ))) ^ 2
          = (Nat.choose (2 * k) k : ℝ) ^ 2 * (Real.sqrt (2 * (k : ℝ))) ^ 2 := by ring
        _ = (Nat.choose (2 * k) k : ℝ) ^ 2 * (2 * (k : ℝ)) := by
            rw [Real.sq_sqrt (by positivity)]
        _ ≤ ((4 : ℝ) ^ k) ^ 2 := hsq
    have hle1 : (Nat.choose (2 * k) k : ℝ) * Real.sqrt (2 * (k : ℝ)) ≤ (4 : ℝ) ^ k := by
      nlinarith [sq_nonneg ((Nat.choose (2 * k) k : ℝ) * Real.sqrt (2 * (k : ℝ))),
        show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]
    push_cast
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]
  · have hhalf : N / 2 = k := by omega
    rw [hhalf]
    have hle_next : Nat.choose N k ≤ Nat.choose (2 * (k + 1)) (k + 1) := by
      have hN1 : N ≤ 2 * k + 1 := by omega
      calc Nat.choose N k ≤ Nat.choose (2 * k + 1) k := Nat.choose_le_choose k hN1
        _ ≤ Nat.choose (2 * k + 2) (k + 1) := by
            rw [Nat.choose_succ_succ (2 * k + 1) k]
            omega
    have hsq : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ)) ≤
        ((4 : ℝ) ^ (k + 1)) ^ 2 := by
      have hnat := centralBinom_sq_mul_le (k + 1)
      have hreal : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 *
          (2 * ((k + 1 : ℕ) : ℝ) + 1) ≤ (16 : ℝ) ^ (k + 1) := by
        exact_mod_cast hnat
      have h16 : (16 : ℝ) ^ (k + 1) = ((4 : ℝ) ^ (k + 1)) ^ 2 := by
        have : (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
        rw [this, ← pow_mul, mul_comm 2 (k + 1), pow_mul]
      rw [h16] at hreal
      nlinarith [sq_nonneg (Nat.choose (2 * (k + 1)) (k + 1) : ℝ)]
    have h4pow : (4 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ N := by
      have h21 : N = 2 * k + 1 := by omega
      rw [h21, pow_succ, pow_add, pow_mul]
      norm_num
      ring
    have hN_le : (N : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * (k + 1))
    have hsqN : ((Nat.choose N k : ℝ) * Real.sqrt (N : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ N) ^ 2 := by
      calc ((Nat.choose N k : ℝ) * Real.sqrt (N : ℝ)) ^ 2
          = (Nat.choose N k : ℝ) ^ 2 * (N : ℝ) := by
            rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (by omega : 0 ≤ N))]
        _ ≤ (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) ^ 2 * (2 * ((k + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _)
              (by exact_mod_cast hle_next) 2) hN_le (Nat.cast_nonneg _) (by positivity)
        _ ≤ ((4 : ℝ) ^ (k + 1)) ^ 2 := hsq
        _ = (2 * (2 : ℝ) ^ N) ^ 2 := by rw [h4pow]
    rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
    nlinarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ N by positivity,
      show (0 : ℝ) ≤ (Nat.choose N k : ℝ) * Real.sqrt (N : ℝ) by positivity]

lemma sum_inv_le_one_add_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have ih' := ih hn_pos
      have hsp : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc])]
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have hn1R : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hpos : 0 < (n : ℝ) / ((n + 1 : ℕ) : ℝ) := div_pos hnR hn1R
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div hnR.ne' hn1R.ne'] at hlog
        have hsub : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -(1 / ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hn1R.ne']
          ring
        linarith
      linarith

lemma sum_inv_sq_tail_le (M n : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc (M + 1) n, (1 / (2 * (m : ℝ) ^ 2)) ≤ 1 / (2 * (M : ℝ)) := by
  have hle : ∀ m ∈ Finset.Icc (M + 1) n,
      (1 / (2 * (m : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm2 : 2 ≤ m := by omega
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1R : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hdiff : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have : m = (m - 1) + 1 := by omega
      conv_rhs => rw [this]
      push_cast
      ring
    rw [hdiff]
    have hmul : (m : ℝ) * ((m : ℝ) - 1) ≤ (m : ℝ) ^ 2 := by nlinarith
    have h1 : 1 / (m : ℝ) ^ 2 ≤ 1 / ((m : ℝ) * ((m : ℝ) - 1)) :=
      one_div_le_one_div_of_le (by nlinarith) hmul
    have h2 : 1 / ((m : ℝ) * ((m : ℝ) - 1)) = 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) := by
      field_simp [hmR.ne', sub_ne_zero.mpr (by linarith : (m : ℝ) ≠ 1)]
      ring
    rw [h2] at h1
    have hmul2 : 1 / (2 * (m : ℝ) ^ 2) = (1 / 2 : ℝ) * (1 / (m : ℝ) ^ 2) := by ring
    rw [hmul2]
    linarith
  have hsum_tel : ∑ m ∈ Finset.Icc (M + 1) n,
      ((1 / 2 : ℝ) * (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))) ≤ 1 / (2 * (M : ℝ)) := by
    rw [← Finset.mul_sum]
    have htel_Ico : ∀ a b : ℕ, a ≤ b → ∀ g : ℕ → ℝ,
        ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b := by
      intro a b hab g
      induction hab with
      | refl => simp
      | @step b h ih =>
        rw [Finset.sum_Ico_succ_top h, ih]
        ring
    have htel : ∑ m ∈ Finset.Icc (M + 1) n, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) ≤
        1 / (M : ℝ) := by
      rcases le_or_gt n M with hnm | hmn
      · have hemp : Finset.Icc (M + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        positivity
      · have hbij : ∑ m ∈ Finset.Icc (M + 1) n, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ)) =
            ∑ i ∈ Finset.Ico M n, (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_Ico]; omega
          · intro m1 hm1 m2 hm2 h; rw [Finset.mem_Icc] at hm1 hm2; omega
          · intro i hi; rw [Finset.mem_Ico] at hi
            refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm
            have hm_add : (m - 1) + 1 = m := by omega
            rw [hm_add]
        rw [hbij, htel_Ico M n (le_of_lt hmn) (fun i => 1 / (i : ℝ))]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have : 0 ≤ 1 / (n : ℝ) := by positivity
        linarith
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (M + 1) n, (1 / ((m - 1 : ℕ) : ℝ) - 1 / (m : ℝ))
        ≤ (1 / 2 : ℝ) * (1 / (M : ℝ)) := by linarith
      _ = 1 / (2 * (M : ℝ)) := by ring
  exact (Finset.sum_le_sum hle).trans hsum_tel

lemma abs_S_div_pow_le (n m : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) :
    |S n m| / (2 : ℝ) ^ n ≤
      1 / (2 * (m : ℝ)) + 2 / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : |S n m| ≤ ∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ) := by
    dsimp only [S]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h2_nat := sum_choose_mod_le (n - 1) m hm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2_nat
  have h2_real : (m : ℝ) * ∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ) ≤
      (2 : ℝ) ^ (n - 1) + 2 * (m : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
    exact_mod_cast h2_nat
  have h3 : (∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ)) / (2 : ℝ) ^ n ≤
      1 / (2 * (m : ℝ)) + (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1) := by
    have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [pow_add, pow_one, mul_comm]
    have h2p : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hm_pos : 0 < (m : ℝ) := by positivity
    rw [h2n, div_le_iff₀ (by positivity)]
    have hsum_le : ∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ) ≤
        (2 : ℝ) ^ (n - 1) / (m : ℝ) + 2 * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hm_pos
      calc (∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ)) * (m : ℝ)
          = (m : ℝ) * ∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ) :=
            mul_comm _ _
        _ ≤ (2 : ℝ) ^ (n - 1) + 2 * (m : ℝ) * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := h2_real
        _ = ((2 : ℝ) ^ (n - 1) / (m : ℝ) +
              2 * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ)) * (m : ℝ) := by
            field_simp [hm0]
    calc ∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ)
        ≤ (2 : ℝ) ^ (n - 1) / (m : ℝ) + 2 * (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := hsum_le
      _ = (1 / (2 * (m : ℝ)) + (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / (2 : ℝ) ^ (n - 1)) *
            (2 * (2 : ℝ) ^ (n - 1)) := by
          field_simp [hm0, h2p]
  have h4 := middle_choose_div_pow_le (n - 1) (by omega)
  have hdiv : |S n m| / (2 : ℝ) ^ n ≤
      (∑ r ∈ Finset.Icc 1 (n / m), (Nat.choose (n - 1) (r * m - 1) : ℝ)) / (2 : ℝ) ^ n :=
    div_le_div_of_nonneg_right h1 (by positivity)
  linarith

end TailBoundPart

section FinalLimit

lemma tendsto_one_add_log_div_sqrt :
    Filter.Tendsto (fun n : ℕ => (1 + Real.log (n : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h0 := (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow]
  have hsqrt_inf : Filter.Tendsto (fun x : ℝ => Real.sqrt x) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp Filter.tendsto_id
  have hinv_sqrt : Filter.Tendsto (fun x : ℝ => 1 / Real.sqrt x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hsqrt_inf
  have hnat : Filter.Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) - 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop (-1) tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (Nat.sub_add_cancel hn).symm
    linarith
  have h1_ratio : Filter.Tendsto (fun n : ℕ => 1 / Real.sqrt ((n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := hinv_sqrt.comp hnat
  have hlog_n1 : Filter.Tendsto (fun n : ℕ => Real.log ((n - 1 : ℕ) : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := hlog.comp hnat
  have hdiff_log : Filter.Tendsto
      (fun n : ℕ => (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hbnd : ∀ᶠ n : ℕ in Filter.atTop,
        |(Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ)| ≤
          1 / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn1R : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsub : Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) =
          Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := (Real.log_div hnR.ne' hn1R.ne').symm
      have hpos_diff : 0 ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        apply Real.log_nonneg
        rw [one_le_div hn1R]
        exact_mod_cast (by omega : n - 1 ≤ n)
      have hle1 : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
        have h2 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hn1R]
          exact_mod_cast (by omega : n ≤ 2 * (n - 1))
        calc Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ))
            ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hnR hn1R)
          _ ≤ 1 := by linarith
      have hsq_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1R
      rw [hsub, abs_div, abs_of_nonneg hpos_diff, abs_of_pos hsq_pos]
      exact div_le_div_of_nonneg_right hle1 hsq_pos.le
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1_ratio
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) hbnd |>.comp Filter.tendsto_id |>
      fun h => (tendsto_zero_iff_abs_tendsto_zero _).mpr h
  have hsum := (h1_ratio.add hlog_n1).add hdiff_log
  rw [zero_add, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n _
  ring

lemma tendsto_partial_zeta_neg_eighth :
    Filter.Tendsto
      (fun T : ℕ => ∑ m ∈ Finset.Icc 1 (2 * T),
        if Even m then -(1 : ℝ) / (2 * (m : ℝ) ^ 2) else 0)
      Filter.atTop (nhds (-(Real.pi ^ 2 / 48))) := by
  have hz := hasSum_zeta_two.tendsto_sum_nat
  have hlim : Filter.Tendsto (fun T : ℕ => -(1 / 8 : ℝ) * ∑ t ∈ Finset.range (T + 1), (1 / (t : ℝ) ^ 2))
      Filter.atTop (nhds (-(1 / 8 : ℝ) * (Real.pi ^ 2 / 6))) :=
    tendsto_const_nhds.mul (hz.comp (Filter.tendsto_add_atTop_nat 1))
  have heq_target : -(1 / 8 : ℝ) * (Real.pi ^ 2 / 6) = -(Real.pi ^ 2 / 48) := by ring
  rw [heq_target] at hlim
  refine hlim.congr' ?_
  filter_upwards with T
  have hrange : ∑ t ∈ Finset.range (T + 1), (1 / (t : ℝ) ^ 2) =
      ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ) ^ 2) := by
    have hsp : Finset.range (T + 1) = insert 0 (Finset.Icc 1 T) := by
      ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsp, Finset.sum_insert (by simp [Finset.mem_Icc])]
    simp
  rw [hrange, Finset.mul_sum, ← Finset.sum_filter]
  have hbij :
      (∑ t ∈ Finset.Icc 1 T, -(1 / 8 : ℝ) * (1 / (t : ℝ) ^ 2)) =
      ∑ m ∈ (Finset.Icc 1 (2 * T)).filter Even, -(1 : ℝ) / (2 * (m : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun t _ => 2 * t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, even_two_mul t⟩
    · intro t1 _ t2 _ h; omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2 with ⟨t, rfl⟩
      refine ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [ht0]
      ring
  exact hbij

theorem main_proof :
    Filter.Tendsto
      (fun n : ℕ => a n / (-((-1 : ℝ) ^ n) * (Real.pi ^ 2 / 48) * (2 : ℝ) ^ n * (n : ℝ)))
      Filter.atTop (nhds 1) := by
  let F : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * a n / ((n : ℝ) * (2 : ℝ) ^ n)
  have hF_lim : Filter.Tendsto F Filter.atTop (nhds (-(Real.pi ^ 2 / 48))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let L : ℕ → ℝ := fun m => if Even m then -(1 : ℝ) / (2 * (m : ℝ) ^ 2) else 0
    have hM_exists : ∃ T : ℕ, 1 ≤ T ∧
        |∑ m ∈ Finset.Icc 1 (2 * T), L m - (-(Real.pi ^ 2 / 48))| < ε / 3 ∧
        1 / (2 * ((2 * T : ℕ) : ℝ)) < ε / 6 := by
      rcases (Metric.tendsto_atTop.mp tendsto_partial_zeta_neg_eighth) (ε / 3) (by positivity) with
        ⟨T1, hT1⟩
      obtain ⟨T2, hT2⟩ := exists_nat_gt (3 / (2 * ε))
      let U := max (max T1 T2) 1
      refine ⟨U, le_max_right _ 1, ?_, ?_⟩
      · have := hT1 U (le_trans (le_max_left _ _) (le_max_left _ _))
        rwa [Real.dist_eq] at this
      · have hT2_le : (T2 : ℝ) ≤ (U : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)
        have hgt : 3 / (2 * ε) < (U : ℝ) := lt_of_lt_of_le hT2 hT2_le
        have hgt2 : 3 < 2 * ε * (U : ℝ) := by
          rw [div_lt_iff₀ (by positivity)] at hgt; linarith
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast
        linarith
    rcases hM_exists with ⟨T, hT1, hzeta_close, hM_small⟩
    set M := 2 * T
    have hM_pos : 1 ≤ M := by omega
    have hfin_lim : Filter.Tendsto
        (fun n : ℕ => ∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n))
        Filter.atTop (nhds (∑ m ∈ Finset.Icc 1 M, L m)) := by
      refine tendsto_finsetSum _ fun m hm => ?_
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hterm := (tendsto_const_nhds (x := (-1 : ℝ) ^ (m - 1) / (m : ℝ))).mul
        (tendsto_S_div_pow m hm.1)
      have hval : (-1 : ℝ) ^ (m - 1) / (m : ℝ) *
          (if Even m then 1 / (2 * (m : ℝ)) else 0) = L m := by
        dsimp only [L]
        split_ifs with hev
        · rcases hev with ⟨t, rfl⟩
          have ht1 : 1 ≤ t := by omega
          have hpow : (-1 : ℝ) ^ (t + t - 1) = -1 := by
            have hodd : Odd (t + t - 1) := ⟨t - 1, by omega⟩
            exact hodd.neg_one_pow
          rw [hpow]
          field_simp [hm0]
        · ring
      rwa [hval] at hterm
    rcases (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by positivity) with ⟨N1, hN1⟩
    rcases (Metric.tendsto_atTop.mp tendsto_one_add_log_div_sqrt) (ε / 12) (by positivity) with
      ⟨N2, hN2⟩
    refine ⟨max (max M N1) (max N2 2), fun n hn => ?_⟩
    have hnM : M ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hnN1 : N1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hnN2 : N2 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
    have hsplit : F n =
        (∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)) +
        ∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n) := by
      dsimp only [F]
      rw [a_eq_sum_S n (by omega)]
      have hunion : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
        ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_Icc] at hm1 hm2
        omega
      rw [hunion, Finset.sum_union hdisj]
    have htail_bnd :
        |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| <
          ε / 3 := by
      have hterm_le : ∀ m ∈ Finset.Icc (M + 1) n,
          |((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| ≤
            1 / (2 * (m : ℝ) ^ 2) +
              (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hS := abs_S_div_pow_le n m hn2 hm1
        have hpre : |((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| =
            (1 / (m : ℝ)) * (|S n m| / (2 : ℝ) ^ n) := by
          rw [abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos hm_pos, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
        rw [hpre]
        calc (1 / (m : ℝ)) * (|S n m| / (2 : ℝ) ^ n)
            ≤ (1 / (m : ℝ)) * (1 / (2 * (m : ℝ)) + 2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hS (by positivity)
          _ = 1 / (2 * (m : ℝ) ^ 2) + (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
              field_simp [hm_pos.ne']
      have hsum_le :
          |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| ≤
          (∑ m ∈ Finset.Icc (M + 1) n, 1 / (2 * (m : ℝ) ^ 2)) +
          (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) := by
        calc |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)|
            ≤ ∑ m ∈ Finset.Icc (M + 1) n,
                |((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Finset.Icc (M + 1) n,
                (1 / (2 * (m : ℝ) ^ 2) + (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * (1 / (m : ℝ))) :=
              Finset.sum_le_sum hterm_le
          _ = (∑ m ∈ Finset.Icc (M + 1) n, 1 / (2 * (m : ℝ) ^ 2)) +
                (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
      have h1_part := sum_inv_sq_tail_le M n hM_pos
      have hsub_log : ∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) ≤
          ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => by
          rw [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ => by positivity
      have hlog_bnd := hsub_log.trans (sum_inv_le_one_add_log n (by omega))
      have hN2_bnd := hN2 n hnN2
      rw [Real.dist_eq, sub_zero] at hN2_bnd
      have hnonneg : 0 ≤ (1 + Real.log (n : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
        have h1le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg h1le
        have hsq_nn : 0 ≤ Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
        positivity
      rw [abs_of_nonneg hnonneg] at hN2_bnd
      have h2_part : (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) ≤
          2 * ((1 + Real.log (n : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        calc (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ))
            ≤ (2 / Real.sqrt ((n - 1 : ℕ) : ℝ)) * (1 + Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_bnd (by positivity)
          _ = 2 * ((1 + Real.log (n : ℝ)) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := by ring
      linarith
    have hfin_close := hN1 n hnN1
    rw [Real.dist_eq] at hfin_close ⊢
    rw [hsplit]
    calc |(∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)) +
            (∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)) -
            (-(Real.pi ^ 2 / 48))|
        = |((∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)) -
              ∑ m ∈ Finset.Icc 1 M, L m) +
            (∑ m ∈ Finset.Icc 1 M, L m - (-(Real.pi ^ 2 / 48))) +
            ∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| := by
          congr 1; ring
      _ ≤ |(∑ m ∈ Finset.Icc 1 M, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)) -
              ∑ m ∈ Finset.Icc 1 M, L m| +
            |∑ m ∈ Finset.Icc 1 M, L m - (-(Real.pi ^ 2 / 48))| +
            |∑ m ∈ Finset.Icc (M + 1) n, ((-1 : ℝ) ^ (m - 1) / (m : ℝ)) * (S n m / (2 : ℝ) ^ n)| :=
          le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  have hc0 : -(Real.pi ^ 2 / 48) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have hdiv := hF_lim.div_const (-(Real.pi ^ 2 / 48))
  rw [div_self hc0] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  have h1sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hne1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  calc F n / -(Real.pi ^ 2 / 48)
      = ((-1 : ℝ) ^ n * a n / ((n : ℝ) * (2 : ℝ) ^ n)) / -(Real.pi ^ 2 / 48) := rfl
    _ = ((-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * a n)) /
          ((-1 : ℝ) ^ n * (((n : ℝ) * (2 : ℝ) ^ n) * -(Real.pi ^ 2 / 48))) := by
        rw [div_div, mul_div_mul_left _ _ hne1]
    _ = a n / (-((-1 : ℝ) ^ n) * (Real.pi ^ 2 / 48) * (2 : ℝ) ^ n * (n : ℝ)) := by
        rw [← mul_assoc ((-1 : ℝ) ^ n), h1sq, one_mul]
        congr 1
        ring

end FinalLimit

end OMA_320589

theorem OMA.solution : type_of% @OMA.S_oeis_a320589.main :=
  OMA_320589.main_proof
