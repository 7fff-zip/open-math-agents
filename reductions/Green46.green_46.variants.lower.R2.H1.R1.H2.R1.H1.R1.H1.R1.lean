import OMAReductions.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @LordMike
-- Port of reductions/Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H1.R1.lean by its author onto the identical hypothesis statement Green46.green_46.variants.lower.R2.H1.R1.H2.R1.H1.R1.H1.
-- below are adapted from Jonas Whidden (kimihiro64), kimihiro64/bombieri-vinogradov, commit
-- 7a1748306e026825ed6a5555516cc2f28989b2ac (Apache-2.0).

/-!
# Reducing FGKMT Lemma 7.2 to Landau-Page, Vaughan mean value, and coprime character reduction

Reduces `OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H1` (FGKMT Lemma 7.2:
effective primes in arithmetic progressions on `(x / 2, x]` for moduli `q <= x ^ (1 / 3)`
coprime to a single exceptional modulus `B <= exp(c_1 sqrt(log x))` with exponential saving
`C x exp(-c_2 sqrt(log x))`) to three decoupled hypotheses:

* `H1`: Effective Landau-Page bound for individual nonprincipal primitive characters of modulus
  `d <= exp(c_1 sqrt(log x))` coprime to `B` with saving `exp(-c_2 sqrt(log x))` (`c_1 < c_2`).
* `H2`: Unconditional Vaughan cumulative mean-value estimate for primitive characters.
* `H3`: Unconditional coprime-filtered character orthogonality and induction to primitive
  conductors (preserving `Nat.Coprime q B -> Nat.Coprime d B`).

Inside `main`, reciprocal Abel summation handles the large conductor tail `(R, Q]` with
`R = floor(exp(c_1 sqrt(log x)))` and `Q = floor(x ^ (1 / 3))`, while finite Abel summation at
`x` and `x / 2` removes the von Mangoldt weight and nonprime prime powers via
`Chebyshev.psi_sub_theta_le`.
-/

namespace OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1

open Finset Filter Real ArithmeticFunction
open scoped Classical

private lemma quadratic_div_boundary_le (a b c q r : ℝ)
    (ha : 0 ≤ a) (hr : 0 < r) (hrq : r ≤ q) :
    (a + b * q + c * q ^ 2) / q ≤ a / r + b + c * q := by
  have hq : 0 < q := hr.trans_le hrq
  have hId : (a + b * q + c * q ^ 2) / q = a / q + b + c * q := by
    field_simp [hq.ne']
  have hConst : a / q ≤ a / r := div_le_div_of_nonneg_left ha hr hrq
  rw [hId]
  linarith

private lemma quadratic_div_reciprocal_kernel_le (a b c k : ℝ) (hc : 0 ≤ c) (hk : 0 < k) :
    (a + b * k + c * k ^ 2) / (k * (k + 1)) ≤
      a / (k * (k + 1)) + b / (k + 1) + c := by
  have hk1 : 0 < k + 1 := by linarith
  have hId : (a + b * k + c * k ^ 2) / (k * (k + 1)) =
      a / (k * (k + 1)) + b / (k + 1) + c - c / (k + 1) := by
    field_simp [hk.ne', hk1.ne']
    ring
  have hRem : 0 ≤ c / (k + 1) := div_nonneg hc hk1.le
  rw [hId]
  linarith

private lemma mul_sub_reciprocal_eq_div_mul (a x : ℝ)
    (hx : x ≠ 0) (hx1 : x + 1 ≠ 0) :
    a * (1 / x - 1 / (x + 1)) = a / (x * (x + 1)) := by
  field_simp [hx, hx1]
  ring

private lemma sum_reciprocal_product_Ico {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) = 1 / (R : ℝ) - 1 / (Q : ℝ) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    have hQ : 0 < Q := Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans hRQ)
    have hQReal : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
    have hDiff : 1 / (Q : ℝ) - 1 / ((Q : ℝ) + 1) = 1 / ((Q : ℝ) * ((Q : ℝ) + 1)) := by
      simpa only [one_mul] using mul_sub_reciprocal_eq_div_mul 1 (Q : ℝ)
        (by positivity) (by positivity)
    rw [Finset.sum_Ico_succ_top hRQ, ih, ← hDiff]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_one_div_add_one_Ico_le {R Q : ℕ} (hR : 1 ≤ R) :
    ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1)) ≤ 1 + Real.log (Q : ℝ) := by
  have hSub : Finset.Ico R Q ⊆ Finset.Icc 1 Q := by
    intro k hk
    exact Finset.mem_Icc.mpr ⟨hR.trans (Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩
  calc ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) + 1))
      ≤ ∑ k ∈ Finset.Ico R Q, (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact one_div_le_one_div_of_le hkPos (by linarith)
    _ ≤ ∑ k ∈ Finset.Icc 1 Q, (1 / (k : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
    _ = (harmonic Q : ℝ) := by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
    _ ≤ 1 + Real.log (Q : ℝ) := harmonic_le_one_add_log Q

private lemma sum_Ioc_mul_eq_abel (F g : ℕ → ℝ) {R Q : ℕ} (hRQ : R ≤ Q) :
    ∑ n ∈ Finset.Ioc R Q, F n * g n =
      (∑ n ∈ Finset.Icc 1 Q, F n) * g Q -
      (∑ n ∈ Finset.Icc 1 R, F n) * g R +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) * (g k - g (k + 1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [Finset.sum_Ioc_succ_top hRQ, Finset.sum_Ico_succ_top hRQ,
      Finset.sum_Icc_succ_top (Nat.succ_pos Q), ih]
    ring

private lemma sum_Ioc_div_le_of_scaled_quadratic_partial_sums
    (F : ℕ → ℝ) (L a b c : ℝ) (hL : 0 ≤ L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hF : ∀ n, 0 ≤ F n)
    {R Q : ℕ} (hR : 1 ≤ R) (hRQ : R ≤ Q)
    (hBound : ∀ k : ℕ, 1 ≤ k → k ≤ Q →
      ∑ n ∈ Finset.Icc 1 k, F n ≤ L * (a + b * (k : ℝ) + c * (k : ℝ) ^ 2)) :
    ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) ≤
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by
  have hRReal : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRQReal : (R : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hRQ
  have hAbel : ∑ n ∈ Finset.Ioc R Q, F n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) -
      (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) +
      ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / (n : ℝ)) hRQ
    simp only [mul_one_div] at h0
    rw [h0]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkPos : (0 : ℝ) < (k : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
    simp only [Nat.cast_add, Nat.cast_one]
    exact mul_sub_reciprocal_eq_div_mul (∑ n ∈ Finset.Icc 1 k, F n) (k : ℝ)
      (by positivity) (by positivity)
  have hBoundary : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
      L * (a / (R : ℝ) + b + c * (Q : ℝ)) := by
    have h1 := hBound Q (hR.trans hRQ) (le_refl Q)
    have h2 : (∑ n ∈ Finset.Icc 1 Q, F n) / (Q : ℝ) ≤
        L * ((a + b * (Q : ℝ) + c * (Q : ℝ) ^ 2) / (Q : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg Q)
    exact h2.trans (mul_le_mul_of_nonneg_left
      (quadratic_div_boundary_le a b c (Q : ℝ) (R : ℝ) ha hRReal hRQReal) hL)
  have hKernel : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) := by
    have hStep1 : ∑ k ∈ Finset.Ico R Q, (∑ n ∈ Finset.Icc 1 k, F n) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        ∑ k ∈ Finset.Ico R Q,
          L * ((a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1))) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (hBound k (hR.trans (Finset.mem_Ico.mp hk).1) (Finset.mem_Ico.mp hk).2.le)
        (by positivity)
    have hStep2 : ∑ k ∈ Finset.Ico R Q,
          (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by
      have hPt : ∑ k ∈ Finset.Ico R Q,
            (a + b * (k : ℝ) + c * (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) + 1)) ≤
          ∑ k ∈ Finset.Ico R Q,
            (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkPos : (0 : ℝ) < (k : ℝ) := by
          exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one (hR.trans (Finset.mem_Ico.mp hk).1))
        exact quadratic_div_reciprocal_kernel_le a b c (k : ℝ) hc hkPos
      have hRec : ∑ k ∈ Finset.Ico R Q, (1 / ((k : ℝ) * ((k : ℝ) + 1))) ≤ 1 / (R : ℝ) := by
        rw [sum_reciprocal_product_Ico hR hRQ]
        have : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
        linarith
      have hCard : ((Finset.Ico R Q).card : ℝ) ≤ (Q : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le Q R
      calc _ ≤ ∑ k ∈ Finset.Ico R Q,
              (a / ((k : ℝ) * ((k : ℝ) + 1)) + b / ((k : ℝ) + 1) + c) := hPt
        _ = a * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) * ((k : ℝ) + 1))) +
            b * (∑ k ∈ Finset.Ico R Q, 1 / ((k : ℝ) + 1)) +
            ((Finset.Ico R Q).card : ℝ) * c := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              Finset.mul_sum, mul_one_div]
        _ ≤ a * (1 / (R : ℝ)) + b * (1 + Real.log (Q : ℝ)) + (Q : ℝ) * c :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hRec ha)
              (mul_le_mul_of_nonneg_left (sum_one_div_add_one_Ico_le hR) hb))
              (mul_le_mul_of_nonneg_right hCard hc)
        _ = a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ) := by ring
    rw [← Finset.mul_sum] at hStep1
    exact hStep1.trans (mul_le_mul_of_nonneg_left hStep2 hL)
  have hDiscard : 0 ≤ (∑ n ∈ Finset.Icc 1 R, F n) / (R : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun n _ => hF n) (Nat.cast_nonneg R)
  have hComb : L * (a / (R : ℝ) + b + c * (Q : ℝ)) +
      L * (a / (R : ℝ) + b * (1 + Real.log (Q : ℝ)) + c * (Q : ℝ)) =
      L * (2 * a / (R : ℝ) + b * (2 + Real.log (Q : ℝ)) + 2 * c * (Q : ℝ)) := by ring
  rw [hAbel]
  linarith

private lemma sum_log_reciprocal_diff {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Ico 2 N, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top hN, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

private lemma abs_sum_primesLE_le_of_vonMangoldt {x : ℕ} (hx : 2 ≤ x) (f : ℕ → ℝ) (M : ℝ)
    (hf : ∀ n ≤ x, |f n| ≤ 1)
    (hM : ∀ t ≤ x, |∑ n ∈ Finset.Icc 1 t, f n * (Λ n : ℝ)| ≤ M) :
    |∑ p ∈ Nat.primesLE x, f p| ≤ (M + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 := by
  let F : ℕ → ℝ := fun n => if n.Prime then f n * (Λ n : ℝ) else 0
  have hOne : F 1 = 0 := by simp [F]
  have hPart : ∀ k : ℕ, 1 ≤ k → k ≤ x →
      |∑ n ∈ Finset.Icc 1 k, F n| ≤ M + (Chebyshev.psi x - Chebyshev.theta x) := by
    intro k _ hk
    let S := (Finset.Icc 1 k).filter (fun n => ¬ n.Prime)
    let G : ℕ → ℝ := fun n => f n * (Λ n : ℝ)
    have hSplit : (∑ n ∈ Finset.Icc 1 k, F n) = (∑ n ∈ Finset.Icc 1 k, G n) - ∑ n ∈ S, G n := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_filter (s := Finset.Icc 1 k) Nat.Prime G]
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have hRem : |∑ n ∈ S, G n| ≤ Chebyshev.psi x - Chebyshev.theta x := by
      calc |∑ n ∈ S, G n|
          ≤ ∑ n ∈ S, |G n| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ S, (Λ n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            dsimp only [G]
            rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
            exact mul_le_of_le_one_left vonMangoldt_nonneg
              (hf n ((Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2.trans hk))
        _ ≤ Chebyshev.psi x - Chebyshev.theta x := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
            intro n hn
            obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn1, hnk⟩ := Finset.mem_Icc.mp h1
            exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hnk.trans hk⟩, h2⟩
    rw [hSplit]
    exact (abs_sub _ _).trans (add_le_add (hM k hk) hRem)
  have hAbel : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
      ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
    have h0 := sum_Ioc_mul_eq_abel F (fun n => 1 / Real.log (n : ℝ)) hx
    have hInit : ∑ n ∈ Finset.Icc 1 2, F n = F 2 := by
      norm_num [Finset.sum_Icc_succ_top, hOne]
    have hIns : Finset.Icc 2 x = insert 2 (Finset.Ioc 2 x) := (Finset.Ioc_insert_left hx).symm
    calc ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ)
        = F 2 / Real.log (2 : ℝ) + ∑ n ∈ Finset.Ioc 2 x, F n * (1 / Real.log (n : ℝ)) := by
          rw [hIns, Finset.sum_insert (by simp)]
          congr 1
          apply Finset.sum_congr rfl
          intro n _; ring
      _ = F 2 / Real.log (2 : ℝ) +
          ((∑ n ∈ Finset.Icc 1 x, F n) * (1 / Real.log (x : ℝ)) -
           (∑ n ∈ Finset.Icc 1 2, F n) * (1 / Real.log (2 : ℝ)) +
           ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
             (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))) := by
          congr 1; simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using h0
      _ = _ := by rw [hInit]; ring
  have hTele : ∑ k ∈ Finset.Ico 2 x, (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log (x : ℝ) := sum_log_reciprocal_diff hx
  have hEq : ∑ n ∈ Finset.Icc 2 x, F n / Real.log (n : ℝ) = ∑ p ∈ Nat.primesLE x, f p := by
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n.Prime
    · have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn.one_lt)
      simp [F, hn, vonMangoldt_apply_prime hn, hl.ne']
    · simp [F, hn]
  rw [← hEq, hAbel]
  set D : ℝ := M + (Chebyshev.psi x - Chebyshev.theta x)
  have hLogx : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  calc |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))|
      ≤ |(∑ n ∈ Finset.Icc 1 x, F n) / Real.log (x : ℝ)| +
        |∑ k ∈ Finset.Ico 2 x, (∑ n ∈ Finset.Icc 1 k, F n) *
          (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1))| := abs_add_le _ _
    _ ≤ D / Real.log (x : ℝ) +
        ∑ k ∈ Finset.Ico 2 x, D * (1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1)) := by
        apply add_le_add
        · rw [abs_div, abs_of_pos hLogx]
          exact div_le_div_of_nonneg_right (hPart x (by omega) (le_refl x)) hLogx.le
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          obtain ⟨hk2, hkx⟩ := Finset.mem_Ico.mp hk
          have hkLog : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          have hDiff : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k : ℝ) + 1) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le hkLog
              (Real.log_le_log (by positivity) (by linarith)))
          rw [abs_mul, abs_of_nonneg hDiff]
          exact mul_le_mul_of_nonneg_right (hPart k (by omega) hkx.le) hDiff
    _ = D / Real.log 2 := by
        rw [← Finset.mul_sum, hTele]
        ring

private lemma psi_sub_theta_mono {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.psi a - Chebyshev.theta a ≤ Chebyshev.psi b - Chebyshev.theta b := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime,
    Nat.floor_natCast, Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
  obtain ⟨h0, ha⟩ := Finset.mem_Ioc.mp h1
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h0, ha.trans hab⟩, h2⟩

private lemma poly_log_le_exp_sqrt (k : ℕ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop, K * (Real.log (x : ℝ)) ^ k ≤ Real.exp (a * √(Real.log (x : ℝ))) := by
  have hu : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ (2 * k) * Real.exp (-(a * u))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * k)).comp
      (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ => (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))))
      atTop (nhds 0) := by
    simpa using h1.const_mul (|K| / a ^ (2 * k))
  filter_upwards [hu.eventually (h2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (1 : ℝ))]
    with x hsmall hL1
  dsimp only [Function.comp_apply] at hL1
  set L : ℝ := Real.log (x : ℝ)
  set u : ℝ := √L
  have hL_nn : 0 ≤ L := by linarith only [hL1]
  have hu2 : u ^ (2 * k) = L ^ k := by
    rw [pow_mul, Real.sq_sqrt hL_nn]
  have hRewrite : (|K| / a ^ (2 * k)) * ((a * u) ^ (2 * k) * Real.exp (-(a * u))) =
      |K| * L ^ k / Real.exp (a * u) := by
    rw [mul_pow, ← hu2, Real.exp_neg]
    field_simp [(pow_pos ha (2 * k)).ne', (Real.exp_pos (a * u)).ne']
  rw [hRewrite] at hsmall
  have h3 : |K| * L ^ k ≤ Real.exp (a * u) := by
    have := (div_le_iff₀ (Real.exp_pos (a * u))).mp hsmall
    linarith only [this]
  have h4 : K * L ^ k ≤ |K| * L ^ k :=
    mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hL_nn k)
  exact h4.trans h3

private lemma rpow_five_sixths_le_exp_sqrt {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 * (x : ℝ) ^ (5 / 6 : ℝ) ≤
        (x : ℝ) * Real.exp (-a * √(Real.log (x : ℝ))) := by
  have h1 : ∀ᶠ x : ℕ in atTop,
      K * (Real.log (x : ℝ)) ^ 6 ≤ Real.exp (a * √(Real.log (x : ℝ))) :=
    poly_log_le_exp_sqrt 6 ha K
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun x : ℕ => √(Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hL
  filter_upwards [h1,
    hL.eventually (eventually_ge_atTop (1 : ℝ)),
    hsqrt.eventually (eventually_ge_atTop (12 * a)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 : ℝ))]
    with x hpoly hL1 hsq hx2
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  have hXpos : 0 < X := by linarith only [hx2]
  have hLpos : 0 < L := by linarith only [hL1]
  have h2a_le : 2 * a * √L ≤ (1 / 6 : ℝ) * L := by
    have hsq2 : √L * √L = L := Real.mul_self_sqrt hLpos.le
    nlinarith only [hsq, hsq2, ha]
  have hexp : Real.exp (2 * a * √L) ≤ X ^ (1 / 6 : ℝ) := by
    have h3 : Real.exp (2 * a * √L) ≤ Real.exp ((1 / 6 : ℝ) * L) := Real.exp_le_exp.mpr h2a_le
    have h4 : Real.exp ((1 / 6 : ℝ) * L) = X ^ (1 / 6 : ℝ) := by
      rw [Real.rpow_def_of_pos hXpos, mul_comm]
    rwa [h4] at h3
  have h56 : X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) = X := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hstep1 : K * L ^ 6 * X ^ (5 / 6 : ℝ) ≤ Real.exp (a * √L) * X ^ (5 / 6 : ℝ) :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  have hstep2 : Real.exp (a * √L) * Real.exp (a * √L) = Real.exp (2 * a * √L) := by
    rw [← Real.exp_add]; congr 1; ring
  have hstep3 : Real.exp (a * √L) * X ^ (5 / 6 : ℝ) ≤ X * Real.exp (-a * √L) := by
    have hpos := Real.exp_pos (a * √L)
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc Real.exp (a * √L) * X ^ (5 / 6 : ℝ) * Real.exp (a * √L)
        = X ^ (5 / 6 : ℝ) * Real.exp (2 * a * √L) := by rw [← hstep2]; ring
      _ ≤ X ^ (5 / 6 : ℝ) * X ^ (1 / 6 : ℝ) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = X := h56
  exact hstep1.trans hstep3

def H1 : Prop :=
  ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < C ∧ ∀ᶠ x : ℕ in Filter.atTop,
    ∃ B : ℕ, (B = 1 ∨ B.Prime) ∧ (B : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) ∧
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ Real.exp (c₁ * √(Real.log x)) → Nat.Coprime d B →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → ∀ y ≤ x,
          ‖∑ n ∈ Finset.Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖ ≤
            C * (x : ℝ) * Real.exp (-c₂ * √(Real.log x))

def H2 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∃ C > (0 : ℝ), ∀ x k : ℕ, 2 ≤ x → 1 ≤ k →
    ∑ d ∈ Finset.Icc 1 k, (d : ℝ) * P x d ≤ (C * Real.log ((x : ℝ) * k) ^ 3) *
      (x + (x : ℝ) ^ (5 / 6 : ℝ) * k + (x : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ 2)

def H3 : Prop :=
  let P (x d : ℕ) := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  ∀ x Q B : ℕ, 2 < x → ∃ M : ℕ → ℝ,
    (∀ q ∈ Finset.Icc 1 Q, ∀ a : (ZMod q)ˣ, ∀ t ≤ x,
      |∑ n ∈ Finset.Icc 1 t, ((if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0)
        - 1 / (q.totient : ℝ)) * (ArithmeticFunction.vonMangoldt n : ℝ)| ≤ M q) ∧
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B), M q ≤
      (1 + Real.log Q) ^ 2 * (∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P x d) +
      (Q : ℝ) * Real.log Q * Real.log x / Real.log 2

theorem main : H1 → H2 → H3 → OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro hLP hVaugh hChar
  obtain ⟨c₁, c₂, C₁, hc₁, hc₁₂, hC₁, hLP_ev⟩ := hLP
  obtain ⟨V, hV, hvaughan⟩ := hVaugh
  set δ : ℝ := min (c₂ - c₁) c₁ with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) hc₁
  have hδ_le1 : δ ≤ c₂ - c₁ := min_le_left _ _
  have hδ_le2 : δ ≤ c₁ := min_le_right _ _
  set c₂' : ℝ := δ / 4 with hc₂'_def
  have hc₂'_pos : 0 < c₂' := by positivity
  refine ⟨c₁, c₂', 1, hc₁, hc₂'_pos, one_pos, ?_⟩
  have hL : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_c1 : Tendsto (fun x : ℕ => Real.exp (c₁ * √(Real.log (x : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((Real.tendsto_sqrt_atTop.comp hL).const_mul_atTop hc₁)
  let hK1 : ℝ := (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4
  let hK2 : ℝ := (2 / Real.log 2) * (4 * (8 * V * 4) + 1 / Real.log 2 + 2) * 4
  filter_upwards [hLP_ev,
    eventually_ge_atTop 100,
    hL.eventually (eventually_ge_atTop (4 : ℝ)),
    hexp_c1.eventually (eventually_ge_atTop (4 : ℝ)),
    poly_log_le_exp_sqrt 5 (a := 3 * δ / 4) (by positivity) hK1,
    rpow_five_sixths_le_exp_sqrt (a := c₂') hc₂'_pos hK2]
    with x hxLP hx100 hL4 hexp4 hDom1 hDom2
  obtain ⟨B, hBprime, hBbound, hLP_x⟩ := hxLP
  set X : ℝ := (x : ℝ)
  set L : ℝ := Real.log X
  set Q : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  set R : ℕ := ⌊Real.exp (c₁ * √L)⌋₊
  have hXpos : 0 < X := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ X := by dsimp only [X]; exact_mod_cast (by omega : 1 ≤ x)
  have hLpos : 0 < L := by linarith only [hL4]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let P (d : ℕ) : ℝ := (∑ χ ∈ ((Finset.univ.filter
    (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1),
      (Finset.range (x + 1)).sup' (by simp) (fun y => ‖∑ n ∈ Finset.Icc 1 y,
        (Λ n : ℂ) * χ (n : ZMod d)‖)) / (d.totient : ℝ)
  have hP_nn : ∀ d : ℕ, 0 ≤ P d := fun d => by
    dsimp only [P]
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro χ _
    exact (norm_nonneg _).trans (Finset.le_sup' (fun y => ‖∑ n ∈ Finset.Icc 1 y,
      (Λ n : ℂ) * χ (n : ZMod d)‖) (by simp : 0 ∈ Finset.range (x + 1)))
  have hR_le : (R : ℝ) ≤ Real.exp (c₁ * √L) := Nat.floor_le (Real.exp_pos _).le
  have hR_ge_half : Real.exp (c₁ * √L) / 2 ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (c₁ * √L))
    linarith only [hlt, hexp4]
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ (R : ℝ) := by linarith only [hR_ge_half, hexp4]
    exact_mod_cast this
  have hQ_le : (Q : ℝ) ≤ X ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hQ_le_X : (Q : ℝ) ≤ X := hQ_le.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 1))
  have hlogQ_le : Real.log (Q : ℝ) ≤ L := by
    by_cases hQ0 : Q = 0
    · simp [hQ0, hLpos.le]
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hQ0) hQ_le_X
  have h1logQ_sq : (1 + Real.log (Q : ℝ)) ^ 2 ≤ 4 * L ^ 2 := by
    have h1 : 0 ≤ Real.log (Q : ℝ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hQ0)
    have h2 : 1 + Real.log (Q : ℝ) ≤ 2 * L := by linarith only [hlogQ_le, hL4]
    have h3 : 0 ≤ 1 + Real.log (Q : ℝ) := by linarith only [h1]
    nlinarith only [h2, h3]
  have hSmall : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
      C₁ * X * Real.exp (-δ * √L) := by
    have hEach : ∀ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B),
        P d ≤ C₁ * X * Real.exp (-c₂ * √L) := by
      intro d hd
      obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdR⟩ := Finset.mem_Icc.mp hdIcc
      have hd_le_exp : (d : ℝ) ≤ Real.exp (c₁ * √L) :=
        (Nat.cast_le.mpr hdR).trans hR_le
      have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
      dsimp only [P]
      rw [div_le_iff₀ htot_pos]
      set T_d := (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).erase 1
      have hcard : T_d.card ≤ d.totient := by
        have h1 := Finset.card_le_univ T_d
        have : NeZero d := ⟨by omega⟩
        simpa only [← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity] using h1
      calc ∑ χ ∈ T_d, (Finset.range (x + 1)).sup' (by simp)
            (fun y => ‖∑ n ∈ Finset.Icc 1 y, (Λ n : ℂ) * χ (n : ZMod d)‖)
          ≤ ∑ _χ ∈ T_d, (C₁ * X * Real.exp (-c₂ * √L)) := by
            apply Finset.sum_le_sum
            intro χ hχ
            apply Finset.sup'_le
            intro y hy
            have hprim := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hχ)).2
            have hne1 := (Finset.mem_erase.mp hχ).1
            exact hLP_x d hd1 hd_le_exp hdCop χ hprim hne1 y (by have := Finset.mem_range.mp hy; omega)
        _ = (T_d.card : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by simp
        _ ≤ (d.totient : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = C₁ * X * Real.exp (-c₂ * √L) * (d.totient : ℝ) := by ring
    have hSum : ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d ≤
        (R : ℝ) * (C₁ * X * Real.exp (-c₂ * √L)) := by
      have h1 := Finset.sum_le_sum hEach
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_le : (((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card : ℝ) ≤ (R : ℝ) := by
        have h2 : ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)).card ≤ (Finset.Icc 1 R).card :=
          Finset.card_filter_le _ _
        rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
        exact_mod_cast h2
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_le (by positivity))
    have hExp : Real.exp (c₁ * √L) * Real.exp (-c₂ * √L) ≤ Real.exp (-δ * √L) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsqrt_nn : 0 ≤ √L := Real.sqrt_nonneg L
      nlinarith only [hδ_le1, hsqrt_nn]
    calc ∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d
        ≤ Real.exp (c₁ * √L) * (C₁ * X * Real.exp (-c₂ * √L)) :=
          hSum.trans (mul_le_mul_of_nonneg_right hR_le (by positivity))
      _ = C₁ * X * (Real.exp (c₁ * √L) * Real.exp (-c₂ * √L)) := by ring
      _ ≤ C₁ * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left hExp (by positivity)
  have hTotalPrim : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
      (C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
      8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
    by_cases hRQ : R ≤ Q
    · have hSplit : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q := by
        intro d hd
        obtain ⟨hdIcc, hdCop⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdQ⟩ := Finset.mem_Icc.mp hdIcc
        rw [Finset.mem_union]
        by_cases hdR : d ≤ R
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdR⟩, hdCop⟩)
        · exact Or.inr (Finset.mem_Ioc.mpr ⟨by omega, hdQ⟩)
      have hDisj : Disjoint ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) (Finset.Ioc R Q) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
        have hgt := (Finset.mem_Ioc.mp hd2).1
        omega
      have hSub : ∑ d ∈ (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B), P d ≤
          (∑ d ∈ (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B), P d) +
          ∑ d ∈ Finset.Ioc R Q, P d := by
        calc _ ≤ ∑ d ∈ ((Finset.Icc 1 R).filter (fun d => Nat.Coprime d B)) ∪ Finset.Ioc R Q, P d :=
              Finset.sum_le_sum_of_subset_of_nonneg hSplit (fun d _ _ => hP_nn d)
          _ = _ := Finset.sum_union hDisj
      have hQ1 : 1 ≤ Q := hR1.trans hRQ
      have hlogXQ : Real.log (X * (Q : ℝ)) ≤ 2 * L := by
        have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        rw [Real.log_mul hXpos.ne' hQpos.ne']
        linarith only [hlogQ_le]
      have hlogXQ_nn : 0 ≤ Real.log (X * (Q : ℝ)) := by
        have hQ1R : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
        exact Real.log_nonneg (by nlinarith only [hX1, hQ1R])
      have hTail : ∑ d ∈ Finset.Ioc R Q, P d ≤
          (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) := by
        have hCut : ∑ d ∈ Finset.Ioc R Q, P d = ∑ d ∈ Finset.Ioc R Q, ((d : ℝ) * P d) / (d : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          have hdpos : (0 : ℝ) < (d : ℝ) := by
            have := (Finset.mem_Ioc.mp hd).1
            exact_mod_cast (by omega : 0 < d)
          field_simp [hdpos.ne']
        rw [hCut]
        have hAbel := sum_Ioc_div_le_of_scaled_quadratic_partial_sums
          (fun d => (d : ℝ) * P d) (V * Real.log (X * (Q : ℝ)) ^ 3) X (X ^ (5 / 6 : ℝ)) (X ^ (1 / 2 : ℝ))
          (by positivity) hXpos.le (by positivity) (by positivity)
          (fun d => mul_nonneg (Nat.cast_nonneg d) (hP_nn d)) hR1 hRQ
          (fun k hk hkQ => by
            have hv := hvaughan x k (by omega) hk
            have hlogk : Real.log (X * (k : ℝ)) ≤ Real.log (X * (Q : ℝ)) := by
              apply Real.log_le_log (by positivity)
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkQ) hXpos.le
            have hlogk_nn : 0 ≤ Real.log (X * (k : ℝ)) := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              exact Real.log_nonneg (by nlinarith only [hX1, hk1])
            have hpow3 : Real.log (X * (k : ℝ)) ^ 3 ≤ Real.log (X * (Q : ℝ)) ^ 3 :=
              pow_le_pow_left₀ hlogk_nn hlogk 3
            exact hv.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow3 hV.le) (by positivity)))
        refine hAbel.trans ?_
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogXQ_nn hlogXQ 3) hV.le
        · have h1 : 2 + Real.log (Q : ℝ) ≤ 2 + L := by linarith only [hlogQ_le]
          have h2 : X ^ (5 / 6 : ℝ) * (2 + Real.log (Q : ℝ)) ≤ X ^ (5 / 6 : ℝ) * (2 + L) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [h2]
        · have hQ_nn : 0 ≤ 2 + Real.log (Q : ℝ) := by
            have h1 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
            linarith only [h1]
          positivity
        · positivity
      have hTerm1 : 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-δ * √L) := by
        have h1 : 2 * X / (R : ℝ) ≤ 2 * X / (Real.exp (c₁ * √L) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge_half
        have h2 : 2 * X / (Real.exp (c₁ * √L) / 2) = 4 * X * Real.exp (-c₁ * √L) := by
          rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos _).ne']; ring
        have h3 : Real.exp (-c₁ * √L) ≤ Real.exp (-δ * √L) := by
          apply Real.exp_le_exp.mpr
          have := Real.sqrt_nonneg L
          nlinarith only [hδ_le2, this]
        calc 2 * X / (R : ℝ) ≤ 4 * X * Real.exp (-c₁ * √L) := h1.trans_eq h2
          _ ≤ 4 * X * Real.exp (-δ * √L) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have hTerm23 : X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤
          4 * L * X ^ (5 / 6 : ℝ) := by
        have hXQ : X ^ (1 / 2 : ℝ) * (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := by
          calc X ^ (1 / 2 : ℝ) * (Q : ℝ)
              ≤ X ^ (1 / 2 : ℝ) * X ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hQ_le (by positivity)
            _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
        have h56_nn : 0 ≤ X ^ (5 / 6 : ℝ) := by positivity
        nlinarith only [hXQ, hL4, h56_nn]
      have hTail2 : ∑ d ∈ Finset.Ioc R Q, P d ≤
          32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by
        have hStep : (V * (2 * L) ^ 3) * (2 * X / (R : ℝ) + X ^ (5 / 6 : ℝ) * (2 + L) + 2 * X ^ (1 / 2 : ℝ) * (Q : ℝ)) ≤
            (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hTerm1, hTerm23]) (by positivity)
        have hEq : (V * (2 * L) ^ 3) * (4 * X * Real.exp (-δ * √L) + 4 * L * X ^ (5 / 6 : ℝ)) =
            32 * V * L ^ 3 * X * Real.exp (-δ * √L) + 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by ring
        linarith only [hTail, hStep, hEq]
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have hSmall2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      linarith only [hSub, hSmall, hSmall2, hTail2]
    · have hSub : (Finset.Icc 1 Q).filter (fun d => Nat.Coprime d B) ⊆
          (Finset.Icc 1 R).filter (fun d => Nat.Coprime d B) := by
        apply Finset.filter_subset_filter
        exact Finset.Icc_subset_Icc_right (by omega)
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun d _ _ => hP_nn d)).trans hSmall
      have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := by
        have : (1 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 3
        linarith only [this]
      have h2 : C₁ * X * Real.exp (-δ * √L) ≤ C₁ * L ^ 3 * X * Real.exp (-δ * √L) := by
        have := mul_le_mul_of_nonneg_left hL3_ge1 (show 0 ≤ C₁ * X * Real.exp (-δ * √L) by positivity)
        linarith only [this]
      have hExtra1 : 0 ≤ 32 * V * L ^ 3 * X * Real.exp (-δ * √L) := by positivity
      have hExtra2 : 0 ≤ 8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ) := by positivity
      linarith only [h1, h2, hExtra1, hExtra2]
  obtain ⟨Mψ, hMψ_pt, hMψ_sum⟩ := hChar x Q B (by omega)
  let M : ℕ → ℝ := fun q => (2 * Mψ q + 2 * (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2
  refine ⟨B, hBprime, hBbound, M, ?_, ?_⟩
  · intro q hq _ a
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    let f : ℕ → ℝ := fun n =>
      (if (n : ZMod q) = (a : ZMod q) then (1 : ℝ) else 0) - 1 / (q.totient : ℝ)
    have hf_abs : ∀ n : ℕ, |f n| ≤ 1 := fun n => by
      dsimp only [f]
      have hinv_nn : (0 : ℝ) ≤ 1 / (q.totient : ℝ) := by positivity
      have hinv_le : 1 / (q.totient : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith only [htot1])]; exact htot1
      split_ifs
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
      · rw [abs_le]; constructor <;> linarith only [hinv_nn, hinv_le]
    have hAb1 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t ht)
    have hAb2 := abs_sum_primesLE_le_of_vonMangoldt (by omega : 2 ≤ x / 2) f (Mψ q)
      (fun n _ => hf_abs n) (fun t ht => hMψ_pt q hq a t (ht.trans (Nat.div_le_self x 2)))
    have hSub_eq : (∑ p ∈ Nat.primesLE x, f p) - (∑ p ∈ Nat.primesLE (x / 2), f p) =
        (((Finset.Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = (a : ZMod q))).card : ℝ) -
        (((Finset.Ioc (x / 2) x).filter Nat.Prime).card : ℝ) / (q.totient : ℝ) := by
      have hIoc : Nat.primesLE x = Nat.primesLE (x / 2) ∪ (Finset.Ioc (x / 2) x).filter Nat.Prime := by
        ext p
        simp only [Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
        constructor
        · rintro ⟨hp1, hp2⟩
          by_cases hle : p ≤ x / 2
          · exact Or.inl ⟨hle, hp2⟩
          · exact Or.inr ⟨⟨by omega, hp1⟩, hp2⟩
        · rintro (⟨h1, h2⟩ | ⟨⟨_, h2⟩, h3⟩)
          · exact ⟨by omega, h2⟩
          · exact ⟨h2, h3⟩
      have hDisj : Disjoint (Nat.primesLE (x / 2)) ((Finset.Ioc (x / 2) x).filter Nat.Prime) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have h1 := (Nat.mem_primesLE.mp hp1).1
        have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
        omega
      rw [hIoc, Finset.sum_union hDisj, add_sub_cancel_left]
      dsimp only [f]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      congr 1
      rw [Finset.sum_boole, Finset.filter_filter]
    have hMono := psi_sub_theta_mono (Nat.div_le_self x 2)
    have hAb2' : |∑ p ∈ Nat.primesLE (x / 2), f p| ≤
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 :=
      hAb2.trans (div_le_div_of_nonneg_right (by linarith only [hMono]) hlog2_pos.le)
    rw [← hSub_eq]
    have hTri := (abs_sub _ _).trans (add_le_add hAb1 hAb2')
    have hEqM : (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 +
        (Mψ q + (Chebyshev.psi x - Chebyshev.theta x)) / Real.log 2 = M q := by
      dsimp only [M]; ring
    linarith only [hTri, hEqM]
  · set S := (Finset.Icc 1 Q).filter (fun q => Nat.Coprime q B)
    have hCard_S : (S.card : ℝ) ≤ (Q : ℝ) := by
      have h1 : S.card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hPsiTh : Chebyshev.psi x - Chebyshev.theta x ≤ 2 * √X * L :=
      Chebyshev.psi_sub_theta_le hX1
    have hSumM : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) := by
      have hEq : ∑ q ∈ S, M q =
          (2 / Real.log 2) * (∑ q ∈ S, Mψ q) +
          (2 / Real.log 2) * (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) := by
        dsimp only [M]
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hEq]
      have hPsiTh_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
      have h1 : (S.card : ℝ) * (Chebyshev.psi x - Chebyshev.theta x) ≤ (Q : ℝ) * (2 * √X * L) :=
        mul_le_mul hCard_S hPsiTh hPsiTh_nn (Nat.cast_nonneg Q)
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / Real.log 2 by positivity)
      linarith only [h2]
    have hQ_sqrt : (Q : ℝ) * (2 * √X * L) ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQX : (Q : ℝ) * √X ≤ X ^ (5 / 6 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        calc (Q : ℝ) * X ^ (1 / 2 : ℝ)
            ≤ X ^ (1 / 3 : ℝ) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hQ_le (by positivity)
          _ = X ^ (5 / 6 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      have hL6 : L ≤ L ^ 6 := by
        have hL5_1 : (1 : ℝ) ≤ L ^ 5 := by
          have : (1 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 5
          linarith only [this]
        have : L * 1 ≤ L * L ^ 5 := mul_le_mul_of_nonneg_left hL5_1 hLpos.le
        linarith only [this]
      calc (Q : ℝ) * (2 * √X * L) = 2 * L * ((Q : ℝ) * √X) := by ring
        _ ≤ 2 * L ^ 6 * X ^ (5 / 6 : ℝ) := mul_le_mul (by linarith only [hL6]) hQX (by positivity) (by positivity)
    have hQloglog : (Q : ℝ) * Real.log (Q : ℝ) * L / Real.log 2 ≤
        (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have hQ_56 : (Q : ℝ) ≤ X ^ (5 / 6 : ℝ) := hQ_le.trans
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 / 3 : ℝ) ≤ 5 / 6))
      have hL2_6 : L ^ 2 ≤ L ^ 6 := by
        have hL4_1 : (1 : ℝ) ≤ L ^ 4 := by
          have : (1 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith only [hL4]) 4
          linarith only [this]
        have : L ^ 2 * 1 ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_left hL4_1 (sq_nonneg L)
        linarith only [this]
      have hQL : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ L ^ 6 * X ^ (5 / 6 : ℝ) := by
        have h1 : (Q : ℝ) * Real.log (Q : ℝ) * L ≤ (Q : ℝ) * L * L := by
          have := mul_le_mul_of_nonneg_left hlogQ_le (Nat.cast_nonneg Q)
          exact mul_le_mul_of_nonneg_right this hLpos.le
        have h2 : (Q : ℝ) * L * L = L ^ 2 * (Q : ℝ) := by ring
        have h3 : L ^ 2 * (Q : ℝ) ≤ L ^ 6 * X ^ (5 / 6 : ℝ) :=
          mul_le_mul hL2_6 hQ_56 (Nat.cast_nonneg Q) (by positivity)
        linarith only [h1, h2, h3]
      have hdiv := div_le_div_of_nonneg_right hQL hlog2_pos.le
      have heq : L ^ 6 * X ^ (5 / 6 : ℝ) / Real.log 2 = (1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [hdiv, heq]
    have hSumMψ : ∑ q ∈ S, Mψ q ≤
        4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
        (4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ) := by
      have h1 := hMψ_sum
      have hP_nonneg : 0 ≤ ∑ d ∈ S, P d := Finset.sum_nonneg fun d _ => hP_nn d
      have h2 : (1 + Real.log (Q : ℝ)) ^ 2 * (∑ d ∈ S, P d) ≤
          4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) :=
        mul_le_mul h1logQ_sq hTotalPrim hP_nonneg (by positivity)
      have hExpand : 4 * L ^ 2 * ((C₁ + 32 * V) * L ^ 3 * X * Real.exp (-δ * √L) +
            8 * V * 4 * L ^ 4 * X ^ (5 / 6 : ℝ)) =
          4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L) +
          4 * (8 * V * 4) * L ^ 6 * X ^ (5 / 6 : ℝ) := by ring
      linarith only [h1, h2, hExpand, hQloglog]
    have hBig1 : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hFactor : (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 ≤ Real.exp ((3 * δ / 4) * √L) := hDom1
      have hExpComb : Real.exp ((3 * δ / 4) * √L) * Real.exp (-δ * √L) = Real.exp (-c₂' * √L) := by
        rw [← Real.exp_add]; congr 1; dsimp only [c₂']; ring
      have hMul := mul_le_mul_of_nonneg_right hFactor (show 0 ≤ X * Real.exp (-δ * √L) by positivity)
      have hLhs : (2 / Real.log 2) * (4 * (C₁ + 32 * V) * L ^ 5 * X * Real.exp (-δ * √L)) * 4 =
          (2 / Real.log 2) * 4 * (C₁ + 32 * V) * 4 * L ^ 5 * (X * Real.exp (-δ * √L)) := by ring
      have hRhs : Real.exp ((3 * δ / 4) * √L) * (X * Real.exp (-δ * √L)) = X * Real.exp (-c₂' * √L) := by
        rw [← hExpComb]; ring
      linarith only [hMul, hLhs, hRhs]
    have hBig2 : (2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
        (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ)) ≤
        (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) := by
      have hLhs : ((2 / Real.log 2) * ((4 * (8 * V * 4) + 1 / Real.log 2) * L ^ 6 * X ^ (5 / 6 : ℝ)) +
          (2 / Real.log 2) * (2 * L ^ 6 * X ^ (5 / 6 : ℝ))) * 4 =
          hK2 * L ^ 6 * X ^ (5 / 6 : ℝ) := by dsimp only [hK2]; ring
      linarith only [hDom2, hLhs]
    have hSumM' : ∑ q ∈ S, M q ≤
        (2 / Real.log 2) * (∑ q ∈ S, Mψ q) + (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by
      have : (2 / Real.log 2) * (Q : ℝ) * (2 * √X * L) = (2 / Real.log 2) * ((Q : ℝ) * (2 * √X * L)) := by ring
      linarith only [hSumM, this]
    have hComb := hSumM'.trans (add_le_add (mul_le_mul_of_nonneg_left hSumMψ (by positivity))
      (mul_le_mul_of_nonneg_left hQ_sqrt (by positivity)))
    have hHalf : (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) + (1 / 4 : ℝ) * X * Real.exp (-c₂' * √L) ≤
        1 * X * Real.exp (-c₂' * √L) := by
      have : 0 ≤ X * Real.exp (-c₂' * √L) := by positivity
      linarith only [this]
    linarith only [hComb, hBig1, hBig2, hHalf]

end OMA.R_Green46_green_46_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R1
