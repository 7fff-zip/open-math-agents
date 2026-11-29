import OMAReductions.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2
import Mathlib

-- Proof of Erdos5.erdos_5.variants.goldston_pintz_yildirim.R2.H2
-- Maynard's bounded prime gaps theorem (m = 1) conditional on Bombieri-Vinogradov at any level theta > 0.


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 1: 1D Chebyshev & P-Series Bounds
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- Elementary bound `1 / 2 ≤ log 2` from `log(1/2) ≤ 1/2 - 1`. -/
lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [one_div, Real.log_inv] at h
  linarith

/-- Elementary Chebyshev prime lower bound on `(X, 5X]`: for all `X ≥ 10 ^ 12`,
`Chebyshev.theta (5 * X) - Chebyshev.theta X ≥ X`. -/
lemma theta_five_mul_sub_ge {X : ℕ} (hX : 10 ^ 12 ≤ X) :
    (X : ℝ) ≤ Chebyshev.theta (5 * (X : ℝ)) - Chebyshev.theta (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog2 := half_le_log_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlo_nat := Chebyshev.theta_ge (5 * X)
  have h5X_cast : ((5 * X : ℕ) : ℝ) = 5 * (X : ℝ) := by push_cast; ring
  rw [h5X_cast] at hlo_nat
  have hhi := (Chebyshev.theta_le_psi (X : ℝ)).trans (Chebyshev.psi_le hX1)
  have hX_q : (256 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (256 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have hnat : 256 ^ 4 ≤ X := by omega
      exact_mod_cast hnat
    calc (256 : ℝ) = ((256 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hX14_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hX14_le34 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlog16X : Real.log (16 * (X : ℝ)) ≤ 8 * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 16 * (X : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
    have h16 : (16 * (X : ℝ)) ^ (1 / 4 : ℝ) = 2 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX0.le,
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16] at h1
    linarith
  have he1 : Real.log (5 * (X : ℝ) + 1) ≤ 8 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hle16 : Real.log (5 * (X : ℝ) + 1) ≤ Real.log (16 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have he2 : 2 * Real.sqrt (5 * (X : ℝ)) * Real.log (5 * (X : ℝ)) ≤ 48 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs9 : Real.sqrt (5 * (X : ℝ)) ≤ 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (5 * (X : ℝ)) ≤ Real.sqrt (9 * (X : ℝ)) :=
            Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 9 * Real.sqrt (X : ℝ) := Real.sqrt_mul (by norm_num) (X : ℝ)
        _ = 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
    have hl5 : Real.log (5 * (X : ℝ)) ≤ 8 * (X : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog16X
    have hl5_nn : 0 ≤ Real.log (5 * (X : ℝ)) := Real.log_nonneg (by linarith)
    calc 2 * Real.sqrt (5 * (X : ℝ)) * Real.log (5 * (X : ℝ))
        ≤ 2 * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) * (8 * (X : ℝ) ^ (1 / 4 : ℝ)) := by
          have m1 : 2 * Real.sqrt (5 * (X : ℝ)) ≤ 2 * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) := by linarith
          exact mul_le_mul m1 hl5 hl5_nn (by positivity)
      _ = 48 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 48 * (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
  have he3 : 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ 8 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hlX : Real.log (X : ℝ) ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_rpow_div hX0.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hlX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    calc 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)
        = 2 * (X : ℝ) ^ (1 / 2 : ℝ) * Real.log (X : ℝ) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) * (4 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlX (by positivity)
      _ = 8 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 8 * (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
  have herr64 : 64 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) := by
    have hsplit : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    calc 64 * (X : ℝ) ^ (3 / 4 : ℝ)
        = (1 / 4 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * 256) := by ring
      _ ≤ (1 / 4 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hX_q (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * (X : ℝ) := by rw [hsplit]
  nlinarith

/-- Extract maximal power of a prime `p` from a nonzero natural `r`. -/
lemma exists_prime_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, r ≠ 0 → ∃ e r' : ℕ, ¬ p ∣ r' ∧ r = p ^ e * r' := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr0
    by_cases hpr : p ∣ r
    · have hm_lt : r / p < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr0) hp.one_lt
      have hm_ne : r / p ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hpr) hp.pos).ne'
      obtain ⟨e, r', hnd, heq⟩ := ih (r / p) hm_lt hm_ne
      refine ⟨e + 1, r', hnd, ?_⟩
      calc r = p * (r / p) := (Nat.mul_div_cancel' hpr).symm
        _ = p * (p ^ e * r') := by rw [heq]
        _ = p ^ (e + 1) * r' := by rw [pow_succ']; ring
    · exact ⟨0, r, hpr, by simp⟩

/-- For every squarefree `b ≥ 1`, `(b : ℝ) ^ (3 / 4) ≤ 4 * b.totient`. -/
lemma rpow_three_fourths_le_four_mul_totient {b : ℕ} (hb1 : 1 ≤ b) (hsq : Squarefree b) :
    (b : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * (b.totient : ℝ) := by
  let κ (n : ℕ) : ℝ := (if 2 ∣ n then 2 else 1) * (if 3 ∣ n then 2 else 1)
  suffices hmain : ∀ n : ℕ, 1 ≤ n → Squarefree n → (n : ℝ) ^ (3 / 4 : ℝ) ≤ κ n * (n.totient : ℝ) by
    have hκ4 : κ b ≤ 4 := by
      dsimp [κ]
      split_ifs <;> norm_num
    exact (hmain b hb1 hsq).trans (mul_le_mul_of_nonneg_right hκ4 (Nat.cast_nonneg _))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hnsq
    by_cases hgt : 1 < n
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hn_eq : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hnsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hnp_m : ¬ p ∣ m := by
        intro hpm
        obtain ⟨u, hu⟩ := hpm
        exact hp.not_isUnit (hnsq p ⟨u, by rw [← hn_eq, hu]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnp_m
      have ihm := ih m hm_lt hm1 hm_sq
      have htot : (n.totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (m.totient : ℝ) := by
        rw [← hn_eq, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul]
      have hpow_split : (n : ℝ) ^ (3 / 4 : ℝ) = (p : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← hn_eq, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg m)]
      rw [hpow_split, htot]
      by_cases hp5 : 5 ≤ p
      · have hp2_ne : p ≠ 2 := by omega
        have hp3_ne : p ≠ 3 := by omega
        have h2_iff : (2 ∣ n) ↔ (2 ∣ m) := by
          rw [← hn_eq]
          refine ⟨fun h => (Nat.prime_two.dvd_mul.mp h).resolve_left ?_, fun h => dvd_mul_of_dvd_right h p⟩
          intro h2
          exact hp2_ne ((hp.dvd_iff_eq (by norm_num)).mp h2)
        have h3_iff : (3 ∣ n) ↔ (3 ∣ m) := by
          rw [← hn_eq]
          refine ⟨fun h => (Nat.prime_three.dvd_mul.mp h).resolve_left ?_, fun h => dvd_mul_of_dvd_right h p⟩
          intro h3
          exact hp3_ne ((hp.dvd_iff_eq (by norm_num)).mp h3)
        have hκ_eq : κ n = κ m := by dsimp [κ]; simp [h2_iff, h3_iff]
        have hp_rpow : (p : ℝ) ^ (3 / 4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
          have hp4 : (p : ℝ) ^ (3 : ℕ) ≤ ((p - 1 : ℕ) : ℝ) ^ (4 : ℕ) := by
            have hp_nat : p ^ 3 ≤ (p - 1) ^ 4 := by
              obtain ⟨d, hp_eq⟩ : ∃ d, p = d + 5 := ⟨p - 5, by omega⟩
              rw [hp_eq, show d + 5 - 1 = d + 4 by omega]
              calc (d + 5) ^ 3 = d ^ 3 + 15 * d ^ 2 + 75 * d + 125 := by ring
                _ ≤ d ^ 4 + 16 * d ^ 3 + 96 * d ^ 2 + 256 * d + 256 := by
                    have hd3 : 0 ≤ d ^ 3 := Nat.zero_le _
                    have hd4 : 0 ≤ d ^ 4 := Nat.zero_le _
                    have hd2 : 0 ≤ d ^ 2 := Nat.zero_le _
                    omega
                _ = (d + 4) ^ 4 := by ring
            exact_mod_cast hp_nat
          calc (p : ℝ) ^ (3 / 4 : ℝ) = ((p : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num
            _ ≤ (((p - 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hp4 (by norm_num)
            _ = ((p - 1 : ℕ) : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        rw [hκ_eq]
        calc (p : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)
            ≤ ((p - 1 : ℕ) : ℝ) * (κ m * (m.totient : ℝ)) :=
              mul_le_mul hp_rpow ihm (by positivity) (Nat.cast_nonneg _)
          _ = κ m * (((p - 1 : ℕ) : ℝ) * (m.totient : ℝ)) := by ring
      · have hp2 : 2 ≤ p := hp.two_le
        interval_cases p
        · have h2n : 2 ∣ n := hp_dvd
          have h2m : ¬ 2 ∣ m := hnp_m
          have h3_iff : (3 ∣ n) ↔ (3 ∣ m) := by
            rw [← hn_eq]
            exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).resolve_left (by decide),
              fun h => dvd_mul_of_dvd_right h 2⟩
          have hκ_eq : κ n = 2 * κ m := by dsimp [κ]; simp [h2n, h2m, h3_iff]
          have h2_rpow : ((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              _ = 2 := Real.rpow_one 2
          rw [hκ_eq]
          calc ((2 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)
              ≤ 2 * (κ m * (m.totient : ℝ)) :=
                mul_le_mul h2_rpow ihm (by positivity) zero_le_two
            _ = 2 * κ m * (((2 - 1 : ℕ) : ℝ) * (m.totient : ℝ)) := by norm_num; ring
        · have h3n : 3 ∣ n := hp_dvd
          have h3m : ¬ 3 ∣ m := hnp_m
          have h2_iff : (2 ∣ n) ↔ (2 ∣ m) := by
            rw [← hn_eq]
            exact ⟨fun h => (Nat.prime_two.dvd_mul.mp h).resolve_left (by decide),
              fun h => dvd_mul_of_dvd_right h 3⟩
          have hκ_eq : κ n = 2 * κ m := by dsimp [κ]; simp [h3n, h3m, h2_iff]
          have h3_rpow : ((3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
            calc (3 : ℝ) ^ (3 / 4 : ℝ) = ((3 : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ ((4 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
              _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [hκ_eq]
          calc ((3 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ)
              ≤ 4 * (κ m * (m.totient : ℝ)) :=
                mul_le_mul h3_rpow ihm (by positivity) (by norm_num)
            _ = 2 * κ m * (((3 - 1 : ℕ) : ℝ) * (m.totient : ℝ)) := by norm_num; ring
        · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · have hn_one : n = 1 := by omega
      subst hn_one
      dsimp [κ]; norm_num

lemma sum_Ico_sub_succ (f : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ m ∈ Ico 1 N, (f m - f (m + 1)) = f 1 - f N := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

/-- Convergent p-series bound `∑_{n = 1}^N n ^ (-5/4) ≤ 5`. -/
lemma sum_rpow_neg_five_fourths_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 5 := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hsplit : Icc 1 N = insert 1 (Ico 2 (N + 1)) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    rw [hsplit, sum_insert (by simp)]
    simp only [Nat.cast_one, Real.one_rpow]
    have hstep : ∀ n ∈ Ico 2 (N + 1),
        (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
      intro n hn
      have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
      let a : ℝ := ((n - 1 : ℕ) : ℝ)
      let b : ℝ := (n : ℝ)
      have ha_pos : 0 < a := by dsimp [a]; exact_mod_cast (show 0 < n - 1 by omega)
      have hab : a < b := by dsimp [a, b]; exact_mod_cast (show n - 1 < n by omega)
      have hba : b - a = 1 := by dsimp [a, b]; rw [Nat.cast_sub (by omega)]; ring
      let g : ℝ → ℝ := fun t => -4 * t ^ (-(1 / 4 : ℝ))
      have hcont : ContinuousOn g (Set.Icc a b) := by
        refine ContinuousOn.const_mul (ContinuousOn.rpow_const continuousOn_id ?_) (-4)
        intro x hx; left; exact (lt_of_lt_of_le ha_pos hx.1).ne'
      have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt g (x ^ (-(5 / 4 : ℝ))) x := by
        intro x hx
        have hx0 : 0 < x := lt_trans ha_pos hx.1
        have hd := (Real.hasDerivAt_rpow_const (x := x) (p := -(1 / 4 : ℝ)) (Or.inl hx0.ne')).const_mul (-4)
        have heq : -4 * (-(1 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ) - 1)) = x ^ (-(5 / 4 : ℝ)) := by
          rw [show (-(1 / 4 : ℝ) - 1) = -(5 / 4 : ℝ) by norm_num]
          ring
        exact heq ▸ hd
      obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope g (fun x => x ^ (-(5 / 4 : ℝ))) hab hcont hderiv
      have hc_le : b ^ (-(5 / 4 : ℝ)) ≤ c ^ (-(5 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans ha_pos hc.1) hc.2.le (by norm_num)
      rw [hba, div_one] at hval
      have hg_diff : g b - g a = 4 * (a ^ (-(1 / 4 : ℝ)) - b ^ (-(1 / 4 : ℝ))) := by dsimp [g]; ring
      linarith
    have htel : ∑ n ∈ Ico 2 (N + 1),
          (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) =
        4 * (1 - (N : ℝ) ^ (-(1 / 4 : ℝ))) := by
      have hrew : ∑ n ∈ Ico 2 (N + 1),
            (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) =
          ∑ m ∈ Ico 1 N, (4 * (m : ℝ) ^ (-(1 / 4 : ℝ)) - 4 * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
        refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; have := mem_Ico.mp hn; exact mem_Ico.mpr ⟨by omega, by omega⟩
        · intro n₁ hn₁ n₂ hn₂ heq; have := mem_Ico.mp hn₁; have := mem_Ico.mp hn₂; omega
        · intro m hm; have := mem_Ico.mp hm; exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; have := mem_Ico.mp hn
          have hsub : n - 1 + 1 = n := by omega
          rw [hsub]; ring
      rw [hrew, sum_Ico_sub_succ (fun m : ℕ => 4 * (m : ℝ) ^ (-(1 / 4 : ℝ))) hN1]
      simp only [Nat.cast_one, Real.one_rpow]
      ring
    calc 1 + ∑ n ∈ Ico 2 (N + 1), (n : ℝ) ^ (-(5 / 4 : ℝ))
        ≤ 1 + ∑ n ∈ Ico 2 (N + 1),
            (4 * (((n - 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - (n : ℝ) ^ (-(1 / 4 : ℝ)))) :=
          add_le_add le_rfl (sum_le_sum hstep)
      _ = 1 + 4 * (1 - (N : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [htel]
      _ ≤ 5 := by
          have hnn : 0 ≤ (N : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
          linarith

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 1b: Squarefree Coprime Totient Sum & 1D Sieve Integrals
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- Active support of squarefree coprime pairs `(a, b)` with `a * b^2 ∣ n`. -/
def S_ab (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter
    (fun ab => ab.1 * ab.2 ^ 2 ∣ n ∧ Squarefree ab.1 ∧ Squarefree ab.2 ∧ Nat.Coprime ab.1 ab.2)

/-- Auxiliary kernel `h_pair(a, b)` for `1_{Squarefree} · (id / φ)`. -/
noncomputable def h_pair (a b : ℕ) : ℝ :=
  if Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b then
    ((μ b : ℝ) * (b : ℝ)) / ((a.totient : ℝ) * (b.totient : ℝ))
  else 0

lemma mem_S_ab_iff {n a b : ℕ} (hn : n ≠ 0) :
    (a, b) ∈ S_ab n ↔ a * b ^ 2 ∣ n ∧ Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b := by
  unfold S_ab
  simp only [mem_filter, mem_product, Nat.mem_divisors]
  refine ⟨fun h => h.2, fun ⟨hdvd, hsa, hsb, hcop⟩ => ⟨⟨⟨?_, hn⟩, ⟨?_, hn⟩⟩, hdvd, hsa, hsb, hcop⟩⟩
  · exact dvd_trans ⟨b ^ 2, rfl⟩ hdvd
  · have hb1 : b ∣ a * b ^ 2 := ⟨a * b, by ring⟩
    exact dvd_trans hb1 hdvd

lemma h_pair_one_one : h_pair 1 1 = 1 := by
  unfold h_pair
  rw [if_pos ⟨squarefree_one, squarefree_one, Nat.coprime_one_left 1⟩]
  simp

lemma h_pair_mul_prime_left {p a b : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) :
    h_pair (p * a) b = (1 / ((p - 1 : ℕ) : ℝ)) * h_pair a b := by
  unfold h_pair
  have hcopa : Nat.Coprime p a := hp.coprime_iff_not_dvd.mpr hpa
  have hcopb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
  have hsq_iff : Squarefree (p * a) ↔ Squarefree a := by
    rw [Nat.squarefree_mul hcopa]
    exact ⟨fun h => h.2, fun h => ⟨hp.squarefree, h⟩⟩
  have hcop_iff : Nat.Coprime (p * a) b ↔ Nat.Coprime a b := by
    rw [Nat.coprime_mul_iff_left]
    exact ⟨fun h => h.2, fun h => ⟨hcopb, h⟩⟩
  by_cases hcond : Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b
  · rw [if_pos ⟨hsq_iff.mpr hcond.1, hcond.2.1, hcop_iff.mpr hcond.2.2⟩, if_pos hcond]
    rw [Nat.totient_mul hcopa, Nat.totient_prime hp, Nat.cast_mul]
    ring
  · have hcond' : ¬ (Squarefree (p * a) ∧ Squarefree b ∧ Nat.Coprime (p * a) b) :=
      fun hc => hcond ⟨hsq_iff.mp hc.1, hc.2.1, hcop_iff.mp hc.2.2⟩
    rw [if_neg hcond', if_neg hcond, mul_zero]

lemma h_pair_mul_prime_right {p a b : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) :
    h_pair a (p * b) = (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) * h_pair a b := by
  unfold h_pair
  have hcopa : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hcopb : Nat.Coprime p b := hp.coprime_iff_not_dvd.mpr hpb
  have hsq_iff : Squarefree (p * b) ↔ Squarefree b := by
    rw [Nat.squarefree_mul hcopb]
    exact ⟨fun h => h.2, fun h => ⟨hp.squarefree, h⟩⟩
  have hcop_iff : Nat.Coprime a (p * b) ↔ Nat.Coprime a b := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨fun h => h.2, fun h => ⟨hcopa, h⟩⟩
  by_cases hcond : Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b
  · have hsq_pb : Squarefree (p * b) := hsq_iff.mpr hcond.2.1
    rw [if_pos ⟨hcond.1, hsq_pb, hcop_iff.mpr hcond.2.2⟩, if_pos hcond]
    have hb_ne0 : b ≠ 0 := fun hb0 => not_squarefree_zero (hb0 ▸ hcond.2.1)
    have hmu_pb : (μ (p * b) : ℝ) = -(μ b : ℝ) := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_pb,
        ArithmeticFunction.moebius_apply_of_squarefree hcond.2.1,
        ArithmeticFunction.cardFactors_mul hp.ne_zero hb_ne0,
        ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      push_cast; ring
    rw [hmu_pb, Nat.totient_mul hcopb, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul]
    ring
  · have hcond' : ¬ (Squarefree a ∧ Squarefree (p * b) ∧ Nat.Coprime a (p * b)) :=
      fun hc => hcond ⟨hc.1, hsq_iff.mp hc.2.1, hcop_iff.mp hc.2.2⟩
    rw [if_neg hcond', if_neg hcond, mul_zero]

lemma not_dvd_of_mem_S_ab {m p a b : ℕ} (hm : m ≠ 0) (hpm : ¬ p ∣ m) (hab : (a, b) ∈ S_ab m) :
    ¬ p ∣ a ∧ ¬ p ∣ b := by
  have hdvd := (mem_S_ab_iff hm).mp hab
  refine ⟨fun hpa => hpm (dvd_trans hpa (dvd_trans ⟨b ^ 2, rfl⟩ hdvd.1)),
    fun hpb => hpm (dvd_trans hpb (dvd_trans ⟨a * b, by ring⟩ hdvd.1))⟩

/-- Polymorphic 3-way decomposition of `∑ ab ∈ S_ab (p^e * m), Φ ab.1 ab.2` (`p ∤ m`, `e ≥ 1`). -/
lemma sum_S_ab_prime_pow_mul (Φ : ℕ → ℕ → ℝ) {p e m : ℕ}
    (hp : p.Prime) (he : 1 ≤ e) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    ∑ ab ∈ S_ab (p ^ e * m), Φ ab.1 ab.2 =
      (∑ ab ∈ S_ab m, Φ ab.1 ab.2) +
      (∑ ab ∈ S_ab m, Φ (p * ab.1) ab.2) +
      (if 2 ≤ e then ∑ ab ∈ S_ab m, Φ ab.1 (p * ab.2) else 0) := by
  classical
  have hm0 : m ≠ 0 := by omega
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hn0 : p ^ e * m ≠ 0 := Nat.mul_ne_zero hpe_pos.ne' hm0
  let f1 : ℕ × ℕ → ℕ × ℕ := fun ab => (p * ab.1, ab.2)
  let f2 : ℕ × ℕ → ℕ × ℕ := fun ab => (ab.1, p * ab.2)
  have hf1_inj : Function.Injective f1 := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp [f1] at h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hf2_inj : Function.Injective f2 := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    dsimp [f2] at h
    exact Prod.ext (Prod.mk.inj h).1 (Nat.eq_of_mul_eq_mul_left hp.pos (Prod.mk.inj h).2)
  let A0 := S_ab m
  let A1 := (S_ab m).image f1
  let A2 : Finset (ℕ × ℕ) := if 2 ≤ e then (S_ab m).image f2 else ∅
  have hdisj01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h0 h1
    obtain ⟨⟨a', b'⟩, _, heq⟩ := mem_image.mp h1
    have hpa : p ∣ a := ⟨a', (congrArg Prod.fst heq).symm⟩
    exact (not_dvd_of_mem_S_ab hm0 hpm h0).1 hpa
  have hdisj02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h0 h2
    by_cases he2 : 2 ≤ e
    · simp only [A2, if_pos he2, mem_image] at h2
      obtain ⟨⟨a', b'⟩, _, heq⟩ := h2
      have hpb : p ∣ b := ⟨b', (congrArg Prod.snd heq).symm⟩
      exact (not_dvd_of_mem_S_ab hm0 hpm h0).2 hpb
    · simp [A2, he2] at h2
  have hdisj12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    by_cases he2 : 2 ≤ e
    · simp only [A2, if_pos he2, mem_image] at h2
      obtain ⟨⟨a₁, b₁⟩, h1m, heq1⟩ := mem_image.mp h1
      obtain ⟨⟨a₂, b₂⟩, _, heq2⟩ := h2
      have hpb1 : p ∣ b₁ := by
        have hb_eq : b₁ = p * b₂ := (congrArg Prod.snd heq1).trans (congrArg Prod.snd heq2).symm
        exact ⟨b₂, hb_eq⟩
      exact (not_dvd_of_mem_S_ab hm0 hpm h1m).2 hpb1
    · simp [A2, he2] at h2
  have hunion : S_ab (p ^ e * m) = (A0 ∪ A1) ∪ A2 := by
    ext ⟨a, b⟩
    simp only [mem_union]
    constructor
    · intro hab
      obtain ⟨hdvd, hsa, hsb, hcop⟩ := (mem_S_ab_iff hn0).mp hab
      by_cases hpa : p ∣ a
      · have hnpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
        obtain ⟨a', rfl⟩ := hpa
        have hnpa' : ¬ p ∣ a' := fun ⟨u, hu⟩ =>
          hp.not_isUnit (hsa p ⟨u, by rw [hu]; ring⟩)
        have hsa' : Squarefree a' := hsa.squarefree_of_dvd (dvd_mul_left a' p)
        have hcop' : Nat.Coprime a' b := (Nat.coprime_mul_iff_left.mp hcop).2
        have hcop_ab_p : Nat.Coprime (a' * b ^ 2) p :=
          (hp.coprime_iff_not_dvd.mpr hnpa').symm.mul_left ((hp.coprime_iff_not_dvd.mpr hnpb).symm.pow_left 2)
        have hdvd_m : a' * b ^ 2 ∣ m := by
          have hexp : p ^ e * m = p * (p ^ (e - 1) * m) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel he]
          have hdvd1 : p * (a' * b ^ 2) ∣ p * (p ^ (e - 1) * m) := by
            simpa [hexp, mul_assoc] using hdvd
          have hdvd2 : a' * b ^ 2 ∣ p ^ (e - 1) * m := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd1
          exact (hcop_ab_p.pow_right (e - 1)).dvd_of_dvd_mul_left hdvd2
        left; right
        exact mem_image.mpr ⟨(a', b), (mem_S_ab_iff hm0).mpr ⟨hdvd_m, hsa', hsb, hcop'⟩, rfl⟩
      · by_cases hpb : p ∣ b
        · obtain ⟨b', rfl⟩ := hpb
          have hnpb' : ¬ p ∣ b' := fun ⟨u, hu⟩ =>
            hp.not_isUnit (hsb p ⟨u, by rw [hu]; ring⟩)
          have hsb' : Squarefree b' := hsb.squarefree_of_dvd (dvd_mul_left b' p)
          have hcop' : Nat.Coprime a b' := (Nat.coprime_mul_iff_right.mp hcop).2
          have he2 : 2 ≤ e := by
            by_contra! hlt
            have he1 : e = 1 := by omega
            subst he1
            have hp2_ab : p * p ∣ a * (p * b') ^ 2 := ⟨a * b' ^ 2, by ring⟩
            have hp2_dvd : p * p ∣ p * m := dvd_trans hp2_ab (by simpa [pow_one] using hdvd)
            have hp_dvd_m : p ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos hp2_dvd
            exact hpm hp_dvd_m
          have hcop_ab_p : Nat.Coprime (a * b' ^ 2) p :=
            (hp.coprime_iff_not_dvd.mpr hpa).symm.mul_left ((hp.coprime_iff_not_dvd.mpr hnpb').symm.pow_left 2)
          have hdvd_m : a * b' ^ 2 ∣ m := by
            have hexp : p ^ e * m = (p * p) * (p ^ (e - 2) * m) := by
              calc p ^ e * m = p ^ (2 + (e - 2)) * m := by rw [Nat.add_sub_of_le he2]
                _ = (p * p) * (p ^ (e - 2) * m) := by rw [pow_add, sq]; ring
            have hdvd1 : (p * p) * (a * b' ^ 2) ∣ (p * p) * (p ^ (e - 2) * m) := by
              have hl : a * (p * b') ^ 2 = (p * p) * (a * b' ^ 2) := by ring
              rw [← hl, ← hexp]
              exact hdvd
            have hdvd2 : a * b' ^ 2 ∣ p ^ (e - 2) * m :=
              Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hp.pos) hdvd1
            exact (hcop_ab_p.pow_right (e - 2)).dvd_of_dvd_mul_left hdvd2
          right
          simp only [A2, if_pos he2]
          exact mem_image.mpr ⟨(a, b'), (mem_S_ab_iff hm0).mpr ⟨hdvd_m, hsa, hsb', hcop'⟩, rfl⟩
        · have hcop_ab_pe : Nat.Coprime (a * b ^ 2) (p ^ e) :=
            ((hp.coprime_iff_not_dvd.mpr hpa).symm.mul_left
              ((hp.coprime_iff_not_dvd.mpr hpb).symm.pow_left 2)).pow_right e
          have hdvd_m : a * b ^ 2 ∣ m := hcop_ab_pe.dvd_of_dvd_mul_left hdvd
          left; left
          exact (mem_S_ab_iff hm0).mpr ⟨hdvd_m, hsa, hsb, hcop⟩
    · rintro ((h0 | h1) | h2)
      · obtain ⟨hdvd_m, hsa, hsb, hcop⟩ := (mem_S_ab_iff hm0).mp h0
        exact (mem_S_ab_iff hn0).mpr ⟨dvd_mul_of_dvd_right hdvd_m (p ^ e), hsa, hsb, hcop⟩
      · obtain ⟨⟨a', b'⟩, h1m, heq⟩ := mem_image.mp h1
        dsimp [f1] at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hdvd_m, hsa', hsb', hcop'⟩ := (mem_S_ab_iff hm0).mp h1m
        obtain ⟨hnpa', hnpb'⟩ := not_dvd_of_mem_S_ab hm0 hpm h1m
        have hsa : Squarefree (p * a') :=
          (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnpa')).mpr ⟨hp.squarefree, hsa'⟩
        have hcop : Nat.Coprime (p * a') b' :=
          Nat.coprime_mul_iff_left.mpr ⟨hp.coprime_iff_not_dvd.mpr hnpb', hcop'⟩
        have hdvd : (p * a') * b' ^ 2 ∣ p ^ e * m := by
          have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
          rw [mul_assoc]
          exact mul_dvd_mul hp_pe hdvd_m
        exact (mem_S_ab_iff hn0).mpr ⟨hdvd, hsa, hsb', hcop⟩
      · by_cases he2 : 2 ≤ e
        · simp only [A2, if_pos he2] at h2
          obtain ⟨⟨a', b'⟩, h2m, heq⟩ := mem_image.mp h2
          dsimp [f2] at heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          obtain ⟨hdvd_m, hsa', hsb', hcop'⟩ := (mem_S_ab_iff hm0).mp h2m
          obtain ⟨hnpa', hnpb'⟩ := not_dvd_of_mem_S_ab hm0 hpm h2m
          have hsb : Squarefree (p * b') :=
            (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnpb')).mpr ⟨hp.squarefree, hsb'⟩
          have hcop : Nat.Coprime a' (p * b') :=
            Nat.coprime_mul_iff_right.mpr ⟨(hp.coprime_iff_not_dvd.mpr hnpa').symm, hcop'⟩
          have hdvd : a' * (p * b') ^ 2 ∣ p ^ e * m := by
            have hp2_pe : p ^ 2 ∣ p ^ e := pow_dvd_pow p he2
            calc a' * (p * b') ^ 2 = p ^ 2 * (a' * b' ^ 2) := by ring
              _ ∣ p ^ e * m := mul_dvd_mul hp2_pe hdvd_m
          exact (mem_S_ab_iff hn0).mpr ⟨hdvd, hsa', hsb, hcop⟩
        · simp [A2, he2] at h2
  rw [hunion, sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩), sum_union hdisj01]
  have hs1 : ∑ ab ∈ A1, Φ ab.1 ab.2 = ∑ ab ∈ S_ab m, Φ (p * ab.1) ab.2 := by
    dsimp [A1, f1]
    exact sum_image fun x _ y _ h => hf1_inj h
  have hs2 : ∑ ab ∈ A2, Φ ab.1 ab.2 = if 2 ≤ e then ∑ ab ∈ S_ab m, Φ ab.1 (p * ab.2) else 0 := by
    by_cases he2 : 2 ≤ e
    · simp only [A2, if_pos he2, f2]
      exact sum_image fun x _ y _ h => hf2_inj h
    · simp [A2, he2]
  rw [hs1, hs2]

/-- Universal convolution identity: `∑_{(a, b) ∈ S_ab r} h_pair(a, b) = 1_{Squarefree r} · r / φ(r)`. -/
lemma sum_S_ab_h_pair :
    ∀ r : ℕ, 1 ≤ r →
      (∑ ab ∈ S_ab r, h_pair ab.1 ab.2) =
        if Squarefree r then (r : ℝ) / (r.totient : ℝ) else 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr1
    by_cases hgt : 1 < r
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      obtain ⟨e, m, hpm, hr_eq⟩ := exists_prime_pow_mul_not_dvd hp r (by omega)
      have he1 : 1 ≤ e := by
        by_contra! he0
        have hez : e = 0 := by omega
        rw [hez, pow_zero, one_mul] at hr_eq
        exact hpm (hr_eq ▸ Nat.minFac_dvd r)
      have hm1 : 1 ≤ m := by
        by_contra! hm0
        have hmz : m = 0 := by omega
        rw [hmz, mul_zero] at hr_eq
        omega
      have hm_lt : m < r := by
        have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right hpe_gt1 hm1
          _ = r := hr_eq.symm
      have ihm := ih m hm_lt hm1
      rw [hr_eq, sum_S_ab_prime_pow_mul h_pair hp he1 hm1 hpm]
      have hs_left : ∑ ab ∈ S_ab m, h_pair (p * ab.1) ab.2 =
          (1 / ((p - 1 : ℕ) : ℝ)) * ∑ ab ∈ S_ab m, h_pair ab.1 ab.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun ab hab => ?_
        obtain ⟨hnpa, hnpb⟩ := not_dvd_of_mem_S_ab (by omega) hpm hab
        exact h_pair_mul_prime_left hp hnpa hnpb
      have hs_right : (if 2 ≤ e then ∑ ab ∈ S_ab m, h_pair ab.1 (p * ab.2) else 0) =
          (if 2 ≤ e then -((p : ℝ) / ((p - 1 : ℕ) : ℝ)) else 0) *
            ∑ ab ∈ S_ab m, h_pair ab.1 ab.2 := by
        split_ifs with he2
        · rw [mul_sum]
          refine sum_congr rfl fun ab hab => ?_
          obtain ⟨hnpa, hnpb⟩ := not_dvd_of_mem_S_ab (by omega) hpm hab
          exact h_pair_mul_prime_right hp hnpa hnpb
        · simp
      rw [hs_left, hs_right]
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
      have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
      by_cases he2 : 2 ≤ e
      · rw [if_pos he2]
        have hnot_sq : ¬ Squarefree (p ^ e * m) := by
          intro hsq
          have hp2_dvd : p * p ∣ p ^ e * m :=
            dvd_mul_of_dvd_left (by simpa [sq] using pow_dvd_pow p he2) m
          exact hp.not_isUnit (hsq p hp2_dvd)
        rw [if_neg hnot_sq]
        have hcancel : (1 : ℝ) + (1 / ((p - 1 : ℕ) : ℝ)) + (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) = 0 := by
          have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := hpm1_pos.ne'
          field_simp [hne]
          rw [hpm1_eq]
          ring
        calc (∑ ab ∈ S_ab m, h_pair ab.1 ab.2) +
              1 / ((p - 1 : ℕ) : ℝ) * (∑ ab ∈ S_ab m, h_pair ab.1 ab.2) +
              -((p : ℝ) / ((p - 1 : ℕ) : ℝ)) * (∑ ab ∈ S_ab m, h_pair ab.1 ab.2)
            = ((1 : ℝ) + (1 / ((p - 1 : ℕ) : ℝ)) + (-((p : ℝ) / ((p - 1 : ℕ) : ℝ)))) *
                (∑ ab ∈ S_ab m, h_pair ab.1 ab.2) := by ring
          _ = 0 := by rw [hcancel, zero_mul]
      · rw [if_neg he2]
        have he_one : e = 1 := by omega
        subst he_one
        simp only [pow_one, zero_mul, add_zero]
        have hcop_pm' : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hpm
        have hsq_iff : Squarefree (p * m) ↔ Squarefree m := by
          rw [Nat.squarefree_mul hcop_pm']
          exact ⟨fun h => h.2, fun h => ⟨hp.squarefree, h⟩⟩
        rw [ihm]
        by_cases hsqm : Squarefree m
        · rw [if_pos (hsq_iff.mpr hsqm), if_pos hsqm]
          rw [Nat.totient_mul hcop_pm', Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul]
          have hne1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := hpm1_pos.ne'
          have hne2 : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
          field_simp [hne1, hne2]
          rw [hpm1_eq]
          ring
        · rw [if_neg (mt hsq_iff.mp hsqm), if_neg hsqm]
          ring
    · have hr_one : r = 1 := by omega
      subst hr_one
      have hS1 : S_ab 1 = {(1, 1)} := by
        ext ⟨a, b⟩
        rw [mem_S_ab_iff one_ne_zero]
        simp only [mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hdvd, _, _, _⟩
          have ha1 : a = 1 := Nat.eq_one_of_dvd_one (dvd_trans ⟨b ^ 2, rfl⟩ hdvd)
          subst ha1
          have hb1 : b = 1 := Nat.eq_one_of_dvd_one (dvd_trans ⟨b, by ring⟩ hdvd)
          exact ⟨rfl, hb1⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨by norm_num, squarefree_one, squarefree_one, Nat.coprime_one_left 1⟩
      rw [hS1, sum_singleton, h_pair_one_one, if_pos squarefree_one]
      simp

/-- Exact finite Euler-1 identity: for any squarefree `Q ≥ 1`,
`∑_{(a, b) ∈ S_ab (Q^2)} h_pair(a, b) / (a * b^2) = 1`. -/
lemma sum_S_ab_sq_div_eq_one :
    ∀ Q : ℕ, 1 ≤ Q → Squarefree Q →
      (∑ ab ∈ S_ab (Q ^ 2), h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) = 1 := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    intro hQ1 hQsq
    by_cases hgt : 1 < Q
    · let p := Q.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ Q := Nat.minFac_dvd Q
      let m := Q / p
      have hQ_eq : p * m = Q := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hQ1 hp_dvd) hp.pos
      have hm_lt : m < Q := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hQsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
        hp.not_isUnit (hQsq p ⟨u, by rw [← hQ_eq, hu]; ring⟩)
      have hpm2 : ¬ p ∣ m ^ 2 := fun h => hpm (hp.dvd_of_dvd_pow h)
      have hm2_ge1 : 1 ≤ m ^ 2 := Nat.pow_pos hm1
      have hQ2_eq : Q ^ 2 = p ^ 2 * m ^ 2 := by rw [← hQ_eq]; ring
      rw [hQ2_eq, sum_S_ab_prime_pow_mul
        (fun a b => h_pair a b / ((a : ℝ) * (b : ℝ) ^ 2)) hp (by norm_num) hm2_ge1 hpm2]
      rw [if_pos (by norm_num : 2 ≤ 2)]
      have hs1 : ∑ ab ∈ S_ab (m ^ 2), h_pair (p * ab.1) ab.2 / (((p * ab.1 : ℕ) : ℝ) * (ab.2 : ℝ) ^ 2) =
          (1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) *
            ∑ ab ∈ S_ab (m ^ 2), h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun ab hab => ?_
        obtain ⟨hnpa, hnpb⟩ := not_dvd_of_mem_S_ab (by positivity) hpm2 hab
        rw [h_pair_mul_prime_left hp hnpa hnpb, Nat.cast_mul]
        ring
      have hs2 : ∑ ab ∈ S_ab (m ^ 2), h_pair ab.1 (p * ab.2) / ((ab.1 : ℝ) * ((p * ab.2 : ℕ) : ℝ) ^ 2) =
          (-(1 / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))) *
            ∑ ab ∈ S_ab (m ^ 2), h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun ab hab => ?_
        obtain ⟨hnpa, hnpb⟩ := not_dvd_of_mem_S_ab (by positivity) hpm2 hab
        rw [h_pair_mul_prime_right hp hnpa hnpb, Nat.cast_mul]
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        field_simp [hp_ne]
      rw [hs1, hs2, ih m hm_lt hm1 hm_sq]
      ring
    · have hQ_one : Q = 1 := by omega
      subst hQ_one
      norm_num
      have hS1 : S_ab 1 = {(1, 1)} := by
        ext ⟨a, b⟩
        rw [mem_S_ab_iff one_ne_zero]
        simp only [mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hdvd, _, _, _⟩ => ?_, fun ⟨ha, hb⟩ => ?_⟩
        · have ha1 : a = 1 := Nat.eq_one_of_dvd_one (dvd_trans ⟨b ^ 2, rfl⟩ hdvd)
          subst ha1
          exact ⟨rfl, Nat.eq_one_of_dvd_one (dvd_trans ⟨b, by ring⟩ hdvd)⟩
        · subst ha; subst hb
          exact ⟨by norm_num, squarefree_one, squarefree_one, Nat.coprime_one_left 1⟩
      rw [hS1, sum_singleton, h_pair_one_one]
      norm_num

/-- Uniform bound `∑_{a = 1}^K ∑_{b = 1}^K |h_pair a b| / (a * b^2)^(3/4) ≤ 400`. -/
lemma sum_abs_h_pair_div_rpow_le (K : ℕ) :
    ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K,
      |h_pair a b| / (((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ)) ≤ 400 := by
  have hpt : ∀ a ∈ Icc 1 K, ∀ b ∈ Icc 1 K,
      |h_pair a b| / (((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ)) ≤
        (4 * (a : ℝ) ^ (-(5 / 4 : ℝ))) * (4 * (b : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro a ha b hb
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
    unfold h_pair
    by_cases hcond : Squarefree a ∧ Squarefree b ∧ Nat.Coprime a b
    · have hden_pos : (0 : ℝ) < (a.totient : ℝ) * (b.totient : ℝ) :=
        mul_pos (by exact_mod_cast Nat.totient_pos.mpr ha1) (by exact_mod_cast Nat.totient_pos.mpr hb1)
      have habs_h : |((μ b : ℝ) * (b : ℝ)) / ((a.totient : ℝ) * (b.totient : ℝ))| =
          (b : ℝ) / ((a.totient : ℝ) * (b.totient : ℝ)) := by
        rw [abs_div, abs_mul, abs_of_pos hb0, abs_of_pos hden_pos, ← Int.cast_abs,
          ArithmeticFunction.abs_moebius_eq_one_of_squarefree hcond.2.1, Int.cast_one, one_mul]
      rw [if_pos hcond, habs_h]
      have hsplit_rpow : ((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ) =
          (a : ℝ) ^ (3 / 4 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_natCast (b : ℝ) 2,
          ← Real.rpow_mul hb0.le]
        norm_num
      rw [hsplit_rpow]
      have ha_tot : (a : ℝ) ^ (1 / 2 : ℝ) ≤ 4 * (a.totient : ℝ) := by
        calc (a : ℝ) ^ (1 / 2 : ℝ) ≤ (a : ℝ) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ha1) (by norm_num)
          _ ≤ 4 * (a.totient : ℝ) := rpow_three_fourths_le_four_mul_totient ha1 hcond.1
      have hb_tot : (b : ℝ) ^ (3 / 4 : ℝ) ≤ 4 * (b.totient : ℝ) :=
        rpow_three_fourths_le_four_mul_totient hb1 hcond.2.1
      have ha_term : 1 / ((a.totient : ℝ) * (a : ℝ) ^ (3 / 4 : ℝ)) ≤ 4 * (a : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [show (a : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / ((a : ℝ) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (3 / 4 : ℝ)) by
          rw [← Real.rpow_add ha0, Real.rpow_neg ha0.le, one_div]; norm_num]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.rpow_pos_of_pos ha0 (3 / 4 : ℝ)]
      have hb_term : (b : ℝ) / ((b.totient : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) ≤ 4 * (b : ℝ) ^ (-(5 / 4 : ℝ)) := by
        have hbt_pos : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr hb1
        have hl : (b : ℝ) / ((b.totient : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ)) =
            1 / ((b.totient : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ)) := by
          have hb32 : (b : ℝ) ^ (3 / 2 : ℝ) = (b : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) := by
            calc (b : ℝ) ^ (3 / 2 : ℝ) = (b : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
              _ = (b : ℝ) ^ (1 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hb0 1 (1 / 2)
              _ = (b : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          rw [hb32]
          field_simp [hb0.ne', hbt_pos.ne']
        rw [hl, show (b : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / ((b : ℝ) ^ (3 / 4 : ℝ) * (b : ℝ) ^ (1 / 2 : ℝ)) by
          rw [← Real.rpow_add hb0, Real.rpow_neg hb0.le, one_div]; norm_num]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.rpow_pos_of_pos hb0 (1 / 2 : ℝ)]
      calc (b : ℝ) / ((a.totient : ℝ) * (b.totient : ℝ)) / ((a : ℝ) ^ (3 / 4 : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ))
          = (1 / ((a.totient : ℝ) * (a : ℝ) ^ (3 / 4 : ℝ))) *
              ((b : ℝ) / ((b.totient : ℝ) * (b : ℝ) ^ (3 / 2 : ℝ))) := by ring
        _ ≤ (4 * (a : ℝ) ^ (-(5 / 4 : ℝ))) * (4 * (b : ℝ) ^ (-(5 / 4 : ℝ))) :=
            mul_le_mul ha_term hb_term (by positivity) (by positivity)
    · rw [if_neg hcond, abs_zero, zero_div]
      positivity
  calc ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K, |h_pair a b| / (((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ))
      ≤ ∑ a ∈ Icc 1 K, ∑ b ∈ Icc 1 K,
          (4 * (a : ℝ) ^ (-(5 / 4 : ℝ))) * (4 * (b : ℝ) ^ (-(5 / 4 : ℝ))) :=
        sum_le_sum fun a ha => sum_le_sum fun b hb => hpt a ha b hb
    _ = (∑ a ∈ Icc 1 K, 4 * (a : ℝ) ^ (-(5 / 4 : ℝ))) *
          (∑ b ∈ Icc 1 K, 4 * (b : ℝ) ^ (-(5 / 4 : ℝ))) := (sum_mul_sum _ _ _ _).symm
    _ ≤ 20 * 20 := by
        have h20 : ∑ n ∈ Icc 1 K, 4 * (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 20 := by
          rw [← mul_sum]
          linarith [sum_rpow_neg_five_fourths_le K]
        exact mul_le_mul h20 h20 (sum_nonneg fun n _ => by positivity) (by norm_num)
    _ = 400 := by norm_num

lemma coprime_mod_iff {m W : ℕ} : Nat.Coprime (m % W) W ↔ Nat.Coprime m W := by
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec W m, Nat.gcd_comm]

/-- Coprime count in `[1, Z]`: `|#{1 ≤ m ≤ Z : Coprime m W} - (φ(W)/W) Z| ≤ 2 * W`. -/
lemma card_Icc_coprime_approx {W : ℕ} (hW : 1 ≤ W) (Z : ℕ) :
    |(((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card : ℝ) -
      ((W.totient : ℝ) / (W : ℝ)) * (Z : ℝ)| ≤ 2 * (W : ℝ) := by
  classical
  let q := Z / W
  let r := Z % W
  have hZ_eq : q * W + r = Z := by
    dsimp [q, r]; rw [mul_comm]; exact Nat.div_add_mod Z W
  have hr_lt : r < W := Nat.mod_lt Z hW
  have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW
  have htot_le : W.totient ≤ W := Nat.totient_le W
  have hcount_qW : ((Icc 1 (q * W)).filter (fun m => Nat.Coprime m W)).card = q * W.totient := by
    let P := range q ×ˢ ((range W).filter (fun c => Nat.Coprime c W))
    have hcard_P : P.card = q * W.totient := by
      dsimp [P]
      rw [card_product, card_range]
      congr 1
      simp_rw [Nat.coprime_comm (m := W)]
      exact Nat.totient_eq_card_coprime W |>.symm
    rw [← hcard_P]
    refine Finset.card_bij (fun m _ => ((m - 1) / W, m % W)) ?_ ?_ ?_
    · intro m hm
      obtain ⟨hm_Icc, hcop⟩ := mem_filter.mp hm
      obtain ⟨hm1, hmqW⟩ := mem_Icc.mp hm_Icc
      have hdiv_lt : (m - 1) / W < q := (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
      have hcop_mod : Nat.Coprime (m % W) W := coprime_mod_iff.mpr hcop
      exact mem_product.mpr ⟨mem_range.mpr hdiv_lt, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt m hW), hcop_mod⟩⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := mem_Icc.mp (mem_filter.mp hm₁).1
      have h2 := mem_Icc.mp (mem_filter.mp hm₂).1
      have hq_eq : (m₁ - 1) / W = (m₂ - 1) / W := congrArg Prod.fst heq
      have hr_eq : m₁ % W = m₂ % W := congrArg Prod.snd heq
      have hm1_mod : (m₁ - 1) % W = (m₂ - 1) % W := by
        have e1 : (m₁ - 1 + 1) % W = (m₂ - 1 + 1) % W := by
          simpa [Nat.sub_add_cancel h1.1, Nat.sub_add_cancel h2.1] using hr_eq
        have hmeq : m₁ - 1 + 1 ≡ m₂ - 1 + 1 [MOD W] := e1
        exact Nat.ModEq.add_right_cancel' 1 hmeq
      have id1 := Nat.div_add_mod (m₁ - 1) W
      have id2 := Nat.div_add_mod (m₂ - 1) W
      rw [hq_eq, hm1_mod] at id1
      have hm12 : m₁ - 1 = m₂ - 1 := id1.symm.trans id2
      omega
    · rintro ⟨j, c⟩ hjc
      obtain ⟨hj, hc_f⟩ := mem_product.mp hjc
      have hj_lt : j < q := mem_range.mp hj
      obtain ⟨hc_r, hcop_c⟩ := mem_filter.mp hc_f
      have hc_lt : c < W := mem_range.mp hc_r
      let m := j * W + (if c = 0 then W else c)
      have hm_bounds : 1 ≤ m ∧ m ≤ q * W := by
        dsimp [m]
        split_ifs with hc0
        · refine ⟨by omega, ?_⟩
          have : (j + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
          linarith
        · refine ⟨by omega, ?_⟩
          have : j * W + c ≤ j * W + W := by omega
          have h2 : (j + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
          linarith
      have hm_mod : m % W = c := by
        dsimp [m]
        split_ifs with hc0
        · subst hc0
          have : j * W + W = (j + 1) * W := by ring
          rw [this, Nat.mul_mod_left]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc_lt]
      have hm_div : (m - 1) / W = j := by
        dsimp [m]
        split_ifs with hc0
        · have hsub : j * W + W - 1 = (W - 1) + j * W := by omega
          rw [hsub, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
        · have hsub : j * W + c - 1 = (c - 1) + j * W := by omega
          rw [hsub, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt (by omega), zero_add]
      have hcop_m : Nat.Coprime m W := coprime_mod_iff.mp (hm_mod ▸ hcop_c)
      exact ⟨m, mem_filter.mpr ⟨mem_Icc.mpr hm_bounds, hcop_m⟩, Prod.ext hm_div hm_mod⟩
  have hsub1 : (Icc 1 (q * W)).filter (fun m => Nat.Coprime m W) ⊆
      (Icc 1 Z).filter (fun m => Nat.Coprime m W) :=
    filter_subset_filter _ (Icc_subset_Icc_right (by omega))
  have hcard_ge : q * W.totient ≤ ((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card :=
    hcount_qW ▸ card_le_card hsub1
  have hsub2 : (Icc 1 Z).filter (fun m => Nat.Coprime m W) ⊆
      ((Icc 1 (q * W)).filter (fun m => Nat.Coprime m W)) ∪ Icc (q * W + 1) Z := by
    intro m hm
    obtain ⟨hm_Icc, hcop⟩ := mem_filter.mp hm
    by_cases hle : m ≤ q * W
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hm_Icc).1, hle⟩, hcop⟩)
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hm_Icc).2⟩)
  have hcard_le : ((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card ≤ q * W.totient + r := by
    calc ((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card
        ≤ (((Icc 1 (q * W)).filter (fun m => Nat.Coprime m W)) ∪ Icc (q * W + 1) Z).card :=
          card_le_card hsub2
      _ ≤ ((Icc 1 (q * W)).filter (fun m => Nat.Coprime m W)).card + (Icc (q * W + 1) Z).card :=
          card_union_le _ _
      _ = q * W.totient + r := by
          rw [hcount_qW, Nat.card_Icc]
          omega
  have hc_geR : (q : ℝ) * (W.totient : ℝ) ≤ (((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card : ℝ) := by
    exact_mod_cast hcard_ge
  have hc_leR : (((Icc 1 Z).filter (fun m => Nat.Coprime m W)).card : ℝ) ≤ (q : ℝ) * (W.totient : ℝ) + (r : ℝ) := by
    exact_mod_cast hcard_le
  have hmain_id : ((W.totient : ℝ) / (W : ℝ)) * (Z : ℝ) =
      (q : ℝ) * (W.totient : ℝ) + ((W.totient : ℝ) / (W : ℝ)) * (r : ℝ) := by
    have hZR : (Z : ℝ) = (q : ℝ) * (W : ℝ) + (r : ℝ) := by exact_mod_cast hZ_eq.symm
    rw [hZR]
    field_simp [hW_posR.ne']
  have hrW : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast hr_lt.le
  have hfrac_r_nn : 0 ≤ ((W.totient : ℝ) / (W : ℝ)) * (r : ℝ) := by positivity
  have hfrac_r_le : ((W.totient : ℝ) / (W : ℝ)) * (r : ℝ) ≤ (W : ℝ) := by
    have hc1 : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hW_posR).mpr (by exact_mod_cast htot_le)
    calc ((W.totient : ℝ) / (W : ℝ)) * (r : ℝ) ≤ 1 * (r : ℝ) :=
          mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg r)
      _ ≤ (W : ℝ) := by linarith
  rw [hmain_id, abs_le]
  constructor <;> linarith

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 1c: Coprime Totient Sum `sum_fW_approx`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

lemma squarefree_prod_primes {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact squarefree_one
  | @insert q S' hq ih =>
    rw [prod_insert hq]
    have hq_pr : q.Prime := hpr q (mem_insert_self q S')
    have hS'_pr : ∀ p ∈ S', p.Prime := fun p hp => hpr p (mem_insert_of_mem hp)
    have hnd : ¬ q ∣ ∏ p ∈ S', p := by
      intro hdvd
      obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq_pr.prime _).mp hdvd
      have hpeq : p = q := ((hS'_pr p hp).dvd_iff_eq hq_pr.ne_one).mp hqp
      exact hq (hpeq.symm ▸ hp)
    exact (Nat.squarefree_mul (hq_pr.coprime_iff_not_dvd.mpr hnd)).mpr ⟨hq_pr.squarefree, ih hS'_pr⟩

lemma squarefree_dvd_prod_primesLE_not_dvd {a M W : ℕ}
    (ha1 : 1 ≤ a) (hsq : Squarefree a) (haM : a ≤ M) (hcop : Nat.Coprime a W) :
    a ∣ ∏ p ∈ (Nat.primesLE M).filter (fun p => ¬ p ∣ W), p := by
  have hsub : a.primeFactors ⊆ (Nat.primesLE M).filter (fun p => ¬ p ∣ W) := by
    intro p hp
    obtain ⟨hp_pr, hpa, _⟩ := Nat.mem_primeFactors.mp hp
    have hpM : p ≤ M := (Nat.le_of_dvd ha1 hpa).trans haM
    have hnpW : ¬ p ∣ W := fun hpW =>
      hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpW)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpM, hp_pr⟩, hnpW⟩
  have hprod_eq : ∏ p ∈ a.primeFactors, p = a := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod_eq]
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

/-- Tail bound on `S_ab (Q^2)` for `ab.1 * ab.2^2 > M` with `Q` as an opaque natural variable. -/
lemma tail_S_ab_sq_bound {Q M : ℕ} (hQ1 : 1 ≤ Q) (hQsq : Squarefree Q) (hM : 1 ≤ M) :
    |(∑ ab ∈ (S_ab (Q ^ 2)).filter (fun ab => ab.1 * ab.2 ^ 2 ≤ M),
        h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) - 1| ≤
      400 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  have hQ2_pos : 0 < Q ^ 2 := pow_pos hQ1 2
  have hone := sum_S_ab_sq_div_eq_one Q hQ1 hQsq
  let T_tail := (S_ab (Q ^ 2)).filter (fun ab => ¬ ab.1 * ab.2 ^ 2 ≤ M)
  have hsplit_Q : (∑ ab ∈ (S_ab (Q ^ 2)).filter (fun ab => ab.1 * ab.2 ^ 2 ≤ M),
        h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) - 1 =
      -(∑ ab ∈ T_tail, h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) := by
    rw [← hone]
    have hadd := Finset.sum_filter_add_sum_filter_not (S_ab (Q ^ 2))
      (fun ab => ab.1 * ab.2 ^ 2 ≤ M)
      (fun ab => h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2))
    dsimp [T_tail]
    linarith
  rw [hsplit_Q, abs_neg]
  have hpt_tail : ∀ ab ∈ T_tail,
      |h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)| ≤
        (M : ℝ) ^ (-(1 / 4 : ℝ)) * (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) := by
    intro ab hab
    have hgt_M : M < ab.1 * ab.2 ^ 2 := not_le.mp (mem_filter.mp hab).2
    have hd_gt : (M : ℝ) < (ab.1 : ℝ) * (ab.2 : ℝ) ^ 2 := by exact_mod_cast hgt_M
    have hd_pos : 0 < (ab.1 : ℝ) * (ab.2 : ℝ) ^ 2 := lt_trans hM_posR hd_gt
    rw [abs_div, abs_of_pos hd_pos]
    have hr14 : ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hM_posR hd_gt.le (by norm_num)
    have hsplit_d : ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)⁻¹ =
        ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hd_pos _).ne']
      calc ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)⁻¹ * (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))
          = ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (-1 : ℝ) * (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
            rw [Real.rpow_neg_one]
        _ = ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) := by
            rw [← Real.rpow_add hd_pos]; norm_num
    calc |h_pair ab.1 ab.2| / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)
        = |h_pair ab.1 ab.2| * ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ = ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (-(1 / 4 : ℝ)) *
            (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) := by
          rw [hsplit_d]; ring
      _ ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) *
            (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right hr14 (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hd_pos.le _))
  have hsub_prod : T_tail ⊆ Icc 1 (Q ^ 2) ×ˢ Icc 1 (Q ^ 2) := by
    rintro ⟨a, b⟩ hab
    have hS := (mem_S_ab_iff hQ2_pos.ne').mp (mem_filter.mp hab).1
    have hp_pos : 0 < a * b ^ 2 := Nat.pos_of_dvd_of_pos hS.1 hQ2_pos
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp_pos
    have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hp_pos
    have haQ : a ≤ Q ^ 2 := Nat.le_of_dvd hQ2_pos (dvd_trans ⟨b ^ 2, rfl⟩ hS.1)
    have hbQ : b ≤ Q ^ 2 := Nat.le_of_dvd hQ2_pos (dvd_trans ⟨a * b, by ring⟩ hS.1)
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, haQ⟩, mem_Icc.mpr ⟨hb1, hbQ⟩⟩
  have hm14_nn : 0 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hM_posR.le _
  calc |∑ ab ∈ T_tail, h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)|
      ≤ ∑ ab ∈ T_tail, |h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ ab ∈ T_tail, (M : ℝ) ^ (-(1 / 4 : ℝ)) *
          (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) := sum_le_sum hpt_tail
    _ = (M : ℝ) ^ (-(1 / 4 : ℝ)) *
          ∑ ab ∈ T_tail, |h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
        rw [← mul_sum]
    _ ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) *
          ∑ ab ∈ Icc 1 (Q ^ 2) ×ˢ Icc 1 (Q ^ 2),
            |h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ hm14_nn
        exact sum_le_sum_of_subset_of_nonneg hsub_prod fun x _ _ =>
          div_nonneg (abs_nonneg _) (by positivity)
    _ = (M : ℝ) ^ (-(1 / 4 : ℝ)) *
          ∑ a ∈ Icc 1 (Q ^ 2), ∑ b ∈ Icc 1 (Q ^ 2),
            |h_pair a b| / (((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by rw [sum_product]
    _ ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) * 400 :=
        mul_le_mul_of_nonneg_left (sum_abs_h_pair_div_rpow_le (Q ^ 2)) hm14_nn
    _ = 400 * (M : ℝ) ^ (-(1 / 4 : ℝ)) := by ring

/-- Mean value of `r / φ(r)` over squarefree `r ≤ M` coprime to `W`. -/
lemma sum_fW_approx {W : ℕ} (hW : 1 ≤ W) (M : ℕ) (hM : 1 ≤ M) :
    |(∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (r : ℝ) / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * (M : ℝ)| ≤
      (1200 * (W : ℝ) + 400) * (M : ℝ) ^ (3 / 4 : ℝ) := by
  classical
  have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  let c_W : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_nn : 0 ≤ c_W := div_nonneg (Nat.cast_nonneg _) hW_posR.le
  have hcW_le1 : c_W ≤ 1 := (div_le_one hW_posR).mpr (by exact_mod_cast Nat.totient_le W)
  let A_M := ((Icc 1 M ×ˢ Icc 1 M)).filter
    (fun ab => ab.1 * ab.2 ^ 2 ≤ M ∧ Squarefree ab.1 ∧ Squarefree ab.2 ∧
      Nat.Coprime ab.1 ab.2 ∧ Nat.Coprime ab.1 W ∧ Nat.Coprime ab.2 W)
  have hlhs_eq : (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (r : ℝ) / (r.totient : ℝ)) =
      ∑ ab ∈ A_M, h_pair ab.1 ab.2 *
        (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ) := by
    have hstep1 : (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
          (r : ℝ) / (r.totient : ℝ)) =
        ∑ r ∈ (Icc 1 M).filter (fun r => Nat.Coprime r W), ∑ ab ∈ S_ab r, h_pair ab.1 ab.2 := by
      rw [sum_filter]
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun r hr => ?_
      have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
      rw [sum_S_ab_h_pair r hr1]
      by_cases hcop : Nat.Coprime r W <;> by_cases hsq : Squarefree r <;> simp [hcop, hsq]
    rw [hstep1]
    have hstep2 : ∀ r ∈ (Icc 1 M).filter (fun r => Nat.Coprime r W),
        (∑ ab ∈ S_ab r, h_pair ab.1 ab.2) =
          ∑ ab ∈ A_M, if ab.1 * ab.2 ^ 2 ∣ r then h_pair ab.1 ab.2 else 0 := by
      intro r hr
      obtain ⟨hr_Icc, hcop_r⟩ := mem_filter.mp hr
      obtain ⟨hr1, hrM⟩ := mem_Icc.mp hr_Icc
      rw [← sum_filter]
      refine sum_congr ?_ (fun _ _ => rfl)
      ext ⟨a, b⟩
      rw [mem_S_ab_iff (by omega), mem_filter]
      constructor
      · rintro ⟨hdvd, hsa, hsb, hcop_ab⟩
        have hab_pos : 0 < a * b ^ 2 := Nat.pos_of_dvd_of_pos hdvd hr1
        have hab_leM : a * b ^ 2 ≤ M := (Nat.le_of_dvd hr1 hdvd).trans hrM
        have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by simp [ha0] at hab_pos
        have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by simp [hb0] at hab_pos
        have haM : a ≤ M := (Nat.le_mul_of_pos_right a (pow_pos hb1 2)).trans hab_leM
        have hbM : b ≤ M := by
          have hb_le_ab2 : b ≤ a * b ^ 2 := by
            calc b ≤ b * b := Nat.le_mul_of_pos_left b hb1
              _ = 1 * b ^ 2 := by ring
              _ ≤ a * b ^ 2 := Nat.mul_le_mul_right _ ha1
          exact hb_le_ab2.trans hab_leM
        have hcop_ab2_W : Nat.Coprime (a * b ^ 2) W :=
          Nat.Coprime.coprime_dvd_left hdvd hcop_r
        have hcop_aW : Nat.Coprime a W := (Nat.coprime_mul_iff_left.mp hcop_ab2_W).1
        have hcop_bW : Nat.Coprime b W :=
          Nat.Coprime.coprime_dvd_left (dvd_pow_self b (by norm_num)) (Nat.coprime_mul_iff_left.mp hcop_ab2_W).2
        exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha1, haM⟩, mem_Icc.mpr ⟨hb1, hbM⟩⟩,
          hab_leM, hsa, hsb, hcop_ab, hcop_aW, hcop_bW⟩, hdvd⟩
      · rintro ⟨hAM, hdvd⟩
        have h := (mem_filter.mp hAM).2
        exact ⟨hdvd, h.2.1, h.2.2.1, h.2.2.2.1⟩
    rw [sum_congr rfl hstep2, sum_comm]
    refine sum_congr rfl fun ab hab => ?_
    obtain ⟨hab_prod, hab_leM, hsa, hsb, hcop_ab, hcop_aW, hcop_bW⟩ := mem_filter.mp hab
    have ha1 : 1 ≤ ab.1 := (mem_Icc.mp (mem_product.mp hab_prod).1).1
    have hb1 : 1 ≤ ab.2 := (mem_Icc.mp (mem_product.mp hab_prod).2).1
    let d := ab.1 * ab.2 ^ 2
    have hd_pos : 0 < d := Nat.mul_pos ha1 (pow_pos hb1 2)
    have hcop_dW : Nat.Coprime d W := hcop_aW.mul_left (hcop_bW.pow_left 2)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    refine Finset.card_bij (fun r _ => r / d) ?_ ?_ ?_
    · intro r hr
      obtain ⟨hr_f, hdvd⟩ := mem_filter.mp hr
      obtain ⟨hr_Icc, hcop_r⟩ := mem_filter.mp hr_f
      obtain ⟨hr1, hrM⟩ := mem_Icc.mp hr_Icc
      have hm1 : 1 ≤ r / d := Nat.div_pos (Nat.le_of_dvd hr1 hdvd) hd_pos
      have hm_le : r / d ≤ M / d := Nat.div_le_div_right hrM
      have hcop_m : Nat.Coprime (r / d) W :=
        Nat.Coprime.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd) hcop_r
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_le⟩, hcop_m⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      have hdvd1 := (mem_filter.mp hr₁).2
      have hdvd2 := (mem_filter.mp hr₂).2
      calc r₁ = d * (r₁ / d) := (Nat.mul_div_cancel' hdvd1).symm
        _ = d * (r₂ / d) := by rw [heq]
        _ = r₂ := Nat.mul_div_cancel' hdvd2
    · intro m hm
      obtain ⟨hm_Icc, hcop_m⟩ := mem_filter.mp hm
      obtain ⟨hm1, hm_le⟩ := mem_Icc.mp hm_Icc
      refine ⟨d * m, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hcop_dW.mul_left hcop_m⟩, ⟨m, rfl⟩⟩,
        Nat.mul_div_right m hd_pos⟩
      · exact Nat.mul_pos hd_pos hm1
      · calc d * m ≤ d * (M / d) := Nat.mul_le_mul_left d hm_le
          _ ≤ M := Nat.mul_div_le M d
  rw [hlhs_eq]
  let main_AM : ℝ := c_W * (M : ℝ) * ∑ ab ∈ A_M, h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)
  have herr1 : |(∑ ab ∈ A_M, h_pair ab.1 ab.2 *
        (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ)) - main_AM| ≤
      1200 * (W : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) := by
    have hmain_rw : main_AM = ∑ ab ∈ A_M, h_pair ab.1 ab.2 * (c_W * ((M : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2))) := by
      dsimp [main_AM]
      rw [mul_sum]
      refine sum_congr rfl fun ab _ => by ring
    rw [hmain_rw, ← sum_sub_distrib]
    have hpt_err : ∀ ab ∈ A_M,
        |h_pair ab.1 ab.2 *
            (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ) -
          h_pair ab.1 ab.2 * (c_W * ((M : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)))| ≤
        3 * (W : ℝ) * |h_pair ab.1 ab.2| := by
      intro ab hab
      let d := ab.1 * ab.2 ^ 2
      have ha1 : 1 ≤ ab.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).1).1
      have hb1 : 1 ≤ ab.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).2).1
      have hd_pos : 0 < d := Nat.mul_pos ha1 (pow_pos hb1 2)
      have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
      have hd_cast : (d : ℝ) = (ab.1 : ℝ) * (ab.2 : ℝ) ^ 2 := by dsimp [d]; push_cast; ring
      rw [← mul_sub, abs_mul, ← hd_cast]
      have hcard_approx := card_Icc_coprime_approx hW (M / d)
      have hfl_diff : |c_W * ((M / d : ℕ) : ℝ) - c_W * ((M : ℝ) / (d : ℝ))| ≤ (W : ℝ) := by
        have h1 : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_posR]
          exact_mod_cast Nat.div_mul_le_self M d
        have h2 : (M : ℝ) / (d : ℝ) ≤ ((M / d : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hd_posR]
          have hmod : M < (M / d + 1) * d := by
            have := Nat.div_add_mod M d
            have := Nat.mod_lt M hd_pos
            nlinarith
          exact_mod_cast hmod.le
        rw [← mul_sub, abs_mul, abs_of_nonneg hcW_nn]
        have habs_le1 : |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith
        calc c_W * |((M / d : ℕ) : ℝ) - (M : ℝ) / (d : ℝ)|
            ≤ 1 * 1 := mul_le_mul hcW_le1 habs_le1 (abs_nonneg _) zero_le_one
          _ ≤ (W : ℝ) := by exact_mod_cast hW
      have htot_diff : |(((Icc 1 (M / d)).filter (fun m => Nat.Coprime m W)).card : ℝ) -
          c_W * ((M : ℝ) / (d : ℝ))| ≤ 3 * (W : ℝ) := by
        calc |(((Icc 1 (M / d)).filter (fun m => Nat.Coprime m W)).card : ℝ) - c_W * ((M : ℝ) / (d : ℝ))|
            ≤ |(((Icc 1 (M / d)).filter (fun m => Nat.Coprime m W)).card : ℝ) - c_W * ((M / d : ℕ) : ℝ)| +
                |c_W * ((M / d : ℕ) : ℝ) - c_W * ((M : ℝ) / (d : ℝ))| := abs_sub_le _ _ _
          _ ≤ 2 * (W : ℝ) + (W : ℝ) := add_le_add hcard_approx hfl_diff
          _ = 3 * (W : ℝ) := by ring
      calc |h_pair ab.1 ab.2| *
            |(((Icc 1 (M / d)).filter (fun m => Nat.Coprime m W)).card : ℝ) - c_W * ((M : ℝ) / (d : ℝ))|
          ≤ |h_pair ab.1 ab.2| * (3 * (W : ℝ)) :=
            mul_le_mul_of_nonneg_left htot_diff (abs_nonneg _)
        _ = 3 * (W : ℝ) * |h_pair ab.1 ab.2| := by ring
    have hM34_nn : 0 ≤ (M : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg hM_posR.le _
    have hsum_abs_AM : ∑ ab ∈ A_M, |h_pair ab.1 ab.2| ≤ 400 * (M : ℝ) ^ (3 / 4 : ℝ) := by
      have hle_M : ∀ ab ∈ A_M, |h_pair ab.1 ab.2| ≤
          (M : ℝ) ^ (3 / 4 : ℝ) * (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) := by
        intro ab hab
        have hab_leM : ab.1 * ab.2 ^ 2 ≤ M := (mem_filter.mp hab).2.1
        have ha1 : 1 ≤ ab.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).1).1
        have hb1 : 1 ≤ ab.2 := (mem_Icc.mp (mem_product.mp (mem_filter.mp hab).1).2).1
        have hab_pos : (0 : ℝ) < (ab.1 : ℝ) * (ab.2 : ℝ) ^ 2 := by positivity
        have hab_leR : (ab.1 : ℝ) * (ab.2 : ℝ) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hab_leM
        have hrpow_le : ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ) ≤ (M : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow hab_pos.le hab_leR (by norm_num)
        rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hab_pos _), mul_comm ((M : ℝ) ^ (3 / 4 : ℝ))]
        exact mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg _)
      calc ∑ ab ∈ A_M, |h_pair ab.1 ab.2|
          ≤ ∑ ab ∈ A_M, (M : ℝ) ^ (3 / 4 : ℝ) *
              (|h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ))) := sum_le_sum hle_M
        _ = (M : ℝ) ^ (3 / 4 : ℝ) *
              ∑ ab ∈ A_M, |h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
            rw [← mul_sum]
        _ ≤ (M : ℝ) ^ (3 / 4 : ℝ) *
              ∑ ab ∈ Icc 1 M ×ˢ Icc 1 M,
                |h_pair ab.1 ab.2| / (((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hM34_nn
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
        _ = (M : ℝ) ^ (3 / 4 : ℝ) *
              ∑ a ∈ Icc 1 M, ∑ b ∈ Icc 1 M,
                |h_pair a b| / (((a : ℝ) * (b : ℝ) ^ 2) ^ (3 / 4 : ℝ)) := by
            rw [sum_product]
        _ ≤ (M : ℝ) ^ (3 / 4 : ℝ) * 400 :=
            mul_le_mul_of_nonneg_left (sum_abs_h_pair_div_rpow_le M) hM34_nn
        _ = 400 * (M : ℝ) ^ (3 / 4 : ℝ) := by ring
    let diff_AM (ab : ℕ × ℕ) : ℝ :=
      h_pair ab.1 ab.2 *
        (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ) -
      h_pair ab.1 ab.2 * (c_W * ((M : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)))
    calc |∑ ab ∈ A_M, diff_AM ab| ≤ ∑ ab ∈ A_M, |diff_AM ab| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ ab ∈ A_M, 3 * (W : ℝ) * |h_pair ab.1 ab.2| := sum_le_sum hpt_err
      _ = 3 * (W : ℝ) * ∑ ab ∈ A_M, |h_pair ab.1 ab.2| := by rw [← mul_sum]
      _ ≤ 3 * (W : ℝ) * (400 * (M : ℝ) ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_abs_AM (mul_nonneg (by norm_num) hW_posR.le)
      _ = 1200 * (W : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) := by ring
  let P_set := (Nat.primesLE M).filter (fun p => ¬ p ∣ W)
  let Q_M : ℕ := ∏ p ∈ P_set, p
  have hQM_sq : Squarefree Q_M :=
    squarefree_prod_primes fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hQM_ge1 : 1 ≤ Q_M := Finset.prod_pos fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  have hQM2_ne : Q_M ^ 2 ≠ 0 := (pow_pos hQM_ge1 2).ne'
  have hQM_cop : Nat.Coprime Q_M W := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp => ?_
    have hp_pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact hp_pr.coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
  have hAM_eq_filter : A_M = (S_ab (Q_M ^ 2)).filter (fun ab => ab.1 * ab.2 ^ 2 ≤ M) := by
    ext ⟨a, b⟩
    rw [mem_filter, mem_filter, mem_product, mem_Icc, mem_Icc, mem_S_ab_iff hQM2_ne]
    constructor
    · rintro ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab_le, hsa, hsb, hcop_ab, hcop_aW, hcop_bW⟩
      have haQ : a ∣ Q_M := squarefree_dvd_prod_primesLE_not_dvd ha1 hsa haM hcop_aW
      have hbQ : b ∣ Q_M := squarefree_dvd_prod_primesLE_not_dvd hb1 hsb hbM hcop_bW
      have habQ : a * b ∣ Q_M := hcop_ab.mul_dvd_of_dvd_of_dvd haQ hbQ
      have hdvdQ2 : a * b ^ 2 ∣ Q_M ^ 2 := by
        calc a * b ^ 2 = (a * b) * b := by ring
          _ ∣ Q_M * Q_M := mul_dvd_mul habQ hbQ
          _ = Q_M ^ 2 := (sq Q_M).symm
      exact ⟨⟨hdvdQ2, hsa, hsb, hcop_ab⟩, hab_le⟩
    · rintro ⟨⟨hdvdQ2, hsa, hsb, hcop_ab⟩, hab_le⟩
      have hab_pos : 0 < a * b ^ 2 := Nat.pos_of_dvd_of_pos hdvdQ2 (pow_pos hQM_ge1 2)
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun ha0 => by simp [ha0] at hab_pos
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun hb0 => by simp [hb0] at hab_pos
      have haM : a ≤ M := (Nat.le_mul_of_pos_right a (pow_pos hb1 2)).trans hab_le
      have hbM : b ≤ M := by
        have hb_le : b ≤ a * b ^ 2 := by
          calc b ≤ b * b := Nat.le_mul_of_pos_left b hb1
            _ = 1 * b ^ 2 := by ring
            _ ≤ a * b ^ 2 := Nat.mul_le_mul_right _ ha1
        exact hb_le.trans hab_le
      have hcop_Q2_W : Nat.Coprime (Q_M ^ 2) W := hQM_cop.pow_left 2
      have hcop_ab2_W : Nat.Coprime (a * b ^ 2) W := Nat.Coprime.coprime_dvd_left hdvdQ2 hcop_Q2_W
      have hcop_aW : Nat.Coprime a W := (Nat.coprime_mul_iff_left.mp hcop_ab2_W).1
      have hcop_bW : Nat.Coprime b W :=
        Nat.Coprime.coprime_dvd_left (dvd_pow_self b (by norm_num)) (Nat.coprime_mul_iff_left.mp hcop_ab2_W).2
      exact ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hab_le, hsa, hsb, hcop_ab, hcop_aW, hcop_bW⟩
  have herr2 : |main_AM - c_W * (M : ℝ)| ≤ 400 * (M : ℝ) ^ (3 / 4 : ℝ) := by
    have hmain_sub : main_AM - c_W * (M : ℝ) =
        c_W * (M : ℝ) * ((∑ ab ∈ A_M, h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) - 1) := by
      dsimp [main_AM]; ring
    rw [hmain_sub, hAM_eq_filter, abs_mul, abs_of_nonneg (mul_nonneg hcW_nn hM_posR.le)]
    have htail := tail_S_ab_sq_bound hQM_ge1 hQM_sq hM
    calc c_W * (M : ℝ) *
          |(∑ ab ∈ (S_ab (Q_M ^ 2)).filter (fun ab => ab.1 * ab.2 ^ 2 ≤ M),
              h_pair ab.1 ab.2 / ((ab.1 : ℝ) * (ab.2 : ℝ) ^ 2)) - 1|
        ≤ 1 * (M : ℝ) * (400 * (M : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcW_le1 hM_posR.le) htail (abs_nonneg _)
            (mul_nonneg zero_le_one hM_posR.le)
      _ = 400 * ((M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 / 4 : ℝ))) := by rw [Real.rpow_one]; ring
      _ = 400 * (M : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hM_posR]; norm_num
  calc |(∑ ab ∈ A_M, h_pair ab.1 ab.2 *
          (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ)) -
        c_W * (M : ℝ)|
      ≤ |(∑ ab ∈ A_M, h_pair ab.1 ab.2 *
            (((Icc 1 (M / (ab.1 * ab.2 ^ 2))).filter (fun m => Nat.Coprime m W)).card : ℝ)) - main_AM| +
          |main_AM - c_W * (M : ℝ)| := abs_sub_le _ _ _
    _ ≤ 1200 * (W : ℝ) * (M : ℝ) ^ (3 / 4 : ℝ) + 400 * (M : ℝ) ^ (3 / 4 : ℝ) := add_le_add herr1 herr2
    _ = (1200 * (W : ℝ) + 400) * (M : ℝ) ^ (3 / 4 : ℝ) := by ring

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 1d: Abel Summation & 1D Sieve Integrals `J₁, J₂, J_log`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- Discrete summation by parts for `∑_{r = 1}^M a(r) / r`. -/
lemma sum_div_by_parts (a : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∑ r ∈ Icc 1 M, a r / (r : ℝ) =
      (∑ j ∈ Icc 1 M, a j) / (M : ℝ) +
        ∑ r ∈ Ico 1 M, (∑ j ∈ Icc 1 r, a j) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit_Icc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnr : k + 1 ∉ Icc 1 k := by simp
    rw [hsplit_Icc, sum_insert hnr, sum_insert hnr, Finset.sum_Ico_succ_top hk, ih]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    field_simp [hk_ne, hk1_ne]
    push_cast
    ring

/-- Elementary harmonic-logarithm sandwich `log M ≤ ∑_{r = 1}^M 1 / r ≤ 1 + log M` for `M ≥ 1`. -/
lemma harmonic_log_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) ∧
      (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  constructor
  · have hstep : ∀ r ∈ Ico 1 (M + 1),
        Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) ≤ 1 / (r : ℝ) := by
      intro r hr
      have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + 1 by omega)
      rw [← Real.log_div hr1_pos.ne' hr_pos.ne']
      calc Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ))
          ≤ (((r + 1 : ℕ) : ℝ) / (r : ℝ)) - 1 := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr_pos)
        _ = 1 / (r : ℝ) := by push_cast; field_simp [hr_pos.ne']; ring
    have hIco_eq : Ico 1 (M + 1) = Icc 1 M := by ext x; simp only [mem_Ico, mem_Icc]; omega
    have htel := sum_Ico_sub_succ (fun r : ℕ => Real.log (r : ℝ)) (show 1 ≤ M + 1 by omega)
    have htel' : ∑ r ∈ Ico 1 (M + 1), (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) =
        Real.log ((M + 1 : ℕ) : ℝ) := by
      have hc : ∑ r ∈ Ico 1 (M + 1), (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) =
          -(∑ r ∈ Ico 1 (M + 1), (Real.log (r : ℝ) - Real.log ((r + 1 : ℕ) : ℝ))) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun r _ => by ring
      rw [hc, htel, Nat.cast_one, Real.log_one]
      ring
    calc Real.log (M : ℝ)
        ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast Nat.le_succ M)
      _ = ∑ r ∈ Ico 1 (M + 1), (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) := htel'.symm
      _ ≤ ∑ r ∈ Ico 1 (M + 1), 1 / (r : ℝ) := sum_le_sum hstep
      _ = ∑ r ∈ Icc 1 M, 1 / (r : ℝ) := by rw [hIco_eq]
  · calc ∑ r ∈ Icc 1 M, 1 / (r : ℝ)
        = (harmonic M : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp only [Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log M

/-- Asymptotic for `∑_{1 ≤ r ≤ M, Squarefree r, Coprime r W} 1 / φ(r) = (φ(W)/W) log M + O_W(1)`. -/
lemma sum_sqfree_coprime_inv_totient {W : ℕ} (hW : 1 ≤ W) (M : ℕ) (hM : 1 ≤ M) :
    |(∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W), 1 / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * Real.log (M : ℝ)| ≤ 7200 * (W : ℝ) + 2401 := by
  classical
  let c_W : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW
  have hcW_nn : 0 ≤ c_W := by dsimp [c_W]; positivity
  have hcW_le1 : c_W ≤ 1 := (div_le_one hW_posR).mpr (by exact_mod_cast Nat.totient_le W)
  let a (r : ℕ) : ℝ := if Squarefree r ∧ Nat.Coprime r W then (r : ℝ) / (r.totient : ℝ) else 0
  let E_F (r : ℕ) : ℝ := (∑ j ∈ Icc 1 r, a j) - c_W * (r : ℝ)
  let K_W : ℝ := 1200 * (W : ℝ) + 400
  have hKW_nn : 0 ≤ K_W := by dsimp [K_W]; positivity
  have hEF_bd : ∀ r : ℕ, 1 ≤ r → |E_F r| ≤ K_W * (r : ℝ) ^ (3 / 4 : ℝ) := by
    intro r hr1
    dsimp [E_F, a]
    rw [← sum_filter]
    exact sum_fW_approx hW r hr1
  have hlhs_rw : (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W), 1 / (r.totient : ℝ)) =
      ∑ r ∈ Icc 1 M, a r / (r : ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun r hr => ?_
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by have := (mem_Icc.mp hr).1; omega)
    dsimp [a]
    split_ifs
    · field_simp [hr_ne]
    · simp
  have hcW_parts := sum_div_by_parts (fun _ : ℕ => c_W) hM
  have hcW_sum : ∀ r : ℕ, ∑ _j ∈ Icc 1 r, c_W = c_W * (r : ℝ) := by
    intro r
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  simp_rw [hcW_sum] at hcW_parts
  have ha_parts := sum_div_by_parts a hM
  have hdiff_harm : (∑ r ∈ Icc 1 M, a r / (r : ℝ)) - c_W * (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) =
      E_F M / (M : ℝ) + ∑ r ∈ Ico 1 M, E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
    have hmul_sum : c_W * (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) = ∑ r ∈ Icc 1 M, c_W / (r : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun r _ => by ring
    rw [hmul_sum, ha_parts, hcW_parts]
    have hsub_Ico : (∑ r ∈ Ico 1 M, (∑ j ∈ Icc 1 r, a j) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) -
        (∑ r ∈ Ico 1 M, (c_W * (r : ℝ)) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))) =
        ∑ r ∈ Ico 1 M, E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun r _ => by dsimp [E_F]; ring
    have hsub_M : (∑ j ∈ Icc 1 M, a j) / (M : ℝ) - (c_W * (M : ℝ)) / (M : ℝ) =
        E_F M / (M : ℝ) := by dsimp [E_F]; ring
    linarith
  have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM
  have hterm1 : |E_F M / (M : ℝ)| ≤ K_W := by
    rw [abs_div, abs_of_pos hM_posR]
    calc |E_F M| / (M : ℝ)
        ≤ (K_W * (M : ℝ) ^ (3 / 4 : ℝ)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (hEF_bd M hM) hM_posR.le
      _ ≤ (K_W * (M : ℝ) ^ (1 : ℝ)) / (M : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hKW_nn) hM_posR.le
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by norm_num)
      _ = K_W := by rw [Real.rpow_one, mul_div_cancel_right₀ K_W hM_posR.ne']
  have hterm2 : |∑ r ∈ Ico 1 M, E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))| ≤ 5 * K_W := by
    have hpt_r : ∀ r ∈ Ico 1 M,
        |E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))| ≤ K_W * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (mem_Ico.mp hr).1
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + 1 by omega)
      have hr_prod_pos : (0 : ℝ) < (r : ℝ) * ((r + 1 : ℕ) : ℝ) := mul_pos hr_pos hr1_pos
      have hr_sq : (r : ℝ) ^ 2 ≤ (r : ℝ) * ((r + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      rw [abs_div, abs_of_pos hr_prod_pos]
      calc |E_F r| / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))
          ≤ (K_W * (r : ℝ) ^ (3 / 4 : ℝ)) / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (hEF_bd r hr1) hr_prod_pos.le
        _ ≤ (K_W * (r : ℝ) ^ (3 / 4 : ℝ)) / ((r : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hr_sq
        _ = K_W * ((r : ℝ) ^ (3 / 4 : ℝ) * (r : ℝ) ^ (-2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_neg hr_pos.le]
            push_cast; ring
        _ = K_W * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add hr_pos]; norm_num
    calc |∑ r ∈ Ico 1 M, E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))|
        ≤ ∑ r ∈ Ico 1 M, |E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Ico 1 M, K_W * (r : ℝ) ^ (-(5 / 4 : ℝ)) := sum_le_sum hpt_r
      _ ≤ ∑ r ∈ Icc 1 M, K_W * (r : ℝ) ^ (-(5 / 4 : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (Ico_subset_Icc_self) fun _ _ _ => by positivity
      _ = K_W * ∑ r ∈ Icc 1 M, (r : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [← mul_sum]
      _ ≤ K_W * 5 := mul_le_mul_of_nonneg_left (sum_rpow_neg_five_fourths_le M) hKW_nn
      _ = 5 * K_W := by ring
  have hharm := harmonic_log_bounds hM
  have hharm_err : |c_W * (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) - c_W * Real.log (M : ℝ)| ≤ 1 := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hcW_nn]
    have habs1 : |(∑ r ∈ Icc 1 M, 1 / (r : ℝ)) - Real.log (M : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hharm.1, hharm.2]
    calc c_W * |(∑ r ∈ Icc 1 M, 1 / (r : ℝ)) - Real.log (M : ℝ)|
        ≤ 1 * 1 := mul_le_mul hcW_le1 habs1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [hlhs_rw]
  calc |(∑ r ∈ Icc 1 M, a r / (r : ℝ)) - c_W * Real.log (M : ℝ)|
      ≤ |(∑ r ∈ Icc 1 M, a r / (r : ℝ)) - c_W * (∑ r ∈ Icc 1 M, 1 / (r : ℝ))| +
          |c_W * (∑ r ∈ Icc 1 M, 1 / (r : ℝ)) - c_W * Real.log (M : ℝ)| := abs_sub_le _ _ _
    _ ≤ (|E_F M / (M : ℝ)| + |∑ r ∈ Ico 1 M, E_F r / ((r : ℝ) * ((r + 1 : ℕ) : ℝ))|) + 1 := by
        refine add_le_add ?_ hharm_err
        rw [hdiff_harm]; exact abs_add_le _ _
    _ ≤ (K_W + 5 * K_W) + 1 := add_le_add (add_le_add hterm1 hterm2) le_rfl
    _ = 7200 * (W : ℝ) + 2401 := by dsimp [K_W]; ring

/-- Discrete summation by parts for `∑_{n = 1}^M (A n - A (n - 1)) * ψ n` (`A 0 = 0`). -/
lemma sum_abel_by_parts (A ψ : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) (hA0 : A 0 = 0) :
    ∑ n ∈ Icc 1 M, (A n - A (n - 1)) * ψ n =
      A M * ψ M + ∑ n ∈ Ico 1 M, A n * (ψ n - ψ (n + 1)) := by
  induction M, hM using Nat.le_induction with
  | base => simp [hA0]
  | succ k hk ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), Finset.sum_Ico_succ_top hk, ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- Polymorphic Abel-integral comparison on `R1(M, W)` for decreasing `g : ℝ → ℝ` with antiderivative `G`. -/
lemma abel_log_integral_approx {W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M)
    (g G : ℝ → ℝ) (hG0 : G 0 = 0) (hg0 : g 0 ≤ 1)
    (hgnn : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hanti : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → g t₂ ≤ g t₁)
    (hcontG : ContinuousOn G (Set.Ici 0))
    (hderivG : ∀ t, 0 < t → HasDerivAt G (g t) t) :
    |(∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        g (Real.log (r : ℝ)) / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * G (Real.log (M : ℝ))| ≤ 7200 * (W : ℝ) + 2402 := by
  classical
  let c_W : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW
  have hcW_nn : 0 ≤ c_W := by dsimp [c_W]; positivity
  have hcW_le1 : c_W ≤ 1 := (div_le_one hW_posR).mpr (by exact_mod_cast Nat.totient_le W)
  let C_W : ℝ := 7200 * (W : ℝ) + 2401
  have hCW_nn : 0 ≤ C_W := by dsimp [C_W]; positivity
  let a (n : ℕ) : ℝ := if 1 ≤ n ∧ Squarefree n ∧ Nat.Coprime n W then 1 / (n.totient : ℝ) else 0
  let S_W (n : ℕ) : ℝ := ∑ r ∈ Icc 1 n, a r
  let L_0 (n : ℕ) : ℝ := if n = 0 then 0 else c_W * Real.log (n : ℝ)
  let A (n : ℕ) : ℝ := S_W n - L_0 n
  have hA0 : A 0 = 0 := by simp [A, S_W, L_0]
  have hA_bd : ∀ n : ℕ, |A n| ≤ C_W := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [hA0, abs_zero]; exact hCW_nn
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      dsimp [A, S_W, L_0]
      rw [if_neg hn0]
      have hfilt_eq : ∑ r ∈ Icc 1 n, a r =
          ∑ r ∈ (Icc 1 n).filter (fun r => Squarefree r ∧ Nat.Coprime r W), 1 / (r.totient : ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
        dsimp [a]; simp [hr1]
      rw [hfilt_eq]
      exact sum_sqfree_coprime_inv_totient hW n hn1
  let ψ (n : ℕ) : ℝ := g (Real.log (n : ℝ))
  have hψ_anti : ∀ n ∈ Ico 1 M, 0 ≤ ψ n - ψ (n + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
    have ht1 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have ht12 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast Nat.le_succ n)
    exact sub_nonneg.mpr (hanti _ _ ht1 ht12)
  have hψM_nn : 0 ≤ ψ M := hgnn _ (Real.log_nonneg (by exact_mod_cast hM))
  have hψ1_le1 : ψ 1 ≤ 1 := by dsimp [ψ]; rw [Nat.cast_one, Real.log_one]; exact hg0
  have han_diff : ∀ n ∈ Icc 1 M, S_W n - S_W (n - 1) = a n := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    dsimp [S_W]
    have hsplit : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp; omega)]
    ring
  have hlhs_sum : (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        g (Real.log (r : ℝ)) / (r.totient : ℝ)) = ∑ n ∈ Icc 1 M, a n * ψ n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    dsimp [a, ψ]
    by_cases h : Squarefree n ∧ Nat.Coprime n W
    · simp [hn1, h, div_eq_inv_mul]
    · simp [hn1, h]
  have habp := sum_abel_by_parts A ψ hM hA0
  have habp_sub : ∑ n ∈ Icc 1 M, (A n - A (n - 1)) * ψ n =
      (∑ n ∈ Icc 1 M, a n * ψ n) - ∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hd : A n - A (n - 1) = a n - (L_0 n - L_0 (n - 1)) := by
      dsimp [A]; rw [← han_diff n hn]; ring
    rw [hd, sub_mul]
  have herr_abel : |(∑ n ∈ Icc 1 M, a n * ψ n) - ∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n| ≤ C_W := by
    rw [← habp_sub, habp]
    have htel_ψ : ∑ n ∈ Ico 1 M, (ψ n - ψ (n + 1)) = ψ 1 - ψ M := sum_Ico_sub_succ ψ hM
    calc |A M * ψ M + ∑ n ∈ Ico 1 M, A n * (ψ n - ψ (n + 1))|
        ≤ |A M * ψ M| + |∑ n ∈ Ico 1 M, A n * (ψ n - ψ (n + 1))| := abs_add_le _ _
      _ ≤ C_W * ψ M + ∑ n ∈ Ico 1 M, |A n * (ψ n - ψ (n + 1))| := by
          refine add_le_add ?_ (abs_sum_le_sum_abs _ _)
          rw [abs_mul, abs_of_nonneg hψM_nn]
          exact mul_le_mul_of_nonneg_right (hA_bd M) hψM_nn
      _ ≤ C_W * ψ M + ∑ n ∈ Ico 1 M, C_W * (ψ n - ψ (n + 1)) := by
          refine add_le_add le_rfl (sum_le_sum fun n hn => ?_)
          rw [abs_mul, abs_of_nonneg (hψ_anti n hn)]
          exact mul_le_mul_of_nonneg_right (hA_bd n) (hψ_anti n hn)
      _ = C_W * ψ M + C_W * (ψ 1 - ψ M) := by rw [← mul_sum, htel_ψ]
      _ = C_W * ψ 1 := by ring
      _ ≤ C_W * 1 := mul_le_mul_of_nonneg_left hψ1_le1 hCW_nn
      _ = C_W := mul_one C_W
  -- Compare `∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n` to `c_W * G (log M)`
  have herr_G : |(∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n) - c_W * G (Real.log (M : ℝ))| ≤ 1 := by
    rcases eq_or_ne M 1 with rfl | hM_ne1
    · simp [L_0, hG0]
    · have hM2 : 2 ≤ M := by omega
      have hsplit1 : Icc 1 M = insert 1 (Ico 2 (M + 1)) := by
        ext x; simp only [mem_Icc, mem_insert, mem_Ico]; omega
      rw [hsplit1, sum_insert (by simp)]
      have hL1 : (L_0 1 - L_0 0) * ψ 1 = 0 := by simp [L_0]
      rw [hL1, zero_add]
      have hL_step : ∀ n ∈ Ico 2 (M + 1),
          (L_0 n - L_0 (n - 1)) * ψ n = c_W * ((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n) := by
        intro n hn
        have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
        dsimp [L_0]
        rw [if_neg (by omega), if_neg (by omega)]
        ring
      rw [sum_congr rfl hL_step, ← mul_sum]
      have hG_tel : G (Real.log (M : ℝ)) =
          ∑ n ∈ Ico 2 (M + 1), (G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ))) := by
        have hrew : ∑ n ∈ Ico 2 (M + 1), (G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ))) =
            ∑ m ∈ Ico 1 M, (G (Real.log ((m + 1 : ℕ) : ℝ)) - G (Real.log (m : ℝ))) := by
          refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; have := mem_Ico.mp hn; exact mem_Ico.mpr ⟨by omega, by omega⟩
          · intro n₁ hn₁ n₂ hn₂ h; have := mem_Ico.mp hn₁; have := mem_Ico.mp hn₂; omega
          · intro m hm; have := mem_Ico.mp hm; exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; have := mem_Ico.mp hn; rw [show n - 1 + 1 = n by omega]
        rw [hrew]
        have htel := sum_Ico_sub_succ (fun m : ℕ => G (Real.log (m : ℝ))) hM
        have hc : ∑ m ∈ Ico 1 M, (G (Real.log ((m + 1 : ℕ) : ℝ)) - G (Real.log (m : ℝ))) =
            -(∑ m ∈ Ico 1 M, (G (Real.log (m : ℝ)) - G (Real.log ((m + 1 : ℕ) : ℝ)))) := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun m _ => by ring
        rw [hc, htel, Nat.cast_one, Real.log_one, hG0]
        ring
      rw [hG_tel, ← mul_sub, abs_mul, abs_of_nonneg hcW_nn, ← sum_sub_distrib]
      have hmvt : ∀ n ∈ Ico 2 (M + 1),
          0 ≤ G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ)) -
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n ∧
            G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ)) -
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n ≤
              ψ (n - 1) - ψ n := by
        intro n hn
        have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
        let t₁ := Real.log ((n - 1 : ℕ) : ℝ)
        let t₂ := Real.log (n : ℝ)
        have ht₁_nn : 0 ≤ t₁ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n - 1 by omega))
        have ht₁₂ : t₁ < t₂ := Real.log_lt_log (by exact_mod_cast (show 0 < n - 1 by omega))
          (by exact_mod_cast (show n - 1 < n by omega))
        have hcont_sub : ContinuousOn G (Set.Icc t₁ t₂) :=
          hcontG.mono fun x hx => Set.mem_Ici.mpr (ht₁_nn.trans hx.1)
        have hder_sub : ∀ x ∈ Set.Ioo t₁ t₂, HasDerivAt G (g x) x :=
          fun x hx => hderivG x (lt_of_le_of_lt ht₁_nn hx.1)
        obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope G g ht₁₂ hcont_sub hder_sub
        have hpos_dt : 0 < t₂ - t₁ := sub_pos.mpr ht₁₂
        have hG_diff : G t₂ - G t₁ = (t₂ - t₁) * g ξ := by
          have := (div_eq_iff hpos_dt.ne').mp hsl.symm
          linarith
        have hg_lo : g t₂ ≤ g ξ := hanti ξ t₂ (ht₁_nn.trans hξ.1.le) hξ.2.le
        have hg_hi : g ξ ≤ g t₁ := hanti t₁ ξ ht₁_nn hξ.1.le
        have hdt_le1 : t₂ - t₁ ≤ 1 := by
          dsimp [t₁, t₂]
          have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
          rw [← Real.log_div (by positivity) hnm1_pos.ne']
          calc Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ))
              ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) - 1 := Real.log_le_sub_one_of_pos (by positivity)
            _ = 1 / ((n - 1 : ℕ) : ℝ) := by
                field_simp [hnm1_pos.ne']
                rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
            _ ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ n - 1 by omega)) hnm1_pos.le
        change 0 ≤ G t₂ - G t₁ - (t₂ - t₁) * g t₂ ∧ G t₂ - G t₁ - (t₂ - t₁) * g t₂ ≤ g t₁ - g t₂
        rw [hG_diff]
        refine ⟨by nlinarith, ?_⟩
        calc (t₂ - t₁) * g ξ - (t₂ - t₁) * g t₂
            = (t₂ - t₁) * (g ξ - g t₂) := by ring
          _ ≤ 1 * (g t₁ - g t₂) :=
              mul_le_mul hdt_le1 (by linarith) (by linarith) zero_le_one
          _ = g t₁ - g t₂ := one_mul _
      have hneg_sum : ∑ n ∈ Ico 2 (M + 1),
            ((Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n -
              (G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ)))) =
          -(∑ n ∈ Ico 2 (M + 1),
              (G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ)) -
                (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n)) := by
        rw [← sum_neg_distrib]; refine sum_congr rfl fun n _ => by ring
      rw [hneg_sum, abs_neg, abs_of_nonneg (sum_nonneg fun n hn => (hmvt n hn).1)]
      have hsum_ψ : ∑ n ∈ Ico 2 (M + 1), (ψ (n - 1) - ψ n) = ψ 1 - ψ M := by
        have hrew : ∑ n ∈ Ico 2 (M + 1), (ψ (n - 1) - ψ n) =
            ∑ m ∈ Ico 1 M, (ψ m - ψ (m + 1)) := by
          refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
          · intro n hn; have := mem_Ico.mp hn; exact mem_Ico.mpr ⟨by omega, by omega⟩
          · intro n₁ hn₁ n₂ hn₂ h; have := mem_Ico.mp hn₁; have := mem_Ico.mp hn₂; omega
          · intro m hm; have := mem_Ico.mp hm; exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro n hn; have := mem_Ico.mp hn; rw [show n - 1 + 1 = n by omega]
        rw [hrew, sum_Ico_sub_succ ψ hM]
      have hbd1 : ∑ n ∈ Ico 2 (M + 1),
            (G (Real.log (n : ℝ)) - G (Real.log ((n - 1 : ℕ) : ℝ)) -
              (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * ψ n) ≤ 1 := by
        calc _ ≤ ∑ n ∈ Ico 2 (M + 1), (ψ (n - 1) - ψ n) := sum_le_sum fun n hn => (hmvt n hn).2
          _ = ψ 1 - ψ M := hsum_ψ
          _ ≤ 1 := by linarith
      calc c_W * (∑ n ∈ Ico 2 (M + 1), _) ≤ 1 * 1 :=
            mul_le_mul hcW_le1 hbd1 (sum_nonneg fun n hn => (hmvt n hn).1) zero_le_one
        _ = 1 := one_mul 1
  rw [hlhs_sum]
  calc |(∑ n ∈ Icc 1 M, a n * ψ n) - c_W * G (Real.log (M : ℝ))|
      ≤ |(∑ n ∈ Icc 1 M, a n * ψ n) - ∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n| +
          |(∑ n ∈ Icc 1 M, (L_0 n - L_0 (n - 1)) * ψ n) - c_W * G (Real.log (M : ℝ))| := abs_sub_le _ _ _
    _ ≤ C_W + 1 := add_le_add herr_abel herr_G
    _ = 7200 * (W : ℝ) + 2402 := by dsimp [C_W]; ring

/-- Maynard 1D sum `J₁`: asymptotic for `∑_{r ∈ R₁(M, W)} (1 + β log r)⁻¹ / φ(r)`. -/
lemma J1_approx {W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) :
    |(∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        ((1 + β * Real.log (r : ℝ))⁻¹) / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * ((1 / β) * Real.log (1 + β * Real.log (M : ℝ)))| ≤
      7200 * (W : ℝ) + 2402 := by
  refine abel_log_integral_approx hW hM
    (fun t => (1 + β * t)⁻¹) (fun t => (1 / β) * Real.log (1 + β * t))
    (by simp) (by simp)
    (fun t ht => inv_nonneg.mpr (by nlinarith))
    (fun t₁ t₂ ht₁ hle => inv_anti₀ (by nlinarith) (by nlinarith))
    ?_ ?_
  · refine ContinuousOn.const_mul (ContinuousOn.log (by fun_prop) ?_) (1 / β)
    intro x hx; have hx0 : 0 ≤ x := hx; positivity
  · intro t ht
    have hpos : 1 + β * t ≠ 0 := by positivity
    have hd_inner : HasDerivAt (fun u => 1 + β * u) β t := by
      simpa using (hasDerivAt_id t).const_mul β |>.const_add 1
    have hd_log := (hd_inner.log hpos).const_mul (1 / β)
    have heq : (1 / β) * (β / (1 + β * t)) = (1 + β * t)⁻¹ := by
      field_simp [hβ.ne', hpos]
    exact heq ▸ hd_log

/-- Maynard 1D sum `J₂`: asymptotic for `∑_{r ∈ R₁(M, W)} ((1 + β log r)⁻¹)^2 / φ(r)`. -/
lemma J2_approx {W M : ℕ} (hW : 1 ≤ W) (hM : 1 ≤ M) {β : ℝ} (hβ : 0 < β) :
    |(∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2) / (r.totient : ℝ)) -
      ((W.totient : ℝ) / (W : ℝ)) * ((1 / β) * (1 - (1 + β * Real.log (M : ℝ))⁻¹))| ≤
      7200 * (W : ℝ) + 2402 := by
  refine abel_log_integral_approx hW hM
    (fun t => ((1 + β * t)⁻¹) ^ 2) (fun t => (1 / β) * (1 - (1 + β * t)⁻¹))
    (by simp) (by simp)
    (fun t _ => sq_nonneg _)
    (fun t₁ t₂ ht₁ hle => by
      have ht₂ : 0 ≤ t₂ := ht₁.trans hle
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by nlinarith)) (inv_anti₀ (by nlinarith) (by nlinarith)) 2)
    ?_ ?_
  · refine ContinuousOn.const_mul (continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) ?_)) (1 / β)
    intro x hx; have hx0 : 0 ≤ x := hx; positivity
  · intro t ht
    have hpos : 1 + β * t ≠ 0 := by positivity
    have hd_inner : HasDerivAt (fun u => 1 + β * u) β t := by
      simpa using (hasDerivAt_id t).const_mul β |>.const_add 1
    have hd_inv := hd_inner.inv hpos
    have hd_G := ((hasDerivAt_const t (1 : ℝ)).sub hd_inv).const_mul (1 / β)
    have heq : (1 / β) * (0 - (-β / (1 + β * t) ^ 2)) = ((1 + β * t)⁻¹) ^ 2 := by
      rw [inv_pow]; field_simp [hβ.ne', hpos]; ring
    exact heq ▸ hd_G

/-- Pointwise bound `J_log ≤ (1 / β) * J₁` requiring zero calculus. -/
lemma Jlog_le_inv_beta_mul_J1 {W M : ℕ} {β : ℝ} (hβ : 0 < β) :
    (∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2) / (r.totient : ℝ)) ≤
      (1 / β) * ∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        ((1 + β * Real.log (r : ℝ))⁻¹) / (r.totient : ℝ) := by
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
  have hd_pos : 0 < 1 + β * Real.log (r : ℝ) := by positivity
  have hpt : Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2) ≤
      (1 / β) * (1 + β * Real.log (r : ℝ))⁻¹ := by
    have h1 : β * Real.log (r : ℝ) ≤ 1 + β * Real.log (r : ℝ) := by linarith
    calc Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2)
        = (1 / β) * ((β * Real.log (r : ℝ)) / (1 + β * Real.log (r : ℝ))) *
            (1 + β * Real.log (r : ℝ))⁻¹ := by
          rw [sq]; field_simp [hβ.ne', hd_pos.ne']
      _ ≤ (1 / β) * 1 * (1 + β * Real.log (r : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left ((div_le_one hd_pos).mpr h1) (by positivity)
      _ = (1 / β) * (1 + β * Real.log (r : ℝ))⁻¹ := by ring
  have h : Real.log (r : ℝ) * ((1 + β * Real.log (r : ℝ))⁻¹) ^ 2 / (r.totient : ℝ) ≤
      ((1 / β) * (1 + β * Real.log (r : ℝ))⁻¹) / (r.totient : ℝ) :=
    div_le_div_of_nonneg_right hpt (Nat.cast_nonneg r.totient)
  calc Real.log (r : ℝ) * ((1 + β * Real.log (r : ℝ))⁻¹) ^ 2 / (r.totient : ℝ)
      ≤ ((1 / β) * (1 + β * Real.log (r : ℝ))⁻¹) / (r.totient : ℝ) := h
    _ = (1 / β) * (((1 + β * Real.log (r : ℝ))⁻¹) / (r.totient : ℝ)) := by ring

/-- Prime-divisibility slice bound on `R₁(M, W)`: for any prime `p` and decreasing non-negative `u`,
`∑_{r ∈ R₁(M, W), p ∣ r} u(r) / φ(r) ≤ (1 / (p - 1)) * ∑_{r ∈ R₁(M, W)} u(r) / φ(r)`. -/
lemma sum_R1_dvd_prime_le {W M p : ℕ} (hp : p.Prime)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M, 0 ≤ u r)
    (hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M → u r₂ ≤ u r₁) :
    (∑ r ∈ ((Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W)).filter (fun r => p ∣ r),
        u r / (r.totient : ℝ)) ≤
      (1 / ((p - 1 : ℕ) : ℝ)) *
        ∑ r ∈ (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W), u r / (r.totient : ℝ) := by
  classical
  let R1 := (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W)
  let R1_p := R1.filter (fun r => p ∣ r)
  have hmaps : ∀ r ∈ R1_p, r / p ∈ R1 := by
    intro r hr
    obtain ⟨hr_R1, hpr⟩ := mem_filter.mp hr
    obtain ⟨hr_Icc, hsq, hcop⟩ := mem_filter.mp hr_R1
    obtain ⟨hr1, hrM⟩ := mem_Icc.mp hr_Icc
    have hm1 : 1 ≤ r / p := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
    have hmM : r / p ≤ M := (Nat.div_le_self r p).trans hrM
    have hm_sq : Squarefree (r / p) := hsq.squarefree_of_dvd ⟨p, (Nat.div_mul_cancel hpr).symm⟩
    have hm_cop : Nat.Coprime (r / p) W :=
      Nat.Coprime.coprime_dvd_left ⟨p, (Nat.div_mul_cancel hpr).symm⟩ hcop
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hmM⟩, hm_sq, hm_cop⟩
  have hinj : Set.InjOn (fun r => r / p) (R1_p : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp at heq
    have hd1 : p ∣ r₁ := (mem_filter.mp hr₁).2
    have hd2 : p ∣ r₂ := (mem_filter.mp hr₂).2
    calc r₁ = p * (r₁ / p) := (Nat.mul_div_cancel' hd1).symm
      _ = p * (r₂ / p) := by rw [heq]
      _ = r₂ := Nat.mul_div_cancel' hd2
  have hpt : ∀ r ∈ R1_p,
      u r / (r.totient : ℝ) ≤ (1 / ((p - 1 : ℕ) : ℝ)) * (u (r / p) / ((r / p).totient : ℝ)) := by
    intro r hr
    obtain ⟨hr_R1, hpr⟩ := mem_filter.mp hr
    obtain ⟨hr_Icc, hsq, _⟩ := mem_filter.mp hr_R1
    obtain ⟨hr1, hrM⟩ := mem_Icc.mp hr_Icc
    let m := r / p
    have hr_eq : p * m = r := Nat.mul_div_cancel' hpr
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
    have hm_le_r : m ≤ r := Nat.div_le_self r p
    have hnpm : ¬ p ∣ m := fun ⟨k, hk⟩ =>
      hp.not_isUnit (hsq p ⟨k, by rw [← hr_eq, hk]; ring⟩)
    have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
    have htot : (r.totient : ℝ) = ((p - 1 : ℕ) : ℝ) * (m.totient : ℝ) := by
      rw [← hr_eq, Nat.totient_mul hcop_pm, Nat.totient_prime hp, Nat.cast_mul]
    have hu_le : u r ≤ u m := hu_anti m r hm1 hm_le_r hrM
    rw [htot]
    calc u r / (((p - 1 : ℕ) : ℝ) * (m.totient : ℝ))
        ≤ u m / (((p - 1 : ℕ) : ℝ) * (m.totient : ℝ)) :=
          div_le_div_of_nonneg_right hu_le (by positivity)
      _ = (1 / ((p - 1 : ℕ) : ℝ)) * (u m / (m.totient : ℝ)) := by ring
  let g_val (m : ℕ) : ℝ := (1 / ((p - 1 : ℕ) : ℝ)) * (u m / (m.totient : ℝ))
  calc ∑ r ∈ R1_p, u r / (r.totient : ℝ)
      ≤ ∑ r ∈ R1_p, g_val (r / p) := sum_le_sum hpt
    _ = ∑ m ∈ R1_p.image (fun r => r / p), g_val m := (Finset.sum_image (f := g_val) hinj).symm
    _ ≤ ∑ m ∈ R1, g_val m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro m hm; obtain ⟨r, hr, rfl⟩ := mem_image.mp hm; exact hmaps r hr
        · intro m hm _
          have hm_Icc : m ∈ Icc 1 M := (mem_filter.mp hm).1
          dsimp [g_val]
          exact mul_nonneg (by positivity) (div_nonneg (hu_nn m hm_Icc) (Nat.cast_nonneg _))
    _ = (1 / ((p - 1 : ℕ) : ℝ)) * ∑ m ∈ R1, u m / (m.totient : ℝ) := by
        dsimp [g_val]; rw [← mul_sum]

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 2a: `W`-Trick CRT & 1D Selberg Divisor Sums
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- `W`-trick Chinese Remainder Theorem: for any admissible finite set `H₀` and `w ≥ 2`,
putting `W = ∏_{p ≤ w} p`, there exists `b₀ < W` such that `Coprime (b₀ + a) W` for all `a ∈ H₀`. -/
lemma exists_W_trick_residue {H₀ : Finset ℕ}
    (hadm : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H₀, ¬ p ∣ x + a)
    {w : ℕ} (hw : 2 ≤ w) :
    let W := ∏ p ∈ Nat.primesLE w, p
    1 ≤ W ∧ 2 ∣ W ∧ Squarefree W ∧
      (∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) ∧
      ∃ b₀ < W, ∀ a ∈ H₀, Nat.Coprime (b₀ + a) W := by
  classical
  let P_set := Nat.primesLE w
  let W := ∏ p ∈ P_set, p
  have hW_ge1 : 1 ≤ W := Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  have h2_mem : 2 ∈ P_set := Nat.mem_primesLE.mpr ⟨hw, Nat.prime_two⟩
  have h2_dvd : 2 ∣ W := Finset.dvd_prod_of_mem id h2_mem
  have hW_sq : Squarefree W := squarefree_prod_primes fun p hp => (Nat.mem_primesLE.mp hp).2
  have hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W := fun p hp hpw =>
    Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨hpw, hp⟩)
  -- CRT induction on finite sets of primes `S`
  have hcrt : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∃ b < (∏ p ∈ S, p), ∀ p ∈ S, ∀ a ∈ H₀, ¬ p ∣ b + a := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp, fun p hp => False.elim (notMem_empty p hp)⟩
    | @insert q S' hq ih =>
      intro hpr
      have hq_pr : q.Prime := hpr q (mem_insert_self q S')
      have hS'_pr : ∀ p ∈ S', p.Prime := fun p hp => hpr p (mem_insert_of_mem hp)
      obtain ⟨b', hb'_lt, hb'_nd⟩ := ih hS'_pr
      obtain ⟨x_q, hx_q⟩ := hadm q hq_pr
      let P' := ∏ p ∈ S', p
      have hP'_pos : 0 < P' := Finset.prod_pos fun p hp => (hS'_pr p hp).pos
      have hq_nd_P' : ¬ q ∣ P' := by
        intro hd
        obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq_pr.prime _).mp hd
        have heq : p = q := ((hS'_pr p hp).dvd_iff_eq hq_pr.ne_one).mp hqp
        exact hq (heq.symm ▸ hp)
      have hcop : Nat.Coprime q P' := hq_pr.coprime_iff_not_dvd.mpr hq_nd_P'
      let cr := Nat.chineseRemainder hcop x_q b'
      have hcr_lt : cr.val < q * P' := Nat.chineseRemainder_lt_mul hcop x_q b' hq_pr.ne_zero hP'_pos.ne'
      rw [prod_insert hq]
      refine ⟨cr.val, hcr_lt, ?_⟩
      intro p hp a ha
      rcases mem_insert.mp hp with hpq | hpS'
      · subst hpq
        intro hdvd
        have hmeq : cr.val + a ≡ x_q + a [MOD p] := cr.property.1.add_right a
        exact hx_q a ha ((Nat.ModEq.dvd_iff hmeq dvd_rfl).mp hdvd)
      · intro hdvd
        have hp_dvd_P' : p ∣ P' := Finset.dvd_prod_of_mem id hpS'
        have hmeq_P' : cr.val + a ≡ b' + a [MOD P'] := cr.property.2.add_right a
        have hmeq_p : cr.val + a ≡ b' + a [MOD p] := Nat.ModEq.of_dvd hp_dvd_P' hmeq_P'
        exact hb'_nd p hpS' a ha ((Nat.ModEq.dvd_iff hmeq_p dvd_rfl).mp hdvd)
  obtain ⟨b₀, hb₀_lt, hb₀_nd⟩ := hcrt P_set (fun p hp => (Nat.mem_primesLE.mp hp).2)
  refine ⟨hW_ge1, h2_dvd, hW_sq, hp_dvd_W, b₀, hb₀_lt, ?_⟩
  intro a ha
  refine Nat.coprime_prod_right_iff.mpr fun p hp => ?_
  have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp).2
  exact (hp_pr.coprime_iff_not_dvd.mpr (hb₀_nd p hp a ha)).symm

/-- Pairwise coprimality of `W`-tricked linear forms `W * n + b₀ + a` (`a ∈ H₀`, `a < w`). -/
lemma W_trick_forms_coprime {H₀ : Finset ℕ} {w W b₀ : ℕ}
    (hH_lt : ∀ a ∈ H₀, a < w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    (hb₀_cop : ∀ a ∈ H₀, Nat.Coprime (b₀ + a) W) (n : ℕ) :
    (∀ a ∈ H₀, Nat.Coprime (W * n + b₀ + a) W) ∧
      (∀ a₁ ∈ H₀, ∀ a₂ ∈ H₀, a₁ ≠ a₂ → Nat.Coprime (W * n + b₀ + a₁) (W * n + b₀ + a₂)) := by
  have h1 : ∀ a ∈ H₀, Nat.Coprime (W * n + b₀ + a) W := by
    intro a ha
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let q := (Nat.gcd (W * n + b₀ + a) W).minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq1 : q ∣ W * n + b₀ + a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hqW : q ∣ W := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hqba : q ∣ b₀ + a := by
      have hsub : (W * n + b₀ + a) - W * n = b₀ + a := by omega
      exact hsub ▸ Nat.dvd_sub hq1 (dvd_mul_of_dvd_left hqW n)
    exact hq.not_dvd_one ((hb₀_cop a ha).gcd_eq_one ▸ Nat.dvd_gcd hqba hqW)
  refine ⟨h1, ?_⟩
  intro a₁ ha₁ a₂ ha₂ hne
  by_contra hncop
  have hg_ne1 : Nat.gcd (W * n + b₀ + a₁) (W * n + b₀ + a₂) ≠ 1 := hncop
  let g := Nat.gcd (W * n + b₀ + a₁) (W * n + b₀ + a₂)
  let p := g.minFac
  have hp : p.Prime := Nat.minFac_prime hg_ne1
  have hpg : p ∣ g := Nat.minFac_dvd g
  have hp1 : p ∣ W * n + b₀ + a₁ := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ W * n + b₀ + a₂ := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  by_cases hpw : p ≤ w
  · have hpW : p ∣ W := hp_dvd_W p hp hpw
    exact hp.not_dvd_one ((h1 a₁ ha₁).gcd_eq_one ▸ Nat.dvd_gcd hp1 hpW)
  · have hwp : w < p := lt_of_not_ge hpw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (W * n + b₀ + a₂) - (W * n + b₀ + a₁) = a₂ - a₁ := by omega
      have hpd_diff : p ∣ a₂ - a₁ := hsub ▸ Nat.dvd_sub hp2 hp1
      have hle : p ≤ a₂ - a₁ := Nat.le_of_dvd (by omega) hpd_diff
      have ha2_lt : a₂ < w := hH_lt a₂ ha₂
      omega
    · have hsub : (W * n + b₀ + a₁) - (W * n + b₀ + a₂) = a₁ - a₂ := by omega
      have hpd_diff : p ∣ a₁ - a₂ := hsub ▸ Nat.dvd_sub hp1 hp2
      have hle : p ≤ a₁ - a₂ := Nat.le_of_dvd (by omega) hpd_diff
      have ha1_lt : a₁ < w := hH_lt a₁ ha₁
      omega

/-- Selberg identity for `S₁`: `1 / lcm(d, e) = (1 / (d * e)) * ∑_{r ∣ gcd(d, e)} φ(r)`. -/
lemma inv_lcm_eq_sum_totient {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    1 / (Nat.lcm d e : ℝ) =
      (1 / ((d : ℝ) * (e : ℝ))) * ∑ r ∈ (Nat.gcd d e).divisors, (r.totient : ℝ) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he0 : (0 : ℝ) < e := by exact_mod_cast he
  have hsum : (∑ r ∈ (Nat.gcd d e).divisors, (r.totient : ℝ)) = (Nat.gcd d e : ℝ) := by
    exact_mod_cast Nat.sum_totient (Nat.gcd d e)
  rw [hsum]
  have hprod : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hlcm_pos : 0 < Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hlcm_ne : (Nat.lcm d e : ℝ) ≠ 0 := by exact_mod_cast hlcm_pos.ne'
  field_simp [hd0.ne', he0.ne', hlcm_ne]
  linarith

/-- Multiplicative totient-difference function `φ₁(r) = ∏_{p ∈ r.primeFactors} (p - 2)`. -/
noncomputable def phi1 (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) - 2)

lemma phi1_one : phi1 1 = 1 := by unfold phi1; simp

lemma phi1_mul_coprime {a b : ℕ} (_ha : a ≠ 0) (_hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    phi1 (a * b) = phi1 a * phi1 b := by
  unfold phi1
  rw [Nat.Coprime.primeFactors_mul hcop, Finset.prod_union hcop.disjoint_primeFactors]

lemma phi1_prime {p : ℕ} (hp : p.Prime) : phi1 p = (p : ℝ) - 2 := by
  unfold phi1
  rw [hp.primeFactors, prod_singleton]

lemma sum_divisors_phi1_eq_totient :
    ∀ g : ℕ, 1 ≤ g → Squarefree g →
      ∑ r ∈ g.divisors, phi1 r = (g.totient : ℝ) := by
  intro g
  induction g using Nat.strong_induction_on with
  | h g ih =>
    intro hg1 hgsq
    by_cases hgt : 1 < g
    · let p := g.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ g := Nat.minFac_dvd g
      let m := g / p
      have hg_eq : p * m = g := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hg1 hp_dvd) hp.pos
      have hm_lt : m < g := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hgsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hnpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
        hp.not_isUnit (hgsq p ⟨u, by rw [← hg_eq, hu]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
      have ihm := ih m hm_lt hm1 hm_sq
      -- Partition `(p * m).divisors` into `m.divisors` and `(m.divisors).image (p * ·)`
      have hdiv_union : (p * m).divisors = m.divisors ∪ m.divisors.image (fun r => p * r) := by
        ext d
        simp only [mem_union, mem_image, Nat.mem_divisors]
        have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
        have hm_ne : m ≠ 0 := by omega
        constructor
        · rintro ⟨hd, _⟩
          by_cases hpd : p ∣ d
          · obtain ⟨r, rfl⟩ := hpd
            right
            exact ⟨r, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm_ne⟩, rfl⟩
          · left
            exact ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
        · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hd p, hpm_ne⟩
          · exact ⟨mul_dvd_mul_left p hr, hpm_ne⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun r => p * r)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨r, _, rfl⟩ := mem_image.mp hd2
        exact hnpm (dvd_trans ⟨r, rfl⟩ (Nat.mem_divisors.mp hd1).1)
      have hinj : Function.Injective (fun r => p * r) := fun r₁ r₂ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h
      rw [← hg_eq, hdiv_union, sum_union hdisj, sum_image fun x _ y _ h => hinj h]
      have hmul_sum : ∑ r ∈ m.divisors, phi1 (p * r) = ((p : ℝ) - 2) * ∑ r ∈ m.divisors, phi1 r := by
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hr_dvd : r ∣ m := (Nat.mem_divisors.mp hr).1
        have hr_ne : r ≠ 0 := (Nat.pos_of_dvd_of_pos hr_dvd hm1).ne'
        have hnpr : ¬ p ∣ r := fun hpr => hnpm (dvd_trans hpr hr_dvd)
        rw [phi1_mul_coprime hp.ne_zero hr_ne (hp.coprime_iff_not_dvd.mpr hnpr), phi1_prime hp]
      rw [hmul_sum, ihm, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul,
        Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
      ring
    · have hg_one : g = 1 := by omega
      subst hg_one
      simp [phi1_one]

lemma totient_gcd_mul_totient_lcm_sqfree {d e : ℕ}
    (hd1 : 1 ≤ d) (he1 : 1 ≤ e) (hdsq : Squarefree d) (hesq : Squarefree e) :
    (Nat.gcd d e).totient * (Nat.lcm d e).totient = d.totient * e.totient := by
  let g := Nat.gcd d e
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd1
  have hg_d : g ∣ d := Nat.gcd_dvd_left d e
  have hg_e : g ∣ e := Nat.gcd_dvd_right d e
  let d' := d / g
  let e' := e / g
  have hd_eq : g * d' = d := Nat.mul_div_cancel' hg_d
  have he_eq : g * e' = e := Nat.mul_div_cancel' hg_e
  have hcop_gd' : Nat.Coprime g d' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p := (Nat.gcd g d').minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpg : p ∣ g := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left g d')
    have hpd' : p ∣ d' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right g d')
    exact hp.not_isUnit (hdsq p (hd_eq ▸ mul_dvd_mul hpg hpd'))
  have hcop_ge' : Nat.Coprime g e' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    let p := (Nat.gcd g e').minFac
    have hp : p.Prime := Nat.minFac_prime hne1
    have hpg : p ∣ g := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left g e')
    have hpe' : p ∣ e' := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right g e')
    exact hp.not_isUnit (hesq p (he_eq ▸ mul_dvd_mul hpg hpe'))
  have hcop_d'e' : Nat.Coprime d' e' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlcm_eq : Nat.lcm d e = g * (d' * e') := by
    have h2 : g * Nat.lcm d e = g * (g * (d' * e')) := by
      calc g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
        _ = (g * d') * (g * e') := by rw [← hd_eq, ← he_eq]
        _ = g * (g * (d' * e')) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h2
  rw [hlcm_eq, Nat.totient_mul (hcop_gd'.mul_right hcop_ge'), Nat.totient_mul hcop_d'e']
  have htd : d.totient = g.totient * d'.totient := by rw [← hd_eq, Nat.totient_mul hcop_gd']
  have hte : e.totient = g.totient * e'.totient := by rw [← he_eq, Nat.totient_mul hcop_ge']
  rw [htd, hte]
  ring

/-- Selberg identity for `S₂^{(m)}`: for squarefree `d, e ≥ 1`,
`1 / φ(lcm(d, e)) = (1 / (φ(d) * φ(e))) * ∑_{r ∣ gcd(d, e)} φ₁(r)`. -/
lemma inv_totient_lcm_eq_sum_phi1 {d e : ℕ}
    (hd1 : 1 ≤ d) (he1 : 1 ≤ e) (hdsq : Squarefree d) (hesq : Squarefree e) :
    1 / ((Nat.lcm d e).totient : ℝ) =
      (1 / ((d.totient : ℝ) * (e.totient : ℝ))) * ∑ r ∈ (Nat.gcd d e).divisors, phi1 r := by
  have hg1 : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e hd1
  have hgsq : Squarefree (Nat.gcd d e) := hdsq.squarefree_of_dvd (Nat.gcd_dvd_left d e)
  rw [sum_divisors_phi1_eq_totient (Nat.gcd d e) hg1 hgsq]
  have hprod : ((Nat.gcd d e).totient : ℝ) * ((Nat.lcm d e).totient : ℝ) =
      (d.totient : ℝ) * (e.totient : ℝ) := by
    exact_mod_cast totient_gcd_mul_totient_lcm_sqfree hd1 he1 hdsq hesq
  have hdt_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd1).ne'
  have het_ne : (e.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr he1).ne'
  have hlcm_pos : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hlt_ne : ((Nat.lcm d e).totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hlcm_pos).ne'
  field_simp [hdt_ne, het_ne, hlt_ne]
  linarith

/-- Möbius inversion on squarefree `t ≥ 1`: `∑_{d ∈ t.divisors} μ(d) = if t = 1 then 1 else 0`. -/
lemma sum_divisors_moebius_of_squarefree {t : ℕ} (ht1 : 1 ≤ t) (htsq : Squarefree t) :
    ∑ d ∈ t.divisors, (μ d : ℝ) = if t = 1 then 1 else 0 := by
  revert ht1 htsq
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht1 htsq
    by_cases hgt : 1 < t
    · let p := t.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      let m := t / p
      have ht_eq : p * m = t := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd ht1 hp_dvd) hp.pos
      have hm_sq : Squarefree m := htsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hnpm : ¬ p ∣ m := fun ⟨k, hk⟩ =>
        hp.not_isUnit (htsq p ⟨k, by rw [← ht_eq, hk]; ring⟩)
      have hdiv_union : (p * m).divisors = m.divisors ∪ m.divisors.image (fun r => p * r) := by
        ext d
        simp only [mem_union, mem_image, Nat.mem_divisors]
        have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
        have hm_ne : m ≠ 0 := by omega
        constructor
        · rintro ⟨hd, _⟩
          by_cases hpd : p ∣ d
          · obtain ⟨r, rfl⟩ := hpd
            exact Or.inr ⟨r, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm_ne⟩, rfl⟩
          · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
        · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hd p, hpm_ne⟩
          · exact ⟨mul_dvd_mul_left p hr, hpm_ne⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun r => p * r)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨r, _, rfl⟩ := mem_image.mp hd2
        exact hnpm (dvd_trans ⟨r, rfl⟩ (Nat.mem_divisors.mp hd1).1)
      rw [if_neg (by omega), ← ht_eq, hdiv_union, sum_union hdisj,
        sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hneg : ∑ r ∈ m.divisors, (μ (p * r) : ℝ) = -(∑ r ∈ m.divisors, (μ r : ℝ)) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun r hr => ?_
        have hr_dvd : r ∣ m := (Nat.mem_divisors.mp hr).1
        have hr_sq : Squarefree r := hm_sq.squarefree_of_dvd hr_dvd
        have hnpr : ¬ p ∣ r := fun hpr => hnpm (dvd_trans hpr hr_dvd)
        have hpr_sq : Squarefree (p * r) :=
          (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hnpr)).mpr ⟨hp.squarefree, hr_sq⟩
        rw [ArithmeticFunction.moebius_apply_of_squarefree hpr_sq,
          ArithmeticFunction.moebius_apply_of_squarefree hr_sq,
          ArithmeticFunction.cardFactors_mul hp.ne_zero (Nat.pos_of_dvd_of_pos hr_dvd hm1).ne',
          ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
        push_cast; ring
      rw [hneg]; ring
    · have ht_one : t = 1 := by omega
      subst ht_one; simp

/-- 1D Möbius divisor-interval identity for `S₁`: for squarefree `s ≥ 1` and `u ≥ 1`,
`∑_{d ∈ s.divisors, u ∣ d} μ(d) = if u = s then μ(u) else 0`. -/
lemma sum_moebius_dvd_of_squarefree {s u : ℕ} (hs1 : 1 ≤ s) (hssq : Squarefree s) (hu1 : 1 ≤ u) :
    ∑ d ∈ s.divisors.filter (fun d => u ∣ d), (μ d : ℝ) =
      if u = s then (μ u : ℝ) else 0 := by
  classical
  by_cases hus : u ∣ s
  · let t := s / u
    have hs_eq : u * t = s := Nat.mul_div_cancel' hus
    have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hs1 hus) hu1
    have hcop_ut : Nat.Coprime u t := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let p := (Nat.gcd u t).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hpu : p ∣ u := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left u t)
      have hpt : p ∣ t := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right u t)
      exact hp.not_isUnit (hssq p (hs_eq ▸ mul_dvd_mul hpu hpt))
    have hu_sq : Squarefree u := hssq.squarefree_of_dvd hus
    have ht_sq : Squarefree t := hssq.squarefree_of_dvd ⟨u, by rw [← hs_eq, mul_comm]⟩
    have hbij : s.divisors.filter (fun d => u ∣ d) = t.divisors.image (fun d' => u * d') := by
      ext d
      simp only [mem_filter, mem_image, Nat.mem_divisors]
      have hs0 : s ≠ 0 := by omega
      have ht0 : t ≠ 0 := by omega
      constructor
      · rintro ⟨⟨hds, _⟩, hud⟩
        obtain ⟨d', rfl⟩ := hud
        exact ⟨d', ⟨Nat.dvd_of_mul_dvd_mul_left hu1 (hs_eq.symm ▸ hds), ht0⟩, rfl⟩
      · rintro ⟨d', ⟨hd't, _⟩, rfl⟩
        exact ⟨⟨hs_eq ▸ mul_dvd_mul_left u hd't, hs0⟩, ⟨d', rfl⟩⟩
    rw [hbij, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hu1 h)]
    have hmu_mul : ∀ d' ∈ t.divisors, (μ (u * d') : ℝ) = (μ u : ℝ) * (μ d' : ℝ) := by
      intro d' hd'
      have hd't : d' ∣ t := (Nat.mem_divisors.mp hd').1
      have hd'0 : d' ≠ 0 := (Nat.pos_of_dvd_of_pos hd't ht1).ne'
      have hd'_sq : Squarefree d' := ht_sq.squarefree_of_dvd hd't
      have hcop_ud' : Nat.Coprime u d' := Nat.Coprime.coprime_dvd_right hd't hcop_ut
      have hud'_sq : Squarefree (u * d') := (Nat.squarefree_mul hcop_ud').mpr ⟨hu_sq, hd'_sq⟩
      rw [ArithmeticFunction.moebius_apply_of_squarefree hud'_sq,
        ArithmeticFunction.moebius_apply_of_squarefree hu_sq,
        ArithmeticFunction.moebius_apply_of_squarefree hd'_sq,
        ArithmeticFunction.cardFactors_mul (by omega) hd'0, pow_add]
      push_cast; ring
    rw [sum_congr rfl hmu_mul, ← mul_sum, sum_divisors_moebius_of_squarefree ht1 ht_sq]
    have ht1_iff : (t = 1) ↔ (u = s) := by
      constructor
      · intro h; rw [← hs_eq, h, mul_one]
      · intro h; have : u * t = u * 1 := by rw [hs_eq, ← h, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hu1 this
    by_cases heq : u = s
    · rw [if_pos (ht1_iff.mpr heq), if_pos heq, mul_one]
    · rw [if_neg (mt ht1_iff.mp heq), if_neg heq, mul_zero]
  · have hne : u ≠ s := fun heq => hus (heq ▸ dvd_rfl)
    rw [if_neg hne]
    refine sum_eq_zero fun d hd => False.elim (hus ?_)
    exact dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

/-- 1D Möbius `d / φ(d)` divisor-interval identity for `S₂^{(m)}`: for squarefree `s ≥ 1` and `u ≥ 1`,
`∑_{d ∈ s.divisors, u ∣ d} μ(d) * d / φ(d) = if u ∣ s then μ(s) * u / φ(s) else 0`. -/
lemma sum_moebius_id_div_totient_dvd {s u : ℕ} (hs1 : 1 ≤ s) (hssq : Squarefree s) (hu1 : 1 ≤ u) :
    ∑ d ∈ s.divisors.filter (fun d => u ∣ d), ((μ d : ℝ) * (d : ℝ)) / (d.totient : ℝ) =
      if u ∣ s then ((μ s : ℝ) * (u : ℝ)) / (s.totient : ℝ) else 0 := by
  classical
  -- First prove the `u = 1` base identity for any squarefree `t ≥ 1`
  have hbase : ∀ t : ℕ, 1 ≤ t → Squarefree t →
      ∑ d' ∈ t.divisors, ((μ d' : ℝ) * (d' : ℝ)) / (d'.totient : ℝ) = (μ t : ℝ) / (t.totient : ℝ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht1 htsq
      by_cases hgt : 1 < t
      · let p := t.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ t := Nat.minFac_dvd t
        let m := t / p
        have ht_eq : p * m = t := Nat.mul_div_cancel' hp_dvd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd ht1 hp_dvd) hp.pos
        have hm_lt : m < t := Nat.div_lt_self (by omega) hp.one_lt
        have hm_sq : Squarefree m := htsq.squarefree_of_dvd ⟨p, by linarith⟩
        have hnpm : ¬ p ∣ m := fun ⟨k, hk⟩ =>
          hp.not_isUnit (htsq p ⟨k, by rw [← ht_eq, hk]; ring⟩)
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
        have ihm := ih m hm_lt hm1 hm_sq
        have hdiv_union : (p * m).divisors = m.divisors ∪ m.divisors.image (fun r => p * r) := by
          ext d
          simp only [mem_union, mem_image, Nat.mem_divisors]
          have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
          have hm_ne : m ≠ 0 := by omega
          constructor
          · rintro ⟨hd, _⟩
            by_cases hpd : p ∣ d
            · obtain ⟨r, rfl⟩ := hpd
              exact Or.inr ⟨r, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm_ne⟩, rfl⟩
            · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
          · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
            · exact ⟨dvd_mul_of_dvd_right hd p, hpm_ne⟩
            · exact ⟨mul_dvd_mul_left p hr, hpm_ne⟩
        have hdisj : Disjoint m.divisors (m.divisors.image (fun r => p * r)) := by
          rw [Finset.disjoint_left]
          intro d hd1 hd2
          obtain ⟨r, _, rfl⟩ := mem_image.mp hd2
          exact hnpm (dvd_trans ⟨r, rfl⟩ (Nat.mem_divisors.mp hd1).1)
        rw [← ht_eq, hdiv_union, sum_union hdisj,
          sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        have hmul_sum : ∑ r ∈ m.divisors, ((μ (p * r) : ℝ) * ((p * r : ℕ) : ℝ)) / ((p * r).totient : ℝ) =
            (-((p : ℝ) / ((p - 1 : ℕ) : ℝ))) *
              ∑ r ∈ m.divisors, ((μ r : ℝ) * (r : ℝ)) / (r.totient : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          have hr_dvd : r ∣ m := (Nat.mem_divisors.mp hr).1
          have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hm1
          have hr_sq : Squarefree r := hm_sq.squarefree_of_dvd hr_dvd
          have hnpr : ¬ p ∣ r := fun hpr => hnpm (dvd_trans hpr hr_dvd)
          have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnpr
          have hpr_sq : Squarefree (p * r) := (Nat.squarefree_mul hcop_pr).mpr ⟨hp.squarefree, hr_sq⟩
          have hmu_pr : (μ (p * r) : ℝ) = -(μ r : ℝ) := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hpr_sq,
              ArithmeticFunction.moebius_apply_of_squarefree hr_sq,
              ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
              ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
            push_cast; ring
          rw [hmu_pr, Nat.totient_mul hcop_pr, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul]
          ring
        have hmu_pm : (μ (p * m) : ℝ) = -(μ m : ℝ) := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree (ht_eq.symm ▸ htsq),
            ArithmeticFunction.moebius_apply_of_squarefree hm_sq,
            ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
            ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
          push_cast; ring
        rw [hmul_sum, ihm, hmu_pm, Nat.totient_mul hcop, Nat.totient_prime hp, Nat.cast_mul]
        have hpm1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega)
        have hmt_ne : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
        have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
        field_simp [hpm1_ne, hmt_ne]
        rw [hpm1_eq]
        ring
      · have ht_one : t = 1 := by omega
        subst ht_one
        simp
  by_cases hus : u ∣ s
  · rw [if_pos hus]
    let t := s / u
    have hs_eq : u * t = s := Nat.mul_div_cancel' hus
    have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hs1 hus) hu1
    have hu_sq : Squarefree u := hssq.squarefree_of_dvd hus
    have ht_sq : Squarefree t := hssq.squarefree_of_dvd ⟨u, by rw [← hs_eq, mul_comm]⟩
    have hcop_ut : Nat.Coprime u t := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let p := (Nat.gcd u t).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      exact hp.not_isUnit (hssq p (hs_eq ▸ mul_dvd_mul
        (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left u t))
        (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right u t))))
    have hbij : s.divisors.filter (fun d => u ∣ d) = t.divisors.image (fun d' => u * d') := by
      ext d
      simp only [mem_filter, mem_image, Nat.mem_divisors]
      have hs0 : s ≠ 0 := by omega
      have ht0 : t ≠ 0 := by omega
      constructor
      · rintro ⟨⟨hds, _⟩, hud⟩
        obtain ⟨d', rfl⟩ := hud
        exact ⟨d', ⟨Nat.dvd_of_mul_dvd_mul_left hu1 (hs_eq.symm ▸ hds), ht0⟩, rfl⟩
      · rintro ⟨d', ⟨hd't, _⟩, rfl⟩
        exact ⟨⟨hs_eq ▸ mul_dvd_mul_left u hd't, hs0⟩, ⟨d', rfl⟩⟩
    rw [hbij, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hu1 h)]
    have hterm_eq : ∀ d' ∈ t.divisors,
        ((μ (u * d') : ℝ) * ((u * d' : ℕ) : ℝ)) / ((u * d').totient : ℝ) =
          (((μ u : ℝ) * (u : ℝ)) / (u.totient : ℝ)) * (((μ d' : ℝ) * (d' : ℝ)) / (d'.totient : ℝ)) := by
      intro d' hd'
      have hd't : d' ∣ t := (Nat.mem_divisors.mp hd').1
      have hd'0 : d' ≠ 0 := (Nat.pos_of_dvd_of_pos hd't ht1).ne'
      have hd'_sq : Squarefree d' := ht_sq.squarefree_of_dvd hd't
      have hcop_ud' : Nat.Coprime u d' := Nat.Coprime.coprime_dvd_right hd't hcop_ut
      have hud'_sq : Squarefree (u * d') := (Nat.squarefree_mul hcop_ud').mpr ⟨hu_sq, hd'_sq⟩
      have hmu_ud' : (μ (u * d') : ℝ) = (μ u : ℝ) * (μ d' : ℝ) := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hud'_sq,
          ArithmeticFunction.moebius_apply_of_squarefree hu_sq,
          ArithmeticFunction.moebius_apply_of_squarefree hd'_sq,
          ArithmeticFunction.cardFactors_mul (by omega) hd'0, pow_add]
        push_cast; ring
      rw [hmu_ud', Nat.totient_mul hcop_ud', Nat.cast_mul, Nat.cast_mul]
      ring
    have hmu_s : (μ s : ℝ) = (μ u : ℝ) * (μ t : ℝ) := by
      rw [← hs_eq, ArithmeticFunction.moebius_apply_of_squarefree (hs_eq.symm ▸ hssq),
        ArithmeticFunction.moebius_apply_of_squarefree hu_sq,
        ArithmeticFunction.moebius_apply_of_squarefree ht_sq,
        ArithmeticFunction.cardFactors_mul (by omega) (by omega), pow_add]
      push_cast; ring
    have htot_s : (s.totient : ℝ) = (u.totient : ℝ) * (t.totient : ℝ) := by
      rw [← hs_eq, Nat.totient_mul hcop_ut, Nat.cast_mul]
    rw [sum_congr rfl hterm_eq, ← mul_sum, hbase t ht1 ht_sq, hmu_s, htot_s]
    ring
  · rw [if_neg hus]
    refine sum_eq_zero fun d hd => False.elim (hus ?_)
    exact dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

/-- Tail squarefree Euler product bound: for `4 ≤ w` and `∀ p ≤ w, p.Prime → p ∣ W`,
`∑_{t ∈ Icc 2 M, Squarefree t, Coprime t W} 1 / (phi1 t)^2 ≤ Real.exp (1 / (w - 3)) - 1`,
and pointwise `0 < phi1 t ≤ t.totient` on `{t ≥ 1 : Squarefree t ∧ Coprime t W}`. -/
lemma tail_sqfree_phi1_sq_sum_le {W w M : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    (∀ t : ℕ, 1 ≤ t → Squarefree t → Nat.Coprime t W → 0 < phi1 t ∧ phi1 t ≤ (t.totient : ℝ)) ∧
      (∑ t ∈ (Icc 2 M).filter (fun t => Squarefree t ∧ Nat.Coprime t W), 1 / (phi1 t) ^ 2) ≤
        Real.exp (1 / ((w - 3 : ℕ) : ℝ)) - 1 := by
  classical
  have hpt_phi1 : ∀ t : ℕ, 1 ≤ t → Squarefree t → Nat.Coprime t W → 0 < phi1 t ∧ phi1 t ≤ (t.totient : ℝ) := by
    intro t ht1 htsq hcop
    have hp_gt : ∀ p ∈ t.primeFactors, w < p := by
      intro p hp
      obtain ⟨hp_pr, hpt, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra! hpw
      exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpt (hp_dvd_W p hp_pr hpw))
    have hpos : 0 < phi1 t := by
      unfold phi1
      refine Finset.prod_pos fun p hp => ?_
      have hwp : w < p := hp_gt p hp
      have hpR : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      linarith
    have htot_eq : (t.totient : ℝ) = ∏ p ∈ t.primeFactors, ((p : ℝ) - 1) := by
      have ht_prod : ∏ p ∈ t.primeFactors, p = t := Nat.prod_primeFactors_of_squarefree htsq
      -- Induct on finite prime set `S`
      have hprod_tot : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          ((∏ p ∈ S, p).totient : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert q S' hq ih =>
          intro hpr
          have hq_pr := hpr q (mem_insert_self q S')
          have hS'_pr : ∀ p ∈ S', p.Prime := fun p hp => hpr p (mem_insert_of_mem hp)
          have hnd : ¬ q ∣ ∏ p ∈ S', p := by
            intro hd
            obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq_pr.prime _).mp hd
            exact hq ((((hS'_pr p hp).dvd_iff_eq hq_pr.ne_one).mp hqp).symm ▸ hp)
          rw [prod_insert hq, prod_insert hq,
            Nat.totient_mul (hq_pr.coprime_iff_not_dvd.mpr hnd), Nat.totient_prime hq_pr,
            Nat.cast_mul, ih hS'_pr, Nat.cast_sub (by have := hq_pr.two_le; omega), Nat.cast_one]
      have h1 := hprod_tot t.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
      rw [ht_prod] at h1
      exact h1
    refine ⟨hpos, ?_⟩
    rw [htot_eq]; unfold phi1
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => by linarith)
    have hwp : w < p := hp_gt p hp
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    linarith
  refine ⟨hpt_phi1, ?_⟩
  let P_gt := (Nat.primesLE M).filter (fun p => w < p)
  -- Map `t ∈ Icc 2 M` (squarefree, coprime to `W`) injectively into nonempty subsets `S ⊆ P_gt` via `t.primeFactors`
  let T_set := (Icc 2 M).filter (fun t => Squarefree t ∧ Nat.Coprime t W)
  have hmaps : ∀ t ∈ T_set, t.primeFactors ∈ P_gt.powerset.erase ∅ := by
    intro t ht
    obtain ⟨ht_Icc, htsq, hcop⟩ := mem_filter.mp ht
    obtain ⟨ht2, htM⟩ := mem_Icc.mp ht_Icc
    refine mem_erase.mpr ⟨?_, mem_powerset.mpr ?_⟩
    · intro hemp
      rw [Nat.primeFactors_eq_empty] at hemp
      rcases hemp with rfl | rfl <;> omega
    · intro p hp
      obtain ⟨hp_pr, hpt, _⟩ := Nat.mem_primeFactors.mp hp
      have hpM : p ≤ M := (Nat.le_of_dvd (by omega) hpt).trans htM
      have hwp : w < p := by
        by_contra! hpw
        exact hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpt (hp_dvd_W p hp_pr hpw))
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpM, hp_pr⟩, hwp⟩
  have hinj : Set.InjOn Nat.primeFactors (T_set : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hs1 : Squarefree t₁ := (mem_filter.mp ht₁).2.1
    have hs2 : Squarefree t₂ := (mem_filter.mp ht₂).2.1
    calc t₁ = ∏ p ∈ t₁.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs1).symm
      _ = ∏ p ∈ t₂.primeFactors, p := by rw [heq]
      _ = t₂ := Nat.prod_primeFactors_of_squarefree hs2
  let g_S (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 / ((p : ℝ) - 2) ^ 2)
  have hval_t : ∀ t ∈ T_set, 1 / (phi1 t) ^ 2 = g_S t.primeFactors := by
    intro t _
    dsimp [g_S]; unfold phi1
    simp only [one_div]
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  have hsum_powerset : ∑ S ∈ P_gt.powerset.erase ∅, g_S S =
      (∏ p ∈ P_gt, (1 + 1 / ((p : ℝ) - 2) ^ 2)) - 1 := by
    have hind : ∀ A : Finset ℕ, ∑ S ∈ A.powerset, g_S S = ∏ p ∈ A, (1 + 1 / ((p : ℝ) - 2) ^ 2) := by
      intro A
      induction A using Finset.induction_on with
      | empty => simp [g_S]
      | @insert q A' hq ih =>
        rw [Finset.powerset_insert, sum_union (Finset.disjoint_left.mpr fun S h1 h2 => by
          obtain ⟨T, _, rfl⟩ := mem_image.mp h2
          exact hq (mem_powerset.mp h1 (mem_insert_self q T))),
          sum_image (fun T₁ h1 T₂ h2 h => by
            have hq1 : q ∉ T₁ := fun hm => hq (mem_powerset.mp h1 hm)
            have hq2 : q ∉ T₂ := fun hm => hq (mem_powerset.mp h2 hm)
            simpa [hq1, hq2] using congrArg (fun X => X.erase q) h)]
        have himg : ∑ T ∈ A'.powerset, g_S (insert q T) =
            (1 / ((q : ℝ) - 2) ^ 2) * ∑ T ∈ A'.powerset, g_S T := by
          rw [mul_sum]
          refine sum_congr rfl fun T hT => ?_
          have hqT : q ∉ T := fun hm => hq (mem_powerset.mp hT hm)
          dsimp [g_S]; rw [prod_insert hqT]
        rw [himg, ih, prod_insert hq]
        ring
    have herase := Finset.sum_erase_add P_gt.powerset g_S (empty_mem_powerset P_gt)
    have hg0 : g_S ∅ = 1 := by simp [g_S]
    linarith [hind P_gt]
  have hprod_exp : (∏ p ∈ P_gt, (1 + 1 / ((p : ℝ) - 2) ^ 2)) ≤
      Real.exp (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 2) ^ 2)]
  -- Telescoping bound `∑ p ∈ P_gt, 1 / (p - 2)^2 ≤ 1 / (w - 3)`
  have hsum_inv_sq : (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) ≤ 1 / ((w - 3 : ℕ) : ℝ) := by
    let Q_sh := P_gt.image (fun p => p - 2)
    have hinj_sh : Set.InjOn (fun p => p - 2) (P_gt : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ h
      have h1 : w < p₁ := (mem_filter.mp hp₁).2
      have h2 : w < p₂ := (mem_filter.mp hp₂).2
      change p₁ - 2 = p₂ - 2 at h
      omega
    have hrew_Q : (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) = ∑ n ∈ Q_sh, 1 / (n : ℝ) ^ 2 := by
      dsimp [Q_sh]
      rw [sum_image hinj_sh]
      refine sum_congr rfl fun p hp => ?_
      have hwp : w < p := (mem_filter.mp hp).2
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    rw [hrew_Q]
    by_cases hemp : Q_sh = ∅
    · rw [hemp, sum_empty]
      have hw3_pos : (0 : ℝ) < ((w - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - 3 by omega)
      positivity
    · let K_top := Q_sh.sup id + 1
      have hsub_Ico : Q_sh ⊆ Ico (w - 1) K_top := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
        have hwp : w < p := (mem_filter.mp hp).2
        have hsup : p - 2 ≤ Q_sh.sup id := Finset.le_sup (f := id) hn
        exact mem_Ico.mpr ⟨by omega, by dsimp [K_top]; omega⟩
      have hw1_le_K : w - 1 ≤ K_top := by
        obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr hemp
        exact (mem_Ico.mp (hsub_Ico hn)).1.trans (mem_Ico.mp (hsub_Ico hn)).2.le
      have hstep_sq : ∀ n ∈ Ico (w - 1) K_top,
          1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
        intro n hn
        have hwn : w - 1 ≤ n := (mem_Ico.mp hn).1
        have hn3 : 3 ≤ n := by omega
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hrhs : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
          field_simp [hn_pos.ne', hnm1_pos.ne']
          rw [hnm1_eq]; ring
        rw [hrhs]
        refine one_div_le_one_div_of_le (mul_pos hnm1_pos hn_pos) ?_
        rw [hnm1_eq]; nlinarith
      calc ∑ n ∈ Q_sh, 1 / (n : ℝ) ^ 2
          ≤ ∑ n ∈ Ico (w - 1) K_top, 1 / (n : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ => by positivity
        _ ≤ ∑ n ∈ Ico (w - 1) K_top, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := sum_le_sum hstep_sq
        _ = 1 / ((w - 2 : ℕ) : ℝ) - 1 / ((K_top - 1 : ℕ) : ℝ) := by
            have hbij_t : ∑ n ∈ Ico (w - 1) K_top, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
                ∑ m ∈ Ico (w - 2) (K_top - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
              refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn; have := mem_Ico.mp hn; exact mem_Ico.mpr ⟨by omega, by omega⟩
              · intro n₁ h1 n₂ h2 h; have := mem_Ico.mp h1; have := mem_Ico.mp h2; omega
              · intro m hm; have := mem_Ico.mp hm; exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn; have := mem_Ico.mp hn; rw [show n - 1 + 1 = n by omega]
            rw [hbij_t]
            -- Telescope `Ico a b` by splitting `Ico 1 b = Ico 1 a ∪ Ico a b`
            have ha1 : 1 ≤ w - 2 := by omega
            have hab : w - 2 ≤ K_top - 1 := by omega
            have h1 := sum_Ico_sub_succ (fun m : ℕ => 1 / (m : ℝ)) (ha1.trans hab)
            have h2 := sum_Ico_sub_succ (fun m : ℕ => 1 / (m : ℝ)) ha1
            have hun : Ico 1 (K_top - 1) = Ico 1 (w - 2) ∪ Ico (w - 2) (K_top - 1) :=
              (Ico_union_Ico_eq_Ico ha1 hab).symm
            have hdis : Disjoint (Ico 1 (w - 2)) (Ico (w - 2) (K_top - 1)) := Ico_disjoint_Ico_consecutive _ _ _
            rw [hun, sum_union hdis] at h1
            linarith
        _ ≤ 1 / ((w - 2 : ℕ) : ℝ) := sub_le_self _ (by positivity)
        _ ≤ 1 / ((w - 3 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le (by exact_mod_cast (show 0 < w - 3 by omega))
              (by exact_mod_cast (show w - 3 ≤ w - 2 by omega))
  calc ∑ t ∈ T_set, 1 / (phi1 t) ^ 2
      = ∑ t ∈ T_set, g_S t.primeFactors := sum_congr rfl hval_t
    _ = ∑ S ∈ T_set.image Nat.primeFactors, g_S S := (Finset.sum_image (f := g_S) hinj).symm
    _ ≤ ∑ S ∈ P_gt.powerset.erase ∅, g_S S := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro S hS; obtain ⟨t, ht, rfl⟩ := mem_image.mp hS; exact hmaps t ht
        · intro S _ _; dsimp [g_S]; exact prod_nonneg fun p _ => by positivity
    _ = (∏ p ∈ P_gt, (1 + 1 / ((p : ℝ) - 2) ^ 2)) - 1 := hsum_powerset
    _ ≤ Real.exp (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) - 1 := sub_le_sub_right hprod_exp 1
    _ ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.mpr hsum_inv_sq) 1

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 2b: Multidimensional Selberg Weights & Main Terms `Σ₁, Σ₂^{(m)}`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius

/-- Filtered 1D squarefree support `R₁(M, W) = {1 ≤ r ≤ M : Squarefree r ∧ Coprime r W}`. -/
def R1_set (M W : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun r => Squarefree r ∧ Nat.Coprime r W)

lemma mem_R1_set {M W r : ℕ} :
    r ∈ R1_set M W ↔ (1 ≤ r ∧ r ≤ M) ∧ Squarefree r ∧ Nat.Coprime r W := by
  simp [R1_set, mem_filter, mem_Icc]

lemma divisor_mem_R1_set {M W r d : ℕ} (hr : r ∈ R1_set M W) (hd : d ∈ r.divisors) :
    d ∈ R1_set M W := by
  obtain ⟨⟨hr1, hrM⟩, hrsq, hrcop⟩ := mem_R1_set.mp hr
  have hdr : d ∣ r := (Nat.mem_divisors.mp hd).1
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdr hr1
  have hdM : d ≤ M := (Nat.le_of_dvd hr1 hdr).trans hrM
  exact mem_R1_set.mpr ⟨⟨hd1, hdM⟩, hrsq.squarefree_of_dvd hdr,
    Nat.Coprime.coprime_dvd_left hdr hrcop⟩

/-- Prime-factorization divisor bound `2 * m.divisors.card ≤ (p * m).divisors.card` for `p ∤ m`. -/
lemma divisors_mul_coprime_two_le {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) (hcop : Nat.Coprime p m) :
    2 * m.divisors.card ≤ (p * m).divisors.card := by
  classical
  have hp_ne1 : (1 : ℕ) ≠ p := hp.one_lt.ne
  have hpm_ne0 : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
  let B : Finset ℕ := {1, p}
  have hB_card : B.card = 2 := Finset.card_pair hp_ne1
  let S_prod : Finset (ℕ × ℕ) := B ×ˢ m.divisors
  have hnp_m : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp hcop
  have hinj : Set.InjOn (fun bd : ℕ × ℕ => bd.1 * bd.2) (S_prod : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, d₁⟩ h₁ ⟨b₂, d₂⟩ h₂ heq
    dsimp at heq
    have h₁' := Finset.mem_product.mp (show (b₁, d₁) ∈ B ×ˢ m.divisors from h₁)
    have h₂' := Finset.mem_product.mp (show (b₂, d₂) ∈ B ×ˢ m.divisors from h₂)
    have hd₁ : d₁ ∣ m := (Nat.mem_divisors.mp h₁'.2).1
    have hd₂ : d₂ ∣ m := (Nat.mem_divisors.mp h₂'.2).1
    have hb₁ : b₁ = 1 ∨ b₁ = p := by simpa [B] using h₁'.1
    have hb₂ : b₂ = 1 ∨ b₂ = p := by simpa [B] using h₂'.1
    have hnp₁ : ¬ p ∣ d₁ := fun hpd => hnp_m (dvd_trans hpd hd₁)
    have hnp₂ : ¬ p ∣ d₂ := fun hpd => hnp_m (dvd_trans hpd hd₂)
    have hb_eq : b₁ = b₂ := by
      rcases hb₁ with hb₁_1 | hb₁_p <;> rcases hb₂ with hb₂_1 | hb₂_p
      · rw [hb₁_1, hb₂_1]
      · exfalso; exact hnp₁ ⟨d₂, by rw [hb₁_1, hb₂_p] at heq; linarith⟩
      · exfalso; exact hnp₂ ⟨d₁, by rw [hb₁_p, hb₂_1] at heq; linarith⟩
      · rw [hb₁_p, hb₂_p]
    subst hb_eq
    have hb_pos : 0 < b₁ := by
      rcases hb₁ with hb₁_1 | hb₁_p
      · omega
      · rw [hb₁_p]; exact hp.pos
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hb_pos heq)
  have hmaps : ∀ bd ∈ S_prod, bd.1 * bd.2 ∈ (p * m).divisors := by
    rintro ⟨b, d⟩ hbd
    have hbd' := Finset.mem_product.mp hbd
    have hb : b = 1 ∨ b = p := by simpa [B] using hbd'.1
    have hd : d ∣ m := (Nat.mem_divisors.mp hbd'.2).1
    refine Nat.mem_divisors.mpr ⟨?_, hpm_ne0⟩
    rcases hb with hb_1 | hb_p
    · rw [hb_1, one_mul]; exact dvd_mul_of_dvd_right hd p
    · rw [hb_p]; exact mul_dvd_mul_left p hd
  have hle := Finset.card_le_card_of_injOn (fun bd : ℕ × ℕ => bd.1 * bd.2) hmaps hinj
  simpa [S_prod, Finset.card_product, hB_card] using hle

/-- Pointwise bound `φ(t) / φ₁(t) ≤ τ(t)` for squarefree `t` coprime to `W` (`w ≥ 4`). -/
lemma totient_div_phi1_le_divisors_card {W w : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    ∀ t : ℕ, 1 ≤ t → Squarefree t → Nat.Coprime t W →
      (t.totient : ℝ) / phi1 t ≤ (t.divisors.card : ℝ) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht1 htsq htcop
    by_cases hgt : 1 < t
    · let p := t.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ t := Nat.minFac_dvd t
      let m := t / p
      have ht_eq : p * m = t := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd ht1 hp_dvd) hp.pos
      have hm_lt : m < t := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := htsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hm_cop : Nat.Coprime m W := Nat.Coprime.coprime_dvd_left ⟨p, by linarith⟩ htcop
      have hnpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
        hp.not_isUnit (htsq p ⟨u, by rw [← ht_eq, hu]; ring⟩)
      have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
      have hwp : w < p := by
        by_contra! hpw
        exact hp.not_dvd_one (htcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hp_dvd_W p hp hpw))
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      have hp_ratio : ((p - 1 : ℕ) : ℝ) / ((p : ℝ) - 2) ≤ 2 := by
        rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one, div_le_iff₀ (by linarith)]
        linarith
      have ihm := ih m hm_lt hm1 hm_sq hm_cop
      have hm_phi1_pos : 0 < phi1 m :=
        ((tail_sqfree_phi1_sq_sum_le (M := 2) hw4 hp_dvd_W).1 m hm1 hm_sq hm_cop).1
      have hdiv2 : 2 * (m.divisors.card : ℝ) ≤ (t.divisors.card : ℝ) := by
        exact_mod_cast (ht_eq ▸ divisors_mul_coprime_two_le hp hm1 hcop_pm)
      rw [← ht_eq, Nat.totient_mul hcop_pm, Nat.totient_prime hp, Nat.cast_mul,
        phi1_mul_coprime hp.ne_zero (by omega) hcop_pm, phi1_prime hp, ← div_mul_div_comm]
      rw [ht_eq]
      calc (((p - 1 : ℕ) : ℝ) / ((p : ℝ) - 2)) * ((m.totient : ℝ) / phi1 m)
          ≤ 2 * (m.divisors.card : ℝ) :=
            mul_le_mul hp_ratio ihm (div_nonneg (Nat.cast_nonneg _) hm_phi1_pos.le) (by norm_num)
        _ ≤ (t.divisors.card : ℝ) := hdiv2
    · have ht_one : t = 1 := by omega
      subst ht_one
      simp [phi1_one]

/-- Exact convolution identity `1 / φ₁(r) = (1 / φ(r)) * ∑_{a ∣ r} 1 / φ₁(a)` for `r ∈ R₁(M, W)`. -/
lemma inv_phi1_eq_sum_divisors {W w : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    ∀ r : ℕ, 1 ≤ r → Squarefree r → Nat.Coprime r W →
      1 / phi1 r = (1 / (r.totient : ℝ)) * ∑ a ∈ r.divisors, 1 / phi1 a := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr1 hrsq hrcop
    by_cases hgt : 1 < r
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ r := Nat.minFac_dvd r
      let m := r / p
      have hr_eq : p * m = r := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr1 hp_dvd) hp.pos
      have hm_lt : m < r := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hrsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hm_cop : Nat.Coprime m W := Nat.Coprime.coprime_dvd_left ⟨p, by linarith⟩ hrcop
      have hnpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
        hp.not_isUnit (hrsq p ⟨u, by rw [← hr_eq, hu]; ring⟩)
      have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
      have hwp : w < p := by
        by_contra! hpw
        exact hp.not_dvd_one (hrcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hp_dvd_W p hp hpw))
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      have ihm := ih m hm_lt hm1 hm_sq hm_cop
      have hdiv_union : (p * m).divisors = m.divisors ∪ m.divisors.image (fun a => p * a) := by
        ext d
        simp only [mem_union, mem_image, Nat.mem_divisors]
        have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
        have hm_ne : m ≠ 0 := by omega
        constructor
        · rintro ⟨hd, _⟩
          by_cases hpd : p ∣ d
          · obtain ⟨a, rfl⟩ := hpd
            exact Or.inr ⟨a, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm_ne⟩, rfl⟩
          · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
        · rintro (⟨hd, _⟩ | ⟨a, ⟨ha, _⟩, rfl⟩)
          · exact ⟨dvd_mul_of_dvd_right hd p, hpm_ne⟩
          · exact ⟨mul_dvd_mul_left p ha, hpm_ne⟩
      have hdisj : Disjoint m.divisors (m.divisors.image (fun a => p * a)) := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        obtain ⟨a, _, rfl⟩ := mem_image.mp hd2
        exact hnpm (dvd_trans ⟨a, rfl⟩ (Nat.mem_divisors.mp hd1).1)
      rw [← hr_eq, hdiv_union, sum_union hdisj,
        sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      have hmul_sum : ∑ a ∈ m.divisors, 1 / phi1 (p * a) =
          (1 / ((p : ℝ) - 2)) * ∑ a ∈ m.divisors, 1 / phi1 a := by
        rw [mul_sum]
        refine sum_congr rfl fun a ha => ?_
        have ha_dvd : a ∣ m := (Nat.mem_divisors.mp ha).1
        have ha_ne : a ≠ 0 := (Nat.pos_of_dvd_of_pos ha_dvd hm1).ne'
        have hnpa : ¬ p ∣ a := fun hpa => hnpm (dvd_trans hpa ha_dvd)
        rw [phi1_mul_coprime hp.ne_zero ha_ne (hp.coprime_iff_not_dvd.mpr hnpa), phi1_prime hp,
          ← one_div_mul_one_div]
      have hm_phi1_pos : 0 < phi1 m :=
        ((tail_sqfree_phi1_sq_sum_le (M := 2) hw4 hp_dvd_W).1 m hm1 hm_sq hm_cop).1
      have hmt_ne : (m.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm1).ne'
      have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
      have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show p - 1 ≠ 0 by have := hp.two_le; omega)
      have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
      rw [hmul_sum, phi1_mul_coprime hp.ne_zero (by omega) hcop_pm, phi1_prime hp,
        Nat.totient_mul hcop_pm, Nat.totient_prime hp, Nat.cast_mul]
      have hsum_eq : ∑ a ∈ m.divisors, 1 / phi1 a = (m.totient : ℝ) / phi1 m := by
        have := congrArg ((m.totient : ℝ) * ·) ihm
        field_simp [hmt_ne, hm_phi1_pos.ne'] at this ⊢
        linarith
      rw [hsum_eq]
      field_simp [hp2_ne, hp1_ne, hm_phi1_pos.ne', hmt_ne]
      rw [hp1_eq]
      ring
    · have hr_one : r = 1 := by omega
      subst hr_one
      simp [phi1_one]

/-- Full `R₁(M, W)` squarefree Euler sum bound `∑_{t ∈ R₁(M, W)} 1 / φ₁(t)^2 ≤ exp(1 / (w - 3))`. -/
lemma sum_R1_inv_phi1_sq_le {W w M : ℕ} (_hW1 : 1 ≤ W) (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    (∑ t ∈ R1_set M W, 1 / (phi1 t) ^ 2) ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) := by
  classical
  by_cases hM1 : 1 ≤ M
  · have hsplit : R1_set M W = insert 1 ((Icc 2 M).filter (fun t => Squarefree t ∧ Nat.Coprime t W)) := by
      ext t
      simp only [R1_set, mem_insert, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨ht1, htM⟩, hsq, hcop⟩
        rcases eq_or_lt_of_le ht1 with rfl | hgt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨by omega, htM⟩, hsq, hcop⟩
      · rintro (rfl | ⟨⟨ht2, htM⟩, hsq, hcop⟩)
        · exact ⟨⟨le_rfl, hM1⟩, squarefree_one, Nat.coprime_one_left_eq_true W ▸ trivial⟩
        · exact ⟨⟨by omega, htM⟩, hsq, hcop⟩
    rw [hsplit, sum_insert (by simp)]
    have htail := (tail_sqfree_phi1_sq_sum_le (M := M) hw4 hp_dvd_W).2
    rw [phi1_one]
    linarith
  · have hM0 : M = 0 := by omega
    subst hM0
    have hempty : R1_set 0 W = ∅ := by ext t; simp [R1_set]
    rw [hempty, sum_empty]
    positivity

/-- Sandwich comparing `∑_{r ∈ R₁(M, W)} v(r) / φ₁(r)` and `∑_{r ∈ R₁(M, W)} v(r) / φ(r)`. -/
lemma sum_R1_div_phi1_bounds {W w M : ℕ} (hW1 : 1 ≤ W) (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {v : ℕ → ℝ} (hv_nn : ∀ r ∈ Icc 1 M, 0 ≤ v r)
    (hv_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M → v r₂ ≤ v r₁) :
    (∑ r ∈ R1_set M W, v r / (r.totient : ℝ)) ≤ (∑ r ∈ R1_set M W, v r / phi1 r) ∧
      (∑ r ∈ R1_set M W, v r / phi1 r) ≤
        Real.exp (1 / ((w - 3 : ℕ) : ℝ)) * ∑ r ∈ R1_set M W, v r / (r.totient : ℝ) := by
  classical
  have hphi1_pt := (tail_sqfree_phi1_sq_sum_le (M := M) hw4 hp_dvd_W).1
  constructor
  · refine sum_le_sum fun r hr => ?_
    obtain ⟨⟨hr1, hrM⟩, hrsq, hrcop⟩ := mem_R1_set.mp hr
    obtain ⟨hp_pos, hp_le⟩ := hphi1_pt r hr1 hrsq hrcop
    exact div_le_div_of_nonneg_left (hv_nn r (mem_Icc.mpr ⟨hr1, hrM⟩)) hp_pos hp_le
  · let Sig := (R1_set M W).sigma Nat.divisors
    have hlhs : ∑ r ∈ R1_set M W, v r / phi1 r =
        ∑ x ∈ Sig, v x.1 / ((x.1.totient : ℝ) * phi1 x.2) := by
      dsimp [Sig]
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨⟨hr1, _⟩, hrsq, hrcop⟩ := mem_R1_set.mp hr
      have hconv := inv_phi1_eq_sum_divisors hw4 hp_dvd_W r hr1 hrsq hrcop
      calc v r / phi1 r = v r * (1 / phi1 r) := by ring
        _ = v r * ((1 / (r.totient : ℝ)) * ∑ a ∈ r.divisors, 1 / phi1 a) := by rw [hconv]
        _ = ∑ a ∈ r.divisors, v r / ((r.totient : ℝ) * phi1 a) := by
            rw [← mul_assoc, mul_sum]
            refine sum_congr rfl fun a _ => by ring
    rw [hlhs]
    let f : (r : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    let g : ℕ × ℕ → ℝ := fun y => (1 / (phi1 y.1) ^ 2) * (v y.2 / (y.2.totient : ℝ))
    have hmaps : ∀ x ∈ Sig, f x ∈ R1_set M W ×ˢ R1_set M W := by
      rintro ⟨r, a⟩ hx
      have hr : r ∈ R1_set M W := (mem_sigma.mp hx).1
      have ha_div : a ∈ r.divisors := (mem_sigma.mp hx).2
      have ha_R1 : a ∈ R1_set M W := divisor_mem_R1_set hr ha_div
      have har : a ∣ r := (Nat.mem_divisors.mp ha_div).1
      obtain ⟨⟨hr1, _⟩, _⟩ := mem_R1_set.mp hr
      have hm_div : r / a ∈ r.divisors :=
        Nat.mem_divisors.mpr ⟨⟨a, (Nat.div_mul_cancel har).symm⟩, by omega⟩
      exact mem_product.mpr ⟨ha_R1, divisor_mem_R1_set hr hm_div⟩
    have hinj : Set.InjOn f (Sig : Set _) := by
      rintro ⟨r₁, a₁⟩ hx₁ ⟨r₂, a₂⟩ hx₂ heq
      have hd₁ : a₁ ∣ r₁ := (Nat.mem_divisors.mp (mem_sigma.mp hx₁).2).1
      have hd₂ : a₂ ∣ r₂ := (Nat.mem_divisors.mp (mem_sigma.mp hx₂).2).1
      have h1 : a₁ = a₂ := congrArg Prod.fst heq
      have h2 : r₁ / a₁ = r₂ / a₂ := congrArg Prod.snd heq
      have hr_eq : r₁ = r₂ := by
        calc r₁ = a₁ * (r₁ / a₁) := (Nat.mul_div_cancel' hd₁).symm
          _ = a₂ * (r₂ / a₂) := congr_arg₂ (· * ·) h1 h2
          _ = r₂ := Nat.mul_div_cancel' hd₂
      subst hr_eq; subst h1; rfl
    have hpt : ∀ x ∈ Sig, v x.1 / ((x.1.totient : ℝ) * phi1 x.2) ≤ g (f x) := by
      rintro ⟨r, a⟩ hx
      have hr : r ∈ R1_set M W := (mem_sigma.mp hx).1
      have ha_div : a ∈ r.divisors := (mem_sigma.mp hx).2
      have ha_R1 : a ∈ R1_set M W := divisor_mem_R1_set hr ha_div
      obtain ⟨⟨hr1, hrM⟩, hrsq, _⟩ := mem_R1_set.mp hr
      obtain ⟨⟨ha1, _⟩, hasq, hacop⟩ := mem_R1_set.mp ha_R1
      have har : a ∣ r := (Nat.mem_divisors.mp ha_div).1
      let m := r / a
      have hr_eq : a * m = r := Nat.mul_div_cancel' har
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr1 har) ha1
      have hm_le_r : m ≤ r := Nat.div_le_self r a
      have hcop_am : Nat.Coprime a m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        let p := (Nat.gcd a m).minFac
        have hp : p.Prime := Nat.minFac_prime hne1
        exact hp.not_isUnit (hrsq p (hr_eq ▸ mul_dvd_mul
          (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a m))
          (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a m))))
      obtain ⟨hpa_pos, hpa_le⟩ := hphi1_pt a ha1 hasq hacop
      have hv_le : v r ≤ v m := hv_anti m r hm1 hm_le_r hrM
      have hvm_nn : 0 ≤ v m := hv_nn m (mem_Icc.mpr ⟨hm1, hm_le_r.trans hrM⟩)
      have htot : (r.totient : ℝ) = (a.totient : ℝ) * (m.totient : ℝ) := by
        rw [← hr_eq, Nat.totient_mul hcop_am, Nat.cast_mul]
      dsimp [f, g]
      change v r / ((r.totient : ℝ) * phi1 a) ≤ (1 / (phi1 a) ^ 2) * (v m / (m.totient : ℝ))
      rw [htot]
      have hmt_pos : (0 : ℝ) < m.totient := by exact_mod_cast (Nat.totient_pos.mpr hm1)
      have hden_le : (phi1 a) ^ 2 * (m.totient : ℝ) ≤ ((a.totient : ℝ) * (m.totient : ℝ)) * phi1 a := by
        have : phi1 a * phi1 a ≤ (a.totient : ℝ) * phi1 a :=
          mul_le_mul_of_nonneg_right hpa_le hpa_pos.le
        nlinarith
      calc v r / (((a.totient : ℝ) * (m.totient : ℝ)) * phi1 a)
          ≤ v m / (((a.totient : ℝ) * (m.totient : ℝ)) * phi1 a) :=
            div_le_div_of_nonneg_right hv_le (by positivity)
        _ ≤ v m / ((phi1 a) ^ 2 * (m.totient : ℝ)) :=
            div_le_div_of_nonneg_left hvm_nn (by positivity) hden_le
        _ = (1 / (phi1 a) ^ 2) * (v m / (m.totient : ℝ)) := by ring
    calc ∑ x ∈ Sig, v x.1 / ((x.1.totient : ℝ) * phi1 x.2)
        ≤ ∑ x ∈ Sig, g (f x) := sum_le_sum hpt
      _ = ∑ y ∈ Sig.image f, g y := (Finset.sum_image (f := g) hinj).symm
      _ ≤ ∑ y ∈ R1_set M W ×ˢ R1_set M W, g y := by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmaps x hx
          · intro y hy _
            have hy2 : y.2 ∈ Icc 1 M := (mem_filter.mp (mem_product.mp hy).2).1
            dsimp [g]
            exact mul_nonneg (by positivity) (div_nonneg (hv_nn y.2 hy2) (Nat.cast_nonneg _))
      _ = (∑ a ∈ R1_set M W, 1 / (phi1 a) ^ 2) * ∑ m ∈ R1_set M W, v m / (m.totient : ℝ) := by
          dsimp [g]
          rw [Finset.sum_product]
          dsimp only []
          simp_rw [← mul_sum]
          rw [← sum_mul]
      _ ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) * ∑ m ∈ R1_set M W, v m / (m.totient : ℝ) := by
          refine mul_le_mul_of_nonneg_right (sum_R1_inv_phi1_sq_le hW1 hw4 hp_dvd_W) ?_
          exact sum_nonneg fun m hm => div_nonneg (hv_nn m (mem_filter.mp hm).1) (Nat.cast_nonneg _)

/-- Prime-divisibility slice bound with `φ₁`: for prime `p > w` and decreasing non-negative `u`,
`∑_{r ∈ R₁(M, W), p ∣ r} u(r) / φ₁(r) ≤ (1 / (p - 2)) * ∑_{r ∈ R₁(M, W)} u(r) / φ₁(r)`. -/
lemma sum_R1_dvd_prime_phi1_le {W w M p : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    (hp : p.Prime) (hwp : w < p)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M, 0 ≤ u r)
    (hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M → u r₂ ≤ u r₁) :
    (∑ r ∈ (R1_set M W).filter (fun r => p ∣ r), u r / phi1 r) ≤
      (1 / ((p : ℝ) - 2)) * ∑ r ∈ R1_set M W, u r / phi1 r := by
  classical
  let R1_p := (R1_set M W).filter (fun r => p ∣ r)
  have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
  have hphi1_pt := (tail_sqfree_phi1_sq_sum_le (M := M) hw4 hp_dvd_W).1
  have hmaps : ∀ r ∈ R1_p, r / p ∈ R1_set M W := by
    intro r hr
    obtain ⟨hr_R1, hpr⟩ := mem_filter.mp hr
    obtain ⟨⟨hr1, _⟩, _⟩ := mem_R1_set.mp hr_R1
    exact divisor_mem_R1_set hr_R1 (Nat.mem_divisors.mpr ⟨⟨p, (Nat.div_mul_cancel hpr).symm⟩, by omega⟩)
  have hinj : Set.InjOn (fun r => r / p) (R1_p : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp at heq
    calc r₁ = p * (r₁ / p) := (Nat.mul_div_cancel' (mem_filter.mp hr₁).2).symm
      _ = p * (r₂ / p) := by rw [heq]
      _ = r₂ := Nat.mul_div_cancel' (mem_filter.mp hr₂).2
  have hpt : ∀ r ∈ R1_p, u r / phi1 r ≤ (1 / ((p : ℝ) - 2)) * (u (r / p) / phi1 (r / p)) := by
    intro r hr
    obtain ⟨hr_R1, hpr⟩ := mem_filter.mp hr
    obtain ⟨⟨hr1, hrM⟩, hrsq, hrcop⟩ := mem_R1_set.mp hr_R1
    let m := r / p
    have hr_eq : p * m = r := Nat.mul_div_cancel' hpr
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr1 hpr) hp.pos
    have hm_sq : Squarefree m := hrsq.squarefree_of_dvd ⟨p, (Nat.div_mul_cancel hpr).symm⟩
    have hm_cop : Nat.Coprime m W := Nat.Coprime.coprime_dvd_left ⟨p, (Nat.div_mul_cancel hpr).symm⟩ hrcop
    have hnpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
      hp.not_isUnit (hrsq p ⟨u, by rw [← hr_eq, hu]; ring⟩)
    have hphi1_r : phi1 r = ((p : ℝ) - 2) * phi1 m := by
      rw [← hr_eq, phi1_mul_coprime hp.ne_zero (by omega) (hp.coprime_iff_not_dvd.mpr hnpm),
        phi1_prime hp]
    have hm_pos : 0 < phi1 m := (hphi1_pt m hm1 hm_sq hm_cop).1
    rw [hphi1_r]
    calc u r / (((p : ℝ) - 2) * phi1 m)
        ≤ u m / (((p : ℝ) - 2) * phi1 m) :=
          div_le_div_of_nonneg_right (hu_anti m r hm1 (Nat.div_le_self r p) hrM)
            (mul_nonneg (by linarith) hm_pos.le)
      _ = (1 / ((p : ℝ) - 2)) * (u m / phi1 m) := by
          have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
          field_simp [hp2_ne, hm_pos.ne']
  let g_val (m : ℕ) : ℝ := (1 / ((p : ℝ) - 2)) * (u m / phi1 m)
  calc ∑ r ∈ R1_p, u r / phi1 r
      ≤ ∑ r ∈ R1_p, g_val (r / p) := sum_le_sum hpt
    _ = ∑ m ∈ R1_p.image (fun r => r / p), g_val m := (Finset.sum_image (f := g_val) hinj).symm
    _ ≤ ∑ m ∈ R1_set M W, g_val m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro m hm; obtain ⟨r, hr, rfl⟩ := mem_image.mp hm; exact hmaps r hr
        · intro m hm _
          obtain ⟨⟨hm1, hmM⟩, hmsq, hmcop⟩ := mem_R1_set.mp hm
          have hp2_pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
          dsimp [g_val]
          exact mul_nonneg (one_div_nonneg.mpr hp2_pos.le)
            (div_nonneg (hu_nn m (mem_Icc.mpr ⟨hm1, hmM⟩)) (hphi1_pt m hm1 hmsq hmcop).1.le)
    _ = (1 / ((p : ℝ) - 2)) * ∑ m ∈ R1_set M W, u m / phi1 m := by dsimp [g_val]; rw [← mul_sum]

/-- 1D Möbius `φ(d) / d` divisor-interval identity for `S₁` under Maynard weights:
`∑_{d ∈ s.divisors, u ∣ d} μ(d) * φ(d) / d = if u ∣ s then μ(u) * φ(u) / s else 0`. -/
lemma sum_moebius_totient_div_id_dvd {s u : ℕ} (hs1 : 1 ≤ s) (hssq : Squarefree s) (hu1 : 1 ≤ u) :
    ∑ d ∈ s.divisors.filter (fun d => u ∣ d), ((μ d : ℝ) * (d.totient : ℝ)) / (d : ℝ) =
      if u ∣ s then ((μ u : ℝ) * (u.totient : ℝ)) / (s : ℝ) else 0 := by
  classical
  have hbase : ∀ t : ℕ, 1 ≤ t → Squarefree t →
      ∑ d' ∈ t.divisors, ((μ d' : ℝ) * (d'.totient : ℝ)) / (d' : ℝ) = 1 / (t : ℝ) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht1 htsq
      by_cases hgt : 1 < t
      · let p := t.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ t := Nat.minFac_dvd t
        let m := t / p
        have ht_eq : p * m = t := Nat.mul_div_cancel' hp_dvd
        have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd ht1 hp_dvd) hp.pos
        have hm_lt : m < t := Nat.div_lt_self (by omega) hp.one_lt
        have hm_sq : Squarefree m := htsq.squarefree_of_dvd ⟨p, by linarith⟩
        have hnpm : ¬ p ∣ m := fun ⟨k, hk⟩ =>
          hp.not_isUnit (htsq p ⟨k, by rw [← ht_eq, hk]; ring⟩)
        have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
        have ihm := ih m hm_lt hm1 hm_sq
        have hdiv_union : (p * m).divisors = m.divisors ∪ m.divisors.image (fun r => p * r) := by
          ext d
          simp only [mem_union, mem_image, Nat.mem_divisors]
          have hpm_ne : p * m ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
          have hm_ne : m ≠ 0 := by omega
          constructor
          · rintro ⟨hd, _⟩
            by_cases hpd : p ∣ d
            · obtain ⟨r, rfl⟩ := hpd
              exact Or.inr ⟨r, ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos hd, hm_ne⟩, rfl⟩
            · exact Or.inl ⟨(hp.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hd, hm_ne⟩
          · rintro (⟨hd, _⟩ | ⟨r, ⟨hr, _⟩, rfl⟩)
            · exact ⟨dvd_mul_of_dvd_right hd p, hpm_ne⟩
            · exact ⟨mul_dvd_mul_left p hr, hpm_ne⟩
        have hdisj : Disjoint m.divisors (m.divisors.image (fun r => p * r)) := by
          rw [Finset.disjoint_left]
          intro d hd1 hd2
          obtain ⟨r, _, rfl⟩ := mem_image.mp hd2
          exact hnpm (dvd_trans ⟨r, rfl⟩ (Nat.mem_divisors.mp hd1).1)
        rw [← ht_eq, hdiv_union, sum_union hdisj,
          sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
        have hmul_sum : ∑ r ∈ m.divisors, ((μ (p * r) : ℝ) * ((p * r).totient : ℝ)) / ((p * r : ℕ) : ℝ) =
            (-(((p - 1 : ℕ) : ℝ) / (p : ℝ))) *
              ∑ r ∈ m.divisors, ((μ r : ℝ) * (r.totient : ℝ)) / (r : ℝ) := by
          rw [mul_sum]
          refine sum_congr rfl fun r hr => ?_
          have hr_dvd : r ∣ m := (Nat.mem_divisors.mp hr).1
          have hr1 : 1 ≤ r := Nat.pos_of_dvd_of_pos hr_dvd hm1
          have hr_sq : Squarefree r := hm_sq.squarefree_of_dvd hr_dvd
          have hnpr : ¬ p ∣ r := fun hpr => hnpm (dvd_trans hpr hr_dvd)
          have hcop_pr : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnpr
          have hpr_sq : Squarefree (p * r) := (Nat.squarefree_mul hcop_pr).mpr ⟨hp.squarefree, hr_sq⟩
          have hmu_pr : (μ (p * r) : ℝ) = -(μ r : ℝ) := by
            rw [ArithmeticFunction.moebius_apply_of_squarefree hpr_sq,
              ArithmeticFunction.moebius_apply_of_squarefree hr_sq,
              ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
              ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
            push_cast; ring
          rw [hmu_pr, Nat.totient_mul hcop_pr, Nat.totient_prime hp, Nat.cast_mul, Nat.cast_mul]
          ring
        rw [hmul_sum, ihm, Nat.cast_mul]
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
        have hpm1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
        field_simp [hp_ne, hm_ne]
        rw [hpm1_eq]
        ring
      · have ht_one : t = 1 := by omega
        subst ht_one
        simp
  by_cases hus : u ∣ s
  · rw [if_pos hus]
    let t := s / u
    have hs_eq : u * t = s := Nat.mul_div_cancel' hus
    have ht1 : 1 ≤ t := Nat.div_pos (Nat.le_of_dvd hs1 hus) hu1
    have hu_sq : Squarefree u := hssq.squarefree_of_dvd hus
    have ht_sq : Squarefree t := hssq.squarefree_of_dvd ⟨u, by rw [← hs_eq, mul_comm]⟩
    have hcop_ut : Nat.Coprime u t := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne1
      let p := (Nat.gcd u t).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      exact hp.not_isUnit (hssq p (hs_eq ▸ mul_dvd_mul
        (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left u t))
        (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right u t))))
    have hbij : s.divisors.filter (fun d => u ∣ d) = t.divisors.image (fun d' => u * d') := by
      ext d
      simp only [mem_filter, mem_image, Nat.mem_divisors]
      have hs0 : s ≠ 0 := by omega
      have ht0 : t ≠ 0 := by omega
      constructor
      · rintro ⟨⟨hds, _⟩, hud⟩
        obtain ⟨d', rfl⟩ := hud
        exact ⟨d', ⟨Nat.dvd_of_mul_dvd_mul_left hu1 (hs_eq.symm ▸ hds), ht0⟩, rfl⟩
      · rintro ⟨d', ⟨hd't, _⟩, rfl⟩
        exact ⟨⟨hs_eq ▸ mul_dvd_mul_left u hd't, hs0⟩, ⟨d', rfl⟩⟩
    rw [hbij, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hu1 h)]
    have hterm_eq : ∀ d' ∈ t.divisors,
        ((μ (u * d') : ℝ) * ((u * d').totient : ℝ)) / ((u * d' : ℕ) : ℝ) =
          (((μ u : ℝ) * (u.totient : ℝ)) / (u : ℝ)) * (((μ d' : ℝ) * (d'.totient : ℝ)) / (d' : ℝ)) := by
      intro d' hd'
      have hd't : d' ∣ t := (Nat.mem_divisors.mp hd').1
      have hd'0 : d' ≠ 0 := (Nat.pos_of_dvd_of_pos hd't ht1).ne'
      have hd'_sq : Squarefree d' := ht_sq.squarefree_of_dvd hd't
      have hcop_ud' : Nat.Coprime u d' := Nat.Coprime.coprime_dvd_right hd't hcop_ut
      have hud'_sq : Squarefree (u * d') := (Nat.squarefree_mul hcop_ud').mpr ⟨hu_sq, hd'_sq⟩
      have hmu_ud' : (μ (u * d') : ℝ) = (μ u : ℝ) * (μ d' : ℝ) := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hud'_sq,
          ArithmeticFunction.moebius_apply_of_squarefree hu_sq,
          ArithmeticFunction.moebius_apply_of_squarefree hd'_sq,
          ArithmeticFunction.cardFactors_mul (by omega) hd'0, pow_add]
        push_cast; ring
      rw [hmu_ud', Nat.totient_mul hcop_ud', Nat.cast_mul, Nat.cast_mul]
      ring
    have hu_ne : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hs_cast : (s : ℝ) = (u : ℝ) * (t : ℝ) := by rw [← hs_eq, Nat.cast_mul]
    rw [sum_congr rfl hterm_eq, ← mul_sum, hbase t ht1 ht_sq, hs_cast]
    field_simp [hu_ne, ht_ne]
  · rw [if_neg hus]
    refine sum_eq_zero fun d hd => False.elim (hus ?_)
    exact dvd_trans (mem_filter.mp hd).2 (Nat.mem_divisors.mp (mem_filter.mp hd).1).1

/-- Pointwise inequality `φ(r)^3 ≤ r^2 * φ₁(r)` for squarefree `r ≥ 1` coprime to `W` (`w ≥ 4`). -/
lemma totient_cubed_le_sq_mul_phi1 {W w : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    ∀ r : ℕ, 1 ≤ r → Squarefree r → Nat.Coprime r W →
      ((r.totient : ℝ) ^ 3) ≤ ((r : ℝ) ^ 2) * phi1 r := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr1 hrsq hrcop
    by_cases hgt : 1 < r
    · let p := r.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ r := Nat.minFac_dvd r
      let m := r / p
      have hr_eq : p * m = r := Nat.mul_div_cancel' hp_dvd
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hr1 hp_dvd) hp.pos
      have hm_lt : m < r := Nat.div_lt_self (by omega) hp.one_lt
      have hm_sq : Squarefree m := hrsq.squarefree_of_dvd ⟨p, by linarith⟩
      have hm_cop : Nat.Coprime m W := Nat.Coprime.coprime_dvd_left ⟨p, by linarith⟩ hrcop
      have hnpm : ¬ p ∣ m := fun ⟨u, hu⟩ =>
        hp.not_isUnit (hrsq p ⟨u, by rw [← hr_eq, hu]; ring⟩)
      have hcop_pm : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnpm
      have hwp : w < p := by
        by_contra! hpw
        exact hp.not_dvd_one (hrcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd (hp_dvd_W p hp hpw))
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      have hp_ineq : (((p - 1 : ℕ) : ℝ) ^ 3) ≤ ((p : ℝ) ^ 2) * ((p : ℝ) - 2) := by
        rw [Nat.cast_sub (by have := hp.two_le; omega), Nat.cast_one]
        have : ((p : ℝ) ^ 2) * ((p : ℝ) - 2) - ((p : ℝ) - 1) ^ 3 =
            (p : ℝ) * ((p : ℝ) - 3) + 1 := by ring
        nlinarith
      have ihm := ih m hm_lt hm1 hm_sq hm_cop
      rw [← hr_eq, Nat.totient_mul hcop_pm, Nat.totient_prime hp, Nat.cast_mul, mul_pow,
        Nat.cast_mul, mul_pow, phi1_mul_coprime hp.ne_zero (by omega) hcop_pm, phi1_prime hp]
      calc (((p - 1 : ℕ) : ℝ) ^ 3) * ((m.totient : ℝ) ^ 3)
          ≤ (((p : ℝ) ^ 2) * ((p : ℝ) - 2)) * (((m : ℝ) ^ 2) * phi1 m) :=
            mul_le_mul hp_ineq ihm (by positivity) (by nlinarith)
        _ = ((p : ℝ) ^ 2 * (m : ℝ) ^ 2) * (((p : ℝ) - 2) * phi1 m) := by ring
    · have hr_one : r = 1 := by omega
      subst hr_one
      simp [phi1_one]

/-- Cartesian box `R₁(M, W)^k` of `k`-tuples. -/
def Box (k M W : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => R1_set M W)

lemma sum_piFinset_prod {ι : Type*} [DecidableEq ι] [Fintype ι]
    (t : ι → Finset ℕ) (f : ι → ℕ → ℝ) :
    (∑ x ∈ Fintype.piFinset t, ∏ i : ι, f i (x i)) = ∏ i : ι, ∑ a ∈ t i, f i a :=
  (Finset.prod_univ_sum t f).symm

lemma sum_piFinset_prod_const_fn {ι : Type*} [DecidableEq ι] [Fintype ι]
    (t : ι → Finset ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ Fintype.piFinset t, ∏ i : ι, g (x i)) = ∏ i : ι, ∑ a ∈ t i, g a :=
  (Finset.prod_univ_sum t (fun _ : ι => g)).symm

lemma sum_piFinset_const_prod {ι : Type*} [DecidableEq ι] [Fintype ι]
    (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ x ∈ Fintype.piFinset (fun _ : ι => s), ∏ i : ι, g (x i)) = (∑ a ∈ s, g a) ^ Fintype.card ι := by
  have h := (Finset.prod_univ_sum (fun _ : ι => s) (fun _ : ι => g)).symm
  simpa [Finset.prod_const, Finset.card_univ] using h

/-- Pairwise coprimality of coordinates of a `k`-tuple. -/
def PairwiseCoprimeTuple {k : ℕ} (r : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, i ≠ j → Nat.Coprime (r i) (r j)

/-- Cross-coordinate coprimality between two `k`-tuples `d` and `e`. -/
def CrossCoprime {k : ℕ} (d e : Fin k → ℕ) : Prop :=
  ∀ i j : Fin k, i ≠ j → Nat.Coprime (d i) (e j)

/-- Maynard `y`-support: pairwise coprime tuples in `R₁(M_T, W)^k` with total product `≤ M_R`. -/
noncomputable def YSet (k M_T M_R W : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Box k M_T W).filter (fun s => PairwiseCoprimeTuple s ∧ (∏ i : Fin k, s i) ≤ M_R)

lemma mem_YSet {k M_T M_R W : ℕ} {s : Fin k → ℕ} :
    s ∈ YSet k M_T M_R W ↔ s ∈ Box k M_T W ∧ PairwiseCoprimeTuple s ∧ (∏ i : Fin k, s i) ≤ M_R := by
  classical
  unfold YSet
  simp only [mem_filter]

/-- Maynard `d`-support: pairwise coprime tuples in `R₁(M_R, W)^k` with total product `≤ M_R`. -/
noncomputable def DSet (k M_R W : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Box k M_R W).filter (fun d => PairwiseCoprimeTuple d ∧ (∏ i : Fin k, d i) ≤ M_R)

lemma mem_DSet {k M_R W : ℕ} {d : Fin k → ℕ} :
    d ∈ DSet k M_R W ↔ d ∈ Box k M_R W ∧ PairwiseCoprimeTuple d ∧ (∏ i : Fin k, d i) ≤ M_R := by
  classical
  unfold DSet
  simp only [mem_filter]

lemma mem_DSet_and_dvd_iff {k M_T M_R W : ℕ} (hMT_le : M_T ≤ M_R)
    {s d : Fin k → ℕ} (hs : s ∈ YSet k M_T M_R W) :
    (d ∈ DSet k M_R W ∧ ∀ i : Fin k, d i ∣ s i) ↔
      d ∈ Fintype.piFinset (fun i : Fin k => (s i).divisors) := by
  classical
  obtain ⟨hs_box, hs_pair, hs_prod⟩ := mem_YSet.mp hs
  have hs_R1 : ∀ i : Fin k, s i ∈ R1_set M_T W := fun i => (Fintype.mem_piFinset.mp hs_box) i
  constructor
  · rintro ⟨_, hdvd⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp (hs_R1 i)
    exact Nat.mem_divisors.mpr ⟨hdvd i, by omega⟩
  · intro hpi
    have hd_div : ∀ i : Fin k, d i ∈ (s i).divisors := fun i => Fintype.mem_piFinset.mp hpi i
    have hdvd : ∀ i : Fin k, d i ∣ s i := fun i => (Nat.mem_divisors.mp (hd_div i)).1
    refine ⟨mem_DSet.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, ?_⟩, hdvd⟩
    · obtain ⟨⟨hd1, hd_le⟩, hdsq, hdcop⟩ := mem_R1_set.mp (divisor_mem_R1_set (hs_R1 i) (hd_div i))
      exact mem_R1_set.mpr ⟨⟨hd1, hd_le.trans hMT_le⟩, hdsq, hdcop⟩
    · intro i j hij
      exact Nat.Coprime.coprime_dvd_left (hdvd i)
        (Nat.Coprime.coprime_dvd_right (hdvd j) (hs_pair i j hij))
    · refine (Finset.prod_le_prod (fun i _ => Nat.zero_le _) fun i _ => ?_).trans hs_prod
      obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp (hs_R1 i)
      exact Nat.le_of_dvd hsi1 (hdvd i)

/-- Maynard–Tao multidimensional Selberg weight `λ(d)`. -/
noncomputable def maynardLam (k M_T M_R W : ℕ) (u : ℕ → ℝ) (d : Fin k → ℕ) : ℝ := by
  classical
  exact if d ∈ DSet k M_R W then
    (∏ i : Fin k, (μ (d i) : ℝ) * ((d i).totient : ℝ)) *
      ∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, d i ∣ s i),
        ∏ i : Fin k, u (s i) / phi1 (s i)
  else 0

/-- Pointwise bound `|λ(d)| ≤ (∏_i τ(d_i)) * (∑_{b ∈ R₁(M_T, W)} 1 / φ₁(b))^k` on `DSet`. -/
lemma abs_maynardLam_le {k M_T M_R W w : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r) (hu_le1 : ∀ r ∈ Icc 1 M_T, u r ≤ 1)
    {d : Fin k → ℕ} (hd : d ∈ DSet k M_R W) :
    |maynardLam k M_T M_R W u d| ≤
      (∏ i : Fin k, ((d i).divisors.card : ℝ)) *
        (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
  classical
  have hphi1_pt := (tail_sqfree_phi1_sq_sum_le (M := M_R) hw4 hp_dvd_W).1
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  obtain ⟨hd_box, _, _⟩ := mem_DSet.mp hd
  have hd_R1 : ∀ i : Fin k, d i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp hd_box i
  have hlam : maynardLam k M_T M_R W u d =
      (∏ i : Fin k, (μ (d i) : ℝ) * ((d i).totient : ℝ)) *
        ∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, d i ∣ s i),
          ∏ i : Fin k, u (s i) / phi1 (s i) := by
    unfold maynardLam; rw [if_pos hd]
  rw [hlam, abs_mul]
  have habs_prod : |∏ i : Fin k, (μ (d i) : ℝ) * ((d i).totient : ℝ)| =
      ∏ i : Fin k, ((d i).totient : ℝ) := by
    rw [Finset.abs_prod]
    refine prod_congr rfl fun i _ => ?_
    obtain ⟨⟨hdi1, _⟩, hdisq, _⟩ := mem_R1_set.mp (hd_R1 i)
    rw [abs_mul, ArithmeticFunction.moebius_apply_of_squarefree hdisq, Int.cast_pow,
      Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
  rw [habs_prod]
  let Y_d := (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, d i ∣ s i)
  have hsum_nn : 0 ≤ ∑ s ∈ Y_d, ∏ i : Fin k, u (s i) / phi1 (s i) := by
    refine sum_nonneg fun s hs => prod_nonneg fun i _ => ?_
    have hs_box := (mem_YSet.mp (mem_filter.mp hs).1).1
    obtain ⟨⟨hsi1, hsiM⟩, hsisq, hsicop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hs_box i)
    exact div_nonneg (hu_nn (s i) (mem_Icc.mpr ⟨hsi1, hsiM⟩))
      (hphi1_ptT (s i) hsi1 hsisq hsicop).1.le
  rw [abs_of_nonneg hsum_nn]
  -- Inject `s ∈ Y_d` into `b ∈ Box k M_T W` via `b i = s i / d i`
  let f (s : Fin k → ℕ) : Fin k → ℕ := fun i => s i / d i
  have hmaps : ∀ s ∈ Y_d, f s ∈ Box k M_T W := by
    intro s hs
    obtain ⟨hsY, hdvd⟩ := mem_filter.mp hs
    have hs_box := (mem_YSet.mp hsY).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hsi_R1 := Fintype.mem_piFinset.mp hs_box i
    obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp hsi_R1
    exact divisor_mem_R1_set hsi_R1
      (Nat.mem_divisors.mpr ⟨⟨d i, (Nat.div_mul_cancel (hdvd i)).symm⟩, by omega⟩)
  have hinj : Set.InjOn f (Y_d : Set (Fin k → ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    ext i
    have hd1 := (mem_filter.mp hs₁).2 i
    have hd2 := (mem_filter.mp hs₂).2 i
    have hfi : s₁ i / d i = s₂ i / d i := congrFun heq i
    calc s₁ i = d i * (s₁ i / d i) := (Nat.mul_div_cancel' hd1).symm
      _ = d i * (s₂ i / d i) := by rw [hfi]
      _ = s₂ i := Nat.mul_div_cancel' hd2
  have hpt : ∀ s ∈ Y_d,
      (∏ i : Fin k, u (s i) / phi1 (s i)) ≤
        (∏ i : Fin k, 1 / phi1 (d i)) * ∏ i : Fin k, 1 / phi1 (f s i) := by
    intro s hs
    obtain ⟨hsY, hdvd⟩ := mem_filter.mp hs
    have hs_box := (mem_YSet.mp hsY).1
    rw [← prod_mul_distrib]
    refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
    · obtain ⟨⟨hsi1, hsiM⟩, hsisq, hsicop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hs_box i)
      exact div_nonneg (hu_nn (s i) (mem_Icc.mpr ⟨hsi1, hsiM⟩))
        (hphi1_ptT (s i) hsi1 hsisq hsicop).1.le
    · obtain ⟨⟨hsi1, hsiM⟩, hsisq, hsicop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hs_box i)
      obtain ⟨⟨hdi1, _⟩, _⟩ := mem_R1_set.mp (hd_R1 i)
      let bi := s i / d i
      have hsi_eq : d i * bi = s i := Nat.mul_div_cancel' (hdvd i)
      have hbi1 : 1 ≤ bi := Nat.div_pos (Nat.le_of_dvd hsi1 (hdvd i)) hdi1
      have hcop_db : Nat.Coprime (d i) bi := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        let p := (Nat.gcd (d i) bi).minFac
        have hp : p.Prime := Nat.minFac_prime hne1
        exact hp.not_isUnit (hsisq p (hsi_eq ▸ mul_dvd_mul
          (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
          (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))))
      have hphi_s : phi1 (s i) = phi1 (d i) * phi1 bi := by
        rw [← hsi_eq, phi1_mul_coprime (by omega) (by omega) hcop_db]
      have hps_pos : 0 < phi1 (s i) := (hphi1_ptT (s i) hsi1 hsisq hsicop).1
      calc u (s i) / phi1 (s i)
          ≤ 1 / phi1 (s i) := div_le_div_of_nonneg_right (hu_le1 (s i) (mem_Icc.mpr ⟨hsi1, hsiM⟩)) hps_pos.le
        _ = (1 / phi1 (d i)) * (1 / phi1 (f s i)) := by
            dsimp [f]; rw [hphi_s, ← one_div_mul_one_div]
  let g_b (b : Fin k → ℕ) : ℝ := ∏ i : Fin k, 1 / phi1 (b i)
  have hsum_le : ∑ s ∈ Y_d, (∏ i : Fin k, u (s i) / phi1 (s i)) ≤
      (∏ i : Fin k, 1 / phi1 (d i)) * (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
    calc ∑ s ∈ Y_d, (∏ i : Fin k, u (s i) / phi1 (s i))
        ≤ ∑ s ∈ Y_d, (∏ i : Fin k, 1 / phi1 (d i)) * g_b (f s) := sum_le_sum hpt
      _ = (∏ i : Fin k, 1 / phi1 (d i)) * ∑ s ∈ Y_d, g_b (f s) := by rw [← mul_sum]
      _ = (∏ i : Fin k, 1 / phi1 (d i)) * ∑ b ∈ Y_d.image f, g_b b := by
          rw [Finset.sum_image (f := g_b) hinj]
      _ ≤ (∏ i : Fin k, 1 / phi1 (d i)) * ∑ b ∈ Box k M_T W, g_b b := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
          · intro b hb; obtain ⟨s, hs, rfl⟩ := mem_image.mp hb; exact hmaps s hs
          · intro b hb _
            dsimp [g_b]
            refine prod_nonneg fun i _ => ?_
            obtain ⟨⟨hb1, _⟩, hbsq, hbcop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hb i)
            exact one_div_nonneg.mpr (hphi1_ptT (b i) hb1 hbsq hbcop).1.le
          · refine prod_nonneg fun i _ => ?_
            obtain ⟨⟨hdi1, _⟩, hdisq, hdicop⟩ := mem_R1_set.mp (hd_R1 i)
            exact one_div_nonneg.mpr (hphi1_pt (d i) hdi1 hdisq hdicop).1.le
      _ = (∏ i : Fin k, 1 / phi1 (d i)) * (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
          congr 1
          dsimp [Box, g_b]
          simpa [Fintype.card_fin] using
            sum_piFinset_const_prod (ι := Fin k) (R1_set M_T W) (fun b => 1 / phi1 b)
  calc (∏ i : Fin k, ((d i).totient : ℝ)) * ∑ s ∈ Y_d, (∏ i : Fin k, u (s i) / phi1 (s i))
      ≤ (∏ i : Fin k, ((d i).totient : ℝ)) *
          ((∏ i : Fin k, 1 / phi1 (d i)) * (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k) :=
        mul_le_mul_of_nonneg_left hsum_le (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    _ = (∏ i : Fin k, ((d i).totient : ℝ) / phi1 (d i)) * (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
        rw [← mul_assoc, ← prod_mul_distrib]
        congr 1; refine prod_congr rfl fun i _ => by ring
    _ ≤ (∏ i : Fin k, ((d i).divisors.card : ℝ)) * (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
        refine mul_le_mul_of_nonneg_right (prod_le_prod (fun i _ => ?_) fun i _ => ?_) ?_
        · obtain ⟨⟨hdi1, _⟩, hdisq, hdicop⟩ := mem_R1_set.mp (hd_R1 i)
          exact div_nonneg (Nat.cast_nonneg _) (hphi1_pt (d i) hdi1 hdisq hdicop).1.le
        · obtain ⟨⟨hdi1, _⟩, hdisq, hdicop⟩ := mem_R1_set.mp (hd_R1 i)
          exact totient_div_phi1_le_divisors_card hw4 hp_dvd_W (d i) hdi1 hdisq hdicop
        · refine pow_nonneg (sum_nonneg fun b hb => ?_) k
          obtain ⟨⟨hb1, _⟩, hbsq, hbcop⟩ := mem_R1_set.mp hb
          exact one_div_nonneg.mpr (hphi1_ptT b hb1 hbsq hbcop).1.le

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 2c: Multidimensional Main Terms `Σ₁` and `Σ₂^{(m)}`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-- Ordered distinct coordinate pairs `(i, j)` (`i ≠ j`) in `Fin k`. -/
abbrev P_pair (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

lemma card_P_pair (k : ℕ) : Fintype.card (P_pair k) = k * (k - 1) := by
  classical
  have h1 : Fintype.card (P_pair k) = ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).card :=
    Fintype.card_of_subtype _ (fun _ => by simp)
  rw [h1]
  have hpart : (univ : Finset (Fin k × Fin k)) =
      (univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)) ∪
        (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) := by
    ext p; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]; exact ne_or_eq p.1 p.2
  have hdisj : Disjoint (univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2))
      (univ.filter (fun p : Fin k × Fin k => p.1 = p.2)) :=
    disjoint_filter.mpr fun _ _ hne heq => hne heq
  have hdiag : ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2)).card = k := by
    have heq_img : (univ : Finset (Fin k × Fin k)).filter (fun p => p.1 = p.2) =
        (univ : Finset (Fin k)).image (fun i => (i, i)) := by
      ext ⟨i, j⟩; simp [eq_comm]
    rw [heq_img, card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1), card_fin]
  have huniv : (univ : Finset (Fin k × Fin k)).card = k * k := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin]
  have hsum : k * k = ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).card + k := by
    calc k * k = (univ : Finset (Fin k × Fin k)).card := huniv.symm
      _ = ((univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)) ∪
            (univ.filter (fun p : Fin k × Fin k => p.1 = p.2))).card := by rw [← hpart]
      _ = ((univ : Finset (Fin k × Fin k)).filter (fun p => p.1 ≠ p.2)).card + k := by
            rw [card_union_of_disjoint hdisj, hdiag]
  rcases k with _ | k'
  · simp
  · simp only [Nat.add_sub_cancel]
    have : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
    omega

/-- Cartesian box of cross-coprimality Möbius variables `α : P_pair k → ℕ`. -/
def AlphaBox (k M W : ℕ) : Finset (P_pair k → ℕ) :=
  Fintype.piFinset (fun _ : P_pair k => R1_set M W)

/-- Elementary `ℕ`-valued `lcm` over a `Finset` via `Finset.fold`. -/
def finsetNatLcm {ι : Type*} (S : Finset ι) (f : ι → ℕ) : ℕ :=
  S.fold Nat.lcm 1 f

lemma finsetNatLcm_dvd_iff {ι : Type*} (S : Finset ι) (f : ι → ℕ) (d : ℕ) :
    finsetNatLcm S f ∣ d ↔ ∀ x ∈ S, f x ∣ d := by
  classical
  unfold finsetNatLcm
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.fold_insert ha, Nat.lcm_dvd_iff, ih]
    simp only [mem_insert, forall_eq_or_imp]

lemma one_le_finsetNatLcm {ι : Type*} {S : Finset ι} {f : ι → ℕ} (hf : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ finsetNatLcm S f := by
  classical
  unfold finsetNatLcm
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.fold_insert ha]
    have ha1 : 1 ≤ f a := hf a (mem_insert_self a S')
    have hs1 : 1 ≤ S'.fold Nat.lcm 1 f := ih (fun x hx => hf x (mem_insert_of_mem hx))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma finsetNatLcm_eq_prod {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (hf : ∀ x ∈ S, 1 ≤ f x)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime (f x) (f y)) :
    finsetNatLcm S f = ∏ x ∈ S, f x := by
  classical
  unfold finsetNatLcm
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [Finset.fold_insert ha, prod_insert ha]
    have ih_eq := ih (fun x hx => hf x (mem_insert_of_mem hx))
      (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
    rw [ih_eq]
    have hcop_prod : Nat.Coprime (f a) (∏ x ∈ S', f x) :=
      Nat.coprime_prod_right_iff.mpr fun x hx =>
        hcop a (mem_insert_self a S') x (mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    exact hcop_prod.lcm_eq_mul

lemma totient_prod_of_pairwise_coprime {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime (f x) (f y)) :
    (∏ x ∈ S, f x).totient = ∏ x ∈ S, (f x).totient := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    rw [prod_insert ha, prod_insert ha,
      Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun x hx =>
        hcop a (mem_insert_self a S') x (mem_insert_of_mem hx) (fun h => ha (h ▸ hx))),
      ih (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)]

lemma phi1_prod_of_pairwise_coprime {ι : Type*} {S : Finset ι} {f : ι → ℕ}
    (hf : ∀ x ∈ S, 1 ≤ f x)
    (hcop : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime (f x) (f y)) :
    phi1 (∏ x ∈ S, f x) = ∏ x ∈ S, phi1 (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phi1_one]
  | @insert a S' ha ih =>
    have ha0 : f a ≠ 0 := by have := hf a (mem_insert_self a S'); omega
    have hprod0 : (∏ x ∈ S', f x) ≠ 0 :=
      (Finset.prod_pos fun x hx => hf x (mem_insert_of_mem hx)).ne'
    have hcop_prod : Nat.Coprime (f a) (∏ x ∈ S', f x) :=
      Nat.coprime_prod_right_iff.mpr fun x hx =>
        hcop a (mem_insert_self a S') x (mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    rw [prod_insert ha, prod_insert ha, phi1_mul_coprime ha0 hprod0 hcop_prod,
      ih (fun x hx => hf x (mem_insert_of_mem hx))
        (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)]

/-- Combined divisor targets `U_i(r, α)` and `V_i(r, α)` for `d_i` and `e_i`. -/
def U_val {k : ℕ} (r : Fin k → ℕ) (α : P_pair k → ℕ) (i : Fin k) : ℕ :=
  Nat.lcm (r i) (finsetNatLcm (univ.filter (fun p : P_pair k => p.1.1 = i)) α)

def V_val {k : ℕ} (r : Fin k → ℕ) (α : P_pair k → ℕ) (i : Fin k) : ℕ :=
  Nat.lcm (r i) (finsetNatLcm (univ.filter (fun p : P_pair k => p.1.2 = i)) α)

lemma U_val_dvd_iff {k : ℕ} (r : Fin k → ℕ) (α : P_pair k → ℕ) (i : Fin k) (d : ℕ) :
    U_val r α i ∣ d ↔ r i ∣ d ∧ ∀ p : P_pair k, p.1.1 = i → α p ∣ d := by
  simp [U_val, Nat.lcm_dvd_iff, finsetNatLcm_dvd_iff]

lemma V_val_dvd_iff {k : ℕ} (r : Fin k → ℕ) (α : P_pair k → ℕ) (i : Fin k) (e : ℕ) :
    V_val r α i ∣ e ↔ r i ∣ e ∧ ∀ p : P_pair k, p.1.2 = i → α p ∣ e := by
  simp [V_val, Nat.lcm_dvd_iff, finsetNatLcm_dvd_iff]

lemma one_le_U_val {k : ℕ} {r : Fin k → ℕ} {α : P_pair k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hα : ∀ p, 1 ≤ α p) (i : Fin k) : 1 ≤ U_val r α i := by
  unfold U_val
  have h1 := hr i
  have h2 := one_le_finsetNatLcm (S := univ.filter (fun p : P_pair k => p.1.1 = i)) (fun p _ => hα p)
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma one_le_V_val {k : ℕ} {r : Fin k → ℕ} {α : P_pair k → ℕ}
    (hr : ∀ i, 1 ≤ r i) (hα : ∀ p, 1 ≤ α p) (i : Fin k) : 1 ≤ V_val r α i := by
  unfold V_val
  have h1 := hr i
  have h2 := one_le_finsetNatLcm (S := univ.filter (fun p : P_pair k => p.1.2 = i)) (fun p _ => hα p)
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))

lemma prod_P_pair_fst {k : ℕ} (g : P_pair k → ℝ) :
    (∏ i : Fin k, ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), g p) =
      ∏ p : P_pair k, g p := by
  simpa using Finset.prod_fiberwise_of_maps_to
    (s := (univ : Finset (P_pair k))) (t := (univ : Finset (Fin k)))
    (g := fun p : P_pair k => p.1.1) (fun _ _ => mem_univ _) g

lemma prod_P_pair_snd {k : ℕ} (g : P_pair k → ℝ) :
    (∏ i : Fin k, ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), g p) =
      ∏ p : P_pair k, g p := by
  simpa using Finset.prod_fiberwise_of_maps_to
    (s := (univ : Finset (P_pair k))) (t := (univ : Finset (Fin k)))
    (g := fun p : P_pair k => p.1.2) (fun _ _ => mem_univ _) g

/-- Mutual coprimality and multiplicative factorization whenever `U(r, α)` and `V(r, α)` divide
witnesses `s, t ∈ YSet k M_T M_R W`. -/
lemma mutual_coprime_of_YSet_witness {k M_T M_R W : ℕ}
    {r : Fin k → ℕ} {α : P_pair k → ℕ}
    (hr1 : ∀ i, 1 ≤ r i) (hα1 : ∀ p, 1 ≤ α p)
    {s t : Fin k → ℕ} (hs : s ∈ YSet k M_T M_R W) (ht : t ∈ YSet k M_T M_R W)
    (hUs : ∀ i : Fin k, U_val r α i ∣ s i) (hVt : ∀ i : Fin k, V_val r α i ∣ t i) :
    r ∈ Box k M_T W ∧
      PairwiseCoprimeTuple r ∧
      (∀ p₁ p₂ : P_pair k, p₁ ≠ p₂ → Nat.Coprime (α p₁) (α p₂)) ∧
      (∀ (i : Fin k) (p : P_pair k), Nat.Coprime (r i) (α p)) ∧
      (∀ i : Fin k,
        U_val r α i ∈ R1_set M_T W ∧
        U_val r α i = r i * (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), α p) ∧
        ((U_val r α i).totient : ℝ) = ((r i).totient : ℝ) *
          (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), ((α p).totient : ℝ)) ∧
        phi1 (U_val r α i) = phi1 (r i) *
          (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), phi1 (α p))) ∧
      (∀ i : Fin k,
        V_val r α i ∈ R1_set M_T W ∧
        V_val r α i = r i * (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), α p) ∧
        ((V_val r α i).totient : ℝ) = ((r i).totient : ℝ) *
          (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), ((α p).totient : ℝ)) ∧
        phi1 (V_val r α i) = phi1 (r i) *
          (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), phi1 (α p))) := by
  classical
  obtain ⟨hs_box, hs_pair, _⟩ := mem_YSet.mp hs
  obtain ⟨ht_box, ht_pair, _⟩ := mem_YSet.mp ht
  have hr_dvd_s : ∀ i, r i ∣ s i := fun i => ((U_val_dvd_iff r α i (s i)).mp (hUs i)).1
  have hr_dvd_t : ∀ i, r i ∣ t i := fun i => ((V_val_dvd_iff r α i (t i)).mp (hVt i)).1
  have hα_dvd_s : ∀ p : P_pair k, α p ∣ s p.1.1 :=
    fun p => ((U_val_dvd_iff r α p.1.1 (s p.1.1)).mp (hUs p.1.1)).2 p rfl
  have hα_dvd_t : ∀ p : P_pair k, α p ∣ t p.1.2 :=
    fun p => ((V_val_dvd_iff r α p.1.2 (t p.1.2)).mp (hVt p.1.2)).2 p rfl
  have hr_box : r ∈ Box k M_T W := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hsi := Fintype.mem_piFinset.mp hs_box i
    obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp hsi
    exact divisor_mem_R1_set hsi (Nat.mem_divisors.mpr ⟨hr_dvd_s i, by omega⟩)
  have hr_pair : PairwiseCoprimeTuple r := fun i j hij =>
    Nat.Coprime.coprime_dvd_left (hr_dvd_s i)
      (Nat.Coprime.coprime_dvd_right (hr_dvd_s j) (hs_pair i j hij))
  have hα_pair : ∀ p₁ p₂ : P_pair k, p₁ ≠ p₂ → Nat.Coprime (α p₁) (α p₂) := by
    intro p₁ p₂ hne
    by_cases h1 : p₁.1.1 ≠ p₂.1.1
    · exact Nat.Coprime.coprime_dvd_left (hα_dvd_s p₁)
        (Nat.Coprime.coprime_dvd_right (hα_dvd_s p₂) (hs_pair p₁.1.1 p₂.1.1 h1))
    · push_neg at h1
      have h2 : p₁.1.2 ≠ p₂.1.2 := fun h2eq => hne (Subtype.ext (Prod.ext h1 h2eq))
      exact Nat.Coprime.coprime_dvd_left (hα_dvd_t p₁)
        (Nat.Coprime.coprime_dvd_right (hα_dvd_t p₂) (ht_pair p₁.1.2 p₂.1.2 h2))
  have hrα_cop : ∀ (i : Fin k) (p : P_pair k), Nat.Coprime (r i) (α p) := by
    intro i p
    by_cases hi : i ≠ p.1.1
    · exact Nat.Coprime.coprime_dvd_left (hr_dvd_s i)
        (Nat.Coprime.coprime_dvd_right (hα_dvd_s p) (hs_pair i p.1.1 hi))
    · push_neg at hi
      have hj : i ≠ p.1.2 := hi ▸ p.2
      exact Nat.Coprime.coprime_dvd_left (hr_dvd_t i)
        (Nat.Coprime.coprime_dvd_right (hα_dvd_t p) (ht_pair i p.1.2 hj))
  refine ⟨hr_box, hr_pair, hα_pair, hrα_cop, ?_, ?_⟩
  · intro i
    have hsi := Fintype.mem_piFinset.mp hs_box i
    obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp hsi
    have hU_mem : U_val r α i ∈ R1_set M_T W :=
      divisor_mem_R1_set hsi (Nat.mem_divisors.mpr ⟨hUs i, by omega⟩)
    let F_i := univ.filter (fun p : P_pair k => p.1.1 = i)
    have hlcm_Fi : finsetNatLcm F_i α = ∏ p ∈ F_i, α p :=
      finsetNatLcm_eq_prod (fun p _ => hα1 p) (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne)
    have hcop_r_Fi : Nat.Coprime (r i) (∏ p ∈ F_i, α p) :=
      Nat.coprime_prod_right_iff.mpr fun p _ => hrα_cop i p
    have hU_eq : U_val r α i = r i * ∏ p ∈ F_i, α p := by
      unfold U_val; rw [hlcm_Fi]; exact hcop_r_Fi.lcm_eq_mul
    have hU_tot : ((U_val r α i).totient : ℝ) = ((r i).totient : ℝ) * ∏ p ∈ F_i, ((α p).totient : ℝ) := by
      rw [hU_eq, Nat.totient_mul hcop_r_Fi,
        totient_prod_of_pairwise_coprime (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne),
        Nat.cast_mul, Nat.cast_prod]
    have hU_phi1 : phi1 (U_val r α i) = phi1 (r i) * ∏ p ∈ F_i, phi1 (α p) := by
      rw [hU_eq, phi1_mul_coprime (by have := hr1 i; omega)
        (Finset.prod_pos fun p _ => hα1 p).ne' hcop_r_Fi,
        phi1_prod_of_pairwise_coprime (fun p _ => hα1 p) (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne)]
    exact ⟨hU_mem, hU_eq, hU_tot, hU_phi1⟩
  · intro i
    have hti := Fintype.mem_piFinset.mp ht_box i
    obtain ⟨⟨hti1, _⟩, _⟩ := mem_R1_set.mp hti
    have hV_mem : V_val r α i ∈ R1_set M_T W :=
      divisor_mem_R1_set hti (Nat.mem_divisors.mpr ⟨hVt i, by omega⟩)
    let G_i := univ.filter (fun p : P_pair k => p.1.2 = i)
    have hlcm_Gi : finsetNatLcm G_i α = ∏ p ∈ G_i, α p :=
      finsetNatLcm_eq_prod (fun p _ => hα1 p) (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne)
    have hcop_r_Gi : Nat.Coprime (r i) (∏ p ∈ G_i, α p) :=
      Nat.coprime_prod_right_iff.mpr fun p _ => hrα_cop i p
    have hV_eq : V_val r α i = r i * ∏ p ∈ G_i, α p := by
      unfold V_val; rw [hlcm_Gi]; exact hcop_r_Gi.lcm_eq_mul
    have hV_tot : ((V_val r α i).totient : ℝ) = ((r i).totient : ℝ) * ∏ p ∈ G_i, ((α p).totient : ℝ) := by
      rw [hV_eq, Nat.totient_mul hcop_r_Gi,
        totient_prod_of_pairwise_coprime (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne),
        Nat.cast_mul, Nat.cast_prod]
    have hV_phi1 : phi1 (V_val r α i) = phi1 (r i) * ∏ p ∈ G_i, phi1 (α p) := by
      rw [hV_eq, phi1_mul_coprime (by have := hr1 i; omega)
        (Finset.prod_pos fun p _ => hα1 p).ne' hcop_r_Gi,
        phi1_prod_of_pairwise_coprime (fun p _ => hα1 p) (fun p₁ _ p₂ _ hne => hα_pair p₁ p₂ hne)]
    exact ⟨hV_mem, hV_eq, hV_tot, hV_phi1⟩

/-- Möbius expansion of `CrossCoprime d e` over `α ∈ AlphaBox k M_R W`. -/
lemma crossCoprime_eq_sum_alpha {k M_R W : ℕ} {d e : Fin k → ℕ}
    (hd : d ∈ DSet k M_R W) :
    (if CrossCoprime d e then (1 : ℝ) else 0) =
      ∑ α ∈ AlphaBox k M_R W,
        ∏ p : P_pair k, (if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) := by
  classical
  obtain ⟨hd_box, _, _⟩ := mem_DSet.mp hd
  have hd_R1 : ∀ i : Fin k, d i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp hd_box i
  have h1d : ∀ p : P_pair k,
      (if Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) =
        ∑ a ∈ R1_set M_R W, (if a ∣ d p.1.1 ∧ a ∣ e p.1.2 then (μ a : ℝ) else 0) := by
    intro p
    let g := Nat.gcd (d p.1.1) (e p.1.2)
    obtain ⟨⟨hd1, _⟩, hdsq, _⟩ := mem_R1_set.mp (hd_R1 p.1.1)
    have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hd1
    have hgsq : Squarefree g := hdsq.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
    have hfilt : (R1_set M_R W).filter (fun a => a ∣ d p.1.1 ∧ a ∣ e p.1.2) = g.divisors := by
      ext a
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨_, ha1, ha2⟩
        exact ⟨Nat.dvd_gcd ha1 ha2, by omega⟩
      · rintro ⟨hag, _⟩
        have had : a ∣ d p.1.1 := dvd_trans hag (Nat.gcd_dvd_left _ _)
        have hae : a ∣ e p.1.2 := dvd_trans hag (Nat.gcd_dvd_right _ _)
        exact ⟨divisor_mem_R1_set (hd_R1 p.1.1) (Nat.mem_divisors.mpr ⟨had, by omega⟩), had, hae⟩
    rw [← sum_filter, hfilt, sum_divisors_moebius_of_squarefree hg1 hgsq]
  have hprod_bool : (if CrossCoprime d e then (1 : ℝ) else 0) =
      ∏ p : P_pair k, (if Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) := by
    rw [Finset.prod_boole]
    have hiff : CrossCoprime d e ↔ ∀ p ∈ (univ : Finset (P_pair k)), Nat.Coprime (d p.1.1) (e p.1.2) := by
      constructor
      · intro h p _; exact h p.1.1 p.1.2 p.2
      · intro h i j hij; exact h ⟨(i, j), hij⟩ (mem_univ _)
    by_cases h : CrossCoprime d e
    · rw [if_pos h, if_pos (hiff.mp h)]
    · rw [if_neg h, if_neg (mt hiff.mpr h)]
  rw [hprod_bool]
  simp_rw [h1d]
  dsimp [AlphaBox]
  rw [Finset.prod_univ_sum]

/-- Inner `d`-sum identity for `S₁`: evaluates `∑_{d ∈ DSet, ∀ i, U i ∣ d i} λ(d) / ∏_i d_i`. -/
lemma sum_lam_div_id_dvd {k M_T M_R W : ℕ} (hMT_le : M_T ≤ M_R)
    (u : ℕ → ℝ) {U : Fin k → ℕ} (hU1 : ∀ i, 1 ≤ U i) :
    (∑ d ∈ (DSet k M_R W).filter (fun d => ∀ i : Fin k, U i ∣ d i),
        maynardLam k M_T M_R W u d / (∏ i : Fin k, (d i : ℝ))) =
      (∏ i : Fin k, (μ (U i) : ℝ) * ((U i).totient : ℝ)) *
        ∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, U i ∣ s i),
          ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i)) := by
  classical
  have hrew_d : ∀ d ∈ (DSet k M_R W).filter (fun d => ∀ i : Fin k, U i ∣ d i),
      maynardLam k M_T M_R W u d / (∏ i : Fin k, (d i : ℝ)) =
        ∑ s ∈ YSet k M_T M_R W,
          if ∀ i : Fin k, d i ∣ s i then
            (∏ i : Fin k, (((μ (d i) : ℝ) * ((d i).totient : ℝ)) / (d i : ℝ))) *
              (∏ i : Fin k, u (s i) / phi1 (s i))
          else 0 := by
    intro d hd
    have hdD : d ∈ DSet k M_R W := (mem_filter.mp hd).1
    unfold maynardLam
    rw [if_pos hdD, mul_div_right_comm, ← prod_div_distrib, mul_sum, sum_filter]
  rw [sum_congr rfl hrew_d, sum_comm]
  have hs_eval : ∀ s ∈ YSet k M_T M_R W,
      (∑ d ∈ (DSet k M_R W).filter (fun d => ∀ i : Fin k, U i ∣ d i),
          if ∀ i : Fin k, d i ∣ s i then
            (∏ i : Fin k, (((μ (d i) : ℝ) * ((d i).totient : ℝ)) / (d i : ℝ))) *
              (∏ i : Fin k, u (s i) / phi1 (s i))
          else 0) =
        if ∀ i : Fin k, U i ∣ s i then
          (∏ i : Fin k, (μ (U i) : ℝ) * ((U i).totient : ℝ)) *
            (∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i)))
        else 0 := by
    intro s hs
    obtain ⟨hs_box, _, _⟩ := mem_YSet.mp hs
    have hs_R1 : ∀ i, s i ∈ R1_set M_T W := fun i => Fintype.mem_piFinset.mp hs_box i
    rw [← sum_filter]
    have hdom : ((DSet k M_R W).filter (fun d => ∀ i, U i ∣ d i)).filter (fun d => ∀ i, d i ∣ s i) =
        Fintype.piFinset (fun i : Fin k => (s i).divisors.filter (fun d => U i ∣ d)) := by
      ext d
      simp only [mem_filter, Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨hdD, hUd⟩, hds⟩
        have hpi := (mem_DSet_and_dvd_iff hMT_le hs).mp ⟨hdD, hds⟩
        exact fun i => ⟨Fintype.mem_piFinset.mp hpi i, hUd i⟩
      · intro h
        have hpi : d ∈ Fintype.piFinset (fun i => (s i).divisors) :=
          Fintype.mem_piFinset.mpr fun i => (h i).1
        obtain ⟨hdD, hds⟩ := (mem_DSet_and_dvd_iff hMT_le hs).mpr hpi
        exact ⟨⟨hdD, fun i => (h i).2⟩, hds⟩
    rw [hdom, ← sum_mul]
    have hprod_d : (∑ d ∈ Fintype.piFinset (fun i : Fin k => (s i).divisors.filter (fun d => U i ∣ d)),
        ∏ i : Fin k, (((μ (d i) : ℝ) * ((d i).totient : ℝ)) / (d i : ℝ))) =
        ∏ i : Fin k, (if U i ∣ s i then ((μ (U i) : ℝ) * ((U i).totient : ℝ)) / (s i : ℝ) else 0) := by
      rw [sum_piFinset_prod_const_fn _ (fun x => (((μ x : ℝ) * (x.totient : ℝ)) / (x : ℝ)))]
      refine prod_congr rfl fun i _ => ?_
      obtain ⟨⟨hsi1, _⟩, hsisq, _⟩ := mem_R1_set.mp (hs_R1 i)
      exact sum_moebius_totient_div_id_dvd hsi1 hsisq (hU1 i)
    rw [hprod_d]
    by_cases hUs : ∀ i : Fin k, U i ∣ s i
    · rw [if_pos hUs]
      have hp1 : (∏ i : Fin k, (if U i ∣ s i then ((μ (U i) : ℝ) * ((U i).totient : ℝ)) / (s i : ℝ) else 0)) =
          ∏ i : Fin k, (((μ (U i) : ℝ) * ((U i).totient : ℝ)) / (s i : ℝ)) :=
        prod_congr rfl fun i _ => if_pos (hUs i)
      rw [hp1, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => by ring
    · rw [if_neg hUs]
      push_neg at hUs
      obtain ⟨i₀, hi₀⟩ := hUs
      have hp0 : (∏ i : Fin k, (if U i ∣ s i then ((μ (U i) : ℝ) * ((U i).totient : ℝ)) / (s i : ℝ) else 0)) = 0 :=
        prod_eq_zero (mem_univ i₀) (if_neg hi₀)
      rw [hp0, zero_mul]
  rw [sum_congr rfl hs_eval, ← sum_filter, ← mul_sum]

/-- Inner `d`-sum identity for `S₂^{(m)}`: collapses `s i = U i` for all `i ≠ m`! -/
lemma sum_lam_div_totient_dvd_m {k M_T M_R W : ℕ} (hMT_le : M_T ≤ M_R)
    (u : ℕ → ℝ) (m : Fin k) {U : Fin k → ℕ} (hU1 : ∀ i, 1 ≤ U i) (hUm : U m = 1) :
    (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i : Fin k, U i ∣ d i),
        maynardLam k M_T M_R W u d / (∏ i : Fin k, ((d i).totient : ℝ))) =
      (∏ i ∈ univ.erase m, (μ (U i) : ℝ)) *
        ∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = U i),
          ∏ i : Fin k, u (s i) / phi1 (s i) := by
  classical
  have hrew_d : ∀ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i : Fin k, U i ∣ d i),
      maynardLam k M_T M_R W u d / (∏ i : Fin k, ((d i).totient : ℝ)) =
        ∑ s ∈ YSet k M_T M_R W,
          if ∀ i : Fin k, d i ∣ s i then
            (∏ i : Fin k, (μ (d i) : ℝ)) * (∏ i : Fin k, u (s i) / phi1 (s i))
          else 0 := by
    intro d hd
    have hdD : d ∈ DSet k M_R W := (mem_filter.mp hd).1
    obtain ⟨hd_box, _, _⟩ := mem_DSet.mp hdD
    have hprod_tot_ne : (∏ i : Fin k, ((d i).totient : ℝ)) ≠ 0 := by
      refine (Finset.prod_pos fun i _ => ?_).ne'
      obtain ⟨⟨hdi1, _⟩, _⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hd_box i)
      exact_mod_cast Nat.totient_pos.mpr hdi1
    unfold maynardLam
    rw [if_pos hdD, prod_mul_distrib, mul_right_comm, mul_div_assoc,
      div_self hprod_tot_ne, mul_one, mul_sum, sum_filter]
  rw [sum_congr rfl hrew_d, sum_comm]
  have hs_eval : ∀ s ∈ YSet k M_T M_R W,
      (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i : Fin k, U i ∣ d i),
          if ∀ i : Fin k, d i ∣ s i then
            (∏ i : Fin k, (μ (d i) : ℝ)) * (∏ i : Fin k, u (s i) / phi1 (s i))
          else 0) =
        if ∀ i : Fin k, i ≠ m → s i = U i then
          (∏ i ∈ univ.erase m, (μ (U i) : ℝ)) * (∏ i : Fin k, u (s i) / phi1 (s i))
        else 0 := by
    intro s hs
    obtain ⟨hs_box, _, _⟩ := mem_YSet.mp hs
    have hs_R1 : ∀ i, s i ∈ R1_set M_T W := fun i => Fintype.mem_piFinset.mp hs_box i
    rw [← sum_filter, ← sum_mul]
    let D_i (i : Fin k) : Finset ℕ :=
      if i = m then {1} else (s i).divisors.filter (fun d => U i ∣ d)
    have hdom : ((DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U i ∣ d i)).filter
          (fun d => ∀ i, d i ∣ s i) = Fintype.piFinset D_i := by
      ext d
      simp only [mem_filter, Fintype.mem_piFinset, D_i]
      constructor
      · rintro ⟨⟨hdD, hdm1, hUd⟩, hds⟩
        have hpi := (mem_DSet_and_dvd_iff hMT_le hs).mp ⟨hdD, hds⟩
        intro i
        split_ifs with him
        · subst him; simp [hdm1]
        · exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hpi i, hUd i⟩
      · intro h
        have hdm1 : d m = 1 := by simpa using h m
        have hpi : d ∈ Fintype.piFinset (fun i => (s i).divisors) := by
          refine Fintype.mem_piFinset.mpr fun i => ?_
          by_cases him : i = m
          · rw [him, hdm1]
            obtain ⟨⟨hsm1, _⟩, _⟩ := mem_R1_set.mp (hs_R1 m)
            exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
          · have hi := h i; rw [if_neg him] at hi; exact (mem_filter.mp hi).1
        obtain ⟨hdD, hds⟩ := (mem_DSet_and_dvd_iff hMT_le hs).mpr hpi
        refine ⟨⟨hdD, hdm1, fun i => ?_⟩, hds⟩
        by_cases him : i = m
        · rw [him, hdm1, hUm]
        · have hi := h i; rw [if_neg him] at hi; exact (mem_filter.mp hi).2
    rw [hdom, sum_piFinset_prod_const_fn D_i (fun x => (μ x : ℝ))]
    have hprod_eval : (∏ i : Fin k, ∑ x ∈ D_i i, (μ x : ℝ)) =
        ∏ i ∈ univ.erase m, (if U i = s i then (μ (U i) : ℝ) else 0) := by
      rw [← Finset.mul_prod_erase univ (fun i => ∑ x ∈ D_i i, (μ x : ℝ)) (mem_univ m)]
      have hm_val : ∑ x ∈ D_i m, (μ x : ℝ) = 1 := by simp [D_i]
      rw [hm_val, one_mul]
      refine prod_congr rfl fun i hi => ?_
      have him : i ≠ m := ne_of_mem_erase hi
      dsimp [D_i]
      rw [if_neg him]
      obtain ⟨⟨hsi1, _⟩, hsisq, _⟩ := mem_R1_set.mp (hs_R1 i)
      exact sum_moebius_dvd_of_squarefree hsi1 hsisq (hU1 i)
    rw [hprod_eval]
    by_cases hall : ∀ i : Fin k, i ≠ m → s i = U i
    · rw [if_pos hall]
      have hp1 : (∏ i ∈ univ.erase m, (if U i = s i then (μ (U i) : ℝ) else 0)) =
          ∏ i ∈ univ.erase m, (μ (U i) : ℝ) :=
        prod_congr rfl fun i hi => if_pos (hall i (ne_of_mem_erase hi)).symm
      rw [hp1]
    · rw [if_neg hall]
      push_neg at hall
      obtain ⟨i₀, hi₀m, hne⟩ := hall
      have hp0 : (∏ i ∈ univ.erase m, (if U i = s i then (μ (U i) : ℝ) else 0)) = 0 :=
        prod_eq_zero (mem_erase.mpr ⟨hi₀m, mem_univ i₀⟩) (if_neg (Ne.symm hne))
      rw [hp0, zero_mul]
  rw [sum_congr rfl hs_eval, ← sum_filter, ← mul_sum]

set_option maxHeartbeats 800000 in
/-- Main-term upper bound for `S₁`:
`Σ₁ ≤ exp(k * (k + 1) / (w - 3)) * (∑_{r ∈ R₁(M_T, W)} u(r)^2 / φ₁(r))^k`. -/
lemma sigma1_le {k M_T M_R W w : ℕ} (hW1 : 1 ≤ W) (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    (hMT_le : M_T ≤ M_R)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r)
    (hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M_T → u r₂ ≤ u r₁) :
    (∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
        if CrossCoprime d e then
          (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
            (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))
        else 0) ≤
      Real.exp (((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) *
        (∑ r ∈ R1_set M_T W, (u r) ^ 2 / phi1 r) ^ k := by
  classical
  have hphi1_ptR := (tail_sqfree_phi1_sq_sum_le (M := M_R) hw4 hp_dvd_W).1
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  let lam := maynardLam k M_T M_R W u
  have hde_rew : ∀ d ∈ DSet k M_R W, ∀ e ∈ DSet k M_R W,
      (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) =
        ∑ α ∈ AlphaBox k M_R W, ∑ r ∈ Box k M_R W,
          (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
            (if ∀ i : Fin k, U_val r α i ∣ d i then lam d / (∏ i : Fin k, (d i : ℝ)) else 0) *
            (if ∀ i : Fin k, V_val r α i ∣ e i then lam e / (∏ i : Fin k, (e i : ℝ)) else 0) := by
    intro d hd e he
    obtain ⟨hd_box, _, _⟩ := mem_DSet.mp hd
    obtain ⟨he_box, _, _⟩ := mem_DSet.mp he
    have hd_R1 : ∀ i, d i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp hd_box i
    have he_R1 : ∀ i, e i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp he_box i
    have hlcm_exp : 1 / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) =
        (1 / ((∏ i : Fin k, (d i : ℝ)) * ∏ i : Fin k, (e i : ℝ))) *
          ∑ r ∈ Box k M_R W, ∏ i : Fin k, (if r i ∣ d i ∧ r i ∣ e i then ((r i).totient : ℝ) else 0) := by
      simp only [one_div]
      rw [← Finset.prod_inv_distrib, ← prod_mul_distrib, ← Finset.prod_inv_distrib]
      have h1d : ∀ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)⁻¹ =
          ((d i : ℝ) * (e i : ℝ))⁻¹ *
            ∑ ri ∈ R1_set M_R W, (if ri ∣ d i ∧ ri ∣ e i then (ri.totient : ℝ) else 0) := by
        intro i
        obtain ⟨⟨hd1, _⟩, _⟩ := mem_R1_set.mp (hd_R1 i)
        obtain ⟨⟨he1, _⟩, _⟩ := mem_R1_set.mp (he_R1 i)
        have hinv := inv_lcm_eq_sum_totient hd1 he1
        simp only [one_div] at hinv
        rw [hinv, ← sum_filter]
        congr 1
        have hfilt : (R1_set M_R W).filter (fun ri => ri ∣ d i ∧ ri ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
          ext ri
          simp only [mem_filter, Nat.mem_divisors]
          have hg0 : Nat.gcd (d i) (e i) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hd1).ne'
          constructor
          · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hg0⟩
          · rintro ⟨hg, _⟩
            have h1 := dvd_trans hg (Nat.gcd_dvd_left _ _)
            have h2 := dvd_trans hg (Nat.gcd_dvd_right _ _)
            exact ⟨divisor_mem_R1_set (hd_R1 i) (Nat.mem_divisors.mpr ⟨h1, by omega⟩), h1, h2⟩
        rw [hfilt]
      simp_rw [h1d]
      rw [prod_mul_distrib]
      congr 1
      dsimp [Box]; rw [Finset.prod_univ_sum]
    have hsplit_cc : (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) =
        (if CrossCoprime d e then (1 : ℝ) else 0) *
          (1 / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))) * (lam d * lam e) := by
      split_ifs <;> ring
    rw [hsplit_cc, crossCoprime_eq_sum_alpha hd, hlcm_exp]
    have hrearr :
        (∑ α ∈ AlphaBox k M_R W, ∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) *
          ((1 / ((∏ i : Fin k, (d i : ℝ)) * ∏ i : Fin k, (e i : ℝ))) *
            ∑ r ∈ Box k M_R W, ∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then ((r i).totient : ℝ) else 0) *
          (lam d * lam e) =
        ((∑ α ∈ AlphaBox k M_R W, ∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) *
          (∑ r ∈ Box k M_R W, ∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then ((r i).totient : ℝ) else 0)) *
          ((1 / ((∏ i : Fin k, (d i : ℝ)) * ∏ i : Fin k, (e i : ℝ))) * (lam d * lam e)) := by
      ring
    rw [hrearr, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r _ => ?_
    have hcond_iff : ((∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2) ∧
        (∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i)) ↔
        ((∀ i : Fin k, U_val r α i ∣ d i) ∧ (∀ i : Fin k, V_val r α i ∣ e i)) := by
      simp_rw [U_val_dvd_iff, V_val_dvd_iff]
      constructor
      · rintro ⟨hα, hr⟩
        exact ⟨fun i => ⟨(hr i).1, fun p hp => hp ▸ (hα p).1⟩,
          fun i => ⟨(hr i).2, fun p hp => hp ▸ (hα p).2⟩⟩
      · rintro ⟨hU, hV⟩
        exact ⟨fun p => ⟨(hU p.1.1).2 p rfl, (hV p.1.2).2 p rfl⟩,
          fun i => ⟨(hU i).1, (hV i).1⟩⟩
    have hp_α : (∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) =
        if ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then ∏ p : P_pair k, (μ (α p) : ℝ) else 0 := by
      by_cases h : ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2
      · rw [if_pos h]; exact prod_congr rfl fun p _ => if_pos (h p)
      · rw [if_neg h]; simp only [not_forall] at h; obtain ⟨p₀, hp₀⟩ := h
        exact prod_eq_zero (mem_univ p₀) (if_neg hp₀)
    have hp_r : (∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then ((r i).totient : ℝ) else 0) =
        if ∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i then ∏ i : Fin k, ((r i).totient : ℝ) else 0 := by
      by_cases h : ∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i
      · rw [if_pos h]; exact prod_congr rfl fun i _ => if_pos (h i)
      · rw [if_neg h]; simp only [not_forall] at h; obtain ⟨i₀, hi₀⟩ := h
        exact prod_eq_zero (mem_univ i₀) (if_neg hi₀)
    rw [hp_α, hp_r]
    by_cases hUV : (∀ i : Fin k, U_val r α i ∣ d i) ∧ (∀ i : Fin k, V_val r α i ∣ e i)
    · obtain ⟨hαc, hrc⟩ := hcond_iff.mpr hUV
      rw [if_pos hαc, if_pos hrc, if_pos hUV.1, if_pos hUV.2]
      ring
    · have hn := mt hcond_iff.mp hUV
      by_cases hαc : ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2
      · have hrc : ¬ ∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i := fun h => hn ⟨hαc, h⟩
        rw [if_neg hrc]
        by_cases hU : ∀ i : Fin k, U_val r α i ∣ d i
        · have hV : ¬ ∀ i : Fin k, V_val r α i ∣ e i := fun h => hUV ⟨hU, h⟩
          rw [if_neg hV]; ring
        · rw [if_neg hU]; ring
      · rw [if_neg hαc]
        by_cases hU : ∀ i : Fin k, U_val r α i ∣ d i
        · have hV : ¬ ∀ i : Fin k, V_val r α i ∣ e i := fun h => hUV ⟨hU, h⟩
          rw [if_neg hV]; ring
        · rw [if_neg hU]; ring
  have hsum_swap :
      (∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
        if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) =
      ∑ α ∈ AlphaBox k M_R W, ∑ r ∈ Box k M_R W,
        (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
          (∑ d ∈ (DSet k M_R W).filter (fun d => ∀ i, U_val r α i ∣ d i), lam d / (∏ i, (d i : ℝ))) *
          (∑ e ∈ (DSet k M_R W).filter (fun e => ∀ i, V_val r α i ∣ e i), lam e / (∏ i, (e i : ℝ))) := by
    rw [sum_congr rfl (fun d hd => sum_congr rfl (fun e he => hde_rew d hd e he))]
    simp_rw [Finset.sum_comm (s := DSet k M_R W) (t := AlphaBox k M_R W)]
    refine sum_congr rfl fun α _ => ?_
    simp_rw [Finset.sum_comm (s := DSet k M_R W) (t := Box k M_R W)]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [sum_filter]
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => by ring
  rw [hsum_swap]
  let B_sum : ℝ := ∑ b ∈ R1_set M_T W, 1 / (phi1 b) ^ 2
  have hB_nn : 0 ≤ B_sum := sum_nonneg fun _ _ => by positivity
  have hB_le : B_sum ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) := sum_R1_inv_phi1_sq_le hW1 hw4 hp_dvd_W
  -- Helper bounding `∑_{s ∈ YSet, ∀ i, W_t i ∣ s i} ∏_i u(s_i) / (s_i φ₁(s_i))` when `W_t i ∈ R1_set M_T W`
  have hY_bound : ∀ (W_t r : Fin k → ℕ),
      (∀ i, W_t i ∈ R1_set M_T W) → (∀ i, r i ∣ W_t i) → (∀ i, r i ∈ R1_set M_T W) →
      (∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i, W_t i ∣ s i),
          ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) ≤
        (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * B_sum ^ k := by
    intro W_t r hWt_mem hrW hr_T
    let Y_W := (YSet k M_T M_R W).filter (fun s => ∀ i, W_t i ∣ s i)
    let f_b (s : Fin k → ℕ) : Fin k → ℕ := fun i => s i / W_t i
    have hmaps : ∀ s ∈ Y_W, f_b s ∈ Box k M_T W := by
      intro s hs
      obtain ⟨hsY, hdvd⟩ := mem_filter.mp hs
      have hs_box := (mem_YSet.mp hsY).1
      refine Fintype.mem_piFinset.mpr fun i => ?_
      have hsi_R1 := Fintype.mem_piFinset.mp hs_box i
      obtain ⟨⟨hsi1, _⟩, _⟩ := mem_R1_set.mp hsi_R1
      exact divisor_mem_R1_set hsi_R1
        (Nat.mem_divisors.mpr ⟨⟨W_t i, (Nat.div_mul_cancel (hdvd i)).symm⟩, by omega⟩)
    have hinj : Set.InjOn f_b (Y_W : Set (Fin k → ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      ext i
      have hd1 := (mem_filter.mp hs₁).2 i
      have hd2 := (mem_filter.mp hs₂).2 i
      have hfi : s₁ i / W_t i = s₂ i / W_t i := congrFun heq i
      calc s₁ i = W_t i * (s₁ i / W_t i) := (Nat.mul_div_cancel' hd1).symm
        _ = W_t i * (s₂ i / W_t i) := by rw [hfi]
        _ = s₂ i := Nat.mul_div_cancel' hd2
    have hpt : ∀ s ∈ Y_W,
        (∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) ≤
          (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) *
            ∏ i : Fin k, 1 / (phi1 (f_b s i)) ^ 2 := by
      intro s hs
      obtain ⟨hsY, hdvd⟩ := mem_filter.mp hs
      have hs_box := (mem_YSet.mp hsY).1
      rw [← prod_mul_distrib]
      refine prod_le_prod (fun i _ => ?_) fun i _ => ?_
      · obtain ⟨⟨hsi1, hsiM⟩, hsisq, hsicop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hs_box i)
        exact div_nonneg (hu_nn (s i) (mem_Icc.mpr ⟨hsi1, hsiM⟩))
          (mul_nonneg (Nat.cast_nonneg _) (hphi1_ptT (s i) hsi1 hsisq hsicop).1.le)
      · obtain ⟨⟨hsi1, hsiM⟩, hsisq, _⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hs_box i)
        obtain ⟨⟨hwi1, _⟩, hwisq, hwicop⟩ := mem_R1_set.mp (hWt_mem i)
        obtain ⟨⟨hri1, _⟩, _⟩ := mem_R1_set.mp (hr_T i)
        let bi := s i / W_t i
        have hsi_eq : W_t i * bi = s i := Nat.mul_div_cancel' (hdvd i)
        have hbi_mem : bi ∈ R1_set M_T W := Fintype.mem_piFinset.mp (hmaps s hs) i
        obtain ⟨⟨hbi1, _⟩, hbisq, hbicop⟩ := mem_R1_set.mp hbi_mem
        have hcop_wb : Nat.Coprime (W_t i) bi := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne1
          let p := (Nat.gcd (W_t i) bi).minFac
          have hp : p.Prime := Nat.minFac_prime hne1
          exact hp.not_isUnit (hsisq p (hsi_eq ▸ mul_dvd_mul
            (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _))
            (dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _))))
        have hphi_s : phi1 (s i) = phi1 (W_t i) * phi1 bi := by
          rw [← hsi_eq, phi1_mul_coprime (by omega) (by omega) hcop_wb]
        have hpw_pos : 0 < phi1 (W_t i) := (hphi1_ptT (W_t i) hwi1 hwisq hwicop).1
        obtain ⟨hpb_pos, hpb_le_tot⟩ := hphi1_ptT bi hbi1 hbisq hbicop
        have hpb_le_id : phi1 bi ≤ (bi : ℝ) :=
          hpb_le_tot.trans (by exact_mod_cast Nat.totient_le bi)
        have hus_le : u (s i) ≤ u (r i) :=
          hu_anti (r i) (s i) hri1 (Nat.le_of_dvd hsi1 (dvd_trans (hrW i) (hdvd i))) hsiM
        dsimp [f_b]
        change u (s i) / ((s i : ℝ) * phi1 (s i)) ≤
          (u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * (1 / (phi1 bi) ^ 2)
        have hs_cast : (s i : ℝ) = (W_t i : ℝ) * (bi : ℝ) := by rw [← hsi_eq, Nat.cast_mul]
        rw [hs_cast, hphi_s]
        have hden_ge : ((W_t i : ℝ) * phi1 (W_t i)) * (phi1 bi) ^ 2 ≤
            ((W_t i : ℝ) * (bi : ℝ)) * (phi1 (W_t i) * phi1 bi) := by
          have : (phi1 bi) ^ 2 ≤ (bi : ℝ) * phi1 bi := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hpb_le_id hpb_pos.le
          have hw_pos : 0 < (W_t i : ℝ) * phi1 (W_t i) := mul_pos (by exact_mod_cast hwi1) hpw_pos
          calc ((W_t i : ℝ) * phi1 (W_t i)) * (phi1 bi) ^ 2
              ≤ ((W_t i : ℝ) * phi1 (W_t i)) * ((bi : ℝ) * phi1 bi) :=
                mul_le_mul_of_nonneg_left this hw_pos.le
            _ = ((W_t i : ℝ) * (bi : ℝ)) * (phi1 (W_t i) * phi1 bi) := by ring
        calc u (s i) / (((W_t i : ℝ) * (bi : ℝ)) * (phi1 (W_t i) * phi1 bi))
            ≤ u (r i) / (((W_t i : ℝ) * (bi : ℝ)) * (phi1 (W_t i) * phi1 bi)) :=
              div_le_div_of_nonneg_right hus_le (by positivity)
          _ ≤ u (r i) / (((W_t i : ℝ) * phi1 (W_t i)) * (phi1 bi) ^ 2) :=
              div_le_div_of_nonneg_left (hu_nn (r i) (mem_filter.mp (hr_T i)).1) (by positivity) hden_ge
          _ = (u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * (1 / (phi1 bi) ^ 2) := by ring
    let g_b (b : Fin k → ℕ) : ℝ := ∏ i : Fin k, 1 / (phi1 (b i)) ^ 2
    calc ∑ s ∈ Y_W, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))
        ≤ ∑ s ∈ Y_W, (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * g_b (f_b s) :=
          sum_le_sum hpt
      _ = (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * ∑ b ∈ Y_W.image f_b, g_b b := by
          rw [← mul_sum, Finset.sum_image (f := g_b) hinj]
      _ ≤ (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * ∑ b ∈ Box k M_T W, g_b b := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
          · intro b hb; obtain ⟨s, hs, rfl⟩ := mem_image.mp hb; exact hmaps s hs
          · intro b _ _; dsimp [g_b]; exact prod_nonneg fun _ _ => by positivity
          · refine prod_nonneg fun i _ => ?_
            obtain ⟨⟨hwi1, _⟩, hwisq, hwicop⟩ := mem_R1_set.mp (hWt_mem i)
            exact div_nonneg (hu_nn (r i) (mem_filter.mp (hr_T i)).1)
              (mul_nonneg (Nat.cast_nonneg _) (hphi1_ptT (W_t i) hwi1 hwisq hwicop).1.le)
      _ = (∏ i : Fin k, u (r i) / ((W_t i : ℝ) * phi1 (W_t i))) * B_sum ^ k := by
          congr 1; dsimp [Box, g_b, B_sum]
          rw [sum_piFinset_const_prod (ι := Fin k) (R1_set M_T W) (fun b => 1 / (phi1 b) ^ 2),
            Fintype.card_fin]
  -- Pointwise bound on each `(α, r)` summand
  have hterm_ar : ∀ α ∈ AlphaBox k M_R W, ∀ r ∈ Box k M_R W,
      (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
          (∑ d ∈ (DSet k M_R W).filter (fun d => ∀ i, U_val r α i ∣ d i), lam d / (∏ i, (d i : ℝ))) *
          (∑ e ∈ (DSet k M_R W).filter (fun e => ∀ i, V_val r α i ∣ e i), lam e / (∏ i, (e i : ℝ))) ≤
        if r ∈ Box k M_T W then
          (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
            (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k)
        else 0 := by
    intro α hα r hr
    have hr1 : ∀ i, 1 ≤ r i := fun i => (mem_R1_set.mp (Fintype.mem_piFinset.mp hr i)).1.1
    have hα_R1 : ∀ p, α p ∈ R1_set M_R W := fun p => Fintype.mem_piFinset.mp hα p
    have hα1 : ∀ p, 1 ≤ α p := fun p => (mem_R1_set.mp (hα_R1 p)).1.1
    rw [sum_lam_div_id_dvd hMT_le u (one_le_U_val hr1 hα1),
      sum_lam_div_id_dvd hMT_le u (one_le_V_val hr1 hα1)]
    let Y_U := (YSet k M_T M_R W).filter (fun s => ∀ i, U_val r α i ∣ s i)
    let Y_V := (YSet k M_T M_R W).filter (fun t => ∀ i, V_val r α i ∣ t i)
    have hrhs_nn : 0 ≤ (if r ∈ Box k M_T W then
        (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
          (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k) else 0) := by
      split_ifs with hrT
      · refine mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun i _ => ?_))
          (pow_nonneg hB_nn _)
        obtain ⟨⟨hri1, _⟩, hrisq, hricop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hrT i)
        exact div_nonneg (sq_nonneg _) (hphi1_ptT (r i) hri1 hrisq hricop).1.le
      · exact le_rfl
    by_cases hne_UV : Y_U.Nonempty ∧ Y_V.Nonempty
    · obtain ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ := hne_UV
      obtain ⟨hr_boxT, _, _, _, hU_fac, hV_fac⟩ :=
        mutual_coprime_of_YSet_witness hr1 hα1 (mem_filter.mp hs₀).1 (mem_filter.mp ht₀).1
          (mem_filter.mp hs₀).2 (mem_filter.mp ht₀).2
      rw [if_pos hr_boxT]
      have hr_T : ∀ i, r i ∈ R1_set M_T W := fun i => Fintype.mem_piFinset.mp hr_boxT i
      have hbU := hY_bound (U_val r α) r (fun i => (hU_fac i).1)
        (fun i => Nat.dvd_lcm_left _ _) hr_T
      have hbV := hY_bound (V_val r α) r (fun i => (hV_fac i).1)
        (fun i => Nat.dvd_lcm_left _ _) hr_T
      have hYU_nn : 0 ≤ ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i)) := by
        refine sum_nonneg fun s hs => prod_nonneg fun i _ => ?_
        have hs_R1 := Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp hs).1).1 i
        exact div_nonneg (hu_nn _ (mem_filter.mp hs_R1).1)
          (mul_nonneg (Nat.cast_nonneg _)
            (hphi1_ptT _ (mem_R1_set.mp hs_R1).1.1 (mem_R1_set.mp hs_R1).2.1 (mem_R1_set.mp hs_R1).2.2).1.le)
      have hYV_nn : 0 ≤ ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i)) := by
        refine sum_nonneg fun t ht => prod_nonneg fun i _ => ?_
        have ht_R1 := Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp ht).1).1 i
        exact div_nonneg (hu_nn _ (mem_filter.mp ht_R1).1)
          (mul_nonneg (Nat.cast_nonneg _)
            (hphi1_ptT _ (mem_R1_set.mp ht_R1).1.1 (mem_R1_set.mp ht_R1).2.1 (mem_R1_set.mp ht_R1).2.2).1.le)
      have habs_mu_α : |∏ p : P_pair k, (μ (α p) : ℝ)| = 1 := by
        rw [Finset.abs_prod]
        refine prod_eq_one fun p _ => ?_
        obtain ⟨_, hsq, _⟩ := mem_R1_set.mp (hα_R1 p)
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, Int.cast_pow, Int.cast_neg,
          Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
      have habs_U : |∏ i : Fin k, (μ (U_val r α i) : ℝ) * ((U_val r α i).totient : ℝ)| =
          ∏ i : Fin k, ((U_val r α i).totient : ℝ) := by
        rw [Finset.abs_prod]
        refine prod_congr rfl fun i _ => ?_
        rw [abs_mul, ArithmeticFunction.moebius_apply_of_squarefree (mem_R1_set.mp (hU_fac i).1).2.1]
        push_cast; rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have habs_V : |∏ i : Fin k, (μ (V_val r α i) : ℝ) * ((V_val r α i).totient : ℝ)| =
          ∏ i : Fin k, ((V_val r α i).totient : ℝ) := by
        rw [Finset.abs_prod]
        refine prod_congr rfl fun i _ => ?_
        rw [abs_mul, ArithmeticFunction.moebius_apply_of_squarefree (mem_R1_set.mp (hV_fac i).1).2.1]
        push_cast; rw [abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hrtot_nn : 0 ≤ ∏ i : Fin k, ((r i).totient : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
      change (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
          ((∏ i : Fin k, (μ (U_val r α i) : ℝ) * ((U_val r α i).totient : ℝ)) *
            ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
          ((∏ i : Fin k, (μ (V_val r α i) : ℝ) * ((V_val r α i).totient : ℝ)) *
            ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i))) ≤ _
      calc (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
              ((∏ i : Fin k, (μ (U_val r α i) : ℝ) * ((U_val r α i).totient : ℝ)) *
                ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
              ((∏ i : Fin k, (μ (V_val r α i) : ℝ) * ((V_val r α i).totient : ℝ)) *
                ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i)))
          ≤ |(∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
              ((∏ i : Fin k, (μ (U_val r α i) : ℝ) * ((U_val r α i).totient : ℝ)) *
                ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
              ((∏ i : Fin k, (μ (V_val r α i) : ℝ) * ((V_val r α i).totient : ℝ)) *
                ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i)))| := le_abs_self _
        _ = (∏ i : Fin k, ((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ)) *
              (∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
              (∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i))) := by
            simp only [abs_mul, habs_mu_α, habs_U, habs_V, one_mul,
              abs_of_nonneg hrtot_nn, abs_of_nonneg hYU_nn, abs_of_nonneg hYV_nn]
            have hcomm : (∏ i : Fin k, ((r i).totient : ℝ)) *
                ((∏ i : Fin k, ((U_val r α i).totient : ℝ)) *
                  ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
                ((∏ i : Fin k, ((V_val r α i).totient : ℝ)) *
                  ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i))) =
              ((∏ i : Fin k, ((r i).totient : ℝ)) *
                (∏ i : Fin k, ((U_val r α i).totient : ℝ)) *
                (∏ i : Fin k, ((V_val r α i).totient : ℝ))) *
                (∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
                (∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i))) := by ring
            rw [hcomm, ← prod_mul_distrib, ← prod_mul_distrib]
        _ ≤ (∏ i : Fin k, ((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ)) *
              ((∏ i : Fin k, u (r i) / ((U_val r α i : ℝ) * phi1 (U_val r α i))) * B_sum ^ k) *
              ((∏ i : Fin k, u (r i) / ((V_val r α i : ℝ) * phi1 (V_val r α i))) * B_sum ^ k) := by
            have h1 := mul_le_mul hbU hbV hYV_nn
              (mul_nonneg (prod_nonneg fun i _ => div_nonneg (hu_nn _ (mem_filter.mp (hr_T i)).1)
                (mul_nonneg (Nat.cast_nonneg _)
                  (hphi1_ptT _ (mem_R1_set.mp (hU_fac i).1).1.1 (mem_R1_set.mp (hU_fac i).1).2.1
                    (mem_R1_set.mp (hU_fac i).1).2.2).1.le)) (pow_nonneg hB_nn k))
            have hprod_tot_nn :
                0 ≤ ∏ i : Fin k, ((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ) :=
              prod_nonneg fun _ _ => by positivity
            have h2 := mul_le_mul_of_nonneg_left h1 hprod_tot_nn
            linarith
        _ = (∏ i : Fin k,
              (((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ) *
                (u (r i)) ^ 2) /
              ((U_val r α i : ℝ) * phi1 (U_val r α i) * (V_val r α i : ℝ) * phi1 (V_val r α i))) *
              B_sum ^ (2 * k) := by
            have hpow_2k : B_sum ^ k * B_sum ^ k = B_sum ^ (2 * k) := by rw [← pow_add, two_mul]
            rw [show (∏ i : Fin k, ((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ)) *
                ((∏ i : Fin k, u (r i) / ((U_val r α i : ℝ) * phi1 (U_val r α i))) * B_sum ^ k) *
                ((∏ i : Fin k, u (r i) / ((V_val r α i : ℝ) * phi1 (V_val r α i))) * B_sum ^ k) =
              ((∏ i : Fin k, ((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ)) *
                (∏ i : Fin k, u (r i) / ((U_val r α i : ℝ) * phi1 (U_val r α i))) *
                (∏ i : Fin k, u (r i) / ((V_val r α i : ℝ) * phi1 (V_val r α i)))) *
                (B_sum ^ k * B_sum ^ k) by ring, hpow_2k, ← prod_mul_distrib, ← prod_mul_distrib]
            congr 1; refine prod_congr rfl fun i _ => by ring
        _ ≤ ((∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
              (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i))) * B_sum ^ (2 * k) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB_nn _)
            have hcoord : ∀ i : Fin k,
                (((r i).totient : ℝ) * ((U_val r α i).totient : ℝ) * ((V_val r α i).totient : ℝ) *
                  (u (r i)) ^ 2) /
                ((U_val r α i : ℝ) * phi1 (U_val r α i) * (V_val r α i : ℝ) * phi1 (V_val r α i)) ≤
                ((u (r i)) ^ 2 / phi1 (r i)) *
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), 1 / phi1 (α p)) *
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), 1 / phi1 (α p)) := by
              intro i
              obtain ⟨_, hU_eq, hU_tot, hU_phi⟩ := hU_fac i
              obtain ⟨_, hV_eq, hV_tot, hV_phi⟩ := hV_fac i
              obtain ⟨⟨hri1, _⟩, hrisq, hricop⟩ := mem_R1_set.mp (hr_T i)
              have hU_cast : (U_val r α i : ℝ) = (r i : ℝ) *
                  ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), (α p : ℝ) := by
                rw [hU_eq, Nat.cast_mul, Nat.cast_prod]
              have hV_cast : (V_val r α i : ℝ) = (r i : ℝ) *
                  ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), (α p : ℝ) := by
                rw [hV_eq, Nat.cast_mul, Nat.cast_prod]
              rw [hU_tot, hV_tot, hU_cast, hV_cast, hU_phi, hV_phi]
              have hcub := totient_cubed_le_sq_mul_phi1 hw4 hp_dvd_W (r i) hri1 hrisq hricop
              have hpr_pos : 0 < phi1 (r i) := (hphi1_ptT (r i) hri1 hrisq hricop).1
              have hri_pos : (0 : ℝ) < r i := by exact_mod_cast hri1
              have hr_part : (((r i).totient : ℝ) ^ 3 * (u (r i)) ^ 2) /
                  ((r i : ℝ) ^ 2 * (phi1 (r i)) ^ 2) ≤ (u (r i)) ^ 2 / phi1 (r i) := by
                calc (((r i).totient : ℝ) ^ 3 * (u (r i)) ^ 2) / ((r i : ℝ) ^ 2 * (phi1 (r i)) ^ 2)
                    ≤ (((r i : ℝ) ^ 2 * phi1 (r i)) * (u (r i)) ^ 2) / ((r i : ℝ) ^ 2 * (phi1 (r i)) ^ 2) :=
                      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcub (sq_nonneg _)) (by positivity)
                  _ = (u (r i)) ^ 2 / phi1 (r i) := by
                      rw [sq (phi1 (r i))]; field_simp [hri_pos.ne', hpr_pos.ne']
              have hF_part :
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), ((α p).totient : ℝ)) /
                    ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), (α p : ℝ)) *
                      (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), phi1 (α p))) ≤
                  ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), 1 / phi1 (α p) := by
                rw [← prod_mul_distrib, ← prod_div_distrib]
                refine prod_le_prod (fun p _ => div_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _)
                    (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1 (mem_R1_set.mp (hα_R1 p)).2.2).1.le))
                  fun p _ => ?_
                have hp_pos := (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1 (mem_R1_set.mp (hα_R1 p)).2.2).1
                have ha_pos : (0 : ℝ) < α p := by exact_mod_cast hα1 p
                calc ((α p).totient : ℝ) / ((α p : ℝ) * phi1 (α p))
                    ≤ (α p : ℝ) / ((α p : ℝ) * phi1 (α p)) :=
                      div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le (α p)) (by positivity)
                  _ = 1 / phi1 (α p) := by field_simp [ha_pos.ne', hp_pos.ne']
              have hG_part :
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), ((α p).totient : ℝ)) /
                    ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), (α p : ℝ)) *
                      (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), phi1 (α p))) ≤
                  ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), 1 / phi1 (α p) := by
                rw [← prod_mul_distrib, ← prod_div_distrib]
                refine prod_le_prod (fun p _ => div_nonneg (Nat.cast_nonneg _)
                  (mul_nonneg (Nat.cast_nonneg _)
                    (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1 (mem_R1_set.mp (hα_R1 p)).2.2).1.le))
                  fun p _ => ?_
                have hp_pos := (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1 (mem_R1_set.mp (hα_R1 p)).2.2).1
                have ha_pos : (0 : ℝ) < α p := by exact_mod_cast hα1 p
                calc ((α p).totient : ℝ) / ((α p : ℝ) * phi1 (α p))
                    ≤ (α p : ℝ) / ((α p : ℝ) * phi1 (α p)) :=
                      div_le_div_of_nonneg_right (by exact_mod_cast Nat.totient_le (α p)) (by positivity)
                  _ = 1 / phi1 (α p) := by field_simp [ha_pos.ne', hp_pos.ne']
              have hlhs_split :
                  (((r i).totient : ℝ) *
                    (((r i).totient : ℝ) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), ((α p).totient : ℝ)) *
                    (((r i).totient : ℝ) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), ((α p).totient : ℝ)) *
                    (u (r i)) ^ 2) /
                  (((r i : ℝ) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), (α p : ℝ)) *
                    (phi1 (r i) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), phi1 (α p)) *
                    ((r i : ℝ) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), (α p : ℝ)) *
                    (phi1 (r i) * ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), phi1 (α p))) =
                  ((((r i).totient : ℝ) ^ 3 * (u (r i)) ^ 2) / ((r i : ℝ) ^ 2 * (phi1 (r i)) ^ 2)) *
                    ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), ((α p).totient : ℝ)) /
                      ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), (α p : ℝ)) *
                        (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), phi1 (α p)))) *
                    ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), ((α p).totient : ℝ)) /
                      ((∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), (α p : ℝ)) *
                        (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), phi1 (α p)))) := by ring
              rw [hlhs_split]
              have hFG := mul_le_mul hF_part hG_part
                (div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                  (mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                    (prod_nonneg fun p _ => (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1
                      (mem_R1_set.mp (hα_R1 p)).2.2).1.le)))
                (prod_nonneg fun p _ => one_div_nonneg.mpr (hphi1_ptR _ (hα1 p)
                  (mem_R1_set.mp (hα_R1 p)).2.1 (mem_R1_set.mp (hα_R1 p)).2.2).1.le)
              have hall := mul_le_mul hr_part hFG
                (mul_nonneg (div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                  (mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                    (prod_nonneg fun p _ => (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1
                      (mem_R1_set.mp (hα_R1 p)).2.2).1.le)))
                  (div_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                    (mul_nonneg (prod_nonneg fun _ _ => Nat.cast_nonneg _)
                      (prod_nonneg fun p _ => (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1
                        (mem_R1_set.mp (hα_R1 p)).2.2).1.le))))
                (div_nonneg (sq_nonneg _) hpr_pos.le)
              linarith
            calc (∏ i : Fin k, _)
                ≤ ∏ i : Fin k, (((u (r i)) ^ 2 / phi1 (r i)) *
                    (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), 1 / phi1 (α p)) *
                    (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), 1 / phi1 (α p))) := by
                  refine prod_le_prod (fun i _ => ?_) fun i _ => hcoord i
                  obtain ⟨_, _, _, _⟩ := hU_fac i
                  exact div_nonneg (by positivity)
                    (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                      (hphi1_ptT _ (mem_R1_set.mp (hU_fac i).1).1.1 (mem_R1_set.mp (hU_fac i).1).2.1
                        (mem_R1_set.mp (hU_fac i).1).2.2).1.le) (Nat.cast_nonneg _))
                      (hphi1_ptT _ (mem_R1_set.mp (hV_fac i).1).1.1 (mem_R1_set.mp (hV_fac i).1).2.1
                        (mem_R1_set.mp (hV_fac i).1).2.2).1.le)
              _ = (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * ∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i) := by
                  rw [prod_mul_distrib, prod_mul_distrib, prod_P_pair_fst, prod_P_pair_snd]
                  have hsq_p : (∏ p : P_pair k, 1 / phi1 (α p)) * (∏ p : P_pair k, 1 / phi1 (α p)) =
                      ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2 := by
                    rw [← prod_mul_distrib]
                    refine prod_congr rfl fun p _ => by ring
                  rw [mul_assoc, hsq_p, mul_comm]
        _ = (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
              (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k) := by ring
    · -- Either `Y_U = ∅` or `Y_V = ∅`, so the LHS is `0 ≤ RHS`!
      have hzero : (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i : Fin k, ((r i).totient : ℝ)) *
          ((∏ i : Fin k, (μ (U_val r α i) : ℝ) * ((U_val r α i).totient : ℝ)) *
            ∑ s ∈ Y_U, ∏ i : Fin k, u (s i) / ((s i : ℝ) * phi1 (s i))) *
          ((∏ i : Fin k, (μ (V_val r α i) : ℝ) * ((V_val r α i).totient : ℝ)) *
            ∑ t ∈ Y_V, ∏ i : Fin k, u (t i) / ((t i : ℝ) * phi1 (t i))) = 0 := by
        by_cases hU : Y_U.Nonempty
        · have hV : ¬ Y_V.Nonempty := fun hV => hne_UV ⟨hU, hV⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hV, sum_empty, mul_zero, mul_zero]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hU, sum_empty, mul_zero, mul_zero, zero_mul]
      rw [hzero]
      exact hrhs_nn
  -- Sum `hterm_ar` over `α ∈ AlphaBox k M_R W` and `r ∈ Box k M_R W`
  have hBox_sub : Box k M_T W ⊆ Box k M_R W := by
    intro r hr
    refine Fintype.mem_piFinset.mpr fun i => ?_
    obtain ⟨⟨h1, hM⟩, hsq, hcop⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hr i)
    exact mem_R1_set.mpr ⟨⟨h1, hM.trans hMT_le⟩, hsq, hcop⟩
  let A_sum : ℝ := ∑ a ∈ R1_set M_R W, 1 / (phi1 a) ^ 2
  have hA_nn : 0 ≤ A_sum := sum_nonneg fun _ _ => by positivity
  have hA_le : A_sum ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) := sum_R1_inv_phi1_sq_le hW1 hw4 hp_dvd_W
  let J2_t : ℝ := ∑ r₀ ∈ R1_set M_T W, (u r₀) ^ 2 / phi1 r₀
  have hJ2t_nn : 0 ≤ J2_t := sum_nonneg fun r₀ hr₀ =>
    div_nonneg (sq_nonneg _)
      (hphi1_ptT r₀ (mem_R1_set.mp hr₀).1.1 (mem_R1_set.mp hr₀).2.1 (mem_R1_set.mp hr₀).2.2).1.le
  calc ∑ α ∈ AlphaBox k M_R W, ∑ r ∈ Box k M_R W, _
      ≤ ∑ α ∈ AlphaBox k M_R W, ∑ r ∈ Box k M_R W,
          (if r ∈ Box k M_T W then
            (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
              (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k)
          else 0) :=
        sum_le_sum fun α hα => sum_le_sum fun r hr => hterm_ar α hα r hr
    _ = (∑ α ∈ AlphaBox k M_R W, ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
          (∑ r ∈ Box k M_T W, ∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k) := by
        have hr_filt : ∀ α : P_pair k → ℕ,
            (∑ r ∈ Box k M_R W, if r ∈ Box k M_T W then
              (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
                (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k)
            else 0) =
            (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
              (∑ r ∈ Box k M_T W, ∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k) := by
          intro α
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBox_sub]
          have : ∀ r ∈ Box k M_T W,
              (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
                (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) * B_sum ^ (2 * k) =
              ((∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * B_sum ^ (2 * k)) *
                (∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) := fun _ _ => by ring
          rw [sum_congr rfl this, ← mul_sum]
          ring
        simp_rw [hr_filt]
        rw [← sum_mul, ← sum_mul]
    _ = A_sum ^ (k * (k - 1)) * J2_t ^ k * B_sum ^ (2 * k) := by
        have h1 : (∑ α ∈ AlphaBox k M_R W, ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) = A_sum ^ (k * (k - 1)) := by
          dsimp [AlphaBox, A_sum]
          rw [sum_piFinset_const_prod (ι := P_pair k) (R1_set M_R W) (fun a => 1 / (phi1 a) ^ 2),
            card_P_pair]
        have h2 : (∑ r ∈ Box k M_T W, ∏ i : Fin k, (u (r i)) ^ 2 / phi1 (r i)) = J2_t ^ k := by
          dsimp [Box, J2_t]
          rw [sum_piFinset_const_prod (ι := Fin k) (R1_set M_T W) (fun r₀ => (u r₀) ^ 2 / phi1 r₀),
            Fintype.card_fin]
        rw [h1, h2]
    _ ≤ (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (k * (k - 1)) * J2_t ^ k *
          (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (2 * k) := by
        have hpA := pow_le_pow_left₀ hA_nn hA_le (k * (k - 1))
        have hpB := pow_le_pow_left₀ hB_nn hB_le (2 * k)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hpA (pow_nonneg hJ2t_nn k)) hpB
          (pow_nonneg hB_nn _) (by positivity)
    _ = Real.exp (((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) * J2_t ^ k := by
        have hexp_mul : (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (k * (k - 1)) *
            (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (2 * k) =
            Real.exp (((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) := by
          rw [← pow_add, ← Real.exp_nat_mul]
          have hkk : k * (k - 1) + 2 * k = k * (k + 1) := by
            rcases k with _ | k'
            · simp
            · simp only [Nat.add_sub_cancel]; ring
          rw [hkk]; congr 1; ring
        calc _ = ((Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (k * (k - 1)) *
              (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (2 * k)) * J2_t ^ k := by ring
          _ = Real.exp (((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) * J2_t ^ k := by rw [hexp_mul]

/-- Restricted box `Box_m(k, M, W, m)` of tuples `r` with `r m = 1` and `r i ∈ R₁(M, W)` for `i ≠ m`. -/
def Box_m (k M W : ℕ) (m : Fin k) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun i : Fin k => if i = m then ({1} : Finset ℕ) else R1_set M W)

set_option maxHeartbeats 800000 in
/-- Main-term lower bound for `S₂^{(m)}`: separates the exact `α = 1` sum of squares from the
`α ≠ 1` tail bounded by `(exp(k * (k - 1) / (w - 3)) - 1) * J̃₁^2 * J̃₂^{k - 1}`. -/
lemma sigma2_ge {k M_T M_R W w : ℕ} (hW1 : 1 ≤ W) (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    (hMT1 : 1 ≤ M_T) (hMT_le : M_T ≤ M_R)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r)
    (hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M_T → u r₂ ≤ u r₁)
    (m : Fin k) :
    let DSet_m := (DSet k M_R W).filter (fun d => d m = 1)
    (∑ r ∈ (Box_m k M_T W m).filter PairwiseCoprimeTuple,
        (∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) *
          (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
              (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
            u sm / phi1 sm) ^ 2) -
      (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) *
        (∑ r₀ ∈ R1_set M_T W, u r₀ / phi1 r₀) ^ 2 *
        (∑ r₀ ∈ R1_set M_T W, (u r₀) ^ 2 / phi1 r₀) ^ (k - 1) ≤
      ∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        if CrossCoprime d e then
          (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
            (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0 := by
  classical
  intro DSet_m
  have hMR1 : 1 ≤ M_R := hMT1.trans hMT_le
  have hphi1_ptR := (tail_sqfree_phi1_sq_sum_le (M := M_R) hw4 hp_dvd_W).1
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  let lam := maynardLam k M_T M_R W u
  let AlphaBox_m : Finset (P_pair k → ℕ) :=
    Fintype.piFinset (fun p : P_pair k => if p.1.1 = m ∨ p.1.2 = m then ({1} : Finset ℕ) else R1_set M_R W)
  -- Expand `(d, e) ∈ DSet_m × DSet_m` over `α ∈ AlphaBox_m` and `r ∈ Box_m k M_R W m`
  have hde_rew : ∀ d ∈ DSet_m, ∀ e ∈ DSet_m,
      (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
        ∑ α ∈ AlphaBox_m, ∑ r ∈ Box_m k M_R W m,
          (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
            (if ∀ i : Fin k, U_val r α i ∣ d i then lam d / (∏ i : Fin k, ((d i).totient : ℝ)) else 0) *
            (if ∀ i : Fin k, V_val r α i ∣ e i then lam e / (∏ i : Fin k, ((e i).totient : ℝ)) else 0) := by
    intro d hd e he
    obtain ⟨hdD, hdm1⟩ := mem_filter.mp hd
    obtain ⟨heD, hem1⟩ := mem_filter.mp he
    obtain ⟨hd_box, _, _⟩ := mem_DSet.mp hdD
    obtain ⟨he_box, _, _⟩ := mem_DSet.mp heD
    have hd_R1 : ∀ i, d i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp hd_box i
    have he_R1 : ∀ i, e i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp he_box i
    have hcc_m : (if CrossCoprime d e then (1 : ℝ) else 0) =
        ∑ α ∈ AlphaBox_m, ∏ p : P_pair k, (if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) := by
      have h1d : ∀ p : P_pair k,
          (if Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) =
            ∑ a ∈ (if p.1.1 = m ∨ p.1.2 = m then ({1} : Finset ℕ) else R1_set M_R W),
              (if a ∣ d p.1.1 ∧ a ∣ e p.1.2 then (μ a : ℝ) else 0) := by
        intro p
        by_cases hpm : p.1.1 = m ∨ p.1.2 = m
        · rw [if_pos hpm]
          rcases hpm with h1 | h2
          · rw [h1, hdm1]; simp
          · rw [h2, hem1]; simp
        · rw [if_neg hpm]
          let g := Nat.gcd (d p.1.1) (e p.1.2)
          obtain ⟨⟨hd1, _⟩, hdsq, _⟩ := mem_R1_set.mp (hd_R1 p.1.1)
          have hg1 : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hd1
          have hgsq : Squarefree g := hdsq.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
          have hfilt : (R1_set M_R W).filter (fun a => a ∣ d p.1.1 ∧ a ∣ e p.1.2) = g.divisors := by
            ext a; simp only [mem_filter, Nat.mem_divisors]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, by omega⟩
            · rintro ⟨hag, _⟩
              have h1 := dvd_trans hag (Nat.gcd_dvd_left _ _)
              have h2 := dvd_trans hag (Nat.gcd_dvd_right _ _)
              exact ⟨divisor_mem_R1_set (hd_R1 p.1.1) (Nat.mem_divisors.mpr ⟨h1, by omega⟩), h1, h2⟩
          rw [← sum_filter, hfilt, sum_divisors_moebius_of_squarefree hg1 hgsq]
      have hprod_bool : (if CrossCoprime d e then (1 : ℝ) else 0) =
          ∏ p : P_pair k, (if Nat.Coprime (d p.1.1) (e p.1.2) then (1 : ℝ) else 0) := by
        rw [Finset.prod_boole]
        have hiff : CrossCoprime d e ↔ ∀ p ∈ (univ : Finset (P_pair k)), Nat.Coprime (d p.1.1) (e p.1.2) :=
          ⟨fun h p _ => h p.1.1 p.1.2 p.2, fun h i j hij => h ⟨(i, j), hij⟩ (mem_univ _)⟩
        by_cases h : CrossCoprime d e
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      rw [hprod_bool]; simp_rw [h1d]; dsimp [AlphaBox_m]; rw [Finset.prod_univ_sum]
    have hlcm_exp : 1 / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) =
        (1 / ((∏ i : Fin k, ((d i).totient : ℝ)) * ∏ i : Fin k, ((e i).totient : ℝ))) *
          ∑ r ∈ Box_m k M_R W m, ∏ i : Fin k, (if r i ∣ d i ∧ r i ∣ e i then phi1 (r i) else 0) := by
      simp only [one_div]
      rw [← Finset.prod_inv_distrib, ← prod_mul_distrib, ← Finset.prod_inv_distrib]
      have h1d : ∀ i : Fin k, (((Nat.lcm (d i) (e i)).totient : ℝ))⁻¹ =
          (((d i).totient : ℝ) * ((e i).totient : ℝ))⁻¹ *
            ∑ ri ∈ (if i = m then ({1} : Finset ℕ) else R1_set M_R W),
              (if ri ∣ d i ∧ ri ∣ e i then phi1 ri else 0) := by
        intro i
        split_ifs with him
        · subst him; rw [hdm1, hem1]; simp [phi1_one]
        · obtain ⟨⟨hd1, _⟩, hdsq, _⟩ := mem_R1_set.mp (hd_R1 i)
          obtain ⟨⟨he1, _⟩, hesq, _⟩ := mem_R1_set.mp (he_R1 i)
          have hinv := inv_totient_lcm_eq_sum_phi1 hd1 he1 hdsq hesq
          simp only [one_div] at hinv
          rw [hinv, ← sum_filter]
          congr 1
          have hfilt : (R1_set M_R W).filter (fun ri => ri ∣ d i ∧ ri ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
            ext ri; simp only [mem_filter, Nat.mem_divisors]
            have hg0 : Nat.gcd (d i) (e i) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hd1).ne'
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨Nat.dvd_gcd h1 h2, hg0⟩
            · rintro ⟨hg, _⟩
              have h1 := dvd_trans hg (Nat.gcd_dvd_left _ _)
              have h2 := dvd_trans hg (Nat.gcd_dvd_right _ _)
              exact ⟨divisor_mem_R1_set (hd_R1 i) (Nat.mem_divisors.mpr ⟨h1, by omega⟩), h1, h2⟩
          rw [hfilt]
      simp_rw [h1d]
      rw [prod_mul_distrib]
      congr 1; dsimp [Box_m]; rw [Finset.prod_univ_sum]
    have hsplit_cc : (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
        (if CrossCoprime d e then (1 : ℝ) else 0) *
          (1 / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))) * (lam d * lam e) := by
      split_ifs <;> ring
    rw [hsplit_cc, hcc_m, hlcm_exp]
    have hrearr :
        (∑ α ∈ AlphaBox_m, ∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) *
          ((1 / ((∏ i : Fin k, ((d i).totient : ℝ)) * ∏ i : Fin k, ((e i).totient : ℝ))) *
            ∑ r ∈ Box_m k M_R W m, ∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then phi1 (r i) else 0) *
          (lam d * lam e) =
        ((∑ α ∈ AlphaBox_m, ∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) *
          (∑ r ∈ Box_m k M_R W m, ∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then phi1 (r i) else 0)) *
          ((1 / ((∏ i : Fin k, ((d i).totient : ℝ)) * ∏ i : Fin k, ((e i).totient : ℝ))) * (lam d * lam e)) := by
      ring
    rw [hrearr, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    have hrm1 : r m = 1 := by simpa [Box_m] using Fintype.mem_piFinset.mp hr m
    have hphi_erase : (∏ i : Fin k, phi1 (r i)) = ∏ i ∈ univ.erase m, phi1 (r i) := by
      rw [← Finset.mul_prod_erase univ (fun i => phi1 (r i)) (mem_univ m), hrm1, phi1_one, one_mul]
    have hcond_iff : ((∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2) ∧
        (∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i)) ↔
        ((∀ i : Fin k, U_val r α i ∣ d i) ∧ (∀ i : Fin k, V_val r α i ∣ e i)) := by
      simp_rw [U_val_dvd_iff, V_val_dvd_iff]
      exact ⟨fun ⟨hα, hr'⟩ => ⟨fun i => ⟨(hr' i).1, fun p hp => hp ▸ (hα p).1⟩,
        fun i => ⟨(hr' i).2, fun p hp => hp ▸ (hα p).2⟩⟩,
        fun ⟨hU, hV⟩ => ⟨fun p => ⟨(hU p.1.1).2 p rfl, (hV p.1.2).2 p rfl⟩,
          fun i => ⟨(hU i).1, (hV i).1⟩⟩⟩
    have hp_α : (∏ p : P_pair k, if α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then (μ (α p) : ℝ) else 0) =
        if ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2 then ∏ p : P_pair k, (μ (α p) : ℝ) else 0 := by
      by_cases h : ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2
      · rw [if_pos h]; exact prod_congr rfl fun p _ => if_pos (h p)
      · rw [if_neg h]; simp only [not_forall] at h; obtain ⟨p₀, hp₀⟩ := h
        exact prod_eq_zero (mem_univ p₀) (if_neg hp₀)
    have hp_r : (∏ i : Fin k, if r i ∣ d i ∧ r i ∣ e i then phi1 (r i) else 0) =
        if ∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i then ∏ i ∈ univ.erase m, phi1 (r i) else 0 := by
      by_cases h : ∀ i : Fin k, r i ∣ d i ∧ r i ∣ e i
      · rw [if_pos h, ← hphi_erase]; exact prod_congr rfl fun i _ => if_pos (h i)
      · rw [if_neg h]; simp only [not_forall] at h; obtain ⟨i₀, hi₀⟩ := h
        exact prod_eq_zero (mem_univ i₀) (if_neg hi₀)
    rw [hp_α, hp_r]
    by_cases hUV : (∀ i : Fin k, U_val r α i ∣ d i) ∧ (∀ i : Fin k, V_val r α i ∣ e i)
    · obtain ⟨hαc, hrc⟩ := hcond_iff.mpr hUV
      rw [if_pos hαc, if_pos hrc, if_pos hUV.1, if_pos hUV.2]; ring
    · have hn := mt hcond_iff.mp hUV
      by_cases hαc : ∀ p : P_pair k, α p ∣ d p.1.1 ∧ α p ∣ e p.1.2
      · rw [if_neg (fun h => hn ⟨hαc, h⟩)]
        by_cases hU : ∀ i : Fin k, U_val r α i ∣ d i
        · rw [if_neg (fun h => hUV ⟨hU, h⟩)]; ring
        · rw [if_neg hU]; ring
      · rw [if_neg hαc]
        by_cases hU : ∀ i : Fin k, U_val r α i ∣ d i
        · rw [if_neg (fun h => hUV ⟨hU, h⟩)]; ring
        · rw [if_neg hU]; ring
  have hsum_swap :
      (∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
      ∑ α ∈ AlphaBox_m, ∑ r ∈ Box_m k M_R W m,
        (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
          (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U_val r α i ∣ d i),
            lam d / (∏ i, ((d i).totient : ℝ))) *
          (∑ e ∈ (DSet k M_R W).filter (fun e => e m = 1 ∧ ∀ i, V_val r α i ∣ e i),
            lam e / (∏ i, ((e i).totient : ℝ))) := by
    rw [sum_congr rfl (fun d hd => sum_congr rfl (fun e he => hde_rew d hd e he))]
    simp_rw [Finset.sum_comm (s := DSet_m) (t := AlphaBox_m)]
    refine sum_congr rfl fun α _ => ?_
    simp_rw [Finset.sum_comm (s := DSet_m) (t := Box_m k M_R W m)]
    refine sum_congr rfl fun r _ => ?_
    have hfilt_U : DSet_m.filter (fun d => ∀ i, U_val r α i ∣ d i) =
        (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U_val r α i ∣ d i) := by
      ext d; simp [DSet_m, and_assoc]
    have hfilt_V : DSet_m.filter (fun e => ∀ i, V_val r α i ∣ e i) =
        (DSet k M_R W).filter (fun e => e m = 1 ∧ ∀ i, V_val r α i ∣ e i) := by
      ext e; simp [DSet_m, and_assoc]
    rw [← hfilt_U, ← hfilt_V]
    simp_rw [sum_filter]
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => by ring
  rw [hsum_swap]
  -- Split `AlphaBox_m` into `α₀ = (fun _ => 1)` and `AlphaBox_m.erase α₀`
  let α₀ : P_pair k → ℕ := fun _ => 1
  have h1_mem_R1R : 1 ∈ R1_set M_R W :=
    mem_R1_set.mpr ⟨⟨le_rfl, hMR1⟩, squarefree_one, Nat.coprime_one_left_eq_true W ▸ trivial⟩
  have hα₀_mem : α₀ ∈ AlphaBox_m := by
    refine Fintype.mem_piFinset.mpr fun p => ?_
    dsimp [α₀]; split_ifs <;> simp [h1_mem_R1R]
  let Term_α (α : P_pair k → ℕ) : ℝ :=
    ∑ r ∈ Box_m k M_R W m,
      (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
        (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U_val r α i ∣ d i),
          lam d / (∏ i, ((d i).totient : ℝ))) *
        (∑ e ∈ (DSet k M_R W).filter (fun e => e m = 1 ∧ ∀ i, V_val r α i ∣ e i),
          lam e / (∏ i, ((e i).totient : ℝ)))
  have hsplit_α : ∑ α ∈ AlphaBox_m, Term_α α = Term_α α₀ + ∑ α ∈ AlphaBox_m.erase α₀, Term_α α :=
    (Finset.add_sum_erase AlphaBox_m Term_α hα₀_mem).symm
  change _ ≤ ∑ α ∈ AlphaBox_m, Term_α α
  rw [hsplit_α]
  -- Properties of `(α, r) ∈ AlphaBox_m × Box_m k M_R W m`
  have hUm1 : ∀ α ∈ AlphaBox_m, ∀ r ∈ Box_m k M_R W m, U_val r α m = 1 ∧ V_val r α m = 1 := by
    intro α hα r hr
    have hrm1 : r m = 1 := by simpa [Box_m] using Fintype.mem_piFinset.mp hr m
    have hα_m1 : ∀ p ∈ univ.filter (fun p : P_pair k => p.1.1 = m), α p = 1 := by
      intro p hp
      have hp1 : p.1.1 = m := (mem_filter.mp hp).2
      simpa [hp1] using Fintype.mem_piFinset.mp hα p
    have hα_m2 : ∀ p ∈ univ.filter (fun p : P_pair k => p.1.2 = m), α p = 1 := by
      intro p hp
      have hp2 : p.1.2 = m := (mem_filter.mp hp).2
      simpa [hp2] using Fintype.mem_piFinset.mp hα p
    have hl1 : finsetNatLcm (univ.filter (fun p : P_pair k => p.1.1 = m)) α = 1 := by
      rw [finsetNatLcm_eq_prod (fun p hp => by rw [hα_m1 p hp]) (fun p₁ hp₁ _ _ _ => by rw [hα_m1 p₁ hp₁]; simp)]
      exact prod_eq_one hα_m1
    have hl2 : finsetNatLcm (univ.filter (fun p : P_pair k => p.1.2 = m)) α = 1 := by
      rw [finsetNatLcm_eq_prod (fun p hp => by rw [hα_m2 p hp]) (fun p₁ hp₁ _ _ _ => by rw [hα_m2 p₁ hp₁]; simp)]
      exact prod_eq_one hα_m2
    exact ⟨by unfold U_val; rw [hrm1, hl1]; simp, by unfold V_val; rw [hrm1, hl2]; simp⟩
  have hr_ge1 : ∀ r ∈ Box_m k M_R W m, ∀ i, 1 ≤ r i := by
    intro r hr i
    have hri := Fintype.mem_piFinset.mp hr i
    by_cases him : i = m
    · have : r i = 1 := by simpa [him] using hri
      omega
    · exact (mem_R1_set.mp (by simpa [him] using hri)).1.1
  have hα_ge1 : ∀ α ∈ AlphaBox_m, ∀ p, 1 ≤ α p := by
    intro α hα p
    have hαp := Fintype.mem_piFinset.mp hα p
    by_cases hpm : p.1.1 = m ∨ p.1.2 = m
    · have : α p = 1 := by simpa [hpm] using hαp
      omega
    · exact (mem_R1_set.mp (by simpa [hpm] using hαp)).1.1
  -- 1. Lower bound on `Term_α α₀` (sum of non-negative squares!)
  have hBoxm_sub : (Box_m k M_T W m).filter PairwiseCoprimeTuple ⊆ Box_m k M_R W m := by
    intro r hr
    have hrB := (mem_filter.mp hr).1
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hri := Fintype.mem_piFinset.mp hrB i
    split_ifs with him
    · simpa [him] using hri
    · obtain ⟨⟨h1, hM⟩, hsq, hcop⟩ := mem_R1_set.mp (by simpa [him] using hri)
      exact mem_R1_set.mpr ⟨⟨h1, hM.trans hMT_le⟩, hsq, hcop⟩
  have hU_α₀ : ∀ r : Fin k → ℕ, ∀ i : Fin k, U_val r α₀ i = r i ∧ V_val r α₀ i = r i := by
    intro r i
    have hl1 : finsetNatLcm (univ.filter (fun p : P_pair k => p.1.1 = i)) α₀ = 1 := by
      rw [finsetNatLcm_eq_prod (fun _ _ => le_rfl) (fun _ _ _ _ _ => by simp [α₀])]; simp [α₀]
    have hl2 : finsetNatLcm (univ.filter (fun p : P_pair k => p.1.2 = i)) α₀ = 1 := by
      rw [finsetNatLcm_eq_prod (fun _ _ => le_rfl) (fun _ _ _ _ _ => by simp [α₀])]; simp [α₀]
    exact ⟨by unfold U_val; rw [hl1, Nat.lcm_one_right], by unfold V_val; rw [hl2, Nat.lcm_one_right]⟩
  have hTerm_α₀_ge :
      (∑ r ∈ (Box_m k M_T W m).filter PairwiseCoprimeTuple,
        (∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) *
          (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
              (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
            u sm / phi1 sm) ^ 2) ≤ Term_α α₀ := by
    dsimp [Term_α]
    have hnn_r : ∀ r ∈ Box_m k M_R W m,
        0 ≤ (∏ p : P_pair k, (μ (α₀ p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
          (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U_val r α₀ i ∣ d i),
            lam d / (∏ i, ((d i).totient : ℝ))) *
          (∑ e ∈ (DSet k M_R W).filter (fun e => e m = 1 ∧ ∀ i, V_val r α₀ i ∣ e i),
            lam e / (∏ i, ((e i).totient : ℝ))) := by
      intro r hr
      have hUVeq : (fun i => U_val r α₀ i) = (fun i => V_val r α₀ i) := by
        ext i; rw [(hU_α₀ r i).1, (hU_α₀ r i).2]
      simp_rw [← hUVeq]
      have hmu1 : (∏ p : P_pair k, (μ (α₀ p) : ℝ)) = 1 := by simp [α₀]
      have hphi_nn : 0 ≤ ∏ i ∈ univ.erase m, phi1 (r i) := by
        refine prod_nonneg fun i hi => ?_
        have him : i ≠ m := ne_of_mem_erase hi
        have hri : r i ∈ R1_set M_R W := by simpa [Box_m, him] using Fintype.mem_piFinset.mp hr i
        obtain ⟨⟨h1, _⟩, hsq, hcop⟩ := mem_R1_set.mp hri
        exact (hphi1_ptR (r i) h1 hsq hcop).1.le
      rw [hmu1, one_mul, mul_assoc]
      exact mul_nonneg hphi_nn (mul_self_nonneg _)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hBoxm_sub (fun r hr _ => hnn_r r hr))
    refine sum_congr rfl fun r hr => ?_
    have hrR := hBoxm_sub hr
    obtain ⟨hrBT, hr_pair⟩ := mem_filter.mp hr
    have hrm1 : r m = 1 := by simpa [Box_m] using Fintype.mem_piFinset.mp hrBT m
    rw [sum_lam_div_totient_dvd_m hMT_le u m (one_le_U_val (hr_ge1 r hrR) (hα_ge1 α₀ hα₀_mem))
      (hUm1 α₀ hα₀_mem r hrR).1,
      sum_lam_div_totient_dvd_m hMT_le u m (one_le_V_val (hr_ge1 r hrR) (hα_ge1 α₀ hα₀_mem))
      (hUm1 α₀ hα₀_mem r hrR).2]
    have hUeq : U_val r α₀ = r := funext fun i => (hU_α₀ r i).1
    have hVeq : V_val r α₀ = r := funext fun i => (hU_α₀ r i).2
    rw [hUeq, hVeq]
    have hmu1 : (∏ p : P_pair k, (μ (α₀ p) : ℝ)) = 1 := by simp [α₀]
    have hmu_r_sq : (∏ i ∈ univ.erase m, (μ (r i) : ℝ)) * (∏ i ∈ univ.erase m, (μ (r i) : ℝ)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun i hi => ?_
      have him : i ≠ m := ne_of_mem_erase hi
      have hri : r i ∈ R1_set M_T W := by simpa [Box_m, him] using Fintype.mem_piFinset.mp hrBT i
      obtain ⟨_, hsq, _⟩ := mem_R1_set.mp hri
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    -- Evaluate `∑ s ∈ YSet with ∀ i ≠ m, s i = r i` by bijecting `s ↦ s m`
    let S_m := (R1_set M_T W).filter (fun sm =>
      (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧ (∏ i ∈ univ.erase m, r i) * sm ≤ M_R)
    have hbij_sm : (∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = r i),
        ∏ i : Fin k, u (s i) / phi1 (s i)) =
        (∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) * ∑ sm ∈ S_m, u sm / phi1 sm := by
      let mk_s (sm : ℕ) : Fin k → ℕ := fun i => if i = m then sm else r i
      have hfilt_img : (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = r i) =
          S_m.image mk_s := by
        ext s
        simp only [mem_filter, mem_image, mem_YSet, S_m]
        constructor
        · rintro ⟨⟨hs_box, hs_pair, hs_prod⟩, hs_eq⟩
          have hsm_R1 : s m ∈ R1_set M_T W := Fintype.mem_piFinset.mp hs_box m
          have hsm_cop : ∀ i ∈ univ.erase m, Nat.Coprime (s m) (r i) := by
            intro i hi
            have him : i ≠ m := ne_of_mem_erase hi
            rw [← hs_eq i him]
            exact hs_pair m i him.symm
          have hprod_s : (∏ i ∈ univ.erase m, r i) * s m ≤ M_R := by
            have heq_p : (∏ i : Fin k, s i) = (∏ i ∈ univ.erase m, r i) * s m := by
              rw [← Finset.mul_prod_erase univ s (mem_univ m), mul_comm]
              congr 1; exact prod_congr rfl fun i hi => hs_eq i (ne_of_mem_erase hi)
            omega
          refine ⟨s m, ⟨hsm_R1, hsm_cop, hprod_s⟩, ?_⟩
          ext i; dsimp [mk_s]
          split_ifs with him
          · subst him; rfl
          · exact (hs_eq i him).symm
        · rintro ⟨sm, ⟨hsm_R1, hsm_cop, hsm_prod⟩, rfl⟩
          refine ⟨⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, ?_⟩, fun i him => by simp [mk_s, him]⟩
          · dsimp [mk_s]
            split_ifs with him
            · exact hsm_R1
            · simpa [Box_m, him] using Fintype.mem_piFinset.mp hrBT i
          · intro i j hij
            dsimp [mk_s]
            by_cases him : i = m
            · subst him
              rw [if_pos rfl, if_neg hij.symm]
              exact hsm_cop j (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)
            · by_cases hjm : j = m
              · subst hjm
                rw [if_neg him, if_pos rfl]
                exact (hsm_cop i (mem_erase.mpr ⟨him, mem_univ i⟩)).symm
              · rw [if_neg him, if_neg hjm]
                exact hr_pair i j hij
          · have heq_p : (∏ i : Fin k, mk_s sm i) = (∏ i ∈ univ.erase m, r i) * sm := by
              rw [← Finset.mul_prod_erase univ (mk_s sm) (mem_univ m), mul_comm]
              dsimp [mk_s]; rw [if_pos rfl]
              congr 1; exact prod_congr rfl fun i hi => if_neg (ne_of_mem_erase hi)
            omega
      rw [hfilt_img, sum_image (fun sm₁ _ sm₂ _ h => by simpa [mk_s] using congrFun h m), mul_sum]
      refine sum_congr rfl fun sm _ => ?_
      rw [← Finset.mul_prod_erase univ (fun i => u (mk_s sm i) / phi1 (mk_s sm i)) (mem_univ m)]
      dsimp [mk_s]; rw [if_pos rfl]
      have hp_er : (∏ x ∈ univ.erase m, u (if x = m then sm else r x) / phi1 (if x = m then sm else r x)) =
          ∏ i ∈ univ.erase m, u (r i) / phi1 (r i) :=
        prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
      rw [hp_er, mul_comm]
    rw [hbij_sm, hmu1]
    have hphi_cancel : (∏ i ∈ univ.erase m, phi1 (r i)) *
        (∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) *
        (∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) =
        ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i) := by
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi => ?_
      have him : i ≠ m := ne_of_mem_erase hi
      have hri : r i ∈ R1_set M_T W := by simpa [Box_m, him] using Fintype.mem_piFinset.mp hrBT i
      obtain ⟨⟨h1, _⟩, hsq, hcop⟩ := mem_R1_set.mp hri
      have hp_ne : phi1 (r i) ≠ 0 := (hphi1_ptT (r i) h1 hsq hcop).1.ne'
      field_simp [hp_ne]
    calc (∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) * (∑ sm ∈ S_m, u sm / phi1 sm) ^ 2
        = ((∏ i ∈ univ.erase m, phi1 (r i)) *
            (∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) *
            (∏ i ∈ univ.erase m, u (r i) / phi1 (r i))) *
            ((∏ i ∈ univ.erase m, (μ (r i) : ℝ)) * (∏ i ∈ univ.erase m, (μ (r i) : ℝ))) *
            (∑ sm ∈ S_m, u sm / phi1 sm) ^ 2 := by rw [hphi_cancel, hmu_r_sq]; ring
      _ = 1 * (∏ i ∈ univ.erase m, phi1 (r i)) *
            ((∏ i ∈ univ.erase m, (μ (r i) : ℝ)) * ((∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) * ∑ sm ∈ S_m, u sm / phi1 sm)) *
            ((∏ i ∈ univ.erase m, (μ (r i) : ℝ)) * ((∏ i ∈ univ.erase m, u (r i) / phi1 (r i)) * ∑ sm ∈ S_m, u sm / phi1 sm)) := by
          ring
  -- 2. Upper bound on `|∑ α ∈ AlphaBox_m.erase α₀, Term_α α|`
  let J1_t : ℝ := ∑ r₀ ∈ R1_set M_T W, u r₀ / phi1 r₀
  let J2_t : ℝ := ∑ r₀ ∈ R1_set M_T W, (u r₀) ^ 2 / phi1 r₀
  have hJ1t_nn : 0 ≤ J1_t := sum_nonneg fun r₀ hr₀ =>
    div_nonneg (hu_nn _ (mem_filter.mp hr₀).1)
      (hphi1_ptT r₀ (mem_R1_set.mp hr₀).1.1 (mem_R1_set.mp hr₀).2.1 (mem_R1_set.mp hr₀).2.2).1.le
  have hJ2t_nn : 0 ≤ J2_t := sum_nonneg fun r₀ hr₀ =>
    div_nonneg (sq_nonneg _)
      (hphi1_ptT r₀ (mem_R1_set.mp hr₀).1.1 (mem_R1_set.mp hr₀).2.1 (mem_R1_set.mp hr₀).2.2).1.le
  have hBoxmT_sub : Box_m k M_T W m ⊆ Box_m k M_R W m := by
    intro r hr
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hri := Fintype.mem_piFinset.mp hr i
    split_ifs with him
    · simpa [him] using hri
    · obtain ⟨⟨h1, hM⟩, hsq, hcop⟩ := mem_R1_set.mp (by simpa [him] using hri)
      exact mem_R1_set.mpr ⟨⟨h1, hM.trans hMT_le⟩, hsq, hcop⟩
  have hYm_bound : ∀ (W_t r : Fin k → ℕ),
      (∀ i ∈ univ.erase m, W_t i ∈ R1_set M_T W) →
      (∀ i ∈ univ.erase m, r i ∣ W_t i) →
      (∀ i ∈ univ.erase m, r i ∈ R1_set M_T W) →
      (∑ s ∈ (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = W_t i),
          ∏ i : Fin k, u (s i) / phi1 (s i)) ≤
        (∏ i ∈ univ.erase m, u (r i) / phi1 (W_t i)) * J1_t := by
    intro W_t r hWt_mem hrW hr_T
    let Y_Wm := (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = W_t i)
    have hmaps : ∀ s ∈ Y_Wm, s m ∈ R1_set M_T W := fun s hs =>
      Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp hs).1).1 m
    have hinj : Set.InjOn (fun s : Fin k → ℕ => s m) (Y_Wm : Set (Fin k → ℕ)) := by
      intro s₁ hs₁ s₂ hs₂ hsm
      ext i
      by_cases him : i = m
      · subst him; exact hsm
      · rw [(mem_filter.mp hs₁).2 i him, (mem_filter.mp hs₂).2 i him]
    have hpt : ∀ s ∈ Y_Wm,
        (∏ i : Fin k, u (s i) / phi1 (s i)) ≤
          (∏ i ∈ univ.erase m, u (r i) / phi1 (W_t i)) * (u (s m) / phi1 (s m)) := by
      intro s hs
      have hseq := (mem_filter.mp hs).2
      rw [← Finset.mul_prod_erase univ (fun i => u (s i) / phi1 (s i)) (mem_univ m), mul_comm]
      have hsm_R1 := hmaps s hs
      refine mul_le_mul_of_nonneg_right (prod_le_prod (fun i hi => ?_) fun i hi => ?_)
        (div_nonneg (hu_nn _ (mem_filter.mp hsm_R1).1)
          (hphi1_ptT _ (mem_R1_set.mp hsm_R1).1.1 (mem_R1_set.mp hsm_R1).2.1 (mem_R1_set.mp hsm_R1).2.2).1.le)
      · have hs_R1 := Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp hs).1).1 i
        exact div_nonneg (hu_nn _ (mem_filter.mp hs_R1).1)
          (hphi1_ptT _ (mem_R1_set.mp hs_R1).1.1 (mem_R1_set.mp hs_R1).2.1 (mem_R1_set.mp hs_R1).2.2).1.le
      · rw [hseq i (ne_of_mem_erase hi)]
        obtain ⟨⟨hw1, hwM⟩, hwsq, hwcop⟩ := mem_R1_set.mp (hWt_mem i hi)
        obtain ⟨⟨hr1, _⟩, _⟩ := mem_R1_set.mp (hr_T i hi)
        exact div_le_div_of_nonneg_right
          (hu_anti (r i) (W_t i) hr1 (Nat.le_of_dvd hw1 (hrW i hi)) hwM)
          (hphi1_ptT _ hw1 hwsq hwcop).1.le
    calc ∑ s ∈ Y_Wm, ∏ i : Fin k, u (s i) / phi1 (s i)
        ≤ ∑ s ∈ Y_Wm, (∏ i ∈ univ.erase m, u (r i) / phi1 (W_t i)) * (u (s m) / phi1 (s m)) :=
          sum_le_sum hpt
      _ = (∏ i ∈ univ.erase m, u (r i) / phi1 (W_t i)) *
            ∑ sm ∈ Y_Wm.image (fun s => s m), u sm / phi1 sm := by
          rw [← mul_sum, Finset.sum_image (f := fun sm => u sm / phi1 sm) hinj]
      _ ≤ (∏ i ∈ univ.erase m, u (r i) / phi1 (W_t i)) * J1_t := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
          · intro sm hsm; obtain ⟨s, hs, rfl⟩ := mem_image.mp hsm; exact hmaps s hs
          · intro sm hsm _
            exact div_nonneg (hu_nn _ (mem_filter.mp hsm).1)
              (hphi1_ptT _ (mem_R1_set.mp hsm).1.1 (mem_R1_set.mp hsm).2.1 (mem_R1_set.mp hsm).2.2).1.le
          · refine prod_nonneg fun i hi => div_nonneg (hu_nn _ (mem_filter.mp (hr_T i hi)).1)
              (hphi1_ptT _ (mem_R1_set.mp (hWt_mem i hi)).1.1 (mem_R1_set.mp (hWt_mem i hi)).2.1
                (mem_R1_set.mp (hWt_mem i hi)).2.2).1.le
  have hTerm_α_abs : ∀ α ∈ AlphaBox_m,
      |Term_α α| ≤ (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 * J2_t ^ (k - 1) := by
    intro α hα
    dsimp [Term_α]
    have hα_R1 : ∀ p : P_pair k, α p ∈ R1_set M_R W := by
      intro p
      have hαp := Fintype.mem_piFinset.mp hα p
      by_cases hpm : p.1.1 = m ∨ p.1.2 = m
      · have : α p = 1 := by simpa [hpm] using hαp
        rw [this]; exact h1_mem_R1R
      · simpa [hpm] using hαp
    have hpt_r : ∀ r ∈ Box_m k M_R W m,
        |(∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
          (∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1 ∧ ∀ i, U_val r α i ∣ d i),
            lam d / (∏ i, ((d i).totient : ℝ))) *
          (∑ e ∈ (DSet k M_R W).filter (fun e => e m = 1 ∧ ∀ i, V_val r α i ∣ e i),
            lam e / (∏ i, ((e i).totient : ℝ)))| ≤
        if r ∈ Box_m k M_T W m then
          (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 *
            ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)
        else 0 := by
      intro r hr
      have hr1 := hr_ge1 r hr
      have hα1 := hα_ge1 α hα
      obtain ⟨hUm, hVm⟩ := hUm1 α hα r hr
      rw [sum_lam_div_totient_dvd_m hMT_le u m (one_le_U_val hr1 hα1) hUm,
        sum_lam_div_totient_dvd_m hMT_le u m (one_le_V_val hr1 hα1) hVm]
      let Y_Um := (YSet k M_T M_R W).filter (fun s => ∀ i : Fin k, i ≠ m → s i = U_val r α i)
      let Y_Vm := (YSet k M_T M_R W).filter (fun t => ∀ i : Fin k, i ≠ m → t i = V_val r α i)
      have hrhs_nn : 0 ≤ (if r ∈ Box_m k M_T W m then
          (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 *
            ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i) else 0) := by
        split_ifs with hrT
        · refine mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => by positivity) (sq_nonneg _))
            (prod_nonneg fun i hi => ?_)
          have hri : r i ∈ R1_set M_T W := by
            simpa [Box_m, ne_of_mem_erase hi] using Fintype.mem_piFinset.mp hrT i
          exact div_nonneg (sq_nonneg _)
            (hphi1_ptT _ (mem_R1_set.mp hri).1.1 (mem_R1_set.mp hri).2.1 (mem_R1_set.mp hri).2.2).1.le
        · exact le_rfl
      by_cases hne : Y_Um.Nonempty ∧ Y_Vm.Nonempty
      · obtain ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩⟩ := hne
        have hUs₀ : ∀ i : Fin k, U_val r α i ∣ s₀ i := by
          intro i; by_cases him : i = m
          · subst him; rw [hUm]; exact one_dvd _
          · rw [(mem_filter.mp hs₀).2 i him]
        have hVt₀ : ∀ i : Fin k, V_val r α i ∣ t₀ i := by
          intro i; by_cases him : i = m
          · subst him; rw [hVm]; exact one_dvd _
          · rw [(mem_filter.mp ht₀).2 i him]
        obtain ⟨hr_boxT, _, _, _, hU_fac, hV_fac⟩ :=
          mutual_coprime_of_YSet_witness hr1 hα1 (mem_filter.mp hs₀).1 (mem_filter.mp ht₀).1 hUs₀ hVt₀
        have hr_bmT : r ∈ Box_m k M_T W m := by
          refine Fintype.mem_piFinset.mpr fun i => ?_
          by_cases him : i = m
          · rw [him]; simpa [Box_m] using Fintype.mem_piFinset.mp hr m
          · rw [if_neg him]; exact Fintype.mem_piFinset.mp hr_boxT i
        rw [if_pos hr_bmT]
        have hr_T_er : ∀ i ∈ univ.erase m, r i ∈ R1_set M_T W :=
          fun i _ => Fintype.mem_piFinset.mp hr_boxT i
        have hbU := hYm_bound (U_val r α) r (fun i _ => (hU_fac i).1) (fun i _ => Nat.dvd_lcm_left _ _) hr_T_er
        have hbV := hYm_bound (V_val r α) r (fun i _ => (hV_fac i).1) (fun i _ => Nat.dvd_lcm_left _ _) hr_T_er
        have hYUm_nn : 0 ≤ ∑ s ∈ Y_Um, ∏ i : Fin k, u (s i) / phi1 (s i) := by
          refine sum_nonneg fun s hs => prod_nonneg fun i _ => ?_
          have hs_R1 := Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp hs).1).1 i
          exact div_nonneg (hu_nn _ (mem_filter.mp hs_R1).1)
            (hphi1_ptT _ (mem_R1_set.mp hs_R1).1.1 (mem_R1_set.mp hs_R1).2.1 (mem_R1_set.mp hs_R1).2.2).1.le
        have hYVm_nn : 0 ≤ ∑ t ∈ Y_Vm, ∏ i : Fin k, u (t i) / phi1 (t i) := by
          refine sum_nonneg fun t ht => prod_nonneg fun i _ => ?_
          have ht_R1 := Fintype.mem_piFinset.mp (mem_YSet.mp (mem_filter.mp ht).1).1 i
          exact div_nonneg (hu_nn _ (mem_filter.mp ht_R1).1)
            (hphi1_ptT _ (mem_R1_set.mp ht_R1).1.1 (mem_R1_set.mp ht_R1).2.1 (mem_R1_set.mp ht_R1).2.2).1.le
        have habs_mu_α : |∏ p : P_pair k, (μ (α p) : ℝ)| = 1 := by
          rw [Finset.abs_prod]
          refine prod_eq_one fun p _ => ?_
          rw [ArithmeticFunction.moebius_apply_of_squarefree (mem_R1_set.mp (hα_R1 p)).2.1]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        have habs_mu_U : |∏ i ∈ univ.erase m, (μ (U_val r α i) : ℝ)| = 1 := by
          rw [Finset.abs_prod]
          refine prod_eq_one fun i _ => ?_
          rw [ArithmeticFunction.moebius_apply_of_squarefree (mem_R1_set.mp (hU_fac i).1).2.1]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        have habs_mu_V : |∏ i ∈ univ.erase m, (μ (V_val r α i) : ℝ)| = 1 := by
          rw [Finset.abs_prod]
          refine prod_eq_one fun i _ => ?_
          rw [ArithmeticFunction.moebius_apply_of_squarefree (mem_R1_set.mp (hV_fac i).1).2.1]
          push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
        have hphi_r_nn : 0 ≤ ∏ i ∈ univ.erase m, phi1 (r i) := prod_nonneg fun i hi =>
          (hphi1_ptT _ (mem_R1_set.mp (hr_T_er i hi)).1.1 (mem_R1_set.mp (hr_T_er i hi)).2.1
            (mem_R1_set.mp (hr_T_er i hi)).2.2).1.le
        change |(∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
            ((∏ i ∈ univ.erase m, (μ (U_val r α i) : ℝ)) * ∑ s ∈ Y_Um, ∏ i : Fin k, u (s i) / phi1 (s i)) *
            ((∏ i ∈ univ.erase m, (μ (V_val r α i) : ℝ)) * ∑ t ∈ Y_Vm, ∏ i : Fin k, u (t i) / phi1 (t i))| ≤ _
        simp only [abs_mul, habs_mu_α, habs_mu_U, habs_mu_V, one_mul,
          abs_of_nonneg hphi_r_nn, abs_of_nonneg hYUm_nn, abs_of_nonneg hYVm_nn]
        have hprod_UV_eq :
            (∏ i ∈ univ.erase m, phi1 (r i)) *
              (∏ i ∈ univ.erase m, u (r i) / phi1 (U_val r α i)) *
              (∏ i ∈ univ.erase m, u (r i) / phi1 (V_val r α i)) =
            (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
              ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i) := by
          have h1 : (∏ i ∈ univ.erase m, phi1 (r i)) *
              (∏ i ∈ univ.erase m, u (r i) / phi1 (U_val r α i)) *
              (∏ i ∈ univ.erase m, u (r i) / phi1 (V_val r α i)) =
              ∏ i ∈ univ.erase m,
                ((u (r i)) ^ 2 / phi1 (r i)) *
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), 1 / phi1 (α p)) *
                  (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), 1 / phi1 (α p)) := by
            rw [← prod_mul_distrib, ← prod_mul_distrib]
            refine prod_congr rfl fun i hi => ?_
            rw [(hU_fac i).2.2.2, (hV_fac i).2.2.2]
            have hpr_ne : phi1 (r i) ≠ 0 :=
              (hphi1_ptT _ (mem_R1_set.mp (hr_T_er i hi)).1.1 (mem_R1_set.mp (hr_T_er i hi)).2.1
                (mem_R1_set.mp (hr_T_er i hi)).2.2).1.ne'
            have hF_ne : (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), phi1 (α p)) ≠ 0 :=
              (Finset.prod_pos fun p _ => (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1
                (mem_R1_set.mp (hα_R1 p)).2.2).1).ne'
            have hG_ne : (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), phi1 (α p)) ≠ 0 :=
              (Finset.prod_pos fun p _ => (hphi1_ptR _ (hα1 p) (mem_R1_set.mp (hα_R1 p)).2.1
                (mem_R1_set.mp (hα_R1 p)).2.2).1).ne'
            simp only [one_div]
            rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
            field_simp [hpr_ne, hF_ne, hG_ne]
          rw [h1, prod_mul_distrib, prod_mul_distrib]
          -- Extend the `α` fiber products to `univ : Finset (Fin k)` since `α p = 1` (`phi1 1 = 1`) at `m`!
          have hF_m : (∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = m), 1 / phi1 (α p)) = 1 := by
            refine prod_eq_one fun p hp => ?_
            have hp1 : p.1.1 = m := (mem_filter.mp hp).2
            have : α p = 1 := by simpa [hp1] using Fintype.mem_piFinset.mp hα p
            rw [this, phi1_one, div_one]
          have hG_m : (∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = m), 1 / phi1 (α p)) = 1 := by
            refine prod_eq_one fun p hp => ?_
            have hp2 : p.1.2 = m := (mem_filter.mp hp).2
            have : α p = 1 := by simpa [hp2] using Fintype.mem_piFinset.mp hα p
            rw [this, phi1_one, div_one]
          have hF_all : (∏ i ∈ univ.erase m, ∏ p ∈ univ.filter (fun p : P_pair k => p.1.1 = i), 1 / phi1 (α p)) =
              ∏ p : P_pair k, 1 / phi1 (α p) := by
            rw [← prod_P_pair_fst (fun p => 1 / phi1 (α p)),
              ← Finset.mul_prod_erase univ _ (mem_univ m), hF_m, one_mul]
          have hG_all : (∏ i ∈ univ.erase m, ∏ p ∈ univ.filter (fun p : P_pair k => p.1.2 = i), 1 / phi1 (α p)) =
              ∏ p : P_pair k, 1 / phi1 (α p) := by
            rw [← prod_P_pair_snd (fun p => 1 / phi1 (α p)),
              ← Finset.mul_prod_erase univ _ (mem_univ m), hG_m, one_mul]
          rw [hF_all, hG_all, mul_assoc]
          have hsq_p : (∏ p : P_pair k, 1 / phi1 (α p)) * (∏ p : P_pair k, 1 / phi1 (α p)) =
              ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2 := by
            rw [← prod_mul_distrib]; refine prod_congr rfl fun p _ => by ring
          rw [hsq_p, mul_comm]
        calc (∏ i ∈ univ.erase m, phi1 (r i)) * (∑ s ∈ Y_Um, _) * (∑ t ∈ Y_Vm, _)
            ≤ (∏ i ∈ univ.erase m, phi1 (r i)) *
                ((∏ i ∈ univ.erase m, u (r i) / phi1 (U_val r α i)) * J1_t) *
                ((∏ i ∈ univ.erase m, u (r i) / phi1 (V_val r α i)) * J1_t) := by
              have hm1 := mul_le_mul hbU hbV hYVm_nn
                (mul_nonneg (prod_nonneg fun i hi => div_nonneg (hu_nn _ (mem_filter.mp (hr_T_er i hi)).1)
                  (hphi1_ptT _ (mem_R1_set.mp (hU_fac i).1).1.1 (mem_R1_set.mp (hU_fac i).1).2.1
                    (mem_R1_set.mp (hU_fac i).1).2.2).1.le) hJ1t_nn)
              have hm2 := mul_le_mul_of_nonneg_left hm1 hphi_r_nn
              linarith
          _ = ((∏ i ∈ univ.erase m, phi1 (r i)) *
                (∏ i ∈ univ.erase m, u (r i) / phi1 (U_val r α i)) *
                (∏ i ∈ univ.erase m, u (r i) / phi1 (V_val r α i))) * J1_t ^ 2 := by ring
          _ = (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 *
                ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i) := by rw [hprod_UV_eq]; ring
      · have hzero : (∏ p : P_pair k, (μ (α p) : ℝ)) * (∏ i ∈ univ.erase m, phi1 (r i)) *
            ((∏ i ∈ univ.erase m, (μ (U_val r α i) : ℝ)) *
              ∑ s ∈ Y_Um, ∏ i : Fin k, u (s i) / phi1 (s i)) *
            ((∏ i ∈ univ.erase m, (μ (V_val r α i) : ℝ)) *
              ∑ t ∈ Y_Vm, ∏ i : Fin k, u (t i) / phi1 (t i)) = 0 := by
          by_cases hU : Y_Um.Nonempty
          · have hV : ¬ Y_Vm.Nonempty := fun hV => hne ⟨hU, hV⟩
            rw [Finset.not_nonempty_iff_eq_empty.mp hV, sum_empty, mul_zero, mul_zero]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hU, sum_empty, mul_zero, mul_zero, zero_mul]
        rw [hzero, abs_zero]; exact hrhs_nn
    -- Sum `hpt_r` over `r ∈ Box_m k M_R W m`
    have hsum_BoxmT : (∑ r ∈ Box_m k M_T W m, ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) =
        J2_t ^ (k - 1) := by
      -- Biject `Box_m k M_T W m` with `(univ.erase m → R1_set M_T W)` or compute via `Finset.prod_univ_sum`!
      let g_i (i : Fin k) (x : ℕ) : ℝ := if i = m then 1 else (u x) ^ 2 / phi1 x
      have heq_g : ∀ r ∈ Box_m k M_T W m,
          (∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) = ∏ i : Fin k, g_i i (r i) := by
        intro r _
        rw [← Finset.mul_prod_erase univ (fun i => g_i i (r i)) (mem_univ m)]
        dsimp [g_i]; rw [if_pos rfl, one_mul]
        exact prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
      rw [sum_congr rfl heq_g]
      dsimp [Box_m]
      rw [sum_piFinset_prod, ← Finset.mul_prod_erase univ _ (mem_univ m)]
      have hm_sum : (∑ x ∈ if m = m then ({1} : Finset ℕ) else R1_set M_T W, g_i m x) = 1 := by
        simp [g_i]
      rw [hm_sum, one_mul]
      have her_sum : ∀ i ∈ univ.erase m,
          (∑ x ∈ if i = m then ({1} : Finset ℕ) else R1_set M_T W, g_i i x) = J2_t := by
        intro i hi
        have him : i ≠ m := ne_of_mem_erase hi
        rw [if_neg him]
        exact sum_congr rfl fun x _ => by dsimp [g_i]; rw [if_neg him]
      rw [prod_congr rfl her_sum, Finset.prod_const, card_erase_of_mem (mem_univ m), card_fin]
    calc |∑ r ∈ Box_m k M_R W m, _|
        ≤ ∑ r ∈ Box_m k M_R W m, |_| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Box_m k M_R W m,
            (if r ∈ Box_m k M_T W m then
              (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 *
                ∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)
            else 0) := sum_le_sum hpt_r
      _ = (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 * J2_t ^ (k - 1) := by
          rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hBoxmT_sub,
            ← mul_sum, hsum_BoxmT]
  -- Sum `|Term_α α|` over `α ∈ AlphaBox_m.erase α₀`
  have hAlpha_sub : AlphaBox_m.erase α₀ ⊆ (AlphaBox k M_R W).erase α₀ := by
    intro α hα
    obtain ⟨hne, hαm⟩ := mem_erase.mp hα
    refine mem_erase.mpr ⟨hne, Fintype.mem_piFinset.mpr fun p => ?_⟩
    have hαp := Fintype.mem_piFinset.mp hαm p
    by_cases hpm : p.1.1 = m ∨ p.1.2 = m
    · have : α p = 1 := by simpa [hpm] using hαp
      rw [this]; exact h1_mem_R1R
    · simpa [hpm] using hαp
  let A_sum : ℝ := ∑ a ∈ R1_set M_R W, 1 / (phi1 a) ^ 2
  have hA_nn : 0 ≤ A_sum := sum_nonneg fun _ _ => by positivity
  have hA_le : A_sum ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) := sum_R1_inv_phi1_sq_le hW1 hw4 hp_dvd_W
  have hα₀_mem_full : α₀ ∈ AlphaBox k M_R W :=
    Fintype.mem_piFinset.mpr fun _ => h1_mem_R1R
  have hsum_Alpha_erase :
      ∑ α ∈ AlphaBox_m.erase α₀, (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) ≤
        Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1 := by
    have hfull : ∑ α ∈ AlphaBox k M_R W, (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) = A_sum ^ (k * (k - 1)) := by
      dsimp [AlphaBox, A_sum]
      rw [sum_piFinset_const_prod (ι := P_pair k) (R1_set M_R W) (fun a => 1 / (phi1 a) ^ 2),
        card_P_pair]
    have herase_eq := Finset.add_sum_erase (AlphaBox k M_R W)
      (fun α : P_pair k → ℕ => ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) hα₀_mem_full
    have hα₀_val : (∏ p : P_pair k, 1 / (phi1 (α₀ p)) ^ 2) = 1 := by simp [α₀, phi1_one]
    have hsub_le : ∑ α ∈ AlphaBox_m.erase α₀, (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) ≤
        ∑ α ∈ (AlphaBox k M_R W).erase α₀, (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) :=
      sum_le_sum_of_subset_of_nonneg hAlpha_sub fun _ _ _ => prod_nonneg fun _ _ => by positivity
    have hpow_exp : A_sum ^ (k * (k - 1)) ≤ Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) := by
      calc A_sum ^ (k * (k - 1))
          ≤ (Real.exp (1 / ((w - 3 : ℕ) : ℝ))) ^ (k * (k - 1)) := pow_le_pow_left₀ hA_nn hA_le _
        _ = Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have herr_sum : |∑ α ∈ AlphaBox_m.erase α₀, Term_α α| ≤
      (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * J1_t ^ 2 * J2_t ^ (k - 1) := by
    calc |∑ α ∈ AlphaBox_m.erase α₀, Term_α α|
        ≤ ∑ α ∈ AlphaBox_m.erase α₀, |Term_α α| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ AlphaBox_m.erase α₀,
            (∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) * J1_t ^ 2 * J2_t ^ (k - 1) :=
          sum_le_sum fun α hα => hTerm_α_abs α (mem_of_mem_erase hα)
      _ = (∑ α ∈ AlphaBox_m.erase α₀, ∏ p : P_pair k, 1 / (phi1 (α p)) ^ 2) *
            (J1_t ^ 2 * J2_t ^ (k - 1)) := by
          rw [← sum_mul, ← sum_mul, mul_assoc]
      _ ≤ (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) *
            (J1_t ^ 2 * J2_t ^ (k - 1)) :=
          mul_le_mul_of_nonneg_right hsum_Alpha_erase (mul_nonneg (sq_nonneg _) (pow_nonneg hJ2t_nn _))
      _ = (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * J1_t ^ 2 * J2_t ^ (k - 1) := by ring
  have hlo_err : -((Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * J1_t ^ 2 * J2_t ^ (k - 1)) ≤
      ∑ α ∈ AlphaBox_m.erase α₀, Term_α α := (abs_le.mp herr_sum).1
  linarith [hTerm_α₀_ge, hlo_err]

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 3a: CRT Interval Counting & Sieve Sums `S₁, S₂^{(m)}`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-- Submultiplicativity of divisor count `τ(d * u) ≤ τ(d) * τ(u)`. -/
lemma divisors_mul_card_le {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (d * u).divisors.card ≤ d.divisors.card * u.divisors.card := by
  classical
  let DU : Finset (ℕ × ℕ) := d.divisors ×ˢ u.divisors
  have hmaps : ∀ e ∈ (d * u).divisors, (Nat.gcd e d, e / Nat.gcd e d) ∈ DU := by
    intro e he
    have he_dvd : e ∣ d * u := (Nat.mem_divisors.mp he).1
    let g := Nat.gcd e d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right e hd
    have hg_d : g ∣ d := Nat.gcd_dvd_right e d
    have hg_e : g ∣ e := Nat.gcd_dvd_left e d
    have hcop : Nat.Coprime (e / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_dvd : g * (e / g) ∣ g * ((d / g) * u) := by
      rw [Nat.mul_div_cancel' hg_e, ← mul_assoc, Nat.mul_div_cancel' hg_d]
      exact he_dvd
    have he_du : e / g ∣ (d / g) * u := Nat.dvd_of_mul_dvd_mul_left hg_pos hmul_dvd
    have he_u : e / g ∣ u := hcop.dvd_of_dvd_mul_left he_du
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_d, hd.ne'⟩,
      Nat.mem_divisors.mpr ⟨he_u, hu.ne'⟩⟩
  have hinj : Set.InjOn (fun e => (Nat.gcd e d, e / Nat.gcd e d)) ((d * u).divisors : Set ℕ) := by
    intro e₁ _ e₂ _ heq
    have h1 : Nat.gcd e₁ d = Nat.gcd e₂ d := congrArg Prod.fst heq
    have h2 : e₁ / Nat.gcd e₁ d = e₂ / Nat.gcd e₂ d := congrArg Prod.snd heq
    calc e₁ = Nat.gcd e₁ d * (e₁ / Nat.gcd e₁ d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left e₁ d)).symm
      _ = Nat.gcd e₂ d * (e₂ / Nat.gcd e₂ d) := congr_arg₂ (· * ·) h1 h2
      _ = e₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left e₂ d)
  simpa [DU, Finset.card_product] using
    Finset.card_le_card_of_injOn (fun e => (Nat.gcd e d, e / Nat.gcd e d)) hmaps hinj

/-- Divisor-power harmonic bound `∑_{1 ≤ q ≤ Q} τ(q)^m / q ≤ (1 + log Q)^(2^m)`. -/
lemma sum_divisors_pow_div_le (m Q : ℕ) :
    ∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) ^ m) / (q : ℝ) ≤ (1 + Real.log (Q : ℝ)) ^ (2 ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero, pow_one]
    by_cases hQ : 1 ≤ Q
    · exact (harmonic_log_bounds hQ).2
    · have hQ0 : Q = 0 := by omega
      subst hQ0; simp
  | succ m ih =>
    classical
    let SigmaQ := (Icc 1 Q).sigma Nat.divisors
    have h1 : ∑ q ∈ Icc 1 Q, ((q.divisors.card : ℝ) ^ (m + 1)) / (q : ℝ) =
        ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) := by
      dsimp [SigmaQ]
      rw [Finset.sum_sigma]
      refine sum_congr rfl fun q _ => ?_
      dsimp only []
      rw [sum_const, nsmul_eq_mul, pow_succ']
      ring
    rw [h1]
    let f : (q : ℕ) × ℕ → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    let g : ℕ × ℕ → ℝ := fun y =>
      ((y.1.divisors.card : ℝ) ^ m / (y.1 : ℝ)) * ((y.2.divisors.card : ℝ) ^ m / (y.2 : ℝ))
    have hmaps : ∀ x ∈ SigmaQ, f x ∈ Icc 1 Q ×ˢ Icc 1 Q := by
      rintro ⟨q, d⟩ hx
      have hq : q ∈ Icc 1 Q := (mem_sigma.mp hx).1
      have hd : d ∈ q.divisors := (mem_sigma.mp hx).2
      obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq1
      have hu_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd_pos
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hq1 hd_dvd).trans hqQ⟩,
        mem_Icc.mpr ⟨hu_pos, (Nat.div_le_self q d).trans hqQ⟩⟩
    have hinj : Set.InjOn f (SigmaQ : Set _) := by
      rintro ⟨q₁, d₁⟩ hx₁ ⟨q₂, d₂⟩ hx₂ heq
      have hd₁ : d₁ ∣ q₁ := (Nat.mem_divisors.mp (mem_sigma.mp hx₁).2).1
      have hd₂ : d₂ ∣ q₂ := (Nat.mem_divisors.mp (mem_sigma.mp hx₂).2).1
      have hfst : d₁ = d₂ := congrArg Prod.fst heq
      have hsnd : q₁ / d₁ = q₂ / d₂ := congrArg Prod.snd heq
      have hq_eq : q₁ = q₂ := by
        calc q₁ = d₁ * (q₁ / d₁) := (Nat.mul_div_cancel' hd₁).symm
          _ = d₂ * (q₂ / d₂) := congr_arg₂ (· * ·) hfst hsnd
          _ = q₂ := Nat.mul_div_cancel' hd₂
      subst hq_eq; subst hfst; rfl
    have hval : ∀ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) ≤ g (f x) := by
      rintro ⟨q, d⟩ hx
      have hq1 : 1 ≤ q := (mem_Icc.mp (mem_sigma.mp hx).1).1
      have hd_dvd : d ∣ q := (Nat.mem_divisors.mp (mem_sigma.mp hx).2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq1
      have hu_pos : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq1 hd_dvd) hd_pos
      have hq_eq : d * (q / d) = q := Nat.mul_div_cancel' hd_dvd
      have hcard : q.divisors.card ≤ d.divisors.card * (q / d).divisors.card := by
        simpa [hq_eq] using divisors_mul_card_le hd_pos hu_pos
      have hpow : ((q.divisors.card : ℝ) ^ m) ≤
          ((d.divisors.card : ℝ) ^ m) * (((q / d).divisors.card : ℝ) ^ m) := by
        rw [← mul_pow]; exact_mod_cast Nat.pow_le_pow_left hcard m
      have hqR : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast hq_eq.symm
      dsimp [f, g]
      rw [div_mul_div_comm, ← hqR]
      exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg q)
    have hsum_le : ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ) ≤
        (∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ)) ^ 2 := by
      calc ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ)
          ≤ ∑ x ∈ SigmaQ, g (f x) := sum_le_sum hval
        _ = ∑ y ∈ SigmaQ.image f, g y := (Finset.sum_image (f := g) hinj).symm
        _ ≤ ∑ y ∈ Icc 1 Q ×ˢ Icc 1 Q, g y := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by dsimp [g]; positivity)
            intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; exact hmaps x hx
        _ = (∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ)) ^ 2 := by
            dsimp [g]
            rw [Finset.sum_product]
            dsimp only []
            simp_rw [← mul_sum]
            rw [← sum_mul, sq]
    calc ∑ x ∈ SigmaQ, ((x.1.divisors.card : ℝ) ^ m) / (x.1 : ℝ)
        ≤ (∑ d ∈ Icc 1 Q, ((d.divisors.card : ℝ) ^ m) / (d : ℝ)) ^ 2 := hsum_le
      _ ≤ ((1 + Real.log (Q : ℝ)) ^ (2 ^ m)) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) ih 2
      _ = (1 + Real.log (Q : ℝ)) ^ (2 ^ (m + 1)) := by rw [← pow_mul, pow_succ]

/-- Divisor-level splitting inequality eliminating `Real.sqrt` Cauchy–Schwarz. -/
lemma level_split_bound {K δ E M V : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E) (hM : 0 ≤ M)
    (hV : 0 < V) (hδE : δ ≤ E) (hδM : δ ≤ M) :
    K * δ ≤ V * E + (K ^ 2 / V) * M := by
  have h2 : 0 ≤ (K ^ 2 / V) * M := by positivity
  have h1 : 0 ≤ V * E := by positivity
  by_cases hKV : K ≤ V
  · have : K * δ ≤ V * E := (mul_le_mul_of_nonneg_left hδE hK).trans (mul_le_mul_of_nonneg_right hKV hE)
    linarith
  · have hKV' : V < K := lt_of_not_ge hKV
    have hK_le : K ≤ K ^ 2 / V := by rw [le_div_iff₀ hV]; nlinarith
    have : K * δ ≤ (K ^ 2 / V) * M :=
      (mul_le_mul_of_nonneg_left hδM hK).trans (mul_le_mul_of_nonneg_right hK_le hM)
    linarith

/-- Single-modulus linear congruence inversion: if `1 ≤ q` and `Coprime q W`, then for any `c : ℕ`
there exists `r < q` such that `∀ n : ℕ, q ∣ W * n + c ↔ n % q = r`. -/
lemma exists_linear_congr_sol {q W : ℕ} (hq1 : 1 ≤ q) (hcop : Nat.Coprime q W) (c : ℕ) :
    ∃ r < q, ∀ n : ℕ, q ∣ W * n + c ↔ n % q = r := by
  classical
  have hinj : Set.InjOn (fun x => (W * x) % q) (range q : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp at heq
    have hlt1 : x₁ < q := mem_range.mp hx₁
    have hlt2 : x₂ < q := mem_range.mp hx₂
    wlog hle : x₁ ≤ x₂ generalizing x₁ x₂
    · exact (this hx₂ hx₁ heq.symm hlt2 hlt1 (by omega)).symm
    have hmeq : W * x₁ ≡ W * x₂ [MOD q] := heq
    have hdvd_diff : q ∣ W * x₂ - W * x₁ := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left W hle)).mp hmeq
    rw [← Nat.mul_sub_left_distrib] at hdvd_diff
    have hq_diff : q ∣ x₂ - x₁ := hcop.dvd_of_dvd_mul_left hdvd_diff
    by_cases h0 : x₂ - x₁ = 0
    · omega
    · exfalso
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hq_diff
      omega
  have himg_eq : (range q).image (fun x => (W * x) % q) = range q :=
    Finset.eq_of_subset_of_card_le
      (fun y hy => by obtain ⟨x, _, rfl⟩ := mem_image.mp hy; exact mem_range.mpr (Nat.mod_lt _ hq1))
      (by rw [card_image_of_injOn hinj])
  let t := (q - c % q) % q
  have ht_mem : t ∈ range q := mem_range.mpr (Nat.mod_lt _ hq1)
  rw [← himg_eq] at ht_mem
  obtain ⟨r, hr_mem, hWr⟩ := mem_image.mp ht_mem
  have hr_lt : r < q := mem_range.mp hr_mem
  have hrc_dvd : q ∣ W * r + c := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hWr]
    dsimp [t]
    have hlt_c : c % q < q := Nat.mod_lt c hq1
    rw [Nat.mod_add_mod, show q - c % q + c % q = q by omega, Nat.mod_self]
  refine ⟨r, hr_lt, fun n => ?_⟩
  constructor
  · intro hnc_dvd
    have h1 : W * n + c ≡ W * r + c [MOD q] := by
      rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hnc_dvd, Nat.dvd_iff_mod_eq_zero.mp hrc_dvd]
    have h2 : W * n ≡ W * r [MOD q] := Nat.ModEq.add_right_cancel' c h1
    have h3 : W * (n % q) ≡ W * r [MOD q] := ((Nat.mod_modEq n q).mul_left W).trans h2
    have hnq_mem : n % q ∈ (range q : Set ℕ) := mem_range.mpr (Nat.mod_lt n hq1)
    exact hinj hnq_mem hr_mem h3
  · intro hn_eq
    have hmeq : W * n + c ≡ W * r + c [MOD q] := by
      have hn_mod : n ≡ r [MOD q] := by rw [Nat.ModEq, hn_eq, Nat.mod_eq_of_lt hr_lt]
      exact (hn_mod.mul_left W).add_right c
    exact (Nat.ModEq.dvd_iff hmeq.symm dvd_rfl).mp hrc_dvd

/-- Multidimensional CRT for `W`-tricked linear forms `W * n + b₀ + h i` modulo pairwise coprime `L i`. -/
lemma crt_linear_forms {k W b₀ : ℕ} (h : Fin k → ℕ) {L : Fin k → ℕ}
    (hL1 : ∀ i, 1 ≤ L i) (hL_copW : ∀ i, Nat.Coprime (L i) W) (hL_pair : PairwiseCoprimeTuple L) :
    let Q := ∏ i : Fin k, L i
    1 ≤ Q ∧ Nat.Coprime Q W ∧
      ∃ r₀ < Q, ∀ n : ℕ, (∀ i : Fin k, L i ∣ W * n + b₀ + h i) ↔ n % Q = r₀ := by
  classical
  intro Q
  have hQ1 : 1 ≤ Q := Finset.one_le_prod' fun i _ => hL1 i
  have hQ_copW : Nat.Coprime Q W := Nat.coprime_prod_left_iff.mpr fun i _ => hL_copW i
  choose r_i hr_lt hr_iff using fun i : Fin k =>
    exists_linear_congr_sol (hL1 i) (hL_copW i) (b₀ + h i)
  have hcrt : ∀ S : Finset (Fin k),
      ∃ r_S < (∏ i ∈ S, L i), ∀ n : ℕ, (∀ i ∈ S, n % L i = r_i i) ↔ n % (∏ i ∈ S, L i) = r_S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, by simp, fun n => ?_⟩
      simp [Nat.mod_one]
    | @insert j S' hj ih =>
      obtain ⟨r', hr'_lt, hr'_iff⟩ := ih
      let P' := ∏ i ∈ S', L i
      have hP'1 : 1 ≤ P' := Finset.one_le_prod' fun i _ => hL1 i
      have hcop_jP : Nat.Coprime (L j) P' :=
        Nat.coprime_prod_right_iff.mpr fun i hi => hL_pair j i (fun heq => hj (heq ▸ hi))
      let cr := Nat.chineseRemainder hcop_jP (r_i j) r'
      have hcr_lt : cr.val < L j * P' :=
        Nat.chineseRemainder_lt_mul hcop_jP (r_i j) r' (by have := hL1 j; omega) (by omega)
      rw [prod_insert hj]
      refine ⟨cr.val, hcr_lt, fun n => ?_⟩
      simp only [mem_insert, forall_eq_or_imp, hr'_iff]
      constructor
      · rintro ⟨hnj, hnP'⟩
        have hm1 : n ≡ cr.val [MOD L j] := by
          have h1 : n ≡ r_i j [MOD L j] := by rw [Nat.ModEq, hnj, Nat.mod_eq_of_lt (hr_lt j)]
          exact h1.trans cr.property.1.symm
        have hm2 : n ≡ cr.val [MOD P'] := by
          have h2 : n ≡ r' [MOD P'] := by rw [Nat.ModEq, hnP', Nat.mod_eq_of_lt hr'_lt]
          exact h2.trans cr.property.2.symm
        have hm_mul : n ≡ cr.val [MOD L j * P'] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop_jP).mp ⟨hm1, hm2⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt hcr_lt] at hm_mul
        exact hm_mul
      · intro hnmul
        have hm_mul : n ≡ cr.val [MOD L j * P'] := by rw [Nat.ModEq, hnmul, Nat.mod_eq_of_lt hcr_lt]
        obtain ⟨hm1, hm2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop_jP).mpr hm_mul
        have hj1 : n ≡ r_i j [MOD L j] := hm1.trans cr.property.1
        have hP1 : n ≡ r' [MOD P'] := hm2.trans cr.property.2
        rw [Nat.ModEq, Nat.mod_eq_of_lt (hr_lt j)] at hj1
        rw [Nat.ModEq, Nat.mod_eq_of_lt hr'_lt] at hP1
        exact ⟨hj1, hP1⟩
  obtain ⟨r₀, hr₀_lt, hr₀_iff⟩ := hcrt univ
  refine ⟨hQ1, hQ_copW, r₀, hr₀_lt, fun n => ?_⟩
  have h1 : (∀ i : Fin k, L i ∣ W * n + b₀ + h i) ↔ ∀ i ∈ (univ : Finset (Fin k)), n % L i = r_i i := by
    constructor
    · intro hd i _; rw [← hr_iff i]; simpa [add_assoc] using hd i
    · intro hm i; have := (hr_iff i n).mpr (hm i (mem_univ i)); simpa [add_assoc] using this
  exact h1.trans (hr₀_iff n)

/-- Counting residue class `r₀ mod Q` in any interval `Ioc N₀ (N₀ + M_len)`: error `≤ 1`. -/
lemma card_Ioc_mod_approx (N₀ M_len : ℕ) {Q r₀ : ℕ} (hQ1 : 1 ≤ Q) (hr₀ : r₀ < Q) :
    |(((Ioc N₀ (N₀ + M_len)).filter (fun n => n % Q = r₀)).card : ℝ) -
      (M_len : ℝ) / (Q : ℝ)| ≤ 1 := by
  classical
  have hblock : ∀ A : ℕ, ((Ioc A (A + Q)).filter (fun n => n % Q = r₀)).card = 1 := by
    intro A
    have hinj : Set.InjOn (fun n => n % Q) (Ioc A (A + Q) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp at heq
      obtain ⟨h1a, h1b⟩ := mem_Ioc.mp hn₁
      obtain ⟨h2a, h2b⟩ := mem_Ioc.mp hn₂
      wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
      · exact (this hn₂ hn₁ heq.symm h2a h2b h1a h1b (by omega)).symm
      obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' hle).mp (show n₁ ≡ n₂ [MOD Q] from heq)
      rcases eq_or_ne t 0 with rfl | ht0
      · omega
      · exfalso
        have hge : Q ≤ n₂ - n₁ := by
          rw [ht]; exact Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero ht0)
        omega
    have himg : (Ioc A (A + Q)).image (fun n => n % Q) = range Q := by
      refine Finset.eq_of_subset_of_card_le
        (fun y hy => by obtain ⟨n, _, rfl⟩ := mem_image.mp hy; exact mem_range.mpr (Nat.mod_lt _ hQ1)) ?_
      rw [card_image_of_injOn hinj, Nat.card_Ioc, Nat.add_sub_cancel_left, card_range]
    have hr₀_mem : r₀ ∈ (Ioc A (A + Q)).image (fun n => n % Q) := himg.symm ▸ mem_range.mpr hr₀
    obtain ⟨n₀, hn₀, hmod₀⟩ := mem_image.mp hr₀_mem
    have hsing : (Ioc A (A + Q)).filter (fun n => n % Q = r₀) = {n₀} := by
      ext n
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hn, hmod⟩ => hinj hn hn₀ (hmod.trans hmod₀.symm), fun h => h ▸ ⟨hn₀, hmod₀⟩⟩
    rw [hsing, card_singleton]
  have hmult : ∀ q_b : ℕ, ((Ioc N₀ (N₀ + Q * q_b)).filter (fun n => n % Q = r₀)).card = q_b := by
    intro q_b
    induction q_b with
    | zero => simp
    | succ q_b ih =>
      have hun : Ioc N₀ (N₀ + Q * (q_b + 1)) =
          Ioc N₀ (N₀ + Q * q_b) ∪ Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + Q) := by
        rw [show N₀ + Q * (q_b + 1) = N₀ + Q * q_b + Q by ring]
        exact (Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
      have hdis : Disjoint (Ioc N₀ (N₀ + Q * q_b)) (Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + Q)) :=
        Ioc_disjoint_Ioc_of_le le_rfl
      rw [hun, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis), ih,
        hblock (N₀ + Q * q_b)]
  let q_b := M_len / Q
  let rem := M_len % Q
  have hM_eq : Q * q_b + rem = M_len := Nat.div_add_mod M_len Q
  have hrem_lt : rem < Q := Nat.mod_lt M_len hQ1
  have htail_le1 : ((Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + rem)).filter (fun n => n % Q = r₀)).card ≤ 1 := by
    have hsub : (Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + rem)).filter (fun n => n % Q = r₀) ⊆
        (Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + Q)).filter (fun n => n % Q = r₀) :=
      filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
    exact (card_le_card hsub).trans (le_of_eq (hblock (N₀ + Q * q_b)))
  have hun_all : Ioc N₀ (N₀ + M_len) =
      Ioc N₀ (N₀ + Q * q_b) ∪ Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + rem) := by
    rw [← hM_eq, ← add_assoc]
    exact (Ioc_union_Ioc_eq_Ioc (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
  have hdis_all : Disjoint (Ioc N₀ (N₀ + Q * q_b)) (Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + rem)) :=
    Ioc_disjoint_Ioc_of_le le_rfl
  have hcard_split : ((Ioc N₀ (N₀ + M_len)).filter (fun n => n % Q = r₀)).card =
      q_b + ((Ioc (N₀ + Q * q_b) (N₀ + Q * q_b + rem)).filter (fun n => n % Q = r₀)).card := by
    rw [hun_all, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis_all), hmult q_b]
  have hcard_lo : (q_b : ℝ) ≤ (((Ioc N₀ (N₀ + M_len)).filter (fun n => n % Q = r₀)).card : ℝ) := by
    rw [hcard_split]; exact_mod_cast Nat.le_add_right q_b _
  have hcard_hi : (((Ioc N₀ (N₀ + M_len)).filter (fun n => n % Q = r₀)).card : ℝ) ≤ (q_b : ℝ) + 1 := by
    rw [hcard_split]; exact_mod_cast Nat.add_le_add_left htail_le1 q_b
  have hQ_posR : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have hdiv_eq : (M_len : ℝ) / (Q : ℝ) = (q_b : ℝ) + (rem : ℝ) / (Q : ℝ) := by
    have hMc : (M_len : ℝ) = (Q : ℝ) * (q_b : ℝ) + (rem : ℝ) := by exact_mod_cast hM_eq.symm
    rw [hMc]; field_simp [hQ_posR.ne']
  have hrem_lo : 0 ≤ (rem : ℝ) / (Q : ℝ) := by positivity
  have hrem_hi : (rem : ℝ) / (Q : ℝ) ≤ 1 :=
    (div_le_one hQ_posR).mpr (by exact_mod_cast hrem_lt.le)
  rw [abs_le]
  constructor <;> linarith

/-- Remainder sum bound `∑_{d ∈ DSet} |λ(d)| ≤ M_R * (1 + log M_R)^(2^(2*k)) * Λ_base`. -/
lemma sum_abs_maynardLam_le {k M_T M_R W w : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r) (hu_le1 : ∀ r ∈ Icc 1 M_T, u r ≤ 1) :
    (∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d|) ≤
      (M_R : ℝ) * (1 + Real.log (M_R : ℝ)) ^ (2 ^ (2 * k)) *
        (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k := by
  classical
  let Λ_b : ℝ := (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  have hΛ_nn : 0 ≤ Λ_b := pow_nonneg (sum_nonneg fun b hb =>
    one_div_nonneg.mpr (hphi1_ptT b (mem_R1_set.mp hb).1.1 (mem_R1_set.mp hb).2.1 (mem_R1_set.mp hb).2.2).1.le) k
  have hprod_mem : ∀ d ∈ DSet k M_R W, (∏ i : Fin k, d i) ∈ Icc 1 M_R := by
    intro d hd
    obtain ⟨hd_box, _, hd_prod⟩ := mem_DSet.mp hd
    exact mem_Icc.mpr ⟨Finset.one_le_prod' fun i _ => (mem_R1_set.mp (Fintype.mem_piFinset.mp hd_box i)).1.1, hd_prod⟩
  have hfib_sum := Finset.sum_fiberwise_of_maps_to hprod_mem (fun d => |maynardLam k M_T M_R W u d|)
  rw [← hfib_sum]
  have hq_bd : ∀ q ∈ Icc 1 M_R,
      (∑ d ∈ (DSet k M_R W).filter (fun d => (∏ i : Fin k, d i) = q),
        |maynardLam k M_T M_R W u d|) ≤
      (M_R : ℝ) * (((q.divisors.card : ℝ) ^ (2 * k)) / (q : ℝ)) * Λ_b := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := mem_Icc.mp hq
    let F_q := (DSet k M_R W).filter (fun d => (∏ i : Fin k, d i) = q)
    have hsub_pi : F_q ⊆ Fintype.piFinset (fun _ : Fin k => q.divisors) := by
      intro d hd
      obtain ⟨_, rfl⟩ := mem_filter.mp hd
      exact Fintype.mem_piFinset.mpr fun i =>
        Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem d (mem_univ i), by omega⟩
    have hcard_Fq : (F_q.card : ℝ) ≤ (q.divisors.card : ℝ) ^ k := by
      have hc : F_q.card ≤ (Fintype.piFinset (fun _ : Fin k => q.divisors)).card := card_le_card hsub_pi
      rw [Fintype.card_piFinset_const] at hc
      exact_mod_cast hc
    have hpt_d : ∀ d ∈ F_q, |maynardLam k M_T M_R W u d| ≤ ((q.divisors.card : ℝ) ^ k) * Λ_b := by
      intro d hd
      have hdD := (mem_filter.mp hd).1
      have hdi_le : ∀ i : Fin k, ((d i).divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        intro i
        have hdi_div : d i ∈ q.divisors := Fintype.mem_piFinset.mp (hsub_pi hd) i
        have hsub_div : (d i).divisors ⊆ q.divisors := by
          intro x hx
          exact Nat.mem_divisors.mpr
            ⟨dvd_trans (Nat.mem_divisors.mp hx).1 (Nat.mem_divisors.mp hdi_div).1, by omega⟩
        exact_mod_cast card_le_card hsub_div
      calc |maynardLam k M_T M_R W u d|
          ≤ (∏ i : Fin k, ((d i).divisors.card : ℝ)) * Λ_b :=
            abs_maynardLam_le hw4 hp_dvd_W hu_nn hu_le1 hdD
        _ ≤ (∏ _i : Fin k, (q.divisors.card : ℝ)) * Λ_b :=
            mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => hdi_le i) hΛ_nn
        _ = ((q.divisors.card : ℝ) ^ k) * Λ_b := by rw [Finset.prod_const, card_fin]
    have h1_le_MR_q : (1 : ℝ) ≤ (M_R : ℝ) / (q : ℝ) :=
      (one_le_div (by exact_mod_cast hq1)).mpr (by exact_mod_cast hqM)
    calc ∑ d ∈ F_q, |maynardLam k M_T M_R W u d|
        ≤ ∑ _d ∈ F_q, ((q.divisors.card : ℝ) ^ k) * Λ_b := sum_le_sum hpt_d
      _ = (F_q.card : ℝ) * (((q.divisors.card : ℝ) ^ k) * Λ_b) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((q.divisors.card : ℝ) ^ k) * (((q.divisors.card : ℝ) ^ k) * Λ_b) :=
          mul_le_mul_of_nonneg_right hcard_Fq (by positivity)
      _ = 1 * (((q.divisors.card : ℝ) ^ (2 * k)) * Λ_b) := by
          rw [two_mul, pow_add]; ring
      _ ≤ ((M_R : ℝ) / (q : ℝ)) * (((q.divisors.card : ℝ) ^ (2 * k)) * Λ_b) :=
          mul_le_mul_of_nonneg_right h1_le_MR_q (by positivity)
      _ = (M_R : ℝ) * (((q.divisors.card : ℝ) ^ (2 * k)) / (q : ℝ)) * Λ_b := by ring
  calc ∑ q ∈ Icc 1 M_R, ∑ d ∈ (DSet k M_R W).filter (fun d => (∏ i : Fin k, d i) = q),
          |maynardLam k M_T M_R W u d|
      ≤ ∑ q ∈ Icc 1 M_R, (M_R : ℝ) * (((q.divisors.card : ℝ) ^ (2 * k)) / (q : ℝ)) * Λ_b :=
        sum_le_sum hq_bd
    _ = (M_R : ℝ) * (∑ q ∈ Icc 1 M_R, ((q.divisors.card : ℝ) ^ (2 * k)) / (q : ℝ)) * Λ_b := by
        rw [← sum_mul, ← mul_sum]
    _ ≤ (M_R : ℝ) * ((1 + Real.log (M_R : ℝ)) ^ (2 ^ (2 * k))) * Λ_b :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_divisors_pow_div_le (2 * k) M_R) (Nat.cast_nonneg _)) hΛ_nn

/-- Properties of `L i = lcm(d i, e i)` for `d, e ∈ DSet k M_R W`. -/
lemma lcm_tuple_props {k M_R W w b₀ : ℕ}
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {h : Fin k → ℕ} (hh_inj : Function.Injective h)
    (hh_lt : ∀ i, h i < w) (hb₀_cop : ∀ i, Nat.Coprime (b₀ + h i) W)
    {d e : Fin k → ℕ} (hd : d ∈ DSet k M_R W) (he : e ∈ DSet k M_R W) :
    let L : Fin k → ℕ := fun i => Nat.lcm (d i) (e i)
    (∀ i, 1 ≤ L i) ∧
      (∀ i, Nat.Coprime (L i) W) ∧
      (∏ i : Fin k, L i) ≤ M_R ^ 2 ∧
      (CrossCoprime d e → PairwiseCoprimeTuple L) ∧
      (¬ CrossCoprime d e → ∀ n : ℕ, ¬ ∀ i : Fin k, L i ∣ W * n + b₀ + h i) := by
  classical
  intro L
  obtain ⟨hd_box, hd_pair, hd_prod⟩ := mem_DSet.mp hd
  obtain ⟨he_box, he_pair, he_prod⟩ := mem_DSet.mp he
  have hd_R1 : ∀ i, d i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp hd_box i
  have he_R1 : ∀ i, e i ∈ R1_set M_R W := fun i => Fintype.mem_piFinset.mp he_box i
  have hL1 : ∀ i, 1 ≤ L i := fun i =>
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero
      (by have := (mem_R1_set.mp (hd_R1 i)).1.1; omega)
      (by have := (mem_R1_set.mp (he_R1 i)).1.1; omega))
  have hL_copW : ∀ i, Nat.Coprime (L i) W := fun i =>
    Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      ((mem_R1_set.mp (hd_R1 i)).2.2.mul_left (mem_R1_set.mp (he_R1 i)).2.2)
  have hL_prod : (∏ i : Fin k, L i) ≤ M_R ^ 2 := by
    have hle_de : ∀ i : Fin k, L i ≤ d i * e i := fun i =>
      Nat.le_of_dvd (Nat.mul_pos (mem_R1_set.mp (hd_R1 i)).1.1 (mem_R1_set.mp (he_R1 i)).1.1)
        (Nat.lcm_dvd_mul (d i) (e i))
    calc ∏ i : Fin k, L i
        ≤ ∏ i : Fin k, (d i * e i) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hle_de i
      _ = (∏ i : Fin k, d i) * (∏ i : Fin k, e i) := prod_mul_distrib
      _ ≤ M_R * M_R := Nat.mul_le_mul hd_prod he_prod
      _ = M_R ^ 2 := (sq M_R).symm
  refine ⟨hL1, hL_copW, hL_prod, ?_, ?_⟩
  · intro hcc i j hij
    exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      ((Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
          ((hd_pair i j hij).mul_right (hcc i j hij))).mul_left
        (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
          (((hcc j i hij.symm).symm).mul_right (he_pair i j hij))))
  · intro hncc n hall
    have hne : ∃ i j : Fin k, i ≠ j ∧ ¬ Nat.Coprime (d i) (e j) := by
      unfold CrossCoprime at hncc; push_neg at hncc; exact hncc
    obtain ⟨i, j, hij, hncop⟩ := hne
    let g := Nat.gcd (d i) (e j)
    have hp : g.minFac.Prime := Nat.minFac_prime hncop
    have hpi : g.minFac ∣ W * n + b₀ + h i :=
      dvd_trans (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _))
        (dvd_trans (Nat.dvd_lcm_left _ _) (hall i))
    have hpj : g.minFac ∣ W * n + b₀ + h j :=
      dvd_trans (dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _))
        (dvd_trans (Nat.dvd_lcm_right _ _) (hall j))
    let H₀ := (univ : Finset (Fin k)).image h
    have hcop_forms := (W_trick_forms_coprime (H₀ := H₀)
      (fun a ha => by obtain ⟨i', _, rfl⟩ := mem_image.mp ha; exact hh_lt i')
      hp_dvd_W
      (fun a ha => by obtain ⟨i', _, rfl⟩ := mem_image.mp ha; exact hb₀_cop i') n).2
      (h i) (mem_image_of_mem h (mem_univ i)) (h j) (mem_image_of_mem h (mem_univ j))
      (fun heq => hij (hh_inj heq))
    exact hp.not_dvd_one (hcop_forms.gcd_eq_one ▸ Nat.dvd_gcd hpi hpj)

/-- Pointwise sieve sum `W_sieve(n) = ∑_{d ∈ DSet : ∀ i, d_i ∣ W n + b₀ + h_i} λ(d)`. -/
noncomputable def sieveW (k M_T M_R W b₀ : ℕ) (h : Fin k → ℕ) (u : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (DSet k M_R W).filter (fun d => ∀ i : Fin k, d i ∣ W * n + b₀ + h i),
    maynardLam k M_T M_R W u d

/-- Physical upper bound on `S₁ = ∑_{n ∈ Ioc N₀ (5 N₀)} W_sieve(n)^2`. -/
lemma S1_upper_bound {k M_T M_R W w b₀ : ℕ}
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {h : Fin k → ℕ} (hh_inj : Function.Injective h)
    (hh_lt : ∀ i, h i < w) (hb₀_cop : ∀ i, Nat.Coprime (b₀ + h i) W)
    (u : ℕ → ℝ) (N₀ : ℕ) :
    (∑ n ∈ Ioc N₀ (5 * N₀), (sieveW k M_T M_R W b₀ h u n) ^ 2) ≤
      4 * (N₀ : ℝ) *
        (∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
          if CrossCoprime d e then
            (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
              (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))
          else 0) +
      (∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d|) ^ 2 := by
  classical
  let lam := maynardLam k M_T M_R W u
  have h5N : 5 * N₀ = N₀ + 4 * N₀ := by ring
  -- Expand `sieveW n ^ 2` and swap `n` inside `(d, e)`
  have hsq_exp : ∀ n : ℕ, (sieveW k M_T M_R W b₀ h u n) ^ 2 =
      ∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
        if ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i then lam d * lam e else 0 := by
    intro n
    unfold sieveW
    rw [sq, sum_filter, sum_mul_sum]
    refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
    have hiff : ((∀ i, d i ∣ W * n + b₀ + h i) ∧ (∀ i, e i ∣ W * n + b₀ + h i)) ↔
        (∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i) := by
      simp_rw [Nat.lcm_dvd_iff]
      exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
    by_cases h12 : (∀ i, d i ∣ W * n + b₀ + h i) ∧ (∀ i, e i ∣ W * n + b₀ + h i)
    · rw [if_pos h12.1, if_pos h12.2, if_pos (hiff.mp h12)]
    · rw [if_neg (mt hiff.mpr h12)]
      by_cases h1 : ∀ i, d i ∣ W * n + b₀ + h i
      · rw [if_neg (fun h2 => h12 ⟨h1, h2⟩), mul_zero]
      · rw [if_neg h1, zero_mul]
  have hlhs_swap : (∑ n ∈ Ioc N₀ (5 * N₀), (sieveW k M_T M_R W b₀ h u n) ^ 2) =
      ∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
        lam d * lam e *
          (((Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i)).card : ℝ) := by
    rw [h5N, sum_congr rfl fun n _ => hsq_exp n]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs_swap]
  have hpt_de : ∀ d ∈ DSet k M_R W, ∀ e ∈ DSet k M_R W,
      lam d * lam e *
          (((Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i)).card : ℝ) ≤
        4 * (N₀ : ℝ) *
          (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) +
          |lam d| * |lam e| := by
    intro d hd e he
    obtain ⟨hL1, hL_copW, _, hcc_pair, hncc_emp⟩ :=
      lcm_tuple_props hp_dvd_W hh_inj hh_lt hb₀_cop hd he
    by_cases hcc : CrossCoprime d e
    · rw [if_pos hcc]
      obtain ⟨hQ1, _, r₀, hr₀_lt, hr₀_iff⟩ := crt_linear_forms h hL1 hL_copW (hcc_pair hcc)
      have hfilt_eq : (Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i) =
          (Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => n % (∏ i, Nat.lcm (d i) (e i)) = r₀) :=
        filter_congr fun n _ => hr₀_iff n
      rw [hfilt_eq]
      have hcard := card_Ioc_mod_approx N₀ (4 * N₀) hQ1 hr₀_lt
      have hdiff : |(lam d * lam e) *
            (((Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => n % (∏ i, Nat.lcm (d i) (e i)) = r₀)).card : ℝ) -
          4 * (N₀ : ℝ) * ((lam d * lam e) / (∏ i, (Nat.lcm (d i) (e i) : ℝ)))| ≤ |lam d| * |lam e| := by
        have halg : (lam d * lam e) *
              (((Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => n % (∏ i, Nat.lcm (d i) (e i)) = r₀)).card : ℝ) -
            4 * (N₀ : ℝ) * ((lam d * lam e) / (∏ i, (Nat.lcm (d i) (e i) : ℝ))) =
            (lam d * lam e) *
              ((((Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => n % (∏ i, Nat.lcm (d i) (e i)) = r₀)).card : ℝ) -
                ((4 * N₀ : ℕ) : ℝ) / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)) := by
          push_cast; ring
        rw [halg, abs_mul, abs_mul]
        calc (|lam d| * |lam e|) * |_ - _|
            ≤ (|lam d| * |lam e|) * 1 := mul_le_mul_of_nonneg_left hcard (by positivity)
          _ = |lam d| * |lam e| := mul_one _
      linarith [(abs_le.mp hdiff).2]
    · rw [if_neg hcc]
      have hemp : (Ioc N₀ (N₀ + 4 * N₀)).filter (fun n => ∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i) = ∅ := by
        ext n; simp only [mem_filter, notMem_empty, iff_false]
        exact fun ⟨_, hall⟩ => hncc_emp hcc n hall
      rw [hemp, card_empty, Nat.cast_zero, mul_zero, mul_zero, zero_add]
      positivity
  calc ∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W, _
      ≤ ∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
          (4 * (N₀ : ℝ) *
            (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) +
            |lam d| * |lam e|) :=
        sum_le_sum fun d hd => sum_le_sum fun e he => hpt_de d hd e he
    _ = 4 * (N₀ : ℝ) *
          (∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
            if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ)) else 0) +
          (∑ d ∈ DSet k M_R W, |lam d|) ^ 2 := by
        simp_rw [sum_add_distrib, ← mul_sum]
        congr 1
        rw [sq, Finset.sum_mul]

/-- Physical lower bound on `S₂^{(m)}` via Bombieri–Vinogradov residue-class errors `E_max`. -/
lemma S2_lower_bound {k M_T M_R W w b₀ : ℕ} (hW1 : 1 ≤ W) (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {h : Fin k → ℕ} (hh_inj : Function.Injective h)
    (hh_lt : ∀ i, h i < w) (hb₀_cop : ∀ i, Nat.Coprime (b₀ + h i) W)
    {u : ℕ → ℝ} (hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r) (hu_le1 : ∀ r ∈ Icc 1 M_T, u r ≤ 1)
    {N₀ : ℕ} (hMR_lt : M_R < W * N₀)
    (m : Fin k)
    (E_max : ℝ → ℕ → ℝ)
    (hE_nn : ∀ x q, 0 ≤ E_max x q)
    (hE_bd : ∀ (x : ℕ) (q : ℕ), q ∈ Icc 1 (W * M_R ^ 2) → ∀ r : ℕ, Nat.Coprime r q →
      |(∑ p ∈ (Iic x).filter (fun p => p.Prime ∧ p % q = r % q), Real.log (p : ℝ)) -
        Chebyshev.theta (x : ℝ) / (q.totient : ℝ)| ≤ E_max (x : ℝ) q) :
    let DSet_m := (DSet k M_R W).filter (fun d => d m = 1)
    let A_m := W * N₀ + b₀ + h m
    let B_m := 5 * W * N₀ + b₀ + h m
    ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
      (∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        if CrossCoprime d e then
          (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
            (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) -
      ((∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ (2 * k)) *
        ∑ q ∈ Icc 1 (W * M_R ^ 2),
          ((q.divisors.card : ℝ) ^ (4 * k)) * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) ≤
      ∑ n ∈ (Ioc N₀ (5 * N₀)).filter (fun n => (W * n + b₀ + h m).Prime),
        Real.log ((W * n + b₀ + h m : ℕ) : ℝ) * (sieveW k M_T M_R W b₀ h u n) ^ 2 := by
  classical
  intro DSet_m A_m B_m
  let lam := maynardLam k M_T M_R W u
  let P_n := (Ioc N₀ (5 * N₀)).filter (fun n => (W * n + b₀ + h m).Prime)
  -- Step 1: On `n ∈ P_n`, `W * n + b₀ + h m > M_R` and is prime, so `d m ∣ ... ↔ d m = 1`!
  have hsieve_m : ∀ n ∈ P_n,
      sieveW k M_T M_R W b₀ h u n =
        ∑ d ∈ DSet_m.filter (fun d => ∀ i : Fin k, d i ∣ W * n + b₀ + h i), lam d := by
    intro n hn
    obtain ⟨hn_Ioc, hp_pr⟩ := mem_filter.mp hn
    have hn_gt : N₀ < n := (mem_Ioc.mp hn_Ioc).1
    have hp_gt : M_R < W * n + b₀ + h m := by
      have : W * N₀ < W * n := Nat.mul_lt_mul_of_pos_left hn_gt hW1
      omega
    unfold sieveW
    congr 1
    ext d
    simp only [DSet_m, mem_filter]
    constructor
    · rintro ⟨hdD, hall⟩
      have hd_box := (mem_DSet.mp hdD).1
      obtain ⟨⟨hdm1, hdmM⟩, _⟩ := mem_R1_set.mp (Fintype.mem_piFinset.mp hd_box m)
      rcases hp_pr.eq_one_or_self_of_dvd (d m) (hall m) with h1 | hself
      · exact ⟨⟨hdD, h1⟩, hall⟩
      · omega
    · rintro ⟨⟨hdD, _⟩, hall⟩; exact ⟨hdD, hall⟩
  -- Step 2: Expand `(sieveW n)^2` over `(d, e) ∈ DSet_m × DSet_m` and swap `n ∈ P_n` inside `(d, e)`
  have hrhs_swap : (∑ n ∈ P_n, Real.log ((W * n + b₀ + h m : ℕ) : ℝ) * (sieveW k M_T M_R W b₀ h u n) ^ 2) =
      ∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        lam d * lam e *
          ∑ n ∈ P_n.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i),
            Real.log ((W * n + b₀ + h m : ℕ) : ℝ) := by
    have hpt_n : ∀ n ∈ P_n,
        Real.log ((W * n + b₀ + h m : ℕ) : ℝ) * (sieveW k M_T M_R W b₀ h u n) ^ 2 =
          ∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
            if ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i then
              lam d * lam e * Real.log ((W * n + b₀ + h m : ℕ) : ℝ)
            else 0 := by
      intro n hn
      rw [hsieve_m n hn, sq, sum_filter, sum_mul_sum, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have hiff : ((∀ i, d i ∣ W * n + b₀ + h i) ∧ (∀ i, e i ∣ W * n + b₀ + h i)) ↔
          (∀ i, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i) := by
        simp_rw [Nat.lcm_dvd_iff]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      by_cases h12 : (∀ i, d i ∣ W * n + b₀ + h i) ∧ (∀ i, e i ∣ W * n + b₀ + h i)
      · rw [if_pos h12.1, if_pos h12.2, if_pos (hiff.mp h12)]; ring
      · rw [if_neg (mt hiff.mpr h12)]
        by_cases h1 : ∀ i, d i ∣ W * n + b₀ + h i
        · rw [if_neg (fun h2 => h12 ⟨h1, h2⟩), mul_zero, mul_zero]
        · rw [if_neg h1, zero_mul, mul_zero]
    rw [sum_congr rfl hpt_n, Finset.sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_filter, ← mul_sum]
  rw [hrhs_swap]
  -- Step 3: Approximate each `(d, e)` prime sum by `((θ(B_m) - θ(A_m)) / (φ(W) ∏ φ(L i)))` with error `E_max`
  let Q_max := W * M_R ^ 2
  let mod_q (d e : Fin k → ℕ) : ℕ := W * ∏ i : Fin k, Nat.lcm (d i) (e i)
  have hpt_de : ∀ d ∈ DSet_m, ∀ e ∈ DSet_m,
      ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
          (if CrossCoprime d e then (lam d * lam e) / (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) -
        |lam d| * |lam e| * (if CrossCoprime d e then E_max (B_m : ℝ) (mod_q d e) + E_max (A_m : ℝ) (mod_q d e) else 0) ≤
      lam d * lam e *
        ∑ n ∈ P_n.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i),
          Real.log ((W * n + b₀ + h m : ℕ) : ℝ) := by
    intro d hd e he
    have hdD := (mem_filter.mp hd).1
    have heD := (mem_filter.mp he).1
    obtain ⟨hL1, hL_copW, hL_prod, hcc_pair, hncc_emp⟩ :=
      lcm_tuple_props hp_dvd_W hh_inj hh_lt hb₀_cop hdD heD
    by_cases hcc : CrossCoprime d e
    · rw [if_pos hcc, if_pos hcc]
      let L : Fin k → ℕ := fun i => Nat.lcm (d i) (e i)
      let Q := ∏ i : Fin k, L i
      let q := W * Q
      have hq_eq : mod_q d e = q := rfl
      rw [hq_eq]
      obtain ⟨hQ1, hQ_copW, r₀, hr₀_lt, hr₀_iff⟩ := crt_linear_forms h hL1 hL_copW (hcc_pair hcc)
      have hq_mem : q ∈ Icc 1 Q_max :=
        mem_Icc.mpr ⟨Nat.mul_pos hW1 hQ1, Nat.mul_le_mul_left W hL_prod⟩
      let a₀ := W * r₀ + b₀ + h m
      -- Prove `Nat.Coprime a₀ q` using `W_trick_forms_coprime` at `n = r₀`
      have ha₀_cop : Nat.Coprime a₀ q := by
        let H₀ := (univ : Finset (Fin k)).image h
        have hw_forms := W_trick_forms_coprime (H₀ := H₀)
          (fun a ha => by obtain ⟨i', _, rfl⟩ := mem_image.mp ha; exact hh_lt i')
          hp_dvd_W
          (fun a ha => by obtain ⟨i', _, rfl⟩ := mem_image.mp ha; exact hb₀_cop i') r₀
        have hcop_aW : Nat.Coprime a₀ W := hw_forms.1 (h m) (mem_image_of_mem h (mem_univ m))
        have hr₀_dvd : ∀ i : Fin k, L i ∣ W * r₀ + b₀ + h i :=
          (hr₀_iff r₀).mpr (Nat.mod_eq_of_lt hr₀_lt)
        have hcop_aQ : Nat.Coprime a₀ Q := by
          refine Nat.coprime_prod_right_iff.mpr fun i _ => ?_
          by_cases him : i = m
          · rw [him]
            have hdm1 : d m = 1 := (mem_filter.mp hd).2
            have hem1 : e m = 1 := (mem_filter.mp he).2
            have hLm1 : L m = 1 := by dsimp [L]; rw [hdm1, hem1]; simp
            rw [hLm1]; exact Nat.coprime_one_right _
          · exact Nat.Coprime.coprime_dvd_right (hr₀_dvd i)
              (hw_forms.2 (h m) (mem_image_of_mem h (mem_univ m))
                (h i) (mem_image_of_mem h (mem_univ i)) (fun heq => him (hh_inj heq).symm))
        exact hcop_aW.mul_right hcop_aQ
      -- Exact bijection between `P_n.filter (...)` and `(Iic B_m primes ≡ a₀) \ (Iic A_m primes ≡ a₀)`
      let S_B := (Iic B_m).filter (fun p => p.Prime ∧ p % q = a₀ % q)
      let S_A := (Iic A_m).filter (fun p => p.Prime ∧ p % q = a₀ % q)
      have hSA_sub : S_A ⊆ S_B := by
        refine filter_subset_filter _ (Iic_subset_Iic.mpr ?_)
        dsimp [A_m, B_m]
        have : W * N₀ ≤ 5 * W * N₀ := by
          rw [show 5 * W * N₀ = 5 * (W * N₀) by ring]; omega
        omega
      have hsum_primes_eq :
          (∑ n ∈ P_n.filter (fun n => ∀ i : Fin k, L i ∣ W * n + b₀ + h i),
            Real.log ((W * n + b₀ + h m : ℕ) : ℝ)) =
          (∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ)) := by
        let P_nd := P_n.filter (fun n => ∀ i : Fin k, L i ∣ W * n + b₀ + h i)
        have hf_img : P_nd.image (fun n => W * n + b₀ + h m) = S_B \ S_A := by
          ext p
          simp only [mem_image, mem_sdiff, S_B, S_A, P_nd, P_n, mem_filter, mem_Iic, mem_Ioc]
          constructor
          · rintro ⟨n, ⟨⟨⟨hn1, hn2⟩, hpr⟩, hall⟩, rfl⟩
            have hnq : n % Q = r₀ := (hr₀_iff n).mp hall
            have hn_div : Q * (n / Q) + r₀ = n := by rw [← hnq]; exact Nat.div_add_mod n Q
            have hp_mod : (W * n + b₀ + h m) % q = a₀ % q := by
              have hp_eq : W * n + b₀ + h m = a₀ + (n / Q) * q := by
                calc W * n + b₀ + h m
                    = W * (Q * (n / Q) + r₀) + b₀ + h m := by rw [hn_div]
                  _ = a₀ + (n / Q) * q := by dsimp [a₀, q]; ring
              rw [hp_eq, Nat.add_mul_mod_self_right]
            refine ⟨⟨?_, hpr, hp_mod⟩, fun ⟨hleA, _⟩ => ?_⟩
            · dsimp [B_m]
              have : W * n ≤ 5 * W * N₀ := by rw [show 5 * W * N₀ = W * (5 * N₀) by ring]; exact Nat.mul_le_mul_left W hn2
              omega
            · dsimp [A_m] at hleA
              have : W * N₀ < W * n := Nat.mul_lt_mul_of_pos_left hn1 hW1
              omega
          · rintro ⟨⟨hleB, hpr, hp_mod⟩, hnotA⟩
            have hgtA : A_m < p := by
              by_contra! hleA
              exact hnotA ⟨hleA, hpr, hp_mod⟩
            have hp_ge : b₀ + h m ≤ p := by dsimp [A_m] at hgtA; omega
            have hmeq_q : p ≡ a₀ [MOD q] := hp_mod
            have hmeq_W : p ≡ b₀ + h m [MOD W] := by
              have h1 : p ≡ a₀ [MOD W] := Nat.ModEq.of_dvd ⟨Q, rfl⟩ hmeq_q
              have h2 : a₀ ≡ b₀ + h m [MOD W] := by
                dsimp [a₀]
                rw [show W * r₀ + b₀ + h m = (b₀ + h m) + r₀ * W by ring, Nat.ModEq,
                  Nat.add_mul_mod_self_right]
              exact h1.trans h2
            have hW_dvd : W ∣ p - (b₀ + h m) := (Nat.modEq_iff_dvd' hp_ge).mp hmeq_W.symm
            let n := (p - (b₀ + h m)) / W
            have hp_eq : W * n + b₀ + h m = p := by
              have hmul : W * n = p - (b₀ + h m) := Nat.mul_div_cancel' hW_dvd
              omega
            have hn1 : N₀ < n := by
              dsimp [A_m] at hgtA
              by_contra! hle
              have : W * n ≤ W * N₀ := Nat.mul_le_mul_left W hle
              omega
            have hn2 : n ≤ 5 * N₀ := by
              dsimp [B_m] at hleB
              by_contra! hgt
              have : W * (5 * N₀) < W * n := Nat.mul_lt_mul_of_pos_left hgt hW1
              have : 5 * W * N₀ < W * n := by linarith
              omega
            -- Show `n % Q = r₀` from `W * n + b₀ + h m ≡ W * r₀ + b₀ + h m [MOD W * Q]`
            have hWn_mod : W * n ≡ W * r₀ [MOD W * Q] := by
              have hm1 : W * n + (b₀ + h m) ≡ W * r₀ + (b₀ + h m) [MOD q] := by
                have hpe : W * n + (b₀ + h m) = p := by omega
                rw [hpe]; simpa [a₀, add_assoc] using hmeq_q
              exact Nat.ModEq.add_right_cancel' (b₀ + h m) hm1
            have hn_modQ : n % Q = r₀ := by
              by_cases hle_nr : r₀ ≤ n
              · have hdvd_WQ : W * Q ∣ W * n - W * r₀ :=
                  (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left W hle_nr)).mp hWn_mod.symm
                rw [← Nat.mul_sub_left_distrib] at hdvd_WQ
                have hQ_dvd : Q ∣ n - r₀ := Nat.dvd_of_mul_dvd_mul_left hW1 hdvd_WQ
                have hnr_mod : r₀ ≡ n [MOD Q] := (Nat.modEq_iff_dvd' hle_nr).mpr hQ_dvd
                rw [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] at hnr_mod
                exact hnr_mod.symm
              · have hlt_nr : n ≤ r₀ := Nat.le_of_not_ge hle_nr
                have hdvd_WQ : W * Q ∣ W * r₀ - W * n :=
                  (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left W hlt_nr)).mp hWn_mod
                rw [← Nat.mul_sub_left_distrib] at hdvd_WQ
                have hQ_dvd : Q ∣ r₀ - n := Nat.dvd_of_mul_dvd_mul_left hW1 hdvd_WQ
                have hrn_mod : n ≡ r₀ [MOD Q] := (Nat.modEq_iff_dvd' hlt_nr).mpr hQ_dvd
                rw [Nat.ModEq, Nat.mod_eq_of_lt hr₀_lt] at hrn_mod
                exact hrn_mod
            exact ⟨n, ⟨⟨⟨hn1, hn2⟩, hp_eq.symm ▸ hpr⟩, (hr₀_iff n).mpr hn_modQ⟩, hp_eq⟩
        have hinj_Wn : Set.InjOn (fun n => W * n + b₀ + h m) (P_nd : Set ℕ) :=
          fun n₁ _ n₂ _ heq => Nat.eq_of_mul_eq_mul_left hW1 (by dsimp at heq; omega)
        calc ∑ n ∈ P_nd, Real.log ((W * n + b₀ + h m : ℕ) : ℝ)
            = ∑ p ∈ P_nd.image (fun n => W * n + b₀ + h m), Real.log (p : ℝ) :=
              (Finset.sum_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj_Wn).symm
          _ = ∑ p ∈ S_B \ S_A, Real.log (p : ℝ) := by rw [hf_img]
          _ = (∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ)) :=
              Finset.sum_sdiff_eq_sub hSA_sub
      -- Compare `(∑ S_B) - (∑ S_A)` to `(θ(B_m) - θ(A_m)) / φ(q)`
      have hq_tot : (q.totient : ℝ) = (W.totient : ℝ) * ∏ i : Fin k, ((L i).totient : ℝ) := by
        dsimp [q, Q]
        rw [Nat.totient_mul hQ_copW.symm,
          totient_prod_of_pairwise_coprime (fun i _ j _ hij => hcc_pair hcc i j hij),
          Nat.cast_mul, Nat.cast_prod]
      have hB_err := hE_bd B_m q hq_mem a₀ ha₀_cop
      have hA_err := hE_bd A_m q hq_mem a₀ ha₀_cop
      have hdiff_BA :
          |((∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ))) -
            (Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (q.totient : ℝ)| ≤
          E_max (B_m : ℝ) q + E_max (A_m : ℝ) q := by
        have hrew : ((∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ))) -
            (Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (q.totient : ℝ) =
          ((∑ p ∈ S_B, Real.log (p : ℝ)) - Chebyshev.theta (B_m : ℝ) / (q.totient : ℝ)) -
          ((∑ p ∈ S_A, Real.log (p : ℝ)) - Chebyshev.theta (A_m : ℝ) / (q.totient : ℝ)) := by ring
        rw [hrew]
        exact (abs_sub _ _).trans (add_le_add hB_err hA_err)
      rw [hsum_primes_eq]
      have hprod_diff :
          |(lam d * lam e) * ((∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ))) -
            ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
              ((lam d * lam e) / (∏ i : Fin k, ((L i).totient : ℝ)))| ≤
          |lam d| * |lam e| * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) := by
        have halg : (lam d * lam e) * ((∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ))) -
            ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
              ((lam d * lam e) / (∏ i : Fin k, ((L i).totient : ℝ))) =
          (lam d * lam e) *
            (((∑ p ∈ S_B, Real.log (p : ℝ)) - (∑ p ∈ S_A, Real.log (p : ℝ))) -
              (Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (q.totient : ℝ)) := by
          rw [hq_tot]; ring
        rw [halg, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left hdiff_BA (by positivity)
      linarith [(abs_le.mp hprod_diff).1]
    · rw [if_neg hcc, if_neg hcc]
      have hemp : P_n.filter (fun n => ∀ i : Fin k, Nat.lcm (d i) (e i) ∣ W * n + b₀ + h i) = ∅ := by
        ext n; simp only [mem_filter, notMem_empty, iff_false]
        exact fun ⟨_, hall⟩ => hncc_emp hcc n hall
      rw [hemp, sum_empty]; simp
  -- Step 4: Sum `hpt_de` over `(d, e) ∈ DSet_m × DSet_m` and group the error by `q = mod_q d e ∈ Icc 1 Q_max`
  let Λ_b : ℝ := (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  have hΛ_nn : 0 ≤ Λ_b := pow_nonneg (sum_nonneg fun b hb =>
    one_div_nonneg.mpr (hphi1_ptT b (mem_R1_set.mp hb).1.1 (mem_R1_set.mp hb).2.1 (mem_R1_set.mp hb).2.2).1.le) k
  have herr_group :
      (∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        |lam d| * |lam e| *
          (if CrossCoprime d e then E_max (B_m : ℝ) (mod_q d e) + E_max (A_m : ℝ) (mod_q d e) else 0)) ≤
      (Λ_b ^ 2) * ∑ q ∈ Icc 1 Q_max,
        ((q.divisors.card : ℝ) ^ (4 * k)) * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) := by
    let P_de := (DSet_m ×ˢ DSet_m).filter (fun de => CrossCoprime de.1 de.2)
    have hrew_P : (∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        |lam d| * |lam e| *
          (if CrossCoprime d e then E_max (B_m : ℝ) (mod_q d e) + E_max (A_m : ℝ) (mod_q d e) else 0)) =
        ∑ de ∈ P_de, |lam de.1| * |lam de.2| * (E_max (B_m : ℝ) (mod_q de.1 de.2) + E_max (A_m : ℝ) (mod_q de.1 de.2)) := by
      rw [← Finset.sum_product']
      dsimp [P_de]
      rw [sum_filter]
      refine sum_congr rfl fun de _ => by split_ifs <;> ring
    rw [hrew_P]
    have hmaps_q : ∀ de ∈ P_de, mod_q de.1 de.2 ∈ Icc 1 Q_max := by
      intro de hde
      obtain ⟨hprod, _⟩ := mem_filter.mp hde
      obtain ⟨hd, he⟩ := mem_product.mp hprod
      obtain ⟨hL1, _, hL_prod, _, _⟩ :=
        lcm_tuple_props hp_dvd_W hh_inj hh_lt hb₀_cop (mem_filter.mp hd).1 (mem_filter.mp he).1
      exact mem_Icc.mpr ⟨Nat.mul_pos hW1 (Finset.one_le_prod' fun i _ => hL1 i),
        Nat.mul_le_mul_left W hL_prod⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_q]
    have hfib_q : ∀ q ∈ Icc 1 Q_max,
        (∑ de ∈ P_de.filter (fun de => mod_q de.1 de.2 = q),
          |lam de.1| * |lam de.2| * (E_max (B_m : ℝ) (mod_q de.1 de.2) + E_max (A_m : ℝ) (mod_q de.1 de.2))) ≤
        (Λ_b ^ 2) * (((q.divisors.card : ℝ) ^ (4 * k)) * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q)) := by
      intro q hq
      obtain ⟨hq1, _⟩ := mem_Icc.mp hq
      let F_q := P_de.filter (fun de => mod_q de.1 de.2 = q)
      let DivBox := Fintype.piFinset (fun _ : Fin k => q.divisors)
      have hsub_box : F_q ⊆ DivBox ×ˢ DivBox := by
        rintro ⟨d, e⟩ hde
        obtain ⟨hP_de, hq_eq⟩ := mem_filter.mp hde
        have hq0 : q ≠ 0 := by omega
        refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
        · refine Nat.mem_divisors.mpr ⟨?_, hq0⟩
          rw [← hq_eq]
          exact dvd_trans (Nat.dvd_lcm_left _ _)
            (dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin k => Nat.lcm (d j) (e j)) (mem_univ i))
              (Nat.dvd_mul_left _ W))
        · refine Nat.mem_divisors.mpr ⟨?_, hq0⟩
          rw [← hq_eq]
          exact dvd_trans (Nat.dvd_lcm_right _ _)
            (dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin k => Nat.lcm (d j) (e j)) (mem_univ i))
              (Nat.dvd_mul_left _ W))
      have hcard_Fq : (F_q.card : ℝ) ≤ (q.divisors.card : ℝ) ^ (2 * k) := by
        have hc := card_le_card hsub_box
        rw [card_product, Fintype.card_piFinset_const, ← pow_add, ← two_mul] at hc
        exact_mod_cast hc
      have hpt_fq : ∀ de ∈ F_q,
          |lam de.1| * |lam de.2| * (E_max (B_m : ℝ) (mod_q de.1 de.2) + E_max (A_m : ℝ) (mod_q de.1 de.2)) ≤
          (Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) := by
        rintro ⟨d, e⟩ hde
        obtain ⟨hP, hq_eq⟩ := mem_filter.mp hde
        obtain ⟨hd, he⟩ := mem_product.mp (mem_filter.mp hP).1
        have hdD := (mem_filter.mp hd).1
        have heD := (mem_filter.mp he).1
        obtain ⟨hd_div, he_div⟩ := mem_product.mp (hsub_box hde)
        have htau_d : (∏ i : Fin k, ((d i).divisors.card : ℝ)) ≤ (q.divisors.card : ℝ) ^ k := by
          calc (∏ i : Fin k, ((d i).divisors.card : ℝ))
              ≤ ∏ _i : Fin k, (q.divisors.card : ℝ) := by
                refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
                have hi := Fintype.mem_piFinset.mp hd_div i
                exact_mod_cast card_le_card (fun x hx => Nat.mem_divisors.mpr
                  ⟨dvd_trans (Nat.mem_divisors.mp hx).1 (Nat.mem_divisors.mp hi).1, by omega⟩)
            _ = (q.divisors.card : ℝ) ^ k := by rw [Finset.prod_const, card_fin]
        have htau_e : (∏ i : Fin k, ((e i).divisors.card : ℝ)) ≤ (q.divisors.card : ℝ) ^ k := by
          calc (∏ i : Fin k, ((e i).divisors.card : ℝ))
              ≤ ∏ _i : Fin k, (q.divisors.card : ℝ) := by
                refine prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
                have hi := Fintype.mem_piFinset.mp he_div i
                exact_mod_cast card_le_card (fun x hx => Nat.mem_divisors.mpr
                  ⟨dvd_trans (Nat.mem_divisors.mp hx).1 (Nat.mem_divisors.mp hi).1, by omega⟩)
            _ = (q.divisors.card : ℝ) ^ k := by rw [Finset.prod_const, card_fin]
        have hlam_d := (abs_maynardLam_le hw4 hp_dvd_W hu_nn hu_le1 hdD).trans
          (mul_le_mul_of_nonneg_right htau_d hΛ_nn)
        have hlam_e := (abs_maynardLam_le hw4 hp_dvd_W hu_nn hu_le1 heD).trans
          (mul_le_mul_of_nonneg_right htau_e hΛ_nn)
        have hlam_de : |lam d| * |lam e| ≤ (Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) := by
          calc |lam d| * |lam e|
              ≤ (((q.divisors.card : ℝ) ^ k) * Λ_b) * (((q.divisors.card : ℝ) ^ k) * Λ_b) :=
                mul_le_mul hlam_d hlam_e (abs_nonneg _) (by positivity)
            _ = (Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) := by
                rw [two_mul, pow_add]; ring
        rw [hq_eq]
        exact mul_le_mul_of_nonneg_right hlam_de (add_nonneg (hE_nn _ _) (hE_nn _ _))
      calc ∑ de ∈ F_q, _
          ≤ ∑ _de ∈ F_q, (Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) *
              (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) := sum_le_sum hpt_fq
        _ = (F_q.card : ℝ) * ((Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) *
              (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((q.divisors.card : ℝ) ^ (2 * k)) *
              ((Λ_b ^ 2) * ((q.divisors.card : ℝ) ^ (2 * k)) *
                (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q)) :=
            mul_le_mul_of_nonneg_right hcard_Fq
              (mul_nonneg (by positivity) (add_nonneg (hE_nn _ _) (hE_nn _ _)))
        _ = (Λ_b ^ 2) * (((q.divisors.card : ℝ) ^ (4 * k)) * (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q)) := by
            have h4k : 4 * k = 2 * k + 2 * k := by ring
            rw [h4k, pow_add]; ring
    calc ∑ q ∈ Icc 1 Q_max, _
        ≤ ∑ q ∈ Icc 1 Q_max, (Λ_b ^ 2) * (((q.divisors.card : ℝ) ^ (4 * k)) *
            (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q)) := sum_le_sum hfib_q
      _ = (Λ_b ^ 2) * ∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) *
            (E_max (B_m : ℝ) q + E_max (A_m : ℝ) q) := by rw [← mul_sum]
  have hsum_de := sum_le_sum fun d hd => sum_le_sum fun e he => hpt_de d hd e he
  simp_rw [sum_sub_distrib, ← mul_sum] at hsum_de
  have hΛ2_eq : Λ_b ^ 2 = (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ (2 * k) := by
    dsimp [Λ_b]; rw [← pow_mul, mul_comm]
  rw [← hΛ2_eq]
  linarith [hsum_de, herr_group]

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 3b: Markov Concentration & Good-Set Lower Bound on `Σ₂^{(m)}`
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-- Elementary upper bound `exp z ≤ 1 + 2 * z` for `0 ≤ z ≤ 1 / 2`. -/
lemma exp_le_one_add_two_mul {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1 / 2) :
    Real.exp z ≤ 1 + 2 * z := by
  have h1 := Real.add_one_le_exp (-z)
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp z := Real.exp_pos z
  have h2 : (1 - z) * Real.exp z ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right (by linarith : 1 - z ≤ (Real.exp z)⁻¹) hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at hm
  have h3 : 1 ≤ (1 - z) * (1 + 2 * z) := by nlinarith
  have h4 : (1 - z) * Real.exp z ≤ (1 - z) * (1 + 2 * z) := h2.trans h3
  exact le_of_mul_le_mul_left h4 (by linarith)

/-- Convergent tail `∑_{p ≤ M, p > w} 1 / (p - 2)^2 ≤ 1 / (w - 3)` for `4 ≤ w`. -/
lemma sum_primes_gt_w_inv_sub_two_sq_le (M : ℕ) {w : ℕ} (hw4 : 4 ≤ w) :
    (∑ p ∈ (Nat.primesLE M).filter (fun p => w < p), 1 / ((p : ℝ) - 2) ^ 2) ≤
      1 / ((w - 3 : ℕ) : ℝ) := by
  classical
  let P_gt := (Nat.primesLE M).filter (fun p => w < p)
  let Q_sh := P_gt.image (fun p => p - 2)
  have hinj_sh : Set.InjOn (fun p => p - 2) (P_gt : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ h
    have h1 : w < p₁ := (mem_filter.mp hp₁).2
    have h2 : w < p₂ := (mem_filter.mp hp₂).2
    change p₁ - 2 = p₂ - 2 at h
    omega
  have hrew_Q : (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) = ∑ n ∈ Q_sh, 1 / (n : ℝ) ^ 2 := by
    dsimp [Q_sh]
    rw [sum_image hinj_sh]
    refine sum_congr rfl fun p hp => ?_
    have hwp : w < p := (mem_filter.mp hp).2
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [hrew_Q]
  by_cases hemp : Q_sh = ∅
  · rw [hemp, sum_empty]
    have hw3_pos : (0 : ℝ) < ((w - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - 3 by omega)
    positivity
  · let K_top := Q_sh.sup id + 1
    have hsub_Ico : Q_sh ⊆ Ico (w - 1) K_top := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      have hwp : w < p := (mem_filter.mp hp).2
      have hsup : p - 2 ≤ Q_sh.sup id := Finset.le_sup (f := id) hn
      exact mem_Ico.mpr ⟨by omega, by dsimp [K_top]; omega⟩
    have hstep_sq : ∀ n ∈ Ico (w - 1) K_top,
        1 / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
      intro n hn
      have hwn : w - 1 ≤ n := (mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hnm1_eq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hrhs : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n - 1 : ℕ) : ℝ) * (n : ℝ)) := by
        field_simp [hn_pos.ne', hnm1_pos.ne']; rw [hnm1_eq]; ring
      rw [hrhs]
      refine one_div_le_one_div_of_le (mul_pos hnm1_pos hn_pos) ?_
      rw [hnm1_eq]; nlinarith
    have hw1_le_K : w - 1 ≤ K_top := by
      obtain ⟨n, hn⟩ := nonempty_iff_ne_empty.mpr hemp
      exact (mem_Ico.mp (hsub_Ico hn)).1.trans (mem_Ico.mp (hsub_Ico hn)).2.le
    calc ∑ n ∈ Q_sh, 1 / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Ico (w - 1) K_top, 1 / (n : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Ico (w - 1) K_top, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := sum_le_sum hstep_sq
      _ = 1 / ((w - 2 : ℕ) : ℝ) - 1 / ((K_top - 1 : ℕ) : ℝ) := by
          have hbij_t : ∑ n ∈ Ico (w - 1) K_top, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
              ∑ m ∈ Ico (w - 2) (K_top - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
            refine sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
            · intro n hn; have := mem_Ico.mp hn; exact mem_Ico.mpr ⟨by omega, by omega⟩
            · intro n₁ h1 n₂ h2 h; have := mem_Ico.mp h1; have := mem_Ico.mp h2; omega
            · intro m hm; have := mem_Ico.mp hm; exact ⟨m + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn; have := mem_Ico.mp hn; rw [show n - 1 + 1 = n by omega]
          rw [hbij_t]
          have ha1 : 1 ≤ w - 2 := by omega
          have hab : w - 2 ≤ K_top - 1 := by omega
          have h1 := sum_Ico_sub_succ (fun m : ℕ => 1 / (m : ℝ)) (ha1.trans hab)
          have h2 := sum_Ico_sub_succ (fun m : ℕ => 1 / (m : ℝ)) ha1
          have hun : Ico 1 (K_top - 1) = Ico 1 (w - 2) ∪ Ico (w - 2) (K_top - 1) :=
            (Ico_union_Ico_eq_Ico ha1 hab).symm
          have hdis : Disjoint (Ico 1 (w - 2)) (Ico (w - 2) (K_top - 1)) :=
            Ico_disjoint_Ico_consecutive _ _ _
          rw [hun, sum_union hdis] at h1
          linarith
      _ ≤ 1 / ((w - 2 : ℕ) : ℝ) := sub_le_self _ (by positivity)
      _ ≤ 1 / ((w - 3 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by exact_mod_cast (show 0 < w - 3 by omega))
            (by exact_mod_cast (show w - 3 ≤ w - 2 by omega))

/-- Total mass of `∏_{i ≠ m} wt(r i)` over `Box_m(k, M, W, m)`. -/
lemma sum_Box_m_prod {k M W : ℕ} (wt : ℕ → ℝ) (m : Fin k) :
    (∑ r ∈ Box_m k M W m, ∏ i ∈ univ.erase m, wt (r i)) =
      (∑ x ∈ R1_set M W, wt x) ^ (k - 1) := by
  classical
  let g (i : Fin k) (x : ℕ) : ℝ := if i = m then 1 else wt x
  have heq : ∀ r ∈ Box_m k M W m, (∏ i ∈ univ.erase m, wt (r i)) = ∏ i : Fin k, g i (r i) := by
    intro r _
    rw [← Finset.mul_prod_erase univ (fun i => g i (r i)) (mem_univ m)]
    dsimp [g]; rw [if_pos rfl, one_mul]
    exact prod_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi)]
  rw [sum_congr rfl heq]
  dsimp [Box_m]
  rw [sum_piFinset_prod, ← Finset.mul_prod_erase univ _ (mem_univ m)]
  have hm : (∑ x ∈ if m = m then ({1} : Finset ℕ) else R1_set M W, g m x) = 1 := by simp [g]
  rw [hm, one_mul]
  have her : ∀ i ∈ univ.erase m,
      (∑ x ∈ if i = m then ({1} : Finset ℕ) else R1_set M W, g i x) = ∑ x ∈ R1_set M W, wt x := by
    intro i hi
    have him : i ≠ m := ne_of_mem_erase hi
    rw [if_neg him]; exact sum_congr rfl fun x _ => by dsimp [g]; rw [if_neg him]
  rw [prod_congr rfl her, Finset.prod_const, card_erase_of_mem (mem_univ m), card_fin]

/-- 1-coordinate marginal expectation over `Box_m(k, M, W, m)` (`2 ≤ k`). -/
lemma sum_Box_m_one_coord {k M W : ℕ} (_hk2 : 2 ≤ k) (wt f : ℕ → ℝ)
    {m i₀ : Fin k} (hi₀ : i₀ ∈ univ.erase m) :
    (∑ r ∈ Box_m k M W m, f (r i₀) * ∏ i ∈ univ.erase m, wt (r i)) =
      (∑ x ∈ R1_set M W, f x * wt x) * (∑ x ∈ R1_set M W, wt x) ^ (k - 2) := by
  classical
  have hi₀m : i₀ ≠ m := ne_of_mem_erase hi₀
  let g (i : Fin k) (x : ℕ) : ℝ :=
    if i = m then 1 else if i = i₀ then f x * wt x else wt x
  have heq : ∀ r ∈ Box_m k M W m,
      f (r i₀) * (∏ i ∈ univ.erase m, wt (r i)) = ∏ i : Fin k, g i (r i) := by
    intro r _
    rw [← Finset.mul_prod_erase (univ.erase m) (fun i => wt (r i)) hi₀, ← mul_assoc]
    rw [← Finset.mul_prod_erase univ (fun i => g i (r i)) (mem_univ m),
      ← Finset.mul_prod_erase (univ.erase m) (fun i => g i (r i)) hi₀]
    dsimp [g]; rw [if_pos rfl, one_mul, if_neg hi₀m, if_pos rfl]
    congr 1
    exact prod_congr rfl fun i hi => by
      have h1 : i ≠ i₀ := (mem_erase.mp hi).1
      have h2 : i ≠ m := ne_of_mem_erase (mem_erase.mp hi).2
      rw [if_neg h2, if_neg h1]
  rw [sum_congr rfl heq]
  dsimp [Box_m]
  rw [sum_piFinset_prod, ← Finset.mul_prod_erase univ _ (mem_univ m),
    ← Finset.mul_prod_erase (univ.erase m) _ hi₀]
  have hm : (∑ x ∈ if m = m then ({1} : Finset ℕ) else R1_set M W, g m x) = 1 := by simp [g]
  have hi₀_s : (∑ x ∈ if i₀ = m then ({1} : Finset ℕ) else R1_set M W, g i₀ x) =
      ∑ x ∈ R1_set M W, f x * wt x := by
    rw [if_neg hi₀m]; exact sum_congr rfl fun x _ => by dsimp [g]; rw [if_neg hi₀m, if_pos rfl]
  have her : ∀ i ∈ (univ.erase m).erase i₀,
      (∑ x ∈ if i = m then ({1} : Finset ℕ) else R1_set M W, g i x) = ∑ x ∈ R1_set M W, wt x := by
    intro i hi
    have h1 : i ≠ i₀ := (mem_erase.mp hi).1
    have h2 : i ≠ m := ne_of_mem_erase (mem_erase.mp hi).2
    rw [if_neg h2]; exact sum_congr rfl fun x _ => by dsimp [g]; rw [if_neg h2, if_neg h1]
  have hcard : ((univ.erase m).erase i₀).card = k - 2 := by
    rw [card_erase_of_mem hi₀, card_erase_of_mem (mem_univ m), card_fin]; omega
  rw [hm, one_mul, hi₀_s, prod_congr rfl her, Finset.prod_const, hcard]

/-- 2-coordinate divisibility marginal over `Box_m(k, M, W, m)` (`3 ≤ k`). -/
lemma sum_Box_m_two_coords {k M W : ℕ} (_hk3 : 3 ≤ k) (wt : ℕ → ℝ) (p : ℕ)
    {m i₀ j₀ : Fin k} (hi₀ : i₀ ∈ univ.erase m) (hj₀ : j₀ ∈ (univ.erase m).erase i₀) :
    (∑ r ∈ Box_m k M W m, if p ∣ r i₀ ∧ p ∣ r j₀ then ∏ i ∈ univ.erase m, wt (r i) else 0) =
      ((∑ x ∈ (R1_set M W).filter (fun x => p ∣ x), wt x) ^ 2) *
        (∑ x ∈ R1_set M W, wt x) ^ (k - 3) := by
  classical
  have hi₀m : i₀ ≠ m := ne_of_mem_erase hi₀
  have hj₀i₀ : j₀ ≠ i₀ := (mem_erase.mp hj₀).1
  have hj₀m : j₀ ≠ m := ne_of_mem_erase (mem_erase.mp hj₀).2
  let g (i : Fin k) (x : ℕ) : ℝ :=
    if i = m then 1 else if i = i₀ ∨ i = j₀ then (if p ∣ x then wt x else 0) else wt x
  have heq : ∀ r ∈ Box_m k M W m,
      (if p ∣ r i₀ ∧ p ∣ r j₀ then ∏ i ∈ univ.erase m, wt (r i) else 0) =
        ∏ i : Fin k, g i (r i) := by
    intro r _
    rw [← Finset.mul_prod_erase univ (fun i => g i (r i)) (mem_univ m),
      ← Finset.mul_prod_erase (univ.erase m) (fun i => g i (r i)) hi₀,
      ← Finset.mul_prod_erase ((univ.erase m).erase i₀) (fun i => g i (r i)) hj₀]
    dsimp [g]
    rw [if_pos rfl, one_mul, if_neg hi₀m, if_pos (Or.inl rfl), if_neg hj₀m, if_pos (Or.inr rfl)]
    have hrest : (∏ x ∈ ((univ.erase m).erase i₀).erase j₀,
        if x = m then 1 else if x = i₀ ∨ x = j₀ then if p ∣ r x then wt (r x) else 0 else wt (r x)) =
        ∏ x ∈ ((univ.erase m).erase i₀).erase j₀, wt (r x) := by
      refine prod_congr rfl fun i hi => ?_
      have h1 : i ≠ j₀ := (mem_erase.mp hi).1
      have h2 : i ≠ i₀ := (mem_erase.mp (mem_erase.mp hi).2).1
      have h3 : i ≠ m := ne_of_mem_erase (mem_erase.mp (mem_erase.mp hi).2).2
      rw [if_neg h3, if_neg (by rintro (rfl | rfl); exact h2 rfl; exact h1 rfl)]
    rw [hrest]
    have hfull_er : ∏ i ∈ univ.erase m, wt (r i) =
        wt (r i₀) * (wt (r j₀) * ∏ x ∈ ((univ.erase m).erase i₀).erase j₀, wt (r x)) := by
      rw [← Finset.mul_prod_erase (univ.erase m) (fun i => wt (r i)) hi₀,
        ← Finset.mul_prod_erase ((univ.erase m).erase i₀) (fun i => wt (r i)) hj₀]
    by_cases hp12 : p ∣ r i₀ ∧ p ∣ r j₀
    · rw [if_pos hp12, if_pos hp12.1, if_pos hp12.2, hfull_er]
    · rw [if_neg hp12]
      by_cases hp1 : p ∣ r i₀
      · rw [if_neg (fun hp2 => hp12 ⟨hp1, hp2⟩), zero_mul, mul_zero]
      · rw [if_neg hp1, zero_mul]
  rw [sum_congr rfl heq]
  dsimp [Box_m]
  rw [sum_piFinset_prod, ← Finset.mul_prod_erase univ _ (mem_univ m),
    ← Finset.mul_prod_erase (univ.erase m) _ hi₀,
    ← Finset.mul_prod_erase ((univ.erase m).erase i₀) _ hj₀]
  have hm_s : (∑ x ∈ if m = m then ({1} : Finset ℕ) else R1_set M W, g m x) = 1 := by simp [g]
  have hi₀_s : (∑ x ∈ if i₀ = m then ({1} : Finset ℕ) else R1_set M W, g i₀ x) =
      ∑ x ∈ (R1_set M W).filter (fun x => p ∣ x), wt x := by
    rw [if_neg hi₀m, sum_filter]; exact sum_congr rfl fun x _ => by dsimp [g]; rw [if_neg hi₀m, if_pos (Or.inl rfl)]
  have hj₀_s : (∑ x ∈ if j₀ = m then ({1} : Finset ℕ) else R1_set M W, g j₀ x) =
      ∑ x ∈ (R1_set M W).filter (fun x => p ∣ x), wt x := by
    rw [if_neg hj₀m, sum_filter]; exact sum_congr rfl fun x _ => by dsimp [g]; rw [if_neg hj₀m, if_pos (Or.inr rfl)]
  have her : ∀ i ∈ ((univ.erase m).erase i₀).erase j₀,
      (∑ x ∈ if i = m then ({1} : Finset ℕ) else R1_set M W, g i x) = ∑ x ∈ R1_set M W, wt x := by
    intro i hi
    have h1 : i ≠ j₀ := (mem_erase.mp hi).1
    have h2 : i ≠ i₀ := (mem_erase.mp (mem_erase.mp hi).2).1
    have h3 : i ≠ m := ne_of_mem_erase (mem_erase.mp (mem_erase.mp hi).2).2
    rw [if_neg h3]
    exact sum_congr rfl fun x _ => by
      dsimp [g]; rw [if_neg h3, if_neg (by rintro (rfl | rfl); exact h2 rfl; exact h1 rfl)]
  have hcard : (((univ.erase m).erase i₀).erase j₀).card = k - 3 := by
    rw [card_erase_of_mem hj₀, card_erase_of_mem hi₀, card_erase_of_mem (mem_univ m), card_fin]; omega
  rw [hm_s, one_mul, hi₀_s, hj₀_s, prod_congr rfl her, Finset.prod_const, hcard, sq, mul_assoc]

/-- Pointwise `φ₁`-weighted logarithmic integral bound `J̃_log ≤ (1 / β) * J̃₁`. -/
lemma Jtilde_log_le_inv_beta_mul_Jtilde1 {W w M : ℕ} (hw4 : 4 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) {β : ℝ} (hβ : 0 < β) :
    (∑ r ∈ R1_set M W,
        Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2 / phi1 r)) ≤
      (1 / β) * ∑ r ∈ R1_set M W, (1 + β * Real.log (r : ℝ))⁻¹ / phi1 r := by
  have hphi1_pt := (tail_sqfree_phi1_sq_sum_le (M := M) hw4 hp_dvd_W).1
  rw [mul_sum]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨⟨hr1, _⟩, hrsq, hrcop⟩ := mem_R1_set.mp hr
  have hp_pos : 0 < phi1 r := (hphi1_pt r hr1 hrsq hrcop).1
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
  have hd_pos : 0 < 1 + β * Real.log (r : ℝ) := by positivity
  have hpt : Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2) ≤
      (1 / β) * (1 + β * Real.log (r : ℝ))⁻¹ := by
    have h1 : β * Real.log (r : ℝ) ≤ 1 + β * Real.log (r : ℝ) := by linarith
    calc Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2)
        = (1 / β) * ((β * Real.log (r : ℝ)) / (1 + β * Real.log (r : ℝ))) *
            (1 + β * Real.log (r : ℝ))⁻¹ := by
          rw [sq]; field_simp [hβ.ne', hd_pos.ne']
      _ ≤ (1 / β) * 1 * (1 + β * Real.log (r : ℝ))⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left ((div_le_one hd_pos).mpr h1) (by positivity)
      _ = (1 / β) * (1 + β * Real.log (r : ℝ))⁻¹ := by ring
  calc Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2 / phi1 r)
      = (Real.log (r : ℝ) * (((1 + β * Real.log (r : ℝ))⁻¹) ^ 2)) / phi1 r := by ring
    _ ≤ ((1 / β) * (1 + β * Real.log (r : ℝ))⁻¹) / phi1 r :=
        div_le_div_of_nonneg_right hpt hp_pos.le
    _ = (1 / β) * ((1 + β * Real.log (r : ℝ))⁻¹ / phi1 r) := by ring

set_option maxHeartbeats 4000000 in
/-- Markov Good-Set lower bound on `Σ₂^{(m)}` for heavy-tailed weight `u(r) = (1 + β log r)⁻¹`. -/
lemma sigma2_heavy_tail_ge {k W w : ℕ} (hk200 : 200 ≤ k) (hW1 : 1 ≤ W)
    (hw_ge : 100 * k ^ 3 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W)
    {R : ℝ} (hR_ge2 : 2 ≤ R)
    (hRT_ge : let T₀ := 1 / (8 * Real.log (k : ℝ))
              4 ≤ R ^ (T₀ / 2))
    (hL_large : let B := 8 * (k : ℝ) * Real.log (k : ℝ)
                (20 * B * (7200 * (W : ℝ) + 2402)) / ((W.totient : ℝ) / (W : ℝ)) ≤ Real.log R)
    (m : Fin k) :
    let L := Real.log R
    let B := 8 * (k : ℝ) * Real.log (k : ℝ)
    let T₀ := 1 / (8 * Real.log (k : ℝ))
    let β := B / L
    let M_T := ⌊R ^ T₀⌋₊
    let M_R := ⌊R⌋₊
    let u (r : ℕ) : ℝ := (1 + β * Real.log (r : ℝ))⁻¹
    let DSet_m := (DSet k M_R W).filter (fun d => d m = 1)
    let J1_t := ∑ r₀ ∈ R1_set M_T W, u r₀ / phi1 r₀
    let J2_t := ∑ r₀ ∈ R1_set M_T W, (u r₀) ^ 2 / phi1 r₀
    (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) ≤
      (∑ d ∈ DSet_m, ∑ e ∈ DSet_m,
        if CrossCoprime d e then
          (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
            (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) ∧
      ((W.totient : ℝ) / (W : ℝ)) * (1 / (4 * β)) * Real.log (k : ℝ) ≤ J1_t ∧
      J2_t ≤ 2 * ((W.totient : ℝ) / (W : ℝ)) * (1 / β) ∧
      1 ≤ J2_t := by
  classical
  intro L B T₀ β M_T M_R u DSet_m J1_t J2_t
  have hw4 : 4 ≤ w := by
    have : 100 * 200 ^ 3 ≤ w := le_trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hk200 3)) hw_ge
    omega
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have hkR : (200 : ℝ) ≤ k := by exact_mod_cast hk200
  have hk_posR : (0 : ℝ) < k := by linarith
  have hlog2 := half_le_log_two
  have hlogk_ge3 : 3 ≤ Real.log (k : ℝ) := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) := by norm_num; linarith
    have hl := Real.log_le_log (by positivity) h64
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₀_le : T₀ ≤ 1 / 24 := by
    dsimp [T₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBT₀ : B * T₀ = (k : ℝ) := by dsimp [B, T₀]; field_simp [(show Real.log (k : ℝ) ≠ 0 by linarith)]
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 / 2)
    (hlog2.trans (Real.log_le_log (by norm_num) hR_ge2))
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hRT2_ge4 : 4 ≤ R ^ (T₀ / 2) := hRT_ge
  have hRT_eq_sq : (R ^ (T₀ / 2)) ^ (2 : ℕ) = R ^ T₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; ring
  have hRT_ge16 : 16 ≤ R ^ T₀ := by rw [← hRT_eq_sq]; nlinarith
  have hMT_ge16 : 16 ≤ M_T := Nat.le_floor hRT_ge16
  have hMT1 : 1 ≤ M_T := by omega
  have hMT_le_RT : (M_T : ℝ) ≤ R ^ T₀ := Nat.floor_le (by positivity)
  have hRT2_le_MT : R ^ (T₀ / 2) ≤ (M_T : ℝ) := by
    have hlt := Nat.lt_floor_add_one (R ^ T₀)
    have : R ^ (T₀ / 2) + 1 ≤ R ^ T₀ := by rw [← hRT_eq_sq]; nlinarith
    dsimp [M_T]; linarith
  have hRT_le_R : R ^ T₀ ≤ R := by
    calc R ^ T₀ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = R := Real.rpow_one R
  have hMT_le_MR : M_T ≤ M_R := Nat.floor_mono hRT_le_R
  have hMR_le_R : (M_R : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hlogMT_hi : Real.log (M_T : ℝ) ≤ T₀ * L := by
    calc Real.log (M_T : ℝ) ≤ Real.log (R ^ T₀) :=
          Real.log_le_log (by exact_mod_cast hMT1) hMT_le_RT
      _ = T₀ * L := Real.log_rpow (by linarith : 0 < R) T₀
  have hlogMT_lo : (T₀ / 2) * L ≤ Real.log (M_T : ℝ) := by
    calc (T₀ / 2) * L = Real.log (R ^ (T₀ / 2)) := (Real.log_rpow (by linarith : 0 < R) (T₀ / 2)).symm
      _ ≤ Real.log (M_T : ℝ) := Real.log_le_log (by positivity) hRT2_le_MT
  have hβlog_hi : β * Real.log (M_T : ℝ) ≤ (k : ℝ) := by
    calc β * Real.log (M_T : ℝ) ≤ (B / L) * (T₀ * L) :=
          mul_le_mul_of_nonneg_left hlogMT_hi hβ_pos.le
      _ = B * T₀ := by field_simp [hL_pos.ne']
      _ = (k : ℝ) := hBT₀
  have hβlog_lo : (k : ℝ) / 2 ≤ β * Real.log (M_T : ℝ) := by
    calc (k : ℝ) / 2 = (B * T₀) / 2 := by rw [hBT₀]
      _ = (B / L) * ((T₀ / 2) * L) := by field_simp [hL_pos.ne']
      _ ≤ β * Real.log (M_T : ℝ) := mul_le_mul_of_nonneg_left hlogMT_lo hβ_pos.le
  have hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r := fun r hr => by
    dsimp [u]
    have hl : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hr).1)
    exact inv_nonneg.mpr (by positivity)
  have hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M_T → u r₂ ≤ u r₁ := fun r₁ r₂ hr1 h12 _ => by
    dsimp [u]
    have hl1 : 0 ≤ Real.log (r₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
    have hl12 : Real.log (r₁ : ℝ) ≤ Real.log (r₂ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast h12)
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hu2_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ (u r) ^ 2 := fun r _ => sq_nonneg _
  have hu2_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M_T → (u r₂) ^ 2 ≤ (u r₁) ^ 2 :=
    fun r₁ r₂ hr1 h12 hr2 =>
      pow_le_pow_left₀ (hu_nn r₂ (mem_Icc.mpr ⟨hr1.trans h12, hr2⟩)) (hu_anti r₁ r₂ hr1 h12 hr2) 2
  let c_W : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < c_W := div_pos (by exact_mod_cast Nat.totient_pos.mpr hW1) (by exact_mod_cast hW1)
  let C_W : ℝ := 7200 * (W : ℝ) + 2402
  have hCW_le : C_W ≤ (1 / 20) * c_W * (1 / β) := by
    have hL : (20 * B * C_W) / c_W ≤ L := hL_large
    have h1 : 20 * B * C_W ≤ L * c_W := (div_le_iff₀ hcW_pos).mp hL
    have h2 : C_W ≤ (L / B) * c_W / 20 := by
      rw [le_div_iff₀ (by norm_num), div_mul_eq_mul_div, le_div_iff₀ hB_pos]
      linarith
    have hinvβ : 1 / β = L / B := by dsimp [β]; rw [one_div_div]
    rw [hinvβ]; linarith
  have hw3_ge : (99 * (k : ℝ) ^ 3 : ℝ) ≤ ((w - 3 : ℕ) : ℝ) := by
    have h1 : 99 * k ^ 3 + 3 ≤ 100 * k ^ 3 := by
      have : 3 ≤ k ^ 3 := le_trans (by norm_num : 3 ≤ 200 ^ 3) (Nat.pow_le_pow_left hk200 3)
      omega
    have h2 : 99 * k ^ 3 ≤ w - 3 := by omega
    exact_mod_cast h2
  have hw3_pos : (0 : ℝ) < ((w - 3 : ℕ) : ℝ) := by
    have : (0 : ℝ) < 99 * (k : ℝ) ^ 3 := by positivity
    linarith
  have hexp_w_le : Real.exp (1 / ((w - 3 : ℕ) : ℝ)) ≤ 11 / 10 := by
    have hz_le : 1 / ((w - 3 : ℕ) : ℝ) ≤ 1 / 20 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (20 : ℝ) ≤ 99 * (200 : ℝ) ^ 3 := by norm_num
      have : 99 * (200 : ℝ) ^ 3 ≤ 99 * (k : ℝ) ^ 3 := by gcongr
      linarith
    have hex := exp_le_one_add_two_mul (by positivity) (hz_le.trans (by norm_num))
    linarith
  have hJ1_raw := J1_approx hW1 hMT1 hβ_pos
  have hJ2_raw := J2_approx hW1 hMT1 hβ_pos
  have hJ1_sand := sum_R1_div_phi1_bounds hW1 hw4 hp_dvd_W hu_nn hu_anti
  have hJ2_sand := sum_R1_div_phi1_bounds hW1 hw4 hp_dvd_W hu2_nn hu2_anti
  change |(∑ r ∈ R1_set M_T W, u r / (r.totient : ℝ)) -
      c_W * ((1 / β) * Real.log (1 + β * Real.log (M_T : ℝ)))| ≤ C_W at hJ1_raw
  change |(∑ r ∈ R1_set M_T W, (u r) ^ 2 / (r.totient : ℝ)) -
      c_W * ((1 / β) * (1 - (1 + β * Real.log (M_T : ℝ))⁻¹))| ≤ C_W at hJ2_raw
  have hlog1β_hi : Real.log (1 + β * Real.log (M_T : ℝ)) ≤ 2 * Real.log (k : ℝ) := by
    have hsq : 1 + β * Real.log (M_T : ℝ) ≤ (k : ℝ) ^ (2 : ℕ) := by nlinarith
    have hl := Real.log_le_log (by linarith) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog1β_lo : (1 / 2 : ℝ) * Real.log (k : ℝ) ≤ Real.log (1 + β * Real.log (M_T : ℝ)) := by
    have hsq : (k : ℝ) ≤ (1 + β * Real.log (M_T : ℝ)) ^ (2 : ℕ) := by nlinarith
    have hl := Real.log_le_log hk_posR hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hl
    linarith
  have hinv1β_le : (1 + β * Real.log (M_T : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hJ1_lo : c_W * (1 / (4 * β)) * Real.log (k : ℝ) ≤ J1_t := by
    have h1 := (abs_le.mp hJ1_raw).1
    have h2 : c_W * ((1 / β) * ((1 / 2) * Real.log (k : ℝ))) ≤
        c_W * ((1 / β) * Real.log (1 + β * Real.log (M_T : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog1β_lo (by positivity)) hcW_pos.le
    have h3 : c_W * (1 / (4 * β)) * Real.log (k : ℝ) ≤
        c_W * ((1 / β) * ((1 / 2) * Real.log (k : ℝ))) - (1 / 20) * c_W * (1 / β) := by
      have hcβ_pos : 0 < c_W * (1 / β) := by positivity
      have hrew1 : c_W * (1 / (4 * β)) * Real.log (k : ℝ) =
          (c_W * (1 / β)) * ((1 / 4) * Real.log (k : ℝ)) := by ring
      have hrew2 : c_W * ((1 / β) * ((1 / 2) * Real.log (k : ℝ))) - (1 / 20) * c_W * (1 / β) =
          (c_W * (1 / β)) * ((1 / 2) * Real.log (k : ℝ) - 1 / 20) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left (by linarith) hcβ_pos.le
    linarith [hJ1_sand.1]
  have hJ1_hi : J1_t ≤ (5 / 2 : ℝ) * c_W * (1 / β) * Real.log (k : ℝ) := by
    have h1 := (abs_le.mp hJ1_raw).2
    have h2 : c_W * ((1 / β) * Real.log (1 + β * Real.log (M_T : ℝ))) ≤
        c_W * ((1 / β) * (2 * Real.log (k : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog1β_hi (by positivity)) hcW_pos.le
    have hraw_hi : (∑ r ∈ R1_set M_T W, u r / (r.totient : ℝ)) ≤
        (c_W * (1 / β)) * (2 * Real.log (k : ℝ) + 1 / 20) := by linarith
    have hraw_nn : 0 ≤ ∑ r ∈ R1_set M_T W, u r / (r.totient : ℝ) :=
      sum_nonneg fun r hr => div_nonneg (hu_nn r (mem_filter.mp hr).1) (Nat.cast_nonneg _)
    calc J1_t ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) * ∑ r ∈ R1_set M_T W, u r / (r.totient : ℝ) := hJ1_sand.2
      _ ≤ (11 / 10) * ((c_W * (1 / β)) * (2 * Real.log (k : ℝ) + 1 / 20)) :=
          mul_le_mul hexp_w_le hraw_hi hraw_nn (by norm_num)
      _ = (c_W * (1 / β)) * ((11 / 5) * Real.log (k : ℝ) + 11 / 200) := by ring
      _ ≤ (c_W * (1 / β)) * ((5 / 2) * Real.log (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (5 / 2 : ℝ) * c_W * (1 / β) * Real.log (k : ℝ) := by ring
  have hJ2_lo : (4 / 5 : ℝ) * c_W * (1 / β) ≤ J2_t := by
    have h1 := (abs_le.mp hJ2_raw).1
    have h2 : c_W * ((1 / β) * (99 / 100)) ≤
        c_W * ((1 / β) * (1 - (1 + β * Real.log (M_T : ℝ))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hcW_pos.le
    have h3 : (4 / 5 : ℝ) * c_W * (1 / β) ≤
        c_W * ((1 / β) * (99 / 100)) - (1 / 20) * c_W * (1 / β) := by
      have : 0 < c_W * (1 / β) := by positivity
      have hr : c_W * ((1 / β) * (99 / 100)) - (1 / 20) * c_W * (1 / β) =
          (94 / 100 : ℝ) * (c_W * (1 / β)) := by ring
      rw [hr, show (4 / 5 : ℝ) * c_W * (1 / β) = (80 / 100 : ℝ) * (c_W * (1 / β)) by ring]
      linarith
    linarith [hJ2_sand.1]
  have hJ2_hi : J2_t ≤ 2 * c_W * (1 / β) := by
    have h1 := (abs_le.mp hJ2_raw).2
    have hinv_nn : 0 ≤ (1 + β * Real.log (M_T : ℝ))⁻¹ := inv_nonneg.mpr (by linarith)
    have h2 : c_W * ((1 / β) * (1 - (1 + β * Real.log (M_T : ℝ))⁻¹)) ≤ c_W * (1 / β) :=
      mul_le_mul_of_nonneg_left (by nlinarith [show 0 < 1 / β by positivity]) hcW_pos.le
    have hraw_hi : (∑ r ∈ R1_set M_T W, (u r) ^ 2 / (r.totient : ℝ)) ≤ (21 / 20) * c_W * (1 / β) := by
      linarith
    have hraw_nn : 0 ≤ ∑ r ∈ R1_set M_T W, (u r) ^ 2 / (r.totient : ℝ) :=
      sum_nonneg fun r hr => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    calc J2_t ≤ Real.exp (1 / ((w - 3 : ℕ) : ℝ)) * ∑ r ∈ R1_set M_T W, (u r) ^ 2 / (r.totient : ℝ) := hJ2_sand.2
      _ ≤ (11 / 10) * ((21 / 20) * c_W * (1 / β)) := mul_le_mul hexp_w_le hraw_hi hraw_nn (by norm_num)
      _ ≤ 2 * c_W * (1 / β) := by
          have : 0 < c_W * (1 / β) := by positivity
          linarith
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  have hJ2_ge1 : 1 ≤ J2_t := by
    have h1_mem : 1 ∈ R1_set M_T W :=
      mem_R1_set.mpr ⟨⟨le_rfl, hMT1⟩, squarefree_one, Nat.coprime_one_left_eq_true W ▸ trivial⟩
    have hterm1 : (u 1) ^ 2 / phi1 1 = 1 := by dsimp [u]; simp [phi1_one]
    calc (1 : ℝ) = (u 1) ^ 2 / phi1 1 := hterm1.symm
      _ ≤ J2_t := single_le_sum (fun r hr => div_nonneg (sq_nonneg _)
          (hphi1_ptT r (mem_R1_set.mp hr).1.1 (mem_R1_set.mp hr).2.1 (mem_R1_set.mp hr).2.2).1.le) h1_mem
  have hJ2_pos : 0 < J2_t := lt_of_lt_of_le zero_lt_one hJ2_ge1
  have hJ1_pos : 0 < J1_t := lt_of_lt_of_le (by positivity) hJ1_lo
  have hJ1_le_J2 : J1_t ≤ 4 * Real.log (k : ℝ) * J2_t := by
    calc J1_t ≤ (5 / 2 : ℝ) * c_W * (1 / β) * Real.log (k : ℝ) := hJ1_hi
      _ ≤ (16 / 5 : ℝ) * c_W * (1 / β) * Real.log (k : ℝ) := by
          have : 0 < c_W * (1 / β) * Real.log (k : ℝ) := by positivity
          linarith
      _ = 4 * Real.log (k : ℝ) * ((4 / 5 : ℝ) * c_W * (1 / β)) := by ring
      _ ≤ 4 * Real.log (k : ℝ) * J2_t := mul_le_mul_of_nonneg_left hJ2_lo (by positivity)
  -- Markov concentration on `Box_m k M_T W m`
  let wt (x : ℕ) : ℝ := (u x) ^ 2 / phi1 x
  have hwt_nn : ∀ x ∈ R1_set M_T W, 0 ≤ wt x := fun x hx =>
    div_nonneg (sq_nonneg _)
      (hphi1_ptT x (mem_R1_set.mp hx).1.1 (mem_R1_set.mp hx).2.1 (mem_R1_set.mp hx).2.2).1.le
  let μ_m (r : Fin k → ℕ) : ℝ := ∏ i ∈ univ.erase m, wt (r i)
  have hμ_nn : ∀ r ∈ Box_m k M_T W m, 0 ≤ μ_m r := fun r hr =>
    prod_nonneg fun i hi => hwt_nn (r i)
      (by simpa [Box_m, ne_of_mem_erase hi] using Fintype.mem_piFinset.mp hr i)
  have hμ_total : ∑ r ∈ Box_m k M_T W m, μ_m r = J2_t ^ (k - 1) := sum_Box_m_prod wt m
  let P_gt := (Nat.primesLE M_T).filter (fun p => w < p)
  -- Bad Event 1: `¬ PairwiseCoprimeTuple r`
  let Bad₁ := (Box_m k M_T W m).filter (fun r => ¬ PairwiseCoprimeTuple r)
  have hBad1_le : ∑ r ∈ Bad₁, μ_m r ≤ (1 / 50 : ℝ) * J2_t ^ (k - 1) := by
    have hpt1 : ∀ r ∈ Box_m k M_T W m,
        (if ¬ PairwiseCoprimeTuple r then μ_m r else 0) ≤
          ∑ i₀ ∈ univ.erase m, ∑ j₀ ∈ (univ.erase m).erase i₀,
            ∑ p ∈ P_gt, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0) := by
      intro r hr
      have hterm_nn : ∀ i j q, 0 ≤ (if q ∣ r i ∧ q ∣ r j then μ_m r else 0) :=
        fun _ _ _ => by split_ifs; exact hμ_nn r hr; exact le_rfl
      by_cases hnp : ¬ PairwiseCoprimeTuple r
      · rw [if_pos hnp]
        have hex : ∃ i₀ j₀ : Fin k, i₀ ≠ j₀ ∧ ¬ Nat.Coprime (r i₀) (r j₀) := by
          unfold PairwiseCoprimeTuple at hnp
          simp only [not_forall] at hnp
          obtain ⟨i₀, j₀, hij, hnc⟩ := hnp
          exact ⟨i₀, j₀, hij, hnc⟩
        obtain ⟨i₀, j₀, hij, hncop⟩ := hex
        have hrm1 : r m = 1 := by simpa [Box_m] using Fintype.mem_piFinset.mp hr m
        have hi₀m : i₀ ≠ m := fun h => by rw [h, hrm1] at hncop; exact hncop (Nat.coprime_one_left _)
        have hj₀m : j₀ ≠ m := fun h => by rw [h, hrm1] at hncop; exact hncop (Nat.coprime_one_right _)
        let g := Nat.gcd (r i₀) (r j₀)
        let p := g.minFac
        have hp_pr : p.Prime := Nat.minFac_prime hncop
        have hpi : p ∣ r i₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
        have hpj : p ∣ r j₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
        have hri_R1 : r i₀ ∈ R1_set M_T W := by simpa [Box_m, hi₀m] using Fintype.mem_piFinset.mp hr i₀
        obtain ⟨⟨hri1, hriM⟩, _, hricop⟩ := mem_R1_set.mp hri_R1
        have hp_mem : p ∈ P_gt := by
          refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hri1 hpi).trans hriM, hp_pr⟩, ?_⟩
          by_contra! hpw
          exact hp_pr.not_dvd_one (hricop.gcd_eq_one ▸ Nat.dvd_gcd hpi (hp_dvd_W p hp_pr hpw))
        have hi₀_er : i₀ ∈ univ.erase m := mem_erase.mpr ⟨hi₀m, mem_univ i₀⟩
        have hj₀_er : j₀ ∈ (univ.erase m).erase i₀ :=
          mem_erase.mpr ⟨hij.symm, mem_erase.mpr ⟨hj₀m, mem_univ j₀⟩⟩
        calc μ_m r = (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0) := (if_pos ⟨hpi, hpj⟩).symm
          _ ≤ ∑ q ∈ P_gt, (if q ∣ r i₀ ∧ q ∣ r j₀ then μ_m r else 0) :=
              single_le_sum (fun q _ => hterm_nn i₀ j₀ q) hp_mem
          _ ≤ ∑ j ∈ (univ.erase m).erase i₀, ∑ q ∈ P_gt, (if q ∣ r i₀ ∧ q ∣ r j then μ_m r else 0) :=
              single_le_sum (fun j _ => sum_nonneg fun q _ => hterm_nn i₀ j q) hj₀_er
          _ ≤ ∑ i ∈ univ.erase m, ∑ j ∈ (univ.erase m).erase i,
                ∑ q ∈ P_gt, (if q ∣ r i ∧ q ∣ r j then μ_m r else 0) :=
              single_le_sum (fun i _ => sum_nonneg fun j _ => sum_nonneg fun q _ => hterm_nn i j q) hi₀_er
      · rw [if_neg hnp]
        exact sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun q _ => hterm_nn i j q
    have hsum_r := sum_le_sum hpt1
    rw [← sum_filter] at hsum_r
    have hrhs_eq : (∑ r ∈ Box_m k M_T W m, ∑ i₀ ∈ univ.erase m, ∑ j₀ ∈ (univ.erase m).erase i₀,
          ∑ p ∈ P_gt, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0)) =
        ∑ i₀ ∈ univ.erase m, ∑ j₀ ∈ (univ.erase m).erase i₀, ∑ p ∈ P_gt,
          ∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i₀ _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j₀ _ => Finset.sum_comm
    rw [hrhs_eq] at hsum_r
    have hij_bd : ∀ i₀ ∈ univ.erase m, ∀ j₀ ∈ (univ.erase m).erase i₀,
        (∑ p ∈ P_gt, ∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0)) ≤
          (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := by
      intro i₀ hi₀ j₀ hj₀
      have hp_bd : ∀ p ∈ P_gt,
          (∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0)) ≤
            (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := by
        intro p hp
        have hp_pr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have hwp : w < p := (mem_filter.mp hp).2
        rw [sum_Box_m_two_coords hk3 wt p hi₀ hj₀]
        have hslice : (∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) ≤
            (1 / ((p : ℝ) - 2)) * J2_t :=
          sum_R1_dvd_prime_phi1_le hw4 hp_dvd_W hp_pr hwp hu2_nn hu2_anti
        have hslice_nn : 0 ≤ ∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x :=
          sum_nonneg fun x hx => hwt_nn x (mem_filter.mp hx).1
        have hsq_p : (∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) ^ 2 ≤
            (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ 2 := by
          calc (∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) ^ 2
              ≤ ((1 / ((p : ℝ) - 2)) * J2_t) ^ 2 := pow_le_pow_left₀ hslice_nn hslice 2
            _ = (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ 2 := by rw [mul_pow, one_div_pow]
        calc ((∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) ^ 2) * J2_t ^ (k - 3)
            ≤ ((1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ 2) * J2_t ^ (k - 3) :=
              mul_le_mul_of_nonneg_right hsq_p (pow_nonneg hJ2_pos.le _)
          _ = (1 / ((p : ℝ) - 2) ^ 2) * (J2_t ^ 2 * J2_t ^ (k - 3)) := by ring
          _ = (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := by
              rw [← pow_add, show 2 + (k - 3) = k - 1 by omega]
      calc ∑ p ∈ P_gt, ∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0)
          ≤ ∑ p ∈ P_gt, (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := sum_le_sum hp_bd
        _ = (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := (sum_mul _ _ _).symm
        _ ≤ (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) :=
            mul_le_mul_of_nonneg_right (sum_primes_gt_w_inv_sub_two_sq_le M_T hw4) (pow_nonneg hJ2_pos.le _)
    have hi_bd : ∀ i₀ ∈ univ.erase m,
        (∑ j₀ ∈ (univ.erase m).erase i₀, ∑ p ∈ P_gt,
          ∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ ∧ p ∣ r j₀ then μ_m r else 0)) ≤
        (k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) := by
      intro i₀ hi₀
      have hcard_j : (((univ.erase m).erase i₀).card : ℝ) ≤ k := by
        rw [card_erase_of_mem hi₀, card_erase_of_mem (mem_univ m), card_fin]
        exact_mod_cast Nat.sub_le k 2
      calc ∑ j₀ ∈ (univ.erase m).erase i₀, _
          ≤ ∑ _j₀ ∈ (univ.erase m).erase i₀, (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) :=
            sum_le_sum (hij_bd i₀ hi₀)
        _ = (((univ.erase m).erase i₀).card : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hcard_j (by positivity)
    have hcard_i : ((univ.erase m).card : ℝ) ≤ k := by
      rw [card_erase_of_mem (mem_univ m), card_fin]
      exact_mod_cast Nat.sub_le k 1
    have hcoef1 : (k : ℝ) ^ 2 / ((w - 3 : ℕ) : ℝ) ≤ 1 / 50 := by
      rw [div_le_div_iff₀ hw3_pos (by norm_num)]
      have hk3_ge : 200 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by nlinarith
      linarith
    calc ∑ r ∈ Bad₁, μ_m r
        ≤ ∑ i₀ ∈ univ.erase m, (k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) :=
          hsum_r.trans (sum_le_sum hi_bd)
      _ = ((univ.erase m).card : ℝ) * ((k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1))) :=
          mul_le_mul_of_nonneg_right hcard_i (by positivity)
      _ = ((k : ℝ) ^ 2 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := by ring
      _ ≤ (1 / 50 : ℝ) * J2_t ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hcoef1 (pow_nonneg hJ2_pos.le _)
  -- Bad Event 2: `(1 - T₀) * L < ∑_{i ≠ m} log (r i)`
  let Bad₂ := (Box_m k M_T W m).filter (fun r => (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ))
  have hBad2_le : ∑ r ∈ Bad₂, μ_m r ≤ (12 / 23 : ℝ) * J2_t ^ (k - 1) := by
    have h1TL_pos : 0 < (1 - T₀) * L := mul_pos (by linarith) hL_pos
    have hpt2 : ∀ r ∈ Box_m k M_T W m,
        (if (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ) then μ_m r else 0) ≤
          (1 / ((1 - T₀) * L)) * ∑ i₀ ∈ univ.erase m, Real.log (r i₀ : ℝ) * μ_m r := by
      intro r hr
      have hlog_nn : ∀ i₀ ∈ univ.erase m, 0 ≤ Real.log (r i₀ : ℝ) := fun i₀ hi₀ => by
        have hri : r i₀ ∈ R1_set M_T W := by
          simpa [Box_m, ne_of_mem_erase hi₀] using Fintype.mem_piFinset.mp hr i₀
        exact Real.log_nonneg (by exact_mod_cast (mem_R1_set.mp hri).1.1)
      by_cases hgt : (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ)
      · rw [if_pos hgt, ← sum_mul]
        calc μ_m r = (1 / ((1 - T₀) * L)) * (((1 - T₀) * L) * μ_m r) := by
              field_simp [(show 1 - T₀ ≠ 0 by linarith), hL_pos.ne']
          _ ≤ (1 / ((1 - T₀) * L)) * ((∑ i ∈ univ.erase m, Real.log (r i : ℝ)) * μ_m r) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgt.le (hμ_nn r hr)) (by positivity)
      · rw [if_neg hgt]
        exact mul_nonneg (by positivity) (sum_nonneg fun i₀ hi₀ => mul_nonneg (hlog_nn i₀ hi₀) (hμ_nn r hr))
    have hsum_r := sum_le_sum hpt2
    rw [← sum_filter, ← mul_sum, Finset.sum_comm] at hsum_r
    have hi_log : ∀ i₀ ∈ univ.erase m,
        (∑ r ∈ Box_m k M_T W m, Real.log (r i₀ : ℝ) * μ_m r) ≤
          (L / (2 * (k : ℝ))) * J2_t ^ (k - 1) := by
      intro i₀ hi₀
      rw [sum_Box_m_one_coord hk2 wt (fun x => Real.log (x : ℝ)) hi₀]
      have hJlog : (∑ x ∈ R1_set M_T W, Real.log (x : ℝ) * wt x) ≤ (L / B) * J1_t := by
        have h1 := Jtilde_log_le_inv_beta_mul_Jtilde1 (M := M_T) hw4 hp_dvd_W hβ_pos
        have hinvβ : 1 / β = L / B := by dsimp [β]; rw [one_div_div]
        simpa [wt, u, J1_t, hinvβ] using h1
      have hLB_J1 : (L / B) * J1_t ≤ (L / (2 * (k : ℝ))) * J2_t := by
        calc (L / B) * J1_t
            ≤ (L / B) * (4 * Real.log (k : ℝ) * J2_t) :=
              mul_le_mul_of_nonneg_left hJ1_le_J2 (by positivity)
          _ = (L / (2 * (k : ℝ))) * J2_t := by
              dsimp [B]
              have hlk_ne : Real.log (k : ℝ) ≠ 0 := by linarith
              field_simp [hk_posR.ne', hlk_ne]
              ring
      calc (∑ x ∈ R1_set M_T W, Real.log (x : ℝ) * wt x) * J2_t ^ (k - 2)
          ≤ ((L / (2 * (k : ℝ))) * J2_t) * J2_t ^ (k - 2) :=
            mul_le_mul_of_nonneg_right (hJlog.trans hLB_J1) (pow_nonneg hJ2_pos.le _)
        _ = (L / (2 * (k : ℝ))) * (J2_t ^ 1 * J2_t ^ (k - 2)) := by rw [pow_one]; ring
        _ = (L / (2 * (k : ℝ))) * J2_t ^ (k - 1) := by
            rw [← pow_add, show 1 + (k - 2) = k - 1 by omega]
    have hcard_i : ((univ.erase m).card : ℝ) ≤ k := by
      rw [card_erase_of_mem (mem_univ m), card_fin]
      exact_mod_cast Nat.sub_le k 1
    have hcoef2 : (1 / ((1 - T₀) * L)) * ((k : ℝ) * (L / (2 * (k : ℝ)))) ≤ 12 / 23 := by
      have hsimp : (1 / ((1 - T₀) * L)) * ((k : ℝ) * (L / (2 * (k : ℝ)))) = 1 / (2 * (1 - T₀)) := by
        field_simp [h1TL_pos.ne', hL_pos.ne', hk_posR.ne']
      rw [hsimp, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    calc ∑ r ∈ Bad₂, μ_m r
        ≤ (1 / ((1 - T₀) * L)) * ∑ i₀ ∈ univ.erase m, (L / (2 * (k : ℝ))) * J2_t ^ (k - 1) :=
          hsum_r.trans (mul_le_mul_of_nonneg_left (sum_le_sum hi_log) (by positivity))
      _ = (1 / ((1 - T₀) * L)) * (((univ.erase m).card : ℝ) * ((L / (2 * (k : ℝ))) * J2_t ^ (k - 1))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (1 / ((1 - T₀) * L)) * ((k : ℝ) * ((L / (2 * (k : ℝ))) * J2_t ^ (k - 1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_i (by positivity)) (by positivity)
      _ = ((1 / ((1 - T₀) * L)) * ((k : ℝ) * (L / (2 * (k : ℝ))))) * J2_t ^ (k - 1) := by ring
      _ ≤ (12 / 23 : ℝ) * J2_t ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hcoef2 (pow_nonneg hJ2_pos.le _)
  -- Bad Event 3: `(1 / 4 : ℝ) < f_bad r` where `f_bad r = ∑_{i ≠ m} ∑_{p ∈ P_gt, p ∣ r i} 1 / (p - 2)`
  let f_bad (r : Fin k → ℕ) : ℝ :=
    ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt, (if p ∣ r i₀ then 1 / ((p : ℝ) - 2) else 0)
  have hf_bad_nn : ∀ r, 0 ≤ f_bad r := fun r =>
    sum_nonneg fun _ _ => sum_nonneg fun p hp => by
      split_ifs
      · have hwp : w < p := (mem_filter.mp hp).2
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
        exact one_div_nonneg.mpr (by linarith)
      · exact le_rfl
  let Bad₃ := (Box_m k M_T W m).filter (fun r => (1 / 4 : ℝ) < f_bad r)
  have hBad3_le : ∑ r ∈ Bad₃, μ_m r ≤ (1 / 250 : ℝ) * J2_t ^ (k - 1) := by
    have hpt3 : ∀ r ∈ Box_m k M_T W m,
        (if (1 / 4 : ℝ) < f_bad r then μ_m r else 0) ≤ 4 * (f_bad r * μ_m r) := by
      intro r hr
      by_cases hgt : (1 / 4 : ℝ) < f_bad r
      · rw [if_pos hgt]
        nlinarith [hμ_nn r hr]
      · rw [if_neg hgt]
        exact mul_nonneg (by norm_num) (mul_nonneg (hf_bad_nn r) (hμ_nn r hr))
    have hsum_r := sum_le_sum hpt3
    rw [← sum_filter, ← mul_sum] at hsum_r
    have hexp_fbad : (∑ r ∈ Box_m k M_T W m, f_bad r * μ_m r) ≤
        ((k : ℝ) / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := by
      have hswap : (∑ r ∈ Box_m k M_T W m, f_bad r * μ_m r) =
          ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt,
            ∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ then 1 / ((p : ℝ) - 2) else 0) * μ_m r := by
        dsimp [f_bad]
        simp_rw [sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i₀ _ => Finset.sum_comm
      rw [hswap]
      have hi_f : ∀ i₀ ∈ univ.erase m,
          (∑ p ∈ P_gt, ∑ r ∈ Box_m k M_T W m,
            (if p ∣ r i₀ then 1 / ((p : ℝ) - 2) else 0) * μ_m r) ≤
          (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := by
        intro i₀ hi₀
        have hp_f : ∀ p ∈ P_gt,
            (∑ r ∈ Box_m k M_T W m, (if p ∣ r i₀ then 1 / ((p : ℝ) - 2) else 0) * μ_m r) ≤
              (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := by
          intro p hp
          have hp_pr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
          have hwp : w < p := (mem_filter.mp hp).2
          have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
          rw [sum_Box_m_one_coord hk2 wt (fun x => if p ∣ x then 1 / ((p : ℝ) - 2) else 0) hi₀]
          have h1d_eq : (∑ x ∈ R1_set M_T W, (if p ∣ x then 1 / ((p : ℝ) - 2) else 0) * wt x) =
              (1 / ((p : ℝ) - 2)) * ∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x := by
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun x _ => by split_ifs <;> ring
          rw [h1d_eq]
          have hslice : (∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) ≤
              (1 / ((p : ℝ) - 2)) * J2_t :=
            sum_R1_dvd_prime_phi1_le hw4 hp_dvd_W hp_pr hwp hu2_nn hu2_anti
          calc ((1 / ((p : ℝ) - 2)) * ∑ x ∈ (R1_set M_T W).filter (fun x => p ∣ x), wt x) * J2_t ^ (k - 2)
              ≤ ((1 / ((p : ℝ) - 2)) * ((1 / ((p : ℝ) - 2)) * J2_t)) * J2_t ^ (k - 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hslice (one_div_nonneg.mpr (by linarith)))
                  (pow_nonneg hJ2_pos.le _)
            _ = (1 / ((p : ℝ) - 2) ^ 2) * (J2_t ^ 1 * J2_t ^ (k - 2)) := by
                rw [pow_one, ← mul_assoc (1 / ((p : ℝ) - 2)), ← sq, one_div_pow]; ring
            _ = (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := by
                rw [← pow_add, show 1 + (k - 2) = k - 1 by omega]
        calc ∑ p ∈ P_gt, _
            ≤ ∑ p ∈ P_gt, (1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := sum_le_sum hp_f
          _ = (∑ p ∈ P_gt, 1 / ((p : ℝ) - 2) ^ 2) * J2_t ^ (k - 1) := (sum_mul _ _ _).symm
          _ ≤ (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) :=
              mul_le_mul_of_nonneg_right (sum_primes_gt_w_inv_sub_two_sq_le M_T hw4) (pow_nonneg hJ2_pos.le _)
      have hcard_i : ((univ.erase m).card : ℝ) ≤ k := by
        rw [card_erase_of_mem (mem_univ m), card_fin]
        exact_mod_cast Nat.sub_le k 1
      calc ∑ i₀ ∈ univ.erase m, _
          ≤ ∑ _i₀ ∈ univ.erase m, (1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := sum_le_sum hi_f
        _ = ((univ.erase m).card : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((1 / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hcard_i (by positivity)
        _ = ((k : ℝ) / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1) := by ring
    have hcoef3 : 4 * ((k : ℝ) / ((w - 3 : ℕ) : ℝ)) ≤ 1 / 250 := by
      rw [mul_div_assoc', div_le_div_iff₀ hw3_pos (by norm_num)]
      have hk2_ge : 40000 ≤ (k : ℝ) ^ 2 := by nlinarith
      have hk3_ge : 40000 * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      linarith
    calc ∑ r ∈ Bad₃, μ_m r
        ≤ 4 * (((k : ℝ) / ((w - 3 : ℕ) : ℝ)) * J2_t ^ (k - 1)) :=
          hsum_r.trans (mul_le_mul_of_nonneg_left hexp_fbad (by norm_num))
      _ = (4 * ((k : ℝ) / ((w - 3 : ℕ) : ℝ))) * J2_t ^ (k - 1) := by ring
      _ ≤ (1 / 250 : ℝ) * J2_t ^ (k - 1) :=
          mul_le_mul_of_nonneg_right hcoef3 (pow_nonneg hJ2_pos.le _)
  -- Good Set `G_m`: simultaneously outside `Bad₁`, `Bad₂`, and `Bad₃`
  let G_m := (Box_m k M_T W m).filter (fun r =>
    PairwiseCoprimeTuple r ∧
      (∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L) ∧
      f_bad r ≤ 1 / 4)
  have hGm_mass : (2 / 5 : ℝ) * J2_t ^ (k - 1) ≤ ∑ r ∈ G_m, μ_m r := by
    have hpt_split : ∀ r ∈ Box_m k M_T W m,
        μ_m r ≤
          (if PairwiseCoprimeTuple r ∧
              (∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L) ∧
              f_bad r ≤ 1 / 4 then μ_m r else 0) +
          (if ¬ PairwiseCoprimeTuple r then μ_m r else 0) +
          (if (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ) then μ_m r else 0) +
          (if (1 / 4 : ℝ) < f_bad r then μ_m r else 0) := by
      intro r hr
      have hnn := hμ_nn r hr
      by_cases h1 : PairwiseCoprimeTuple r
      · by_cases h2 : ∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L
        · by_cases h3 : f_bad r ≤ 1 / 4
          · rw [if_pos ⟨h1, h2, h3⟩]
            have t1 : 0 ≤ (if ¬ PairwiseCoprimeTuple r then μ_m r else 0) := by split_ifs <;> linarith
            have t2 : 0 ≤ (if (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ) then μ_m r else 0) := by
              split_ifs <;> linarith
            have t3 : 0 ≤ (if (1 / 4 : ℝ) < f_bad r then μ_m r else 0) := by split_ifs <;> linarith
            linarith
          · rw [if_pos (lt_of_not_ge h3)]
            have t0 : 0 ≤ (if PairwiseCoprimeTuple r ∧
                (∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L) ∧ f_bad r ≤ 1 / 4 then μ_m r else 0) := by
              split_ifs <;> linarith
            have t1 : 0 ≤ (if ¬ PairwiseCoprimeTuple r then μ_m r else 0) := by split_ifs <;> linarith
            have t2 : 0 ≤ (if (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ) then μ_m r else 0) := by
              split_ifs <;> linarith
            linarith
        · rw [if_pos (lt_of_not_ge h2)]
          have t0 : 0 ≤ (if PairwiseCoprimeTuple r ∧
              (∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L) ∧ f_bad r ≤ 1 / 4 then μ_m r else 0) := by
            split_ifs <;> linarith
          have t1 : 0 ≤ (if ¬ PairwiseCoprimeTuple r then μ_m r else 0) := by split_ifs <;> linarith
          have t3 : 0 ≤ (if (1 / 4 : ℝ) < f_bad r then μ_m r else 0) := by split_ifs <;> linarith
          linarith
      · rw [if_pos h1]
        have t0 : 0 ≤ (if PairwiseCoprimeTuple r ∧
            (∑ i ∈ univ.erase m, Real.log (r i : ℝ) ≤ (1 - T₀) * L) ∧ f_bad r ≤ 1 / 4 then μ_m r else 0) := by
          split_ifs <;> linarith
        have t2 : 0 ≤ (if (1 - T₀) * L < ∑ i ∈ univ.erase m, Real.log (r i : ℝ) then μ_m r else 0) := by
          split_ifs <;> linarith
        have t3 : 0 ≤ (if (1 / 4 : ℝ) < f_bad r then μ_m r else 0) := by split_ifs <;> linarith
        linarith
    have hsum_all := sum_le_sum hpt_split
    simp only [sum_add_distrib, ← sum_filter] at hsum_all
    change ∑ r ∈ Box_m k M_T W m, μ_m r ≤
      (∑ r ∈ G_m, μ_m r) + (∑ r ∈ Bad₁, μ_m r) + (∑ r ∈ Bad₂, μ_m r) + (∑ r ∈ Bad₃, μ_m r) at hsum_all
    rw [hμ_total] at hsum_all
    have hJ2k1_nn : 0 ≤ J2_t ^ (k - 1) := pow_nonneg hJ2_pos.le _
    linarith [hBad1_le, hBad2_le, hBad3_le]
  -- Pointwise lower bound `(3 / 4) * J1_t ≤ ∑ sm ∈ S_m(r), u sm / phi1 sm` for every `r ∈ G_m`
  have hsm_good : ∀ r ∈ G_m,
      (3 / 4 : ℝ) * J1_t ≤
        ∑ sm ∈ (R1_set M_T W).filter (fun sm =>
            (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
              (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
          u sm / phi1 sm := by
    intro r hr
    obtain ⟨hrB, _, hlog_r, hfbad_r⟩ := mem_filter.mp hr
    have hr_er : ∀ i ∈ univ.erase m, r i ∈ R1_set M_T W := fun i hi => by
      simpa [Box_m, ne_of_mem_erase hi] using Fintype.mem_piFinset.mp hrB i
    -- 1. Show `(∏_{i ≠ m} r i) * sm ≤ M_R` holds automatically for EVERY `sm ∈ R1_set M_T W`!
    have hprod_le_R : ((∏ i ∈ univ.erase m, r i : ℕ) : ℝ) ≤ R ^ (1 - T₀) := by
      have hprod_pos : (0 : ℝ) < (∏ i ∈ univ.erase m, r i : ℕ) := by
        have h1 : 1 ≤ ∏ i ∈ univ.erase m, r i :=
          Finset.one_le_prod' fun i hi => (mem_R1_set.mp (hr_er i hi)).1.1
        exact_mod_cast h1
      have hlog_prod : Real.log ((∏ i ∈ univ.erase m, r i : ℕ) : ℝ) ≤ (1 - T₀) * L := by
        rw [Nat.cast_prod, Real.log_prod (fun i hi => by
          exact_mod_cast (Nat.pos_iff_ne_zero.mp (mem_R1_set.mp (hr_er i hi)).1.1))]
        exact hlog_r
      calc ((∏ i ∈ univ.erase m, r i : ℕ) : ℝ)
          = Real.exp (Real.log ((∏ i ∈ univ.erase m, r i : ℕ) : ℝ)) := (Real.exp_log hprod_pos).symm
        _ ≤ Real.exp ((1 - T₀) * L) := Real.exp_le_exp.mpr hlog_prod
        _ = R ^ (1 - T₀) := by
            rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    have hsm_MR : ∀ sm ∈ R1_set M_T W, (∏ i ∈ univ.erase m, r i) * sm ≤ M_R := by
      intro sm hsm
      have hsm_le : (sm : ℝ) ≤ R ^ T₀ :=
        (by exact_mod_cast (mem_R1_set.mp hsm).1.2 : (sm : ℝ) ≤ M_T).trans hMT_le_RT
      have hmul_R : (((∏ i ∈ univ.erase m, r i) * sm : ℕ) : ℝ) ≤ R := by
        rw [Nat.cast_mul]
        calc ((∏ i ∈ univ.erase m, r i : ℕ) : ℝ) * (sm : ℝ)
            ≤ R ^ (1 - T₀) * R ^ T₀ :=
              mul_le_mul hprod_le_R hsm_le (Nat.cast_nonneg _) (by positivity)
          _ = R ^ ((1 - T₀) + T₀) := (Real.rpow_add (by linarith) _ _).symm
          _ = R := by rw [sub_add_cancel, Real.rpow_one]
      exact Nat.le_floor hmul_R
    -- 2. Bound non-coprime `sm` loss by `f_bad r * J1_t ≤ (1 / 4) * J1_t`
    let u1 (sm : ℕ) : ℝ := u sm / phi1 sm
    have hu1_nn : ∀ sm ∈ R1_set M_T W, 0 ≤ u1 sm := fun sm hsm =>
      div_nonneg (hu_nn sm (mem_filter.mp hsm).1)
        (hphi1_ptT sm (mem_R1_set.mp hsm).1.1 (mem_R1_set.mp hsm).2.1 (mem_R1_set.mp hsm).2.2).1.le
    have hpt_sm : ∀ sm ∈ R1_set M_T W,
        u1 sm ≤
          (if (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
              (∏ i ∈ univ.erase m, r i) * sm ≤ M_R then u1 sm else 0) +
          ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt,
            (if p ∣ r i₀ ∧ p ∣ sm then u1 sm else 0) := by
      intro sm hsm
      have hnn_sum : 0 ≤ ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt, (if p ∣ r i₀ ∧ p ∣ sm then u1 sm else 0) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs; exact hu1_nn sm hsm; exact le_rfl
      by_cases hcop_all : ∀ i ∈ univ.erase m, Nat.Coprime sm (r i)
      · rw [if_pos ⟨hcop_all, hsm_MR sm hsm⟩]
        linarith
      · simp only [not_forall] at hcop_all
        obtain ⟨i₀, hi₀, hncop⟩ := hcop_all
        let g := Nat.gcd sm (r i₀)
        let p := g.minFac
        have hp_pr : p.Prime := Nat.minFac_prime hncop
        have hpsm : p ∣ sm := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_left _ _)
        have hpri : p ∣ r i₀ := dvd_trans (Nat.minFac_dvd g) (Nat.gcd_dvd_right _ _)
        obtain ⟨⟨hri1, hriM⟩, _, hricop⟩ := mem_R1_set.mp (hr_er i₀ hi₀)
        have hp_mem : p ∈ P_gt := by
          refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hri1 hpri).trans hriM, hp_pr⟩, ?_⟩
          by_contra! hpw
          exact hp_pr.not_dvd_one (hricop.gcd_eq_one ▸ Nat.dvd_gcd hpri (hp_dvd_W p hp_pr hpw))
        have hterm_sm : ∀ i q, 0 ≤ (if q ∣ r i ∧ q ∣ sm then u1 sm else 0) :=
          fun _ _ => by split_ifs; exact hu1_nn sm hsm; exact le_rfl
        have h1 : u1 sm ≤ ∑ q ∈ P_gt, (if q ∣ r i₀ ∧ q ∣ sm then u1 sm else 0) := by
          calc u1 sm = (if p ∣ r i₀ ∧ p ∣ sm then u1 sm else 0) := (if_pos ⟨hpri, hpsm⟩).symm
            _ ≤ ∑ q ∈ P_gt, (if q ∣ r i₀ ∧ q ∣ sm then u1 sm else 0) :=
                single_le_sum (fun q _ => hterm_sm i₀ q) hp_mem
        have h2 : ∑ q ∈ P_gt, (if q ∣ r i₀ ∧ q ∣ sm then u1 sm else 0) ≤
            ∑ i ∈ univ.erase m, ∑ q ∈ P_gt, (if q ∣ r i ∧ q ∣ sm then u1 sm else 0) :=
          single_le_sum (fun i _ => sum_nonneg fun q _ => hterm_sm i q) hi₀
        have t0 : 0 ≤ (if (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
            (∏ i ∈ univ.erase m, r i) * sm ≤ M_R then u1 sm else 0) := by
          split_ifs; exact hu1_nn sm hsm; exact le_rfl
        linarith
    have hsum_sm := sum_le_sum hpt_sm
    rw [sum_add_distrib, ← sum_filter] at hsum_sm
    have hloss_le : (∑ sm ∈ R1_set M_T W, ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt,
          (if p ∣ r i₀ ∧ p ∣ sm then u1 sm else 0)) ≤ f_bad r * J1_t := by
      have hswap : (∑ sm ∈ R1_set M_T W, ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt,
            (if p ∣ r i₀ ∧ p ∣ sm then u1 sm else 0)) =
          ∑ i₀ ∈ univ.erase m, ∑ p ∈ P_gt,
            (if p ∣ r i₀ then ∑ sm ∈ (R1_set M_T W).filter (fun sm => p ∣ sm), u1 sm else 0) := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun i₀ _ => ?_
        rw [Finset.sum_comm]
        refine sum_congr rfl fun p _ => ?_
        by_cases hpr : p ∣ r i₀
        · rw [if_pos hpr, sum_filter]
          exact sum_congr rfl fun sm _ => by by_cases hps : p ∣ sm <;> simp [hpr, hps]
        · rw [if_neg hpr]
          exact sum_eq_zero fun sm _ => by simp [hpr]
      rw [hswap]
      dsimp [f_bad]
      rw [sum_mul]
      refine sum_le_sum fun i₀ _ => ?_
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      by_cases hpr : p ∣ r i₀
      · rw [if_pos hpr, if_pos hpr]
        have hp_pr : p.Prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        have hwp : w < p := (mem_filter.mp hp).2
        exact sum_R1_dvd_prime_phi1_le hw4 hp_dvd_W hp_pr hwp hu_nn hu_anti
      · rw [if_neg hpr, if_neg hpr, zero_mul]
    have hfbad_J1 : f_bad r * J1_t ≤ (1 / 4 : ℝ) * J1_t :=
      mul_le_mul_of_nonneg_right hfbad_r hJ1_pos.le
    change J1_t ≤ _ + _ at hsum_sm
    linarith
  -- Combine `G_m` lower bound with `sigma2_ge`
  have hGm_sub : G_m ⊆ (Box_m k M_T W m).filter PairwiseCoprimeTuple := by
    intro r hr
    obtain ⟨hrB, hpair, _⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hrB, hpair⟩
  have hmain_ge :
      (9 / 40 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) ≤
        ∑ r ∈ (Box_m k M_T W m).filter PairwiseCoprimeTuple,
          (∏ i ∈ univ.erase m, (u (r i)) ^ 2 / phi1 (r i)) *
            (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
                (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                  (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
              u sm / phi1 sm) ^ 2 := by
    have hpt_gm : ∀ r ∈ G_m,
        ((9 / 16 : ℝ) * J1_t ^ 2) * μ_m r ≤
          μ_m r *
            (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
                (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                  (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
              u sm / phi1 sm) ^ 2 := by
      intro r hr
      have hsq_sm : (9 / 16 : ℝ) * J1_t ^ 2 ≤
          (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
              (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
            u sm / phi1 sm) ^ 2 := by
        calc (9 / 16 : ℝ) * J1_t ^ 2
            = ((3 / 4 : ℝ) * J1_t) ^ 2 := by ring
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (hsm_good r hr) 2
      rw [mul_comm _ (μ_m r)]
      exact mul_le_mul_of_nonneg_left hsq_sm (hμ_nn r (mem_filter.mp hr).1)
    calc (9 / 40 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1)
        = ((9 / 16 : ℝ) * J1_t ^ 2) * ((2 / 5 : ℝ) * J2_t ^ (k - 1)) := by ring
      _ ≤ ((9 / 16 : ℝ) * J1_t ^ 2) * ∑ r ∈ G_m, μ_m r :=
          mul_le_mul_of_nonneg_left hGm_mass (by positivity)
      _ = ∑ r ∈ G_m, ((9 / 16 : ℝ) * J1_t ^ 2) * μ_m r := mul_sum _ _ _
      _ ≤ ∑ r ∈ G_m, μ_m r *
            (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
                (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                  (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
              u sm / phi1 sm) ^ 2 := sum_le_sum hpt_gm
      _ ≤ ∑ r ∈ (Box_m k M_T W m).filter PairwiseCoprimeTuple,
            μ_m r *
              (∑ sm ∈ (R1_set M_T W).filter (fun sm =>
                  (∀ i ∈ univ.erase m, Nat.Coprime sm (r i)) ∧
                    (∏ i ∈ univ.erase m, r i) * sm ≤ M_R),
                u sm / phi1 sm) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hGm_sub fun r hr _ =>
            mul_nonneg (hμ_nn r (mem_filter.mp hr).1) (sq_nonneg _)
  have hexp_err : Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1 ≤ 1 / 500 := by
    have hz_nn : 0 ≤ ((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ) := by positivity
    have hz_le : ((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hw3_pos (by norm_num)]
      have hkk_le : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : k * (k - 1) ≤ k * k := Nat.mul_le_mul_left k (Nat.sub_le k 1)
        rw [sq]; exact_mod_cast this
      have hk3_ge : 1000 * (k : ℝ) ^ 2 ≤ 99 * (k : ℝ) ^ 3 := by nlinarith
      linarith
    have hex := exp_le_one_add_two_mul hz_nn (hz_le.trans (by norm_num))
    linarith
  have hsig2 := sigma2_ge hW1 hw4 hp_dvd_W hMT1 hMT_le_MR hu_nn hu_anti m
  have herr_term :
      (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * J1_t ^ 2 * J2_t ^ (k - 1) ≤
        (1 / 500 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) := by
    have hprod_nn : 0 ≤ J1_t ^ 2 * J2_t ^ (k - 1) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hJ2_pos.le _)
    calc (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * J1_t ^ 2 * J2_t ^ (k - 1)
        = (Real.exp (((k * (k - 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) - 1) * (J1_t ^ 2 * J2_t ^ (k - 1)) := by ring
      _ ≤ (1 / 500 : ℝ) * (J1_t ^ 2 * J2_t ^ (k - 1)) := mul_le_mul_of_nonneg_right hexp_err hprod_nn
      _ = (1 / 500 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) := by ring
  refine ⟨?_, hJ1_lo, hJ2_hi, hJ2_ge1⟩
  have hnum : (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) ≤
      (9 / 40 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) - (1 / 500 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) := by
    have hprod_nn : 0 ≤ J1_t ^ 2 * J2_t ^ (k - 1) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg hJ2_pos.le _)
    have hrew : (9 / 40 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) - (1 / 500 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) =
        (223 / 1000 : ℝ) * (J1_t ^ 2 * J2_t ^ (k - 1)) := by ring
    have hrew2 : (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) =
        (1 / 16 : ℝ) * (J1_t ^ 2 * J2_t ^ (k - 1)) := by ring
    rw [hrew, hrew2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
  exact hnum.trans ((sub_le_sub hmain_ge herr_term).trans hsig2)

end MaynardR2H2


/-!
# Maynard Bounded Prime Gaps (`R2.H2`) — Module 3c: Bombieri–Vinogradov Cauchy–Schwarz & Final Closure
-/

namespace MaynardR2H2

open Finset Real
open scoped BigOperators ArithmeticFunction.Moebius Classical

/-- Elementary helper: `a ≤ b` from `0 ≤ b` and `a ^ 2 ≤ b ^ 2`. -/
lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

/-- Elementary Chebyshev prime lower bound on `(2X, 5X]`: for all `X ≥ 10 ^ 12`,
`Chebyshev.theta (5 * X) - Chebyshev.theta (2 * X) ≥ (1 / 4) * X`. -/
lemma theta_five_two_sub_ge {X : ℕ} (hX : 10 ^ 12 ≤ X) :
    (1 / 4 : ℝ) * (X : ℝ) ≤ Chebyshev.theta (5 * (X : ℝ)) - Chebyshev.theta (2 * (X : ℝ)) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have h2X1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by linarith
  have hX0 : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog2 := half_le_log_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  have hlo_nat := Chebyshev.theta_ge (5 * X)
  have h5X_cast : ((5 * X : ℕ) : ℝ) = 5 * (X : ℝ) := by push_cast; ring
  rw [h5X_cast] at hlo_nat
  have hhi := (Chebyshev.theta_le_psi (2 * (X : ℝ))).trans (Chebyshev.psi_le h2X1)
  have hX_q : (512 : ℝ) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : (512 : ℝ) ^ (4 : ℕ) ≤ (X : ℝ) := by
      have hnat : 512 ^ 4 ≤ X := by omega
      exact_mod_cast hnat
    calc (512 : ℝ) = ((512 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (X : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  have hX14_le34 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hlog16X : Real.log (16 * (X : ℝ)) ≤ 8 * (X : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 16 * (X : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
    have h16 : (16 * (X : ℝ)) ^ (1 / 4 : ℝ) = 2 * (X : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX0.le,
        show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16] at h1
    linarith
  have he1 : Real.log (5 * (X : ℝ) + 1) ≤ 8 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hle16 : Real.log (5 * (X : ℝ) + 1) ≤ Real.log (16 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  have he2 : 2 * Real.sqrt (5 * (X : ℝ)) * Real.log (5 * (X : ℝ)) ≤ 48 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs9 : Real.sqrt (5 * (X : ℝ)) ≤ 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (5 * (X : ℝ)) ≤ Real.sqrt (9 * (X : ℝ)) := Real.sqrt_le_sqrt (by linarith)
        _ = Real.sqrt 9 * Real.sqrt (X : ℝ) := Real.sqrt_mul (by norm_num) (X : ℝ)
        _ = 3 * (X : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_eq_rpow]
    have hl5 : Real.log (5 * (X : ℝ)) ≤ 8 * (X : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog16X
    have hl5_nn : 0 ≤ Real.log (5 * (X : ℝ)) := Real.log_nonneg (by linarith)
    calc 2 * Real.sqrt (5 * (X : ℝ)) * Real.log (5 * (X : ℝ))
        ≤ 2 * (3 * (X : ℝ) ^ (1 / 2 : ℝ)) * (8 * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (by linarith) hl5 hl5_nn (by positivity)
      _ = 48 * ((X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 48 * (X : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX0]; norm_num
  have he3 : 2 * Real.sqrt (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) ≤ 48 * (X : ℝ) ^ (3 / 4 : ℝ) := by
    have hs : 2 * Real.sqrt (2 * (X : ℝ)) ≤ 2 * Real.sqrt (5 * (X : ℝ)) := by
      have := Real.sqrt_le_sqrt (by linarith : 2 * (X : ℝ) ≤ 5 * (X : ℝ)); linarith
    have hl : Real.log (2 * (X : ℝ)) ≤ Real.log (5 * (X : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    exact (mul_le_mul hs hl (Real.log_nonneg h2X1) (by positivity)).trans he2
  have herr104 : 104 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 4 : ℝ) * (X : ℝ) := by
    have hsplit : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
      rw [← Real.rpow_add hX0]; norm_num
    calc 104 * (X : ℝ) ^ (3 / 4 : ℝ)
        ≤ 128 * (X : ℝ) ^ (3 / 4 : ℝ) := by
          have : (0 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) := by positivity
          linarith
      _ = (1 / 4 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * 512) := by ring
      _ ≤ (1 / 4 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX_q (by positivity)) (by norm_num)
      _ = (1 / 4 : ℝ) * (X : ℝ) := by rw [hsplit]
  have hmain_gap : (1 / 2 : ℝ) * (X : ℝ) ≤ 5 * (X : ℝ) * Real.log 2 - Real.log 4 * (2 * (X : ℝ)) := by
    rw [hlog4]; nlinarith
  linarith

/-- Elementary identity bound `q ≤ τ(q) * φ(q)` via `∑_{d ∣ q} φ(d) = q`. -/
lemma id_le_divisors_mul_totient {q : ℕ} (hq1 : 1 ≤ q) :
    (q : ℝ) ≤ (q.divisors.card : ℝ) * (q.totient : ℝ) := by
  have hnat : q ≤ q.divisors.card * q.totient := by
    calc q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient :=
          sum_le_sum fun d hd => Nat.le_of_dvd (Nat.totient_pos.mpr hq1)
            (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = q.divisors.card * q.totient := by rw [sum_const, smul_eq_mul]
  exact_mod_cast hnat

/-- Trivial residue-class prime error bound `≤ (12 * τ(q) / q) * x * log x` for `1 ≤ q ≤ x`, `2 ≤ x`. -/
lemma trivial_bv_error_le {x q : ℕ} (hx2 : 2 ≤ x) (hq1 : 1 ≤ q) (hqx : q ≤ x) (r : ℕ) :
    |(∑ p ∈ (Iic x).filter (fun p => p.Prime ∧ p % q = r % q), Real.log (p : ℝ)) -
      Chebyshev.theta (x : ℝ) / (q.totient : ℝ)| ≤
      ((12 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by
  classical
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq1
  have hlog2 := half_le_log_two
  have hlogx_ge : (1 / 2 : ℝ) ≤ Real.log (x : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) hxR)
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have htau_ge1 : (1 : ℝ) ≤ q.divisors.card := by
    have h1_mem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
    exact_mod_cast (Finset.card_pos.mpr ⟨1, h1_mem⟩)
  let S := (Iic x).filter (fun p => p.Prime ∧ p % q = r % q)
  have hA_nn : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
  have hA_le : (∑ p ∈ S, Real.log (p : ℝ)) ≤
      ((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by
    have hmaps : ∀ p ∈ S, p / q ∈ Iic (x / q) := fun p hp =>
      mem_Iic.mpr (Nat.div_le_div_right (mem_Iic.mp (mem_filter.mp hp).1))
    have hinj : Set.InjOn (fun p => p / q) (S : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      dsimp at hdiv
      have hm₁ := (mem_filter.mp hp₁).2.2
      have hm₂ := (mem_filter.mp hp₂).2.2
      calc p₁ = q * (p₁ / q) + p₁ % q := (Nat.div_add_mod p₁ q).symm
        _ = q * (p₂ / q) + p₂ % q := by rw [hdiv, hm₁, hm₂]
        _ = p₂ := Nat.div_add_mod p₂ q
    have hcard_nat : S.card ≤ x / q + 1 := by
      have hc := Finset.card_le_card_of_injOn (fun p => p / q) hmaps hinj
      rwa [Nat.card_Iic] at hc
    have hcard_R : (S.card : ℝ) ≤ ((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) := by
      have hdiv_le : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := Nat.cast_div_le
      have h1_le_xq : (1 : ℝ) ≤ (x : ℝ) / (q : ℝ) := (one_le_div hqR_pos).mpr (by exact_mod_cast hqx)
      have h2xq : (2 * (x : ℝ)) / (q : ℝ) = (x : ℝ) / (q : ℝ) + (x : ℝ) / (q : ℝ) := by ring
      calc (S.card : ℝ) ≤ ((x / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_nat
        _ ≤ (2 * (x : ℝ)) / (q : ℝ) := by linarith
        _ = ((2 * 1) / (q : ℝ)) * (x : ℝ) := by ring
        _ ≤ ((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_right (by linarith) hqR_pos.le
    calc ∑ p ∈ S, Real.log (p : ℝ)
        ≤ ∑ _p ∈ S, Real.log (x : ℝ) := sum_le_sum fun p hp =>
          Real.log_le_log (by exact_mod_cast (mem_filter.mp hp).2.1.pos)
            (by exact_mod_cast mem_Iic.mp (mem_filter.mp hp).1)
      _ = (S.card : ℝ) * Real.log (x : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ)) * Real.log (x : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_R hlogx_pos.le
      _ = ((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by ring
  have hB_nn : 0 ≤ Chebyshev.theta (x : ℝ) / (q.totient : ℝ) :=
    div_nonneg (Chebyshev.theta_nonneg (x : ℝ)) (Nat.cast_nonneg _)
  have hB_le : Chebyshev.theta (x : ℝ) / (q.totient : ℝ) ≤
      ((10 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by
    have htheta_hi : Chebyshev.theta (x : ℝ) ≤ 10 * (x : ℝ) * Real.log (x : ℝ) := by
      have hp_le := (Chebyshev.theta_le_psi (x : ℝ)).trans (Chebyshev.psi_le (by linarith))
      have hlog4_le : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
      have hsq_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h1 : Real.log 4 * (x : ℝ) ≤ 6 * (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have h2 : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ 2 * (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      have h3 : (2 : ℝ) ≤ 2 * (x : ℝ) * Real.log (x : ℝ) := by nlinarith
      linarith
    have hinv_phi : 1 / (q.totient : ℝ) ≤ (q.divisors.card : ℝ) / (q : ℝ) := by
      have hq_tot_pos : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr hq1)
      rw [div_le_div_iff₀ hq_tot_pos hqR_pos, one_mul]
      exact id_le_divisors_mul_totient hq1
    calc Chebyshev.theta (x : ℝ) / (q.totient : ℝ)
        = Chebyshev.theta (x : ℝ) * (1 / (q.totient : ℝ)) := by ring
      _ ≤ (10 * (x : ℝ) * Real.log (x : ℝ)) * ((q.divisors.card : ℝ) / (q : ℝ)) :=
          mul_le_mul htheta_hi hinv_phi (by positivity) (by positivity)
      _ = ((10 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by ring
  have habs_add : |(∑ p ∈ S, Real.log (p : ℝ)) - Chebyshev.theta (x : ℝ) / (q.totient : ℝ)| ≤
      (∑ p ∈ S, Real.log (p : ℝ)) + Chebyshev.theta (x : ℝ) / (q.totient : ℝ) := by
    rcases abs_cases ((∑ p ∈ S, Real.log (p : ℝ)) - Chebyshev.theta (x : ℝ) / (q.totient : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have h12 : ((2 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) +
      ((10 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) =
      ((12 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by ring
  exact habs_add.trans ((add_le_add hA_le hB_le).trans (le_of_eq h12))

/-- Pointwise residue-class prime error. -/
noncomputable def bvErr (x q r : ℕ) : ℝ :=
  |(∑ p ∈ (Iic x).filter (fun p => p.Prime ∧ p % q = r % q), Real.log (p : ℝ)) -
    Chebyshev.theta (x : ℝ) / (q.totient : ℝ)|

/-- Nonempty finite set of coprime residue representatives mod `q`. -/
def coprimeRepSet (q : ℕ) : Finset ℕ :=
  insert 1 ((range q).filter (fun a => Nat.Coprime a q))

/-- Maximizing coprime residue class `a_max x q` and maximum error `E_max y q`. -/
noncomputable def a_max (x q : ℕ) : ℕ :=
  Classical.choose (Finset.exists_max_image (coprimeRepSet q) (bvErr x q) ⟨1, mem_insert_self 1 _⟩)

noncomputable def E_max_fn (y : ℝ) (q : ℕ) : ℝ :=
  bvErr ⌊y⌋₊ q (a_max ⌊y⌋₊ q)

lemma a_max_coprime (x q : ℕ) : Nat.Coprime (a_max x q) q := by
  unfold a_max
  have hmem := (Classical.choose_spec
    (Finset.exists_max_image (coprimeRepSet q) (bvErr x q) ⟨1, mem_insert_self 1 _⟩)).1
  rcases mem_insert.mp hmem with h1 | hr
  · rw [h1]; exact Nat.coprime_one_left q
  · exact (mem_filter.mp hr).2

lemma E_max_fn_nonneg (y : ℝ) (q : ℕ) : 0 ≤ E_max_fn y q := by
  unfold E_max_fn bvErr; exact abs_nonneg _

lemma bvErr_le_E_max_fn {x q : ℕ} (hq1 : 1 ≤ q) {r : ℕ} (hr : Nat.Coprime r q) :
    bvErr x q r ≤ E_max_fn (x : ℝ) q := by
  unfold E_max_fn
  rw [Nat.floor_natCast]
  have hspec := (Classical.choose_spec
    (Finset.exists_max_image (coprimeRepSet q) (bvErr x q) ⟨1, mem_insert_self 1 _⟩)).2
  by_cases hq_eq1 : q = 1
  · subst hq_eq1
    have heq : bvErr x 1 r = bvErr x 1 1 := by unfold bvErr; simp [Nat.mod_one]
    rw [heq]
    exact hspec 1 (mem_insert_self 1 _)
  · have hq2 : 2 ≤ q := by omega
    have hmod_eq : bvErr x q r = bvErr x q (r % q) := by
      unfold bvErr; simp
    have hcop_mod : Nat.Coprime (r % q) q := by
      rw [Nat.Coprime, ← Nat.gcd_rec q r, Nat.gcd_comm]
      exact hr
    have hmem : r % q ∈ coprimeRepSet q :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt r (by omega)), hcop_mod⟩)
    rw [hmod_eq]
    exact hspec (r % q) hmem

/-- Cauchy–Schwarz bound on `∑_{q ∈ Icc 1 Q_max} τ(q)^{4k} E_max(x, q)`. -/
lemma weighted_bv_sum_sq_le (k : ℕ) {Q_max x : ℕ} (hx2 : 2 ≤ x) (hQx : Q_max ≤ x)
    {B_bv : ℝ} (_hB_nn : 0 ≤ B_bv)
    (hsum_le : ∑ q ∈ Icc 1 Q_max, E_max_fn (x : ℝ) q ≤ B_bv) :
    (∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (x : ℝ) q) ^ 2 ≤
      ((1 + Real.log (Q_max : ℝ)) ^ (2 ^ (8 * k + 2))) *
        (12 * (x : ℝ) * Real.log (x : ℝ) * B_bv) := by
  let u_q (q : ℕ) : ℝ := ((q.divisors.card : ℝ) ^ (4 * k + 1)) / Real.sqrt (q : ℝ)
  let v_q (q : ℕ) : ℝ := (Real.sqrt (q : ℝ) / (q.divisors.card : ℝ)) * E_max_fn (x : ℝ) q
  have hprod_eq : ∀ q ∈ Icc 1 Q_max,
      ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (x : ℝ) q = u_q q * v_q q := by
    intro q hq
    have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
    have hsq_ne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hq1)).ne'
    have htau_ne : (q.divisors.card : ℝ) ≠ 0 := by
      have h1_mem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨1, h1_mem⟩).ne'
    dsimp [u_q, v_q]
    rw [pow_succ]
    field_simp [hsq_ne, htau_ne]
  have hu_sq : ∀ q ∈ Icc 1 Q_max,
      (u_q q) ^ 2 = ((q.divisors.card : ℝ) ^ (8 * k + 2)) / (q : ℝ) := by
    intro q _
    dsimp [u_q]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q), ← pow_mul,
      show (4 * k + 1) * 2 = 8 * k + 2 by ring]
  have hv_sq : ∀ q ∈ Icc 1 Q_max,
      (v_q q) ^ 2 ≤ (12 * (x : ℝ) * Real.log (x : ℝ)) * E_max_fn (x : ℝ) q := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hqR_pos : (0 : ℝ) < q := by exact_mod_cast hq1
    have htau_ge1 : (1 : ℝ) ≤ q.divisors.card := by
      have h1_mem : 1 ∈ q.divisors := Nat.mem_divisors.mpr ⟨one_dvd q, by omega⟩
      exact_mod_cast (Finset.card_pos.mpr ⟨1, h1_mem⟩)
    have htriv : E_max_fn (x : ℝ) q ≤
        ((12 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ) := by
      unfold E_max_fn
      rw [Nat.floor_natCast]
      exact trivial_bv_error_le hx2 hq1 (hqQ.trans hQx) (a_max x q)
    have hq_mul : ((q : ℝ) / (q.divisors.card : ℝ)) * E_max_fn (x : ℝ) q ≤
        12 * (x : ℝ) * Real.log (x : ℝ) := by
      calc ((q : ℝ) / (q.divisors.card : ℝ)) * E_max_fn (x : ℝ) q
          ≤ ((q : ℝ) / (q.divisors.card : ℝ)) *
              (((12 * (q.divisors.card : ℝ)) / (q : ℝ)) * (x : ℝ) * Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left htriv (by positivity)
        _ = 12 * (x : ℝ) * Real.log (x : ℝ) := by
            field_simp [hqR_pos.ne', (show (q.divisors.card : ℝ) ≠ 0 by linarith)]
    have htau_sq : (q.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) ^ 2 := by nlinarith
    have hdiv_tau : (q : ℝ) / (q.divisors.card : ℝ) ^ 2 ≤ (q : ℝ) / (q.divisors.card : ℝ) :=
      div_le_div_of_nonneg_left hqR_pos.le (by positivity) htau_sq
    calc (v_q q) ^ 2
        = (((q : ℝ) / (q.divisors.card : ℝ) ^ 2) * E_max_fn (x : ℝ) q) * E_max_fn (x : ℝ) q := by
          dsimp [v_q]
          rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
          ring
      _ ≤ (((q : ℝ) / (q.divisors.card : ℝ)) * E_max_fn (x : ℝ) q) * E_max_fn (x : ℝ) q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdiv_tau (E_max_fn_nonneg _ _)) (E_max_fn_nonneg _ _)
      _ ≤ (12 * (x : ℝ) * Real.log (x : ℝ)) * E_max_fn (x : ℝ) q :=
          mul_le_mul_of_nonneg_right hq_mul (E_max_fn_nonneg _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 Q_max) u_q v_q
  rw [← sum_congr rfl hprod_eq, sum_congr rfl hu_sq] at hcs
  have hv_sum : ∑ q ∈ Icc 1 Q_max, (v_q q) ^ 2 ≤
      12 * (x : ℝ) * Real.log (x : ℝ) * B_bv := by
    have hlog_nn : 0 ≤ 12 * (x : ℝ) * Real.log (x : ℝ) := by
      have : (0 : ℝ) ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
      positivity
    calc ∑ q ∈ Icc 1 Q_max, (v_q q) ^ 2
        ≤ ∑ q ∈ Icc 1 Q_max, (12 * (x : ℝ) * Real.log (x : ℝ)) * E_max_fn (x : ℝ) q :=
          sum_le_sum hv_sq
      _ = (12 * (x : ℝ) * Real.log (x : ℝ)) * ∑ q ∈ Icc 1 Q_max, E_max_fn (x : ℝ) q := (mul_sum _ _ _).symm
      _ ≤ 12 * (x : ℝ) * Real.log (x : ℝ) * B_bv := by
          rw [mul_assoc (12 * (x : ℝ))]
          have := mul_le_mul_of_nonneg_left hsum_le hlog_nn
          linarith
  have hu_sum := sum_divisors_pow_div_le (8 * k + 2) Q_max
  exact hcs.trans (mul_le_mul hu_sum hv_sum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-- Upper bound `∑_{b ∈ R₁(M, W)} 1 / φ₁(b) ≤ 2 * (1 + log M)^2` for `5 ≤ w`. -/
lemma sum_R1_inv_phi1_le {W w M : ℕ} (hW1 : 1 ≤ W) (hw5 : 5 ≤ w)
    (hp_dvd_W : ∀ p : ℕ, p.Prime → p ≤ w → p ∣ W) :
    (∑ b ∈ R1_set M W, 1 / phi1 b) ≤ 2 * (1 + Real.log (M : ℝ)) ^ 2 := by
  have hsand := (sum_R1_div_phi1_bounds (M := M) hW1 (by omega : 4 ≤ w) hp_dvd_W
    (v := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ _ => le_rfl)).2
  have hexp_le : Real.exp (1 / ((w - 3 : ℕ) : ℝ)) ≤ 2 := by
    have hz_nn : 0 ≤ 1 / ((w - 3 : ℕ) : ℝ) := by positivity
    have hz_le : 1 / ((w - 3 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hw2 : (2 : ℝ) ≤ ((w - 3 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ w - 3 by omega)
      exact one_div_le_one_div_of_le (by norm_num) hw2
    linarith [exp_le_one_add_two_mul hz_nn hz_le]
  have hsub : R1_set M W ⊆ Icc 1 M := fun b hb => (mem_filter.mp hb).1
  have htot_sum : (∑ b ∈ R1_set M W, (1 : ℝ) / (b.totient : ℝ)) ≤ (1 + Real.log (M : ℝ)) ^ 2 := by
    calc ∑ b ∈ R1_set M W, (1 : ℝ) / (b.totient : ℝ)
        ≤ ∑ b ∈ Icc 1 M, (1 : ℝ) / (b.totient : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ b ∈ Icc 1 M, ((b.divisors.card : ℝ) ^ 1) / (b : ℝ) := by
          refine sum_le_sum fun b hb => ?_
          have hb1 : 1 ≤ b := (mem_Icc.mp hb).1
          have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
          have hbt_pos : (0 : ℝ) < b.totient := by exact_mod_cast (Nat.totient_pos.mpr hb1)
          rw [pow_one, div_le_div_iff₀ hbt_pos hb_pos, one_mul]
          exact id_le_divisors_mul_totient hb1
      _ ≤ (1 + Real.log (M : ℝ)) ^ (2 ^ 1) := sum_divisors_pow_div_le 1 M
      _ = (1 + Real.log (M : ℝ)) ^ 2 := by norm_num
  have hnn : 0 ≤ ∑ b ∈ R1_set M W, (1 : ℝ) / (b.totient : ℝ) := sum_nonneg fun _ _ => by positivity
  exact hsand.trans (mul_le_mul hexp_le htot_sum hnn (by norm_num))

set_option maxHeartbeats 3200000 in
/-- Maynard's bounded prime gaps theorem (`m = 1`) conditional on Bombieri–Vinogradov at any
positive level `θ > 0`. -/
theorem maynard_bounded_gaps_conditional :
    OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.H2 := by
  classical
  intro θ hθ hBV
  let θ₀ : ℝ := min (θ / 2) (1 / 4)
  have hθ₀_pos : 0 < θ₀ := lt_min (by positivity) (by norm_num)
  have hθ₀_le_half : 2 * θ₀ ≤ θ := by
    have : θ₀ ≤ θ / 2 := min_le_left _ _; linarith
  have hθ₀_le_qtr : θ₀ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = max 200 (⌈Real.exp (900000 / θ₀)⌉₊ + 1) := ⟨_, rfl⟩
  have hk200 : 200 ≤ k := hk_def ▸ le_max_left _ _
  have hk_pos : 0 < k := by omega
  have hkR : (200 : ℝ) ≤ k := by exact_mod_cast hk200
  have hk_posR : (0 : ℝ) < k := by linarith
  have hlog2 := half_le_log_two
  have hlogk_ge3 : 3 ≤ Real.log (k : ℝ) := by
    have h64 : (2 : ℝ) ^ (6 : ℕ) ≤ (k : ℝ) := by norm_num; linarith
    have hl := Real.log_le_log (by positivity) h64
    rw [Real.log_pow] at hl; push_cast at hl; linarith
  have hθk_ge : 900000 ≤ θ₀ * Real.log (k : ℝ) := by
    have hlt_k : Real.exp (900000 / θ₀) < (k : ℝ) := by
      have h1 : ⌈Real.exp (900000 / θ₀)⌉₊ + 1 ≤ k := hk_def ▸ le_max_right _ _
      have h2 : Real.exp (900000 / θ₀) ≤ (⌈Real.exp (900000 / θ₀)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈Real.exp (900000 / θ₀)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog_lt : 900000 / θ₀ < Real.log (k : ℝ) := by
      rw [← Real.log_exp (900000 / θ₀)]
      exact Real.log_lt_log (Real.exp_pos _) hlt_k
    rw [mul_comm]
    exact ((div_lt_iff₀ hθ₀_pos).mp hlog_lt).le
  clear hk_def
  refine ⟨k, fun H hH_card hH_adm N => ?_⟩
  -- Extract `k`-element subset `H₀ ⊆ H` and injective enumeration `h : Fin k → ℕ`
  obtain ⟨H₀, hH₀_sub, hH₀_card⟩ := Finset.exists_subset_card_eq hH_card
  let e_H : Fin k ≃ H₀ := (Fintype.equivFinOfCardEq (by simp [hH₀_card])).symm
  let h : Fin k → ℕ := fun i => (e_H i).1
  have hh_inj : Function.Injective h := fun i j hij => e_H.injective (Subtype.ext hij)
  have hh_mem_H₀ : ∀ i, h i ∈ H₀ := fun i => (e_H i).2
  have hh_mem_H : ∀ i, h i ∈ H := fun i => hH₀_sub (hh_mem_H₀ i)
  have hH₀_adm : ∀ p : ℕ, p.Prime → ∃ x : ℕ, ∀ a ∈ H₀, ¬ p ∣ x + a := fun p hp => by
    obtain ⟨x, hx⟩ := hH_adm p hp
    exact ⟨x, fun a ha => hx a (hH₀_sub ha)⟩
  -- Choose `w`, `W`, and `W`-trick residue `b₀`
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ, w = max (100 * k ^ 3) (H.sup id + 1) := ⟨_, rfl⟩
  have hw_ge : 100 * k ^ 3 ≤ w := hw_def ▸ le_max_left _ _
  have hw5 : 5 ≤ w := by
    have : 100 * 200 ^ 3 ≤ w := le_trans (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hk200 3)) hw_ge
    omega
  have hw4 : 4 ≤ w := by omega
  have hh_lt : ∀ i, h i < w := fun i =>
    hw_def ▸ lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hh_mem_H i))) (le_max_right _ _)
  clear hw_def
  obtain ⟨hW1, _, _, hp_dvd_W, b₀, hb₀_lt, hb₀_H₀⟩ :=
    exists_W_trick_residue hH₀_adm (by omega : 2 ≤ w)
  obtain ⟨W, hW_def⟩ : ∃ W : ℕ, W = ∏ p ∈ Nat.primesLE w, p := ⟨_, rfl⟩
  rw [← hW_def] at hW1 hp_dvd_W hb₀_lt hb₀_H₀
  clear hW_def
  have hb₀_cop : ∀ i : Fin k, Nat.Coprime (b₀ + h i) W := fun i => hb₀_H₀ (h i) (hh_mem_H₀ i)
  have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW1
  have hWt_posR : (0 : ℝ) < W.totient := by exact_mod_cast (Nat.totient_pos.mpr hW1)
  let c_W : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW_pos : 0 < c_W := div_pos hWt_posR hW_posR
  -- Query Bombieri–Vinogradov at exponent `C_bv = 2 ^ (8 * k + 2) + 8 * k + 4`
  let D₁ : ℕ := 2 ^ (8 * k + 2)
  let D₂ : ℕ := 2 ^ (2 * k)
  let C_bv : ℕ := D₁ + 8 * k + 4
  obtain ⟨x₀, hx₀_BV⟩ := hBV (C_bv : ℝ)
  -- Sieve scale constants
  let B : ℝ := 8 * (k : ℝ) * Real.log (k : ℝ)
  let T₀ : ℝ := 1 / (8 * Real.log (k : ℝ))
  have hB_pos : 0 < B := by positivity
  have hT₀_pos : 0 < T₀ := by positivity
  let m_deg : ℕ := D₂ + 2 * k
  have hm_deg_pos : 0 < m_deg := Nat.add_pos_right D₂ (Nat.mul_pos (by norm_num) hk_pos)
  -- Abstract exponential constants into opaque variables so tactics never unfold huge powers!
  obtain ⟨K_bv, hK_bv_eq, hK_bv_pos⟩ : ∃ K : ℝ, K = (2 : ℝ) ^ (8 * k + D₁) ∧ 0 < K :=
    ⟨(2 : ℝ) ^ (8 * k + D₁), rfl, by positivity⟩
  obtain ⟨M_rem, hM_rem_eq, hM_rem_pos⟩ : ∃ M : ℝ, M = ((32 * (m_deg : ℝ)) ^ m_deg) ^ 2 ∧ 0 < M :=
    ⟨((32 * (m_deg : ℝ)) ^ m_deg) ^ 2, rfl, by positivity⟩
  -- Choose `N₀` sufficiently large so `X = W * N₀` satisfies every asymptotic threshold at once!
  let L_req : ℝ :=
    max 100
      (max ((2 / θ₀) * ((20 * B * (7200 * (W : ℝ) + 2402)) / c_W + 10))
        (max ((4 / (θ₀ * T₀)) * Real.log 4)
          (max ((2 / θ₀) * Real.log ((W : ℝ) + 2))
            (432 * K_bv * (4 * (W : ℝ) * (k : ℝ)) ^ 2 + 10))))
  let X_req : ℝ :=
    max (10 ^ 12 : ℝ)
      (max (x₀ + 10)
        (max (((W : ℝ) + (w : ℝ) + (N : ℝ) + 10))
          (max (Real.exp L_req)
            (((W : ℝ) * M_rem + 10) ^ 2))))
  obtain ⟨N₀, hN₀_def⟩ : ∃ N₀ : ℕ, N₀ = ⌈X_req⌉₊ + 10 := ⟨_, rfl⟩
  obtain ⟨X, hX_eq⟩ : ∃ X : ℕ, X = W * N₀ := ⟨_, rfl⟩
  have hX_ge_N₀ : N₀ ≤ X := hX_eq ▸ Nat.le_mul_of_pos_left N₀ hW1
  have hX_gt_req : X_req < (X : ℝ) := by
    have h1 : X_req ≤ (⌈X_req⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈X_req⌉₊ : ℝ) + 10 ≤ (N₀ : ℝ) := by rw [hN₀_def]; exact_mod_cast le_rfl
    have h3 : (N₀ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_N₀
    linarith only [h1, h2, h3]
  have hX_ge_10_12 : 10 ^ 12 ≤ X := by
    have : (10 ^ 12 : ℝ) ≤ (X : ℝ) := (le_max_left _ _).trans hX_gt_req.le
    exact_mod_cast this
  have hX_ge2 : 2 ≤ X := by omega
  have hXR_pos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX_ge_x₀ : x₀ ≤ (X : ℝ) := by
    have h := (le_max_left _ _).trans ((le_max_right _ _).trans hX_gt_req.le)
    linarith only [h]
  have hX_ge_WwN : W + w + N + 2 ≤ X := by
    have : (W : ℝ) + (w : ℝ) + (N : ℝ) + 2 ≤ (X : ℝ) := by
      have h := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_gt_req.le))
      linarith only [h]
    exact_mod_cast this
  have hX_ge_exp : Real.exp L_req ≤ (X : ℝ) :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_gt_req.le)))
  have hX_ge_rem : ((W : ℝ) * M_rem + 10) ^ 2 ≤ (X : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hX_gt_req.le)))
  have hlogX_ge_Lreq : L_req ≤ Real.log (X : ℝ) := by
    rw [← Real.log_exp L_req]
    exact Real.log_le_log (Real.exp_pos _) hX_ge_exp
  have hlogX_ge100 : 100 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlogX_ge_Lreq
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge100]
  -- Define `R = X ^ (θ₀ / 2)`, `L = log R`, `β = B / L`, `M_T`, `M_R`, and `u`
  let R : ℝ := (X : ℝ) ^ (θ₀ / 2)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hXR_pos _
  let L : ℝ := Real.log R
  have hL_eq : L = (θ₀ / 2) * Real.log (X : ℝ) := Real.log_rpow hXR_pos (θ₀ / 2)
  have hL_large : (20 * B * (7200 * (W : ℝ) + 2402)) / c_W ≤ L := by
    have h1 : (2 / θ₀) * ((20 * B * (7200 * (W : ℝ) + 2402)) / c_W + 10) ≤ Real.log (X : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_ge_Lreq)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ₀ / 2 by positivity)
    rw [← mul_assoc, show (θ₀ / 2) * (2 / θ₀) = 1 by field_simp [hθ₀_pos.ne'], one_mul] at h2
    rw [hL_eq]; linarith
  have hRT_ge4 : 4 ≤ R ^ (T₀ / 2) := by
    have h1 : (4 / (θ₀ * T₀)) * Real.log 4 ≤ Real.log (X : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlogX_ge_Lreq))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (θ₀ * T₀) / 4 by positivity)
    rw [← mul_assoc, show ((θ₀ * T₀) / 4) * (4 / (θ₀ * T₀)) = 1 by
      field_simp [hθ₀_pos.ne', hT₀_pos.ne'], one_mul] at h2
    have hrpow : R ^ (T₀ / 2) = Real.exp (((θ₀ * T₀) / 4) * Real.log (X : ℝ)) := by
      dsimp [R]
      rw [← Real.rpow_mul hXR_pos.le, Real.rpow_def_of_pos hXR_pos]
      congr 1; ring
    rw [hrpow]
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (((θ₀ * T₀) / 4) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr h2
  have hR_ge2 : 2 ≤ R := by
    have hT2_le1 : T₀ / 2 ≤ 1 := by
      dsimp [T₀]
      rw [div_le_iff₀ (by norm_num), one_mul, div_le_iff₀ (by positivity)]
      linarith
    by_contra! hlt2
    have : R ^ (T₀ / 2) ≤ 2 ^ (1 : ℝ) :=
      (Real.rpow_le_rpow hR_pos.le hlt2.le (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hT2_le1)
    rw [Real.rpow_one] at this; linarith
  have hW_le_Xθ₀ : (W : ℝ) ≤ (X : ℝ) ^ (θ₀ / 2) := by
    have h1 : (2 / θ₀) * Real.log ((W : ℝ) + 2) ≤ Real.log (X : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hlogX_ge_Lreq)))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ θ₀ / 2 by positivity)
    rw [← mul_assoc, show (θ₀ / 2) * (2 / θ₀) = 1 by field_simp [hθ₀_pos.ne'], one_mul] at h2
    calc (W : ℝ) ≤ (W : ℝ) + 2 := by linarith
      _ = Real.exp (Real.log ((W : ℝ) + 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp ((θ₀ / 2) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr h2
      _ = (X : ℝ) ^ (θ₀ / 2) := by rw [Real.rpow_def_of_pos hXR_pos, mul_comm]
  have hlogX_bv : 432 * K_bv * (4 * (W : ℝ) * (k : ℝ)) ^ 2 ≤ Real.log (X : ℝ) := by
    have h := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hlogX_ge_Lreq)))
    linarith only [h]
  clear hN₀_def L_req X_req hX_gt_req hX_ge_exp hlogX_ge_Lreq
  let β : ℝ := B / L
  let M_T : ℕ := ⌊R ^ T₀⌋₊
  let M_R : ℕ := ⌊R⌋₊
  let u (r : ℕ) : ℝ := (1 + β * Real.log (r : ℝ))⁻¹
  let J1_t : ℝ := ∑ r₀ ∈ R1_set M_T W, u r₀ / phi1 r₀
  let J2_t : ℝ := ∑ r₀ ∈ R1_set M_T W, (u r₀) ^ 2 / phi1 r₀
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hβ_pos : 0 < β := div_pos hB_pos hL_pos
  have hu_nn : ∀ r ∈ Icc 1 M_T, 0 ≤ u r := fun r hr => by
    have hl : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hr).1)
    exact inv_nonneg.mpr (by positivity)
  have hu_le1 : ∀ r ∈ Icc 1 M_T, u r ≤ 1 := fun r hr => by
    dsimp [u]
    have hl : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hr).1)
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hu_anti : ∀ r₁ r₂, 1 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ M_T → u r₂ ≤ u r₁ := fun r₁ r₂ hr1 h12 _ => by
    dsimp [u]
    have hl1 : 0 ≤ Real.log (r₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hr1)
    have hl12 : Real.log (r₁ : ℝ) ≤ Real.log (r₂ : ℝ) :=
      Real.log_le_log (by exact_mod_cast hr1) (by exact_mod_cast h12)
    exact inv_anti₀ (by positivity) (by nlinarith)
  have hT₀_le1 : T₀ ≤ 1 := by
    dsimp [T₀]; rw [div_le_one (by positivity)]; linarith
  have hMT_le_MR : M_T ≤ M_R :=
    Nat.floor_mono ((Real.rpow_le_rpow_of_exponent_le (by linarith) hT₀_le1).trans (le_of_eq (Real.rpow_one R)))
  have hMR_le_R : (M_R : ℝ) ≤ R := Nat.floor_le hR_pos.le
  have hMR1 : 1 ≤ M_R := Nat.le_floor (by norm_num; linarith only [hR_ge2] : ((1 : ℕ) : ℝ) ≤ R)
  have hMT_le_MR_R : (M_T : ℝ) ≤ R := (by exact_mod_cast hMT_le_MR : (M_T : ℝ) ≤ M_R).trans hMR_le_R
  have hR_le_X18 : R ≤ (X : ℝ) ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith only [hθ₀_le_qtr])
  have hMR_lt_X : M_R < X := by
    have h1ltX : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
    have hR_lt_X : R < (X : ℝ) := by
      calc R = (X : ℝ) ^ (θ₀ / 2) := rfl
        _ < (X : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1ltX (by linarith only [hθ₀_le_qtr])
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast (hMR_le_R.trans_lt hR_lt_X)
  -- Extract `J1_t`, `J2_t` bounds at `m₀ = ⟨0, hk_pos⟩` and clear the large sum component
  let m₀ : Fin k := ⟨0, hk_pos⟩
  have hsig_m₀ := sigma2_heavy_tail_ge hk200 hW1 hw_ge hp_dvd_W hR_ge2 hRT_ge4 hL_large m₀
  have hJ1_lo : c_W * (1 / (4 * β)) * Real.log (k : ℝ) ≤ J1_t := hsig_m₀.2.1
  have hJ2_hi : J2_t ≤ 2 * c_W * (1 / β) := hsig_m₀.2.2.1
  have hJ2_ge1 : 1 ≤ J2_t := hsig_m₀.2.2.2
  clear hsig_m₀
  have hJ2k_ge1 : 1 ≤ J2_t ^ k := one_le_pow₀ hJ2_ge1
  have hJ2_pos : 0 < J2_t := lt_of_lt_of_le zero_lt_one hJ2_ge1
  have hJ1_pos : 0 < J1_t := lt_of_lt_of_le (by positivity) hJ1_lo
  -- Bound `Λ_b = (∑_{b ∈ R₁(M_T, W)} 1 / φ₁(b))^k ≤ (2 * log X)^(2 * k)`
  let Λ_b : ℝ := (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ k
  have hphi1_ptT := (tail_sqfree_phi1_sq_sum_le (M := M_T) hw4 hp_dvd_W).1
  have hΛ_nn : 0 ≤ Λ_b := pow_nonneg (sum_nonneg fun b hb =>
    one_div_nonneg.mpr (hphi1_ptT b (mem_R1_set.mp hb).1.1 (mem_R1_set.mp hb).2.1 (mem_R1_set.mp hb).2.2).1.le) k
  have h1_logR_le : 1 + Real.log (M_R : ℝ) ≤ 2 * Real.log (X : ℝ) := by
    have hl : Real.log (M_R : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hMR1) (by exact_mod_cast hMR_lt_X.le)
    linarith only [hl, hlogX_ge100]
  have hΛ_le : Λ_b ≤ (2 * Real.log (X : ℝ)) ^ (2 * k) := by
    have hbase : ∑ b ∈ R1_set M_T W, 1 / phi1 b ≤ (2 * Real.log (X : ℝ)) ^ 2 := by
      have h1 := sum_R1_inv_phi1_le (M := M_T) hW1 hw5 hp_dvd_W
      have hlT : 1 + Real.log (M_T : ℝ) ≤ Real.log (X : ℝ) := by
        by_cases hMT0 : M_T = 0
        · rw [hMT0]; simp; linarith only [hlogX_ge100]
        · have hMT1 : 1 ≤ M_T := Nat.pos_of_ne_zero hMT0
          have hl : Real.log (M_T : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast hMT1) hMT_le_MR_R
          rw [hL_eq] at hl
          have h8 : (θ₀ / 2) * Real.log (X : ℝ) ≤ (1 / 8 : ℝ) * Real.log (X : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith only [hθ₀_le_qtr]) hlogX_pos.le
          linarith only [hl, h8, hlogX_ge100]
      have h1_nn : 0 ≤ 1 + Real.log (M_T : ℝ) := by
        by_cases hMT0 : M_T = 0
        · rw [hMT0]; simp
        · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hMT0)))
      calc ∑ b ∈ R1_set M_T W, 1 / phi1 b
          ≤ 2 * (1 + Real.log (M_T : ℝ)) ^ 2 := h1
        _ ≤ 2 * (Real.log (X : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1_nn hlT 2) (by norm_num)
        _ ≤ 4 * (Real.log (X : ℝ)) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = (2 * Real.log (X : ℝ)) ^ 2 := by ring
    have hbase_nn : 0 ≤ ∑ b ∈ R1_set M_T W, 1 / phi1 b := sum_nonneg fun b hb =>
      one_div_nonneg.mpr (hphi1_ptT b (mem_R1_set.mp hb).1.1 (mem_R1_set.mp hb).2.1 (mem_R1_set.mp hb).2.2).1.le
    calc Λ_b ≤ ((2 * Real.log (X : ℝ)) ^ 2) ^ k := pow_le_pow_left₀ hbase_nn hbase k
      _ = (2 * Real.log (X : ℝ)) ^ (2 * k) := (pow_mul _ 2 k).symm
  -- 1. Upper bound `S₁ ≤ (6 / W) * X * J2_t ^ k`
  let S₁ : ℝ := ∑ n ∈ Ioc N₀ (5 * N₀), (sieveW k M_T M_R W b₀ h u n) ^ 2
  have hS1_le : S₁ ≤ (6 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by
    have hphys := S1_upper_bound (M_T := M_T) (M_R := M_R) hp_dvd_W hh_inj hh_lt hb₀_cop u N₀
    have hsig1 := sigma1_le (k := k) hW1 hw4 hp_dvd_W hMT_le_MR hu_nn hu_anti
    have hexp_s1 : Real.exp (((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ)) ≤ 5 / 4 := by
      have hw3_ge : (99 * (k : ℝ) ^ 3 : ℝ) ≤ ((w - 3 : ℕ) : ℝ) := by
        have : 3 ≤ k ^ 3 := le_trans (by norm_num : 3 ≤ 200 ^ 3) (Nat.pow_le_pow_left hk200 3)
        exact_mod_cast (show 99 * k ^ 3 ≤ w - 3 by omega)
      have hz_nn : 0 ≤ ((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ) := by positivity
      have hz_le : ((k * (k + 1) : ℕ) : ℝ) / ((w - 3 : ℕ) : ℝ) ≤ 1 / 8 := by
        have hw3_pos : (0 : ℝ) < ((w - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < w - 3 by omega)
        rw [div_le_div_iff₀ hw3_pos (by norm_num)]
        have hk_up : ((k * (k + 1) : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by push_cast; nlinarith only [hkR]
        have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
        have hk3_lo : 16 * (k : ℝ) ^ 2 ≤ 99 * (k : ℝ) ^ 3 := by nlinarith only [hkR, hk2_nn]
        linarith only [hk_up, hk3_lo, hw3_ge]
      have hexp_bd := exp_le_one_add_two_mul hz_nn (hz_le.trans (by norm_num))
      linarith only [hexp_bd, hz_le]
    have hmain_s1 : 4 * (N₀ : ℝ) *
        (∑ d ∈ DSet k M_R W, ∑ e ∈ DSet k M_R W,
          if CrossCoprime d e then
            (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
              (∏ i : Fin k, (Nat.lcm (d i) (e i) : ℝ))
          else 0) ≤ (5 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by
      have hXN : 4 * (N₀ : ℝ) = (4 / (W : ℝ)) * (X : ℝ) := by
        rw [hX_eq]; push_cast; field_simp [hW_posR.ne']
      rw [hXN]
      calc (4 / (W : ℝ)) * (X : ℝ) * _
          ≤ (4 / (W : ℝ)) * (X : ℝ) * ((5 / 4 : ℝ) * J2_t ^ k) :=
            mul_le_mul_of_nonneg_left
              (hsig1.trans (mul_le_mul_of_nonneg_right hexp_s1 (pow_nonneg hJ2_pos.le k))) (by positivity)
        _ = (5 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by ring
    -- Bound `(∑ |λ_d|)^2 ≤ (1 / W) * X * J2_t ^ k`
    have hrem_s1 : (∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d|) ^ 2 ≤
        (1 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by
      have hsum_abs := sum_abs_maynardLam_le (k := k) (M_R := M_R) hw4 hp_dvd_W hu_nn hu_le1
      have h1_log_nn : 0 ≤ 1 + Real.log (M_R : ℝ) :=
        add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hMR1))
      have hlog_rpow : 2 * Real.log (X : ℝ) ≤
          (32 * (m_deg : ℝ)) * (X : ℝ) ^ (1 / (8 * (m_deg : ℝ))) := by
        have hm_pos : (0 : ℝ) < 1 / (8 * (m_deg : ℝ)) := by positivity
        have h1 := Real.log_le_rpow_div hXR_pos.le hm_pos
        have hdiv : ((X : ℝ) ^ (1 / (8 * (m_deg : ℝ)))) / (1 / (8 * (m_deg : ℝ))) =
            (8 * (m_deg : ℝ)) * (X : ℝ) ^ (1 / (8 * (m_deg : ℝ))) := by
          field_simp [(show (m_deg : ℝ) ≠ 0 by exact_mod_cast hm_deg_pos.ne')]
        rw [hdiv] at h1
        have hrp_nn : 0 ≤ (m_deg : ℝ) * (X : ℝ) ^ (1 / (8 * (m_deg : ℝ))) := by positivity
        linarith only [h1, hrp_nn]
      have hpow_m : (2 * Real.log (X : ℝ)) ^ m_deg ≤
          ((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 * Real.log (X : ℝ)) ^ m_deg
            ≤ ((32 * (m_deg : ℝ)) * (X : ℝ) ^ (1 / (8 * (m_deg : ℝ)))) ^ m_deg :=
              pow_le_pow_left₀ (by positivity) hlog_rpow m_deg
          _ = ((32 * (m_deg : ℝ)) ^ m_deg) * ((X : ℝ) ^ (1 / (8 * (m_deg : ℝ)))) ^ m_deg :=
              mul_pow _ _ _
          _ = ((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 8 : ℝ) := by
              congr 1
              rw [← Real.rpow_natCast, ← Real.rpow_mul hXR_pos.le]
              congr 1
              field_simp [(show (m_deg : ℝ) ≠ 0 by exact_mod_cast hm_deg_pos.ne')]
      have habs_le : ∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d| ≤
          ((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 4 : ℝ) := by
        calc ∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d|
            ≤ (M_R : ℝ) * (1 + Real.log (M_R : ℝ)) ^ D₂ * Λ_b := hsum_abs
          _ ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) * ((2 * Real.log (X : ℝ)) ^ D₂) *
                ((2 * Real.log (X : ℝ)) ^ (2 * k)) := by
              have hm1 := mul_le_mul (hMR_le_R.trans hR_le_X18)
                (pow_le_pow_left₀ h1_log_nn h1_logR_le D₂) (pow_nonneg h1_log_nn D₂) (by positivity)
              exact mul_le_mul hm1 hΛ_le hΛ_nn (by positivity)
          _ = ((X : ℝ) ^ (1 / 8 : ℝ)) * (2 * Real.log (X : ℝ)) ^ m_deg := by
              rw [mul_assoc, ← pow_add]
          _ ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) * (((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_m (by positivity)
          _ = ((32 * (m_deg : ℝ)) ^ m_deg) * ((X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = ((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_add hXR_pos]; norm_num
      have habs_nn : 0 ≤ ∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d| :=
        sum_nonneg fun _ _ => abs_nonneg _
      have hsq_12 : (((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          M_rem * (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hM_rem_eq, mul_pow, sq ((X : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_add hXR_pos]; norm_num
      have hX_half : M_rem * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (1 / (W : ℝ)) * (X : ℝ) := by
        have hX_split : (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXR_pos]; norm_num
        have hW_X12 : (W : ℝ) * M_rem ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : ((W : ℝ) * M_rem) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            rw [sq ((X : ℝ) ^ (1 / 2 : ℝ)), hX_split]
            calc ((W : ℝ) * M_rem) ^ 2
                ≤ ((W : ℝ) * M_rem + 10) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith only) 2
              _ ≤ (X : ℝ) := hX_ge_rem
          exact le_of_sq_le_sq_nonneg (by positivity) hsq
        rw [div_mul_eq_mul_div, le_div_iff₀ hW_posR]
        calc (M_rem * (X : ℝ) ^ (1 / 2 : ℝ)) * (W : ℝ)
            = ((W : ℝ) * M_rem) * (X : ℝ) ^ (1 / 2 : ℝ) := by ring
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hW_X12 (by positivity)
          _ = 1 * (X : ℝ) := by rw [hX_split, one_mul]
      calc (∑ d ∈ DSet k M_R W, |maynardLam k M_T M_R W u d|) ^ 2
          ≤ (((32 * (m_deg : ℝ)) ^ m_deg) * (X : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ habs_nn habs_le 2
        _ ≤ (1 / (W : ℝ)) * (X : ℝ) := by rw [hsq_12]; exact hX_half
        _ = ((1 / (W : ℝ)) * (X : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((1 / (W : ℝ)) * (X : ℝ)) * J2_t ^ k := mul_le_mul_of_nonneg_left hJ2k_ge1 (by positivity)
        _ = (1 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by ring
    have h6 : (5 / (W : ℝ)) * (X : ℝ) * J2_t ^ k + (1 / (W : ℝ)) * (X : ℝ) * J2_t ^ k =
        (6 / (W : ℝ)) * (X : ℝ) * J2_t ^ k := by ring
    exact hphys.trans ((add_le_add hmain_s1 hrem_s1).trans (le_of_eq h6))
  -- 2. Lower bound `S₂^{(m)}` for each `m : Fin k`
  let Q_max : ℕ := W * M_R ^ 2
  have hQmax_le_Xθ : ∀ x : ℕ, X ≤ x → Q_max ≤ ⌊(x : ℝ) ^ θ⌋₊ := by
    intro x hx
    have hQ_R : (Q_max : ℝ) ≤ (x : ℝ) ^ θ := by
      dsimp [Q_max]
      push_cast
      have hMR2 : (M_R : ℝ) ^ 2 ≤ (X : ℝ) ^ θ₀ := by
        calc (M_R : ℝ) ^ 2 ≤ R ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hMR_le_R 2
          _ = (X : ℝ) ^ θ₀ := by
              dsimp [R]; rw [← Real.rpow_natCast, ← Real.rpow_mul hXR_pos.le]; congr 1; ring
      calc (W : ℝ) * (M_R : ℝ) ^ 2
          ≤ ((X : ℝ) ^ (θ₀ / 2)) * ((X : ℝ) ^ θ₀) :=
            mul_le_mul hW_le_Xθ₀ hMR2 (by positivity) (by positivity)
        _ = (X : ℝ) ^ (3 * θ₀ / 2) := by rw [← Real.rpow_add hXR_pos]; congr 1; ring
        _ ≤ (X : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
        _ ≤ (x : ℝ) ^ θ := Real.rpow_le_rpow hXR_pos.le (by exact_mod_cast hx) hθ.le
    exact Nat.le_floor hQ_R
  have hQmax_le_X : Q_max ≤ X := by
    have hQ_R : (Q_max : ℝ) ≤ (X : ℝ) := by
      dsimp [Q_max]; push_cast
      have hMR2 : (M_R : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        calc (M_R : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 8 : ℝ)) ^ (2 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (hMR_le_R.trans hR_le_X18) 2
          _ = (X : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXR_pos.le]; norm_num
      have hW_18 : (W : ℝ) ≤ (X : ℝ) ^ (1 / 8 : ℝ) := hW_le_Xθ₀.trans hR_le_X18
      calc (W : ℝ) * (M_R : ℝ) ^ 2
          ≤ (X : ℝ) ^ (1 / 8 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hW_18 hMR2 (by positivity) (by positivity)
        _ = (X : ℝ) ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hXR_pos]; norm_num
        _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
        _ = (X : ℝ) := Real.rpow_one _
    exact_mod_cast hQ_R
  have hBV_single : ∀ x : ℕ, X ≤ x → x ≤ 6 * X →
      Λ_b ^ 2 * (∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (x : ℝ) q) ≤
        (X : ℝ) / (4 * (W : ℝ) * (k : ℝ)) := by
    intro x hx_lo hx_hi
    have hx2 : 2 ≤ x := hX_ge2.trans hx_lo
    have hxR_lo : (X : ℝ) ≤ x := by exact_mod_cast hx_lo
    have hxR_hi : (x : ℝ) ≤ 6 * (X : ℝ) := by exact_mod_cast hx_hi
    have hlogx_lo : Real.log (X : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log hXR_pos hxR_lo
    have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le hlogX_pos hlogx_lo
    have hsub_q : Icc 1 Q_max ⊆ Icc 1 ⌊(x : ℝ) ^ θ⌋₊ := Icc_subset_Icc_right (hQmax_le_Xθ x hx_lo)
    have hbv_raw := hx₀_BV (x : ℝ) (hX_ge_x₀.trans hxR_lo) (a_max x) (a_max_coprime x)
    have hbv_eq : ∀ q : ℕ,
        |(∑ p ∈ (Iic ⌊(x : ℝ)⌋₊).filter (fun p => p.Prime ∧ p % q = a_max x q % q), Real.log (p : ℝ)) -
          Chebyshev.theta (x : ℝ) / (q.totient : ℝ)| = E_max_fn (x : ℝ) q := by
      intro q; unfold E_max_fn bvErr; rw [Nat.floor_natCast]
    simp_rw [hbv_eq] at hbv_raw
    let B_bv : ℝ := (x : ℝ) / (Real.log (x : ℝ)) ^ (C_bv : ℝ)
    have hB_bv_nn : 0 ≤ B_bv := div_nonneg (by positivity) (Real.rpow_nonneg hlogx_pos.le _)
    have hsum_E : ∑ q ∈ Icc 1 Q_max, E_max_fn (x : ℝ) q ≤ B_bv :=
      (sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ => E_max_fn_nonneg _ _).trans hbv_raw
    have hcs_sq := weighted_bv_sum_sq_le k hx2 (hQmax_le_X.trans hx_lo) hB_bv_nn hsum_E
    have h1_logQ : 1 + Real.log (Q_max : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      by_cases hQ0 : Q_max = 0
      · rw [hQ0]; simp; linarith only [hlogX_ge100, hlogx_lo]
      · have hQ1 : 1 ≤ Q_max := Nat.pos_of_ne_zero hQ0
        have hl : Real.log (Q_max : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by exact_mod_cast hQ1) (by exact_mod_cast (hQmax_le_X.trans hx_lo))
        linarith only [hl, hlogX_ge100, hlogx_lo]
    have h1_logQ_nn : 0 ≤ 1 + Real.log (Q_max : ℝ) := by
      by_cases hQ0 : Q_max = 0
      · rw [hQ0]; simp
      · exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (Nat.pos_of_ne_zero hQ0)))
    have hΛ4_le : Λ_b ^ 4 ≤ (2 * Real.log (x : ℝ)) ^ (8 * k) := by
      calc Λ_b ^ 4 ≤ ((2 * Real.log (X : ℝ)) ^ (2 * k)) ^ 4 := pow_le_pow_left₀ hΛ_nn hΛ_le 4
        _ = (2 * Real.log (X : ℝ)) ^ (8 * k) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (2 * Real.log (x : ℝ)) ^ (8 * k) :=
            pow_le_pow_left₀ (by positivity) (by linarith only [hlogx_lo]) (8 * k)
    let lhs_val : ℝ := Λ_b ^ 2 * ∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (x : ℝ) q
    have hB_bv_nat : B_bv = (x : ℝ) / (Real.log (x : ℝ)) ^ C_bv := by
      dsimp [B_bv]; rw [Real.rpow_natCast]
    have hlhs_sq : lhs_val ^ 2 ≤ ((X : ℝ) / (4 * (W : ℝ) * (k : ℝ))) ^ 2 := by
      have h1 : lhs_val ^ 2 ≤
          ((2 * Real.log (x : ℝ)) ^ (8 * k)) *
            (((2 * Real.log (x : ℝ)) ^ D₁) * (12 * (x : ℝ) * Real.log (x : ℝ) * B_bv)) := by
        dsimp [lhs_val]
        rw [mul_pow, show (Λ_b ^ 2) ^ 2 = Λ_b ^ 4 by ring]
        exact mul_le_mul hΛ4_le
          (hcs_sq.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1_logQ_nn h1_logQ D₁) (by positivity)))
          (sq_nonneg _) (by positivity)
      have h2 : ((2 * Real.log (x : ℝ)) ^ (8 * k)) *
            (((2 * Real.log (x : ℝ)) ^ D₁) * (12 * (x : ℝ) * Real.log (x : ℝ) * B_bv)) =
          (12 * K_bv * (x : ℝ) ^ 2) / (Real.log (x : ℝ)) ^ 3 := by
        rw [hB_bv_nat, hK_bv_eq]
        dsimp [C_bv]
        have hl_ne : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
        rw [mul_pow 2 (Real.log (x : ℝ)) (8 * k), mul_pow 2 (Real.log (x : ℝ)) D₁,
          show D₁ + 8 * k + 4 = (8 * k + D₁) + 1 + 3 by ring, pow_add, pow_add, pow_add, pow_one]
        field_simp [hl_ne]; ring
      have hx2_le : (x : ℝ) ^ 2 ≤ 36 * (X : ℝ) ^ 2 := by
        calc (x : ℝ) ^ 2 ≤ (6 * (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg x) hxR_hi 2
          _ = 36 * (X : ℝ) ^ 2 := by ring
      have hlog3_ge : 432 * K_bv * (4 * (W : ℝ) * (k : ℝ)) ^ 2 ≤ (Real.log (x : ℝ)) ^ 3 := by
        have h1_le_lx : 1 ≤ Real.log (x : ℝ) := by linarith only [hlogX_ge100, hlogx_lo]
        have hlx_le3 : Real.log (x : ℝ) ^ 1 ≤ Real.log (x : ℝ) ^ 3 := pow_le_pow_right₀ h1_le_lx (by norm_num)
        rw [pow_one] at hlx_le3
        exact hlogX_bv.trans (hlogx_lo.trans hlx_le3)
      have hquot : (12 * K_bv * (x : ℝ) ^ 2) / (Real.log (x : ℝ)) ^ 3 ≤
          ((X : ℝ) / (4 * (W : ℝ) * (k : ℝ))) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (12 * K_bv * (x : ℝ) ^ 2) * (4 * (W : ℝ) * (k : ℝ)) ^ 2
            ≤ (12 * K_bv * (36 * (X : ℝ) ^ 2)) * (4 * (W : ℝ) * (k : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2_le (by positivity)) (by positivity)
          _ = (X : ℝ) ^ 2 * (432 * K_bv * (4 * (W : ℝ) * (k : ℝ)) ^ 2) := by ring
          _ ≤ (X : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 3 :=
              mul_le_mul_of_nonneg_left hlog3_ge (by positivity)
      exact (h1.trans (le_of_eq h2)).trans hquot
    exact le_of_sq_le_sq_nonneg
      (div_nonneg hXR_pos.le (mul_nonneg (mul_nonneg (by norm_num) hW_posR.le) hk_posR.le)) hlhs_sq
  -- Pointwise lower bound on `S₂^{(m)}` for every `m : Fin k`
  let S₂ (m : Fin k) : ℝ :=
    ∑ n ∈ (Ioc N₀ (5 * N₀)).filter (fun n => (W * n + b₀ + h m).Prime),
      Real.log ((W * n + b₀ + h m : ℕ) : ℝ) * (sieveW k M_T M_R W b₀ h u n) ^ 2
  have hS2_m_ge : ∀ m : Fin k,
      ((24 : ℝ) / ((W : ℝ) * (k : ℝ))) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k -
        (X : ℝ) / (2 * (W : ℝ) * (k : ℝ)) ≤ S₂ m := by
    intro m
    have hMR_lt_WN₀ : M_R < W * N₀ := hX_eq ▸ hMR_lt_X
    have hphys := S2_lower_bound hW1 hw4 hp_dvd_W hh_inj hh_lt hb₀_cop hu_nn hu_le1
      hMR_lt_WN₀ m E_max_fn E_max_fn_nonneg (fun x q hq r hr => bvErr_le_E_max_fn (mem_Icc.mp hq).1 hr)
    obtain ⟨hsig2_m, _, _, _⟩ := sigma2_heavy_tail_ge hk200 hW1 hw_ge hp_dvd_W hR_ge2 hRT_ge4 hL_large m
    let A_m : ℕ := W * N₀ + b₀ + h m
    let B_m : ℕ := 5 * W * N₀ + b₀ + h m
    have hhm_lt : h m < w := hh_lt m
    have hAm_eq : A_m = X + b₀ + h m := by dsimp [A_m]; rw [← hX_eq]
    have hBm_eq : B_m = 5 * X + b₀ + h m := by
      dsimp [B_m]; rw [show 5 * W * N₀ = 5 * (W * N₀) by ring, ← hX_eq]
    have hAm_lo : X ≤ A_m := by rw [hAm_eq]; omega
    have hAm_hi : A_m ≤ 2 * X := by rw [hAm_eq]; omega
    have hBm_lo : 5 * X ≤ B_m := by rw [hBm_eq]; omega
    have hBm_hi : B_m ≤ 6 * X := by rw [hBm_eq]; omega
    have htheta_diff : (1 / 4 : ℝ) * (X : ℝ) ≤ Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ) := by
      have hb_ge : Chebyshev.theta (5 * (X : ℝ)) ≤ Chebyshev.theta (B_m : ℝ) :=
        Chebyshev.theta_mono (by exact_mod_cast hBm_lo)
      have ha_le : Chebyshev.theta (A_m : ℝ) ≤ Chebyshev.theta (2 * (X : ℝ)) :=
        Chebyshev.theta_mono (by exact_mod_cast hAm_hi)
      have hgap := theta_five_two_sub_ge hX_ge_10_12
      linarith only [hb_ge, ha_le, hgap]
    -- Compare `(1 / 16) * J1_t ^ 2 * J2_t ^ (k - 1)` to `J2_t ^ k`
    have hJ1_sq_J2 : ((96 : ℝ) * c_W / (k : ℝ)) * Real.log (X : ℝ) * J2_t ^ k ≤
        (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) := by
      have h1 : (c_W * (1 / (4 * β)) * Real.log (k : ℝ)) ^ 2 ≤ J1_t ^ 2 :=
        pow_le_pow_left₀ (by positivity) hJ1_lo 2
      have h2 : (1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2 * J2_t ≤
          (c_W * (1 / (4 * β)) * Real.log (k : ℝ)) ^ 2 := by
        calc (1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2 * J2_t
            ≤ (1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2 * (2 * c_W * (1 / β)) :=
              mul_le_mul_of_nonneg_left hJ2_hi (by positivity)
          _ = (c_W * (1 / (4 * β)) * Real.log (k : ℝ)) ^ 2 := by ring
      have hcoef : (96 : ℝ) * c_W / (k : ℝ) * Real.log (X : ℝ) ≤
          (1 / 16 : ℝ) * ((1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2) := by
        have hinvβ : 1 / β = ((θ₀ / 2) * Real.log (X : ℝ)) / (8 * (k : ℝ) * Real.log (k : ℝ)) := by
          dsimp [β, B]; rw [one_div_div, hL_eq]
        rw [hinvβ]
        have hlk_ne : Real.log (k : ℝ) ≠ 0 := by linarith only [hlogk_ge3]
        have hrhs_eq : (1 / 16 : ℝ) *
            ((1 / 32 : ℝ) * c_W * (((θ₀ / 2) * Real.log (X : ℝ)) / (8 * (k : ℝ) * Real.log (k : ℝ))) *
              (Real.log (k : ℝ)) ^ 2) =
            ((θ₀ * Real.log (k : ℝ)) / 8192) * (c_W / (k : ℝ) * Real.log (X : ℝ)) := by
          field_simp [hk_posR.ne', hlk_ne]; ring
        rw [hrhs_eq]
        have h96 : (96 : ℝ) ≤ (θ₀ * Real.log (k : ℝ)) / 8192 := by linarith only [hθk_ge]
        calc (96 : ℝ) * c_W / (k : ℝ) * Real.log (X : ℝ)
            = 96 * (c_W / (k : ℝ) * Real.log (X : ℝ)) := by ring
          _ ≤ ((θ₀ * Real.log (k : ℝ)) / 8192) * (c_W / (k : ℝ) * Real.log (X : ℝ)) :=
              mul_le_mul_of_nonneg_right h96 (by positivity)
      calc ((96 : ℝ) * c_W / (k : ℝ)) * Real.log (X : ℝ) * J2_t ^ k
          = (((96 : ℝ) * c_W / (k : ℝ)) * Real.log (X : ℝ)) * (J2_t * J2_t ^ (k - 1)) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
        _ ≤ ((1 / 16 : ℝ) * ((1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2)) *
              (J2_t * J2_t ^ (k - 1)) :=
            mul_le_mul_of_nonneg_right hcoef (mul_nonneg hJ2_pos.le (pow_nonneg hJ2_pos.le _))
        _ = (1 / 16 : ℝ) * ((1 / 32 : ℝ) * c_W * (1 / β) * (Real.log (k : ℝ)) ^ 2 * J2_t) * J2_t ^ (k - 1) := by ring
        _ ≤ (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h2.trans h1) (by norm_num))
              (pow_nonneg hJ2_pos.le _)
    have hmain_m : ((24 : ℝ) / ((W : ℝ) * (k : ℝ))) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k ≤
        ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
          ∑ d ∈ (DSet k M_R W).filter (fun d => d m = 1),
            ∑ e ∈ (DSet k M_R W).filter (fun d => d m = 1),
              if CrossCoprime d e then
                (maynardLam k M_T M_R W u d * maynardLam k M_T M_R W u e) /
                  (∏ i : Fin k, ((Nat.lcm (d i) (e i)).totient : ℝ))
              else 0 := by
      have hsig_nn : 0 ≤ (1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hJ2_pos.le _)
      have hth_nn : 0 ≤ Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ) :=
        (mul_nonneg (by norm_num) hXR_pos.le).trans htheta_diff
      calc ((24 : ℝ) / ((W : ℝ) * (k : ℝ))) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k
          = (((1 / 4 : ℝ) * (X : ℝ)) / (W.totient : ℝ)) * (((96 : ℝ) * c_W / (k : ℝ)) * Real.log (X : ℝ) * J2_t ^ k) := by
            dsimp [c_W]; field_simp [hW_posR.ne', hWt_posR.ne', hk_posR.ne']; ring
        _ ≤ ((Chebyshev.theta (B_m : ℝ) - Chebyshev.theta (A_m : ℝ)) / (W.totient : ℝ)) *
              ((1 / 16 : ℝ) * J1_t ^ 2 * J2_t ^ (k - 1)) :=
            mul_le_mul (div_le_div_of_nonneg_right htheta_diff hWt_posR.le) hJ1_sq_J2
              (mul_nonneg (mul_nonneg (by positivity) hlogX_pos.le) (pow_nonneg hJ2_pos.le _))
              (div_nonneg hth_nn hWt_posR.le)
        _ ≤ _ := mul_le_mul_of_nonneg_left hsig2_m (div_nonneg hth_nn hWt_posR.le)
    have herr_m : ((∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ (2 * k)) *
          ∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) *
            (E_max_fn (B_m : ℝ) q + E_max_fn (A_m : ℝ) q) ≤
        (X : ℝ) / (2 * (W : ℝ) * (k : ℝ)) := by
      have hΛ2_eq : (∑ b ∈ R1_set M_T W, 1 / phi1 b) ^ (2 * k) = Λ_b ^ 2 := by
        dsimp [Λ_b]; rw [← pow_mul, mul_comm]
      rw [hΛ2_eq]
      have hsplit : ∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) *
            (E_max_fn (B_m : ℝ) q + E_max_fn (A_m : ℝ) q) =
          (∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (B_m : ℝ) q) +
          (∑ q ∈ Icc 1 Q_max, ((q.divisors.card : ℝ) ^ (4 * k)) * E_max_fn (A_m : ℝ) q) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [hsplit, mul_add]
      have hbB := hBV_single B_m (by omega) hBm_hi
      have hbA := hBV_single A_m hAm_lo (by omega)
      have hhalf_eq : (X : ℝ) / (4 * (W : ℝ) * (k : ℝ)) + (X : ℝ) / (4 * (W : ℝ) * (k : ℝ)) =
          (X : ℝ) / (2 * (W : ℝ) * (k : ℝ)) := by ring
      exact (add_le_add hbB hbA).trans (le_of_eq hhalf_eq)
    exact (sub_le_sub hmain_m herr_m).trans hphys
  -- 3. Sum `S₂ m` over `m : Fin k` and beat `Real.log (6 * X) * S₁`!
  have hsum_S2_gt : Real.log (6 * (X : ℝ)) * S₁ < ∑ m : Fin k, S₂ m := by
    have hsum_lo : ((23 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k ≤
        ∑ m : Fin k, S₂ m := by
      have h1 := sum_le_sum fun m (_ : m ∈ (univ : Finset (Fin k))) => hS2_m_ge m
      rw [sum_const, card_fin, nsmul_eq_mul] at h1
      have hsimp : (k : ℝ) * (((24 : ℝ) / ((W : ℝ) * (k : ℝ))) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k -
          (X : ℝ) / (2 * (W : ℝ) * (k : ℝ))) =
          ((24 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k - (X : ℝ) / (2 * (W : ℝ)) := by
        field_simp [hW_posR.ne', hk_posR.ne']
      rw [hsimp] at h1
      have herr_small : (X : ℝ) / (2 * (W : ℝ)) ≤
          (1 / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by
        calc (X : ℝ) / (2 * (W : ℝ))
            ≤ ((1 / (W : ℝ)) * (X : ℝ)) * 1 * 1 := by
              have hpos_XW : 0 < (X : ℝ) / (W : ℝ) := by positivity
              have hrew : (1 / (W : ℝ)) * (X : ℝ) * 1 * 1 = (X : ℝ) / (W : ℝ) := by ring
              have hrew2 : (X : ℝ) / (2 * (W : ℝ)) = (1 / 2 : ℝ) * ((X : ℝ) / (W : ℝ)) := by ring
              linarith only [hpos_XW, hrew, hrew2]
          _ ≤ ((1 / (W : ℝ)) * (X : ℝ)) * Real.log (X : ℝ) * J2_t ^ k := by
              have hm1 : ((1 / (W : ℝ)) * (X : ℝ)) * 1 ≤ ((1 / (W : ℝ)) * (X : ℝ)) * Real.log (X : ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith only [hlogX_ge100]) (by positivity)
              exact mul_le_mul hm1 hJ2k_ge1 zero_le_one (by positivity)
          _ = (1 / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by ring
      have h23 : ((23 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k +
          (1 / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k =
          ((24 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by ring
      linarith only [h1, herr_small, h23]
    have hlog6X_le : Real.log (6 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      rw [Real.log_mul (by norm_num) hXR_pos.ne']
      have hl6 : Real.log 6 ≤ 5 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
      linarith only [hl6, hlogX_ge100]
    have hS1_nn : 0 ≤ S₁ := sum_nonneg fun _ _ => sq_nonneg _
    have hrhs_hi : Real.log (6 * (X : ℝ)) * S₁ ≤
        ((12 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by
      calc Real.log (6 * (X : ℝ)) * S₁
          ≤ (2 * Real.log (X : ℝ)) * ((6 / (W : ℝ)) * (X : ℝ) * J2_t ^ k) :=
            mul_le_mul hlog6X_le hS1_le hS1_nn (mul_nonneg (by norm_num) hlogX_pos.le)
        _ = ((12 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by ring
    have hpos_unit : 0 < (1 / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k :=
      mul_pos (mul_pos (mul_pos (by positivity) hXR_pos) hlogX_pos) (pow_pos hJ2_pos k)
    have hstrict : ((12 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k <
        ((23 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k := by
      have h11 : ((23 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k -
          ((12 : ℝ) / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k =
          11 * ((1 / (W : ℝ)) * (X : ℝ) * Real.log (X : ℝ) * J2_t ^ k) := by ring
      linarith only [hpos_unit, h11]
    linarith only [hrhs_hi, hstrict, hsum_lo]
  -- 4. Pigeonhole on `n ∈ Ioc N₀ (5 * N₀)`: extract `n₀` with `≥ 2` prime shifts!
  have hex_n₀ : ∃ n₀ ∈ Ioc N₀ (5 * N₀),
      2 ≤ ((univ : Finset (Fin k)).filter (fun m => (W * n₀ + b₀ + h m).Prime)).card := by
    by_contra! hle1
    have hswap_S2 : (∑ m : Fin k, S₂ m) =
        ∑ n ∈ Ioc N₀ (5 * N₀),
          (∑ m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime),
            Real.log ((W * n + b₀ + h m : ℕ) : ℝ)) *
          (sieveW k M_T M_R W b₀ h u n) ^ 2 := by
      dsimp [S₂]
      simp_rw [sum_filter]
      rw [Finset.sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun m _ => by split_ifs <;> ring
    have hpt_n : ∀ n ∈ Ioc N₀ (5 * N₀),
        (∑ m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime),
          Real.log ((W * n + b₀ + h m : ℕ) : ℝ)) ≤ Real.log (6 * (X : ℝ)) := by
      intro n hn
      have hn_hi : n ≤ 5 * N₀ := (mem_Ioc.mp hn).2
      have hcard_le1 : (((univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime)).card : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.mp (hle1 n hn)
      have hm_log : ∀ m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime),
          Real.log ((W * n + b₀ + h m : ℕ) : ℝ) ≤ Real.log (6 * (X : ℝ)) := by
        intro m hm
        have hpr := (mem_filter.mp hm).2
        have hhm := hh_lt m
        have hle_6X : W * n + b₀ + h m ≤ 6 * X := by
          have : W * n ≤ 5 * X := by
            rw [hX_eq, show 5 * (W * N₀) = W * (5 * N₀) by ring]; exact Nat.mul_le_mul_left W hn_hi
          omega
        exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hle_6X)
      calc ∑ m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime),
              Real.log ((W * n + b₀ + h m : ℕ) : ℝ)
          ≤ ∑ _m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime),
              Real.log (6 * (X : ℝ)) := sum_le_sum hm_log
        _ = (((univ : Finset (Fin k)).filter (fun m => (W * n + b₀ + h m).Prime)).card : ℝ) *
              Real.log (6 * (X : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * Real.log (6 * (X : ℝ)) := by
            have hX1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
            exact mul_le_mul_of_nonneg_right hcard_le1 (Real.log_nonneg (by linarith only [hX1R]))
        _ = Real.log (6 * (X : ℝ)) := one_mul _
    have hsum_le : (∑ m : Fin k, S₂ m) ≤ Real.log (6 * (X : ℝ)) * S₁ := by
      rw [hswap_S2]
      calc ∑ n ∈ Ioc N₀ (5 * N₀), _
          ≤ ∑ n ∈ Ioc N₀ (5 * N₀), Real.log (6 * (X : ℝ)) * (sieveW k M_T M_R W b₀ h u n) ^ 2 :=
            sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hpt_n n hn) (sq_nonneg _)
        _ = Real.log (6 * (X : ℝ)) * S₁ := (mul_sum _ _ _).symm
    linarith only [hsum_S2_gt, hsum_le]
  obtain ⟨n₀, hn₀_Ioc, hn₀_card⟩ := hex_n₀
  let x_sol : ℕ := W * n₀ + b₀
  have hx_gt_N : N < x_sol := by
    have hn₀_gt : N₀ < n₀ := (mem_Ioc.mp hn₀_Ioc).1
    have hX_lt : X < W * n₀ := by rw [hX_eq]; exact Nat.mul_lt_mul_of_pos_left hn₀_gt hW1
    dsimp [x_sol]; omega
  have hcard_H : 2 ≤ (H.filter (fun a => (x_sol + a).Prime)).card := by
    have hmaps : ∀ m ∈ (univ : Finset (Fin k)).filter (fun m => (W * n₀ + b₀ + h m).Prime),
        h m ∈ H.filter (fun a => (x_sol + a).Prime) := fun m hm =>
      mem_filter.mpr ⟨hh_mem_H m, (mem_filter.mp hm).2⟩
    exact hn₀_card.trans (Finset.card_le_card_of_injOn h hmaps (fun _ _ _ _ heq => hh_inj heq))
  exact ⟨x_sol, hx_gt_N, hcard_H⟩

end MaynardR2H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R2.H2 :=
  MaynardR2H2.maynard_bounded_gaps_conditional
