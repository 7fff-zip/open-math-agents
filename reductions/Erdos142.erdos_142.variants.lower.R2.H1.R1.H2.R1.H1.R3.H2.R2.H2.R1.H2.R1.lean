import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

-- Credit: @LordMike
-- Port of reductions/Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R1.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R2.H2.R1.H2.
-- Port of reductions/Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3.R1.H2.
-- Port of reductions/Erdos142.erdos_142.variants.lower.R3.H2.R2.H2.R2.H2.R1.lean by its author onto the identical hypothesis statement Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R1.H1.R3.H2.R3.H2.

/-!
# Gowers inverse reduction (TestD3R3H2R2H2R2H2R1)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- Gowers `U^4` Parseval 2-fold derivative-spectrum extraction on `ZMod p`. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Super-polylogarithmic 5-AP, 6-AP from `U^5`, and `k ≥ 7` quasipolynomial bound. -/
def H4 : Prop :=
(∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) ∧
(  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
(  ∀ k : ℕ, 7 ≤ k → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)))

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma exp_superpolylog_dense {A c : ℝ} (_hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      2 ≤ (Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A)) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  let n : ℕ := ⌈A⌉₊ + 1
  have hn_pos : 1 ≤ n := by omega
  have hA_le : A ≤ ((n - 1 : ℕ) : ℝ) := by
    have : n - 1 = ⌈A⌉₊ := by omega
    rw [this]; exact Nat.le_ceil A
  let K : ℝ := (m : ℝ) * c
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hc.le
  let T₀ : ℝ := max 2 (2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2)
  filter_upwards [hloglog_top.eventually_ge_atTop T₀, eventually_gt_atTop 16] with p ht hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_⟩
  set t : ℝ := Real.log (Real.log (p : ℝ))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : 1 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hT_le : 2 * K * (Nat.factorial n : ℝ) + 2 * Real.log 2 + 2 ≤ t := le_trans (le_max_right _ _) ht
  have hpow_le : t ^ A ≤ t ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hA_le
  have htn : t ^ (n - 1) * t = t ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn_pos]
  have hfac : t ^ n / (Nat.factorial n : ℝ) ≤ Real.exp t := Real.pow_div_factorial_le_exp t htpos.le n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htn_le : t ^ n ≤ (Nat.factorial n : ℝ) * Real.exp t := by
    rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
  have h1_le : K * t ^ A ≤ (1 / 2) * Real.exp t := by
    have hKt : K * t ^ A * t ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := by
      calc K * t ^ A * t ≤ K * t ^ (n - 1) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hK_nn) htpos.le
        _ = K * (t ^ (n - 1) * t) := by ring
        _ = K * t ^ n := by rw [htn]
        _ ≤ K * ((Nat.factorial n : ℝ) * Real.exp t) := mul_le_mul_of_nonneg_left htn_le hK_nn
    have h2Kt : 2 * K * (Nat.factorial n : ℝ) ≤ t := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have : (2 * K * (Nat.factorial n : ℝ)) * Real.exp t ≤ t * Real.exp t :=
      mul_le_mul_of_nonneg_right h2Kt hexp_pos.le
    nlinarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.exp t := by
    have hexp_ge : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have hKfac : 0 ≤ 2 * K * (Nat.factorial n : ℝ) := by positivity
    linarith
  have hlogp_eq : Real.exp t = Real.log (p : ℝ) := Real.exp_log hlogp_pos
  have hsum : K * t ^ A + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * t ^ A + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * t ^ A + Real.log 2) = 2 * Real.exp (K * t ^ A) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * t ^ A) + K * t ^ A = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) := by
        have : Real.exp (-c * t ^ A) ^ m * (2 * Real.exp (K * t ^ A)) =
            2 * (Real.exp (-c * t ^ A) ^ m * Real.exp (K * t ^ A)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * t ^ A) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)

lemma quasi_5_of_spec
    (hvn : ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))))
    (hpars : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2)
    (hinv : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (∃ ξ : ZMod q → ZMod q → ZMod q,
        (q : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
            ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv
  refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
  filter_upwards [hP, exp_superpolylog_dense hA1 hc 4] with p hp_inv ⟨hp2, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  have h1A : 1 + (A - 1) = A := by ring
  rw [one_mul, h1A] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hgt
  have hα4 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ^ 4 ≤ α ^ 4 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 4
  have hdense : 2 ≤ α ^ 4 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα4 hp_pos.le)
  have hu4 := hvn p E hfree hdense
  let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
  obtain ⟨ξ, hξ⟩ := hpars p f (balanced_abs_le_one E)
  have hmul : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hpow : (p : ℝ) * ((p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16) = (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 := by ring
    rw [hpow]; exact hu4.trans hξ
  exact hfree (hp_inv E hgt ⟨ξ, le_of_mul_le_mul_left hmul hp_pos⟩)

lemma quasi_6_of_u5
    (hvn : ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅))
    (hinv :   ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv
  refine ⟨1, c, A - 1, one_pos, hc, by linarith, ?_⟩
  filter_upwards [hP, exp_superpolylog_dense hA1 hc 5] with p hp_inv ⟨hp2, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  have h1A : 1 + (A - 1) = A := by ring
  rw [one_mul, h1A] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hgt
  have hα5 : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) ^ 5 ≤ α ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 5
  have hdense : 2 ≤ α ^ 5 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα5 hp_pos.le)
  exact hfree (hp_inv E hgt (hvn p E hfree hdense))

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma exists_maximizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      r k N = S.card := by
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, (apFree_iff hk).mpr ?_, rfl⟩
    rintro ⟨a, d, -, h⟩
    simpa using h 0 (by omega)
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨S, hS, hf, he.symm⟩

lemma cyclic_embed_no_wrap {k N p : ℕ} (hk : 2 ≤ k) (hp : p.Prime)
    (hpN : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod p)) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hxN := (Finset.mem_Icc.mp (hS hx)).2
    have hyN := (Finset.mem_Icc.mp (hS hy)).2
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  refine ⟨E, Finset.card_image_of_injOn hinj, ?_⟩
  rintro ⟨a, d, hd, hmem⟩
  have hmem_nat : ∀ i < k, ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := fun i hi =>
    Finset.mem_image.mp (hmem i hi)
  choose xs hxsS hxseq using hmem_nat
  have hxs_bd : ∀ i (hi : i < k), 1 ≤ xs i hi ∧ xs i hi ≤ N := fun i hi =>
    Finset.mem_Icc.mp (hS (hxsS i hi))
  have hx01_ne : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro h
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [h] at h0
    have hd0 : d = 0 := by
      have : a + 0 = a + d := by simpa using h0.symm.trans h1
      exact (add_left_cancel this).symm
    exact hd hd0
  rcases lt_or_gt_of_ne hx01_ne with hlt | hgt
  · set δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = d := by
      have hsum : (xs 0 (by omega) : ZMod p) + (δ : ZMod p) = (xs 1 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 0 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 0 (by omega) : ZMod p) := by ring
        _ = (xs 1 (by omega) : ZMod p) - (xs 0 (by omega) : ZMod p) := by rw [hsum]
        _ = (a + d) - a := by rw [h0, h1]
        _ = d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi = xs i (by omega) + δ := by
      intro i hi
      have hcast : ((xs (i + 1) hi : ℕ) : ZMod p) = ((xs i (by omega) + δ : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hformula : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih => intro hi; rw [hstep i hi, ih (by omega)]; ring
    refine hfree ⟨xs 0 (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hformula i hi]
    exact hxsS i hi
  · set δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ_pos : 0 < δ := by omega
    have hδ_lt : δ < N := by
      have h0 := hxs_bd 0 (by omega); have h1 := hxs_bd 1 (by omega); omega
    have hd_eq : (δ : ZMod p) = -d := by
      have hsum : (xs 1 (by omega) : ZMod p) + (δ : ZMod p) = (xs 0 (by omega) : ZMod p) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hgt.le]
      have h0 : (xs 0 (by omega) : ZMod p) = a := by simpa using hxseq 0 (by omega)
      have h1 : (xs 1 (by omega) : ZMod p) = a + d := by simpa using hxseq 1 (by omega)
      calc (δ : ZMod p) = ((xs 1 (by omega) : ZMod p) + (δ : ZMod p)) - (xs 1 (by omega) : ZMod p) := by ring
        _ = (xs 0 (by omega) : ZMod p) - (xs 1 (by omega) : ZMod p) := by rw [hsum]
        _ = a - (a + d) := by rw [h0, h1]
        _ = -d := by ring
    have hstep : ∀ i (hi : i + 1 < k), xs (i + 1) hi + δ = xs i (by omega) := by
      intro i hi
      have hcast : ((xs (i + 1) hi + δ : ℕ) : ZMod p) = ((xs i (by omega) : ℕ) : ZMod p) := by
        rw [Nat.cast_add, hd_eq, hxseq (i + 1) hi, hxseq i (by omega), Nat.cast_add, Nat.cast_one]
        ring
      have hbi := hxs_bd i (by omega); have hbi1 := hxs_bd (i + 1) hi
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    have hrev : ∀ i (hi : i < k), xs (k - 1 - i) (by omega) = xs (k - 1) (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro hi; simp
      | succ i ih =>
        intro hi
        have hs := hstep (k - 1 - (i + 1)) (by omega)
        have hprev := ih (by omega)
        have hEq : xs (k - 1 - (i + 1) + 1) (by omega) = xs (k - 1 - i) (by omega) := by
          congr 1; omega
        rw [hEq] at hs
        have : xs (k - 1 - (i + 1)) (by omega) = xs (k - 1 - i) (by omega) + δ := by omega
        rw [this, hprev]
        ring
    refine hfree ⟨xs (k - 1) (by omega), δ, hδ_pos, fun i hi => ?_⟩
    rw [← hrev i hi]
    exact hxsS (k - 1 - i) (by omega)

lemma int_quasi_of_cyclic {k : ℕ} (hk : 1 < k)
    (hcyc : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
  obtain ⟨C, c, η, hC, hc, hη, hP⟩ := hcyc
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hP
  refine ⟨1 + η, c / 2, by linarith, by positivity, ?_⟩
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (1 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + η)).comp hloglog_top
  have hdom := hpow_top.eventually_ge_atTop (Real.log (4 * C) / (c / 2))
  filter_upwards [hdom, eventually_ge_atTop (max P₀ 16)] with N hdomN hNge
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hNge
  have hNP0 : P₀ ≤ N := le_trans (le_max_left _ _) hNge
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  obtain ⟨S, hSsub, hSfree_set, hScard⟩ := exists_maximizer hk N
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S :=
    (apFree_iff hk).mp hSfree_set
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  have hp_ge : P₀ ≤ p := by omega
  obtain ⟨E, hEcard, hEfree⟩ := cyclic_embed_no_wrap (by omega) hp_prime hp_gt hSsub hSfree
  have hEb := hP₀ p hp_ge hp_prime E hEfree
  have hEcard' : (E.card : ℝ) = (r k N : ℝ) := by exact_mod_cast (hEcard.trans hScard.symm)
  rw [hEcard'] at hEb
  have hNp : (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show N ≤ p by omega)
  have hp_le4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show p ≤ 4 * N by omega)
  have hlog_le : Real.log (N : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hN_pos hNp
  have hloglog_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (p : ℝ)) :=
    Real.log_le_log hlogN_pos hlog_le
  have hloglogN_nn : 0 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ (N : ℝ) := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      linarith
    exact Real.log_nonneg ((Real.le_log_iff_exp_le hN_pos).mpr h1)
  have hpow_le : Real.log (Real.log (N : ℝ)) ^ (1 + η) ≤ Real.log (Real.log (p : ℝ)) ^ (1 + η) :=
    Real.rpow_le_rpow hloglogN_nn hloglog_le (by linarith)
  have hexp_le : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) ≤
      Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h4C_le : 4 * C ≤ Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    have h1 : Real.log (4 * C) ≤ (c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η) := by
      have h2 := (div_le_iff₀ (show 0 < c / 2 by positivity)).mp hdomN; linarith
    exact (Real.log_le_iff_le_exp (by positivity)).mp h1
  have hprod_exp :
      Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) *
        Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) =
      Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (r k N : ℝ)
      ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := hEb
    _ ≤ C * (4 * (N : ℝ)) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by
        have h1 : C * (p : ℝ) ≤ C * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left hp_le4N hC.le
        exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = (N : ℝ) * ((4 * C) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))) := by ring
    _ ≤ (N : ℝ) * (Real.exp ((c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) *
          Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))) := by
        apply mul_le_mul_of_nonneg_left _ hN_pos.le
        exact mul_le_mul_of_nonneg_right h4C_le (Real.exp_pos _).le
    _ = (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ (1 + η)) := by rw [hprod_exp]


lemma cyclic_unit_of_cyclic_C {k : ℕ}
    (hcyc : ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) := by
  obtain ⟨C, c, η, hC, hc, hη, hP⟩ := hcyc
  refine ⟨1 + η, c / 2, by linarith, by positivity, ?_⟩
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (1 + η)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 + η)).comp hloglog_top
  have hdom := hpow_top.eventually_ge_atTop (Real.log C / (c / 2))
  filter_upwards [hP, hdom] with p hp hdomp hp_prime E hEfree
  have hEb := hp hp_prime E hEfree
  have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hC_le : C ≤ Real.exp ((c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
    have h1 : Real.log C ≤ (c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η) := by
      have h2 := (div_le_iff₀ (show 0 < c / 2 by positivity)).mp hdomp; linarith
    exact (Real.log_le_iff_le_exp hC).mp h1
  have hprod :
      Real.exp ((c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η)) *
        Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) =
      Real.exp (-(c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (E.card : ℝ)
      ≤ C * (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := hEb
    _ = (p : ℝ) * (C * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) := by ring
    _ ≤ (p : ℝ) * (Real.exp ((c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η)) *
          Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ (1 + η))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC_le (Real.exp_pos _).le) hp_pos
    _ = (p : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (p : ℝ)) ^ (1 + η)) := by rw [hprod]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1.H2 := by
  intro hvn4 hvn5 hpars4 ⟨h5, h6, h7⟩ k hk
  by_cases hk5 : k = 5
  · subst hk5; exact cyclic_unit_of_cyclic_C (quasi_5_of_spec hvn4 hpars4 h5)
  · by_cases hk6 : k = 6
    · subst hk6; exact cyclic_unit_of_cyclic_C (quasi_6_of_u5 hvn5 h6)
    · exact cyclic_unit_of_cyclic_C (h7 k (by omega))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H2_R2_H2_R1_H2_R1
