import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R3
import Mathlib

/-!
# Gowers `U^5` Parseval 3-Fold Derivative-Spectrum Extraction on `ZMod p`
-/

namespace Erdos142ProofParsevalU5

open Finset Real
open scoped BigOperators

private noncomputable def eChar (p : ℕ) (t : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ))

lemma eChar_add {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    eChar p (a + b) = eChar p a * eChar p b := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold eChar
  rw [← Complex.exp_add]
  have hval : ((a + b).val : ℕ) + p * ((a.val + b.val) / p) = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hdiff :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) =
      (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hvalC : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = (a.val : ℂ) + (b.val : ℂ) := by
      exact_mod_cast hval
    have hsub : (((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ) = -((p : ℂ) * (q : ℂ)) := by
      linear_combination hvalC
    calc
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) -
        (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ))
          = (2 * Real.pi * Complex.I / (p : ℂ)) * ((((a + b).val : ℕ) : ℂ) - (a.val : ℂ) - (b.val : ℂ)) := by ring
      _ = (2 * Real.pi * Complex.I / (p : ℂ)) * (-((p : ℂ) * (q : ℂ))) := by rw [hsub]
      _ = (-(q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(q : ℤ), by push_cast; linear_combination hdiff⟩

lemma eChar_zero (p : ℕ) [NeZero p] : eChar p 0 = 1 := by
  unfold eChar; simp

lemma eChar_neg {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    starRingEnd ℂ (eChar p a) = eChar p (-a) := by
  have hconj : starRingEnd ℂ (eChar p a) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) := by
    unfold eChar
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, map_ofNat]
    ring
  rw [hconj]
  have hprod : eChar p (-a) * eChar p a = 1 := by
    rw [← eChar_add, neg_add_cancel, eChar_zero]
  have hprod2 : Complex.exp (-(2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))) * eChar p a = 1 := by
    unfold eChar
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hprod2.trans hprod.symm)

lemma sum_eChar_mul {p : ℕ} [Fact p.Prime] (y : ZMod p) :
    ∑ ξ : ZMod p, eChar p (y * ξ) = if y = 0 then (p : ℂ) else 0 := by
  split_ifs with hy
  · subst hy; simp [eChar_zero]
  · have hshift : eChar p y * ∑ ξ : ZMod p, eChar p (y * ξ) = ∑ ξ : ZMod p, eChar p (y * ξ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _ _ fun ξ => ?_
      rw [← eChar_add]; congr 1; change y + y * ξ = y * (1 + ξ); ring
    have hne : eChar p y ≠ 1 := by
      intro h1
      rw [eChar, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : ((y.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        have : 2 * Real.pi * Complex.I * ((y.val : ℕ) : ℂ) / (p : ℂ) =
            2 * Real.pi * Complex.I * (((y.val : ℕ) : ℂ) / (p : ℂ)) := by ring
        rw [← this, hn]; ring
      have hmul : ((y.val : ℕ) : ℂ) = (n : ℂ) * (p : ℂ) := (div_eq_iff hp_ne).mp hdiv
      have hmulR : (y.val : ℝ) = (n : ℝ) * (p : ℝ) := by exact_mod_cast hmul
      have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy ((ZMod.val_eq_zero y).mp h))
      have hylt : y.val < p := ZMod.val_lt y
      have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (y.val : ℝ) by exact_mod_cast hy0]
      have hn_lt : (n : ℝ) < 1 := by nlinarith [show (y.val : ℝ) < (p : ℝ) by exact_mod_cast hylt]
      have hn_pos_z : (0 : ℤ) < n := by exact_mod_cast hn_pos
      have hn1 : 1 ≤ n := by omega
      have hn0 : n < 1 := by exact_mod_cast hn_lt
      omega
    have hzero : (eChar p y - 1) * ∑ ξ : ZMod p, eChar p (y * ξ) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

lemma parseval_sq {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, g x ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hnorm : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
        ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
      intro ξ
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, eChar_neg]
      have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
            = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) =
        ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hswap, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single x]
    · simp; ring
    · intro y _ hyx
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
    · intro hx; exact (hx (Finset.mem_univ x)).elim
  exact_mod_cast hC

lemma parseval_fourth {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 =
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) := by
  have hC : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) : ℝ) : ℂ) := by
    push_cast
    have hnorm4 : ∀ ξ : ZMod p,
        (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
        ∑ x : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by
      intro ξ
      have hsq : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2 =
          ∑ x : ZMod p, ∑ y : ZMod p, (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [map_mul, Complex.conj_ofReal, eChar_neg]
        have hmul : eChar p (x * ξ) * eChar p (-(y * ξ)) = eChar p ((x - y) * ξ) := by
          rw [← eChar_add]; congr 1; ring
        calc
          (g x : ℂ) * eChar p (x * ξ) * ((g y : ℂ) * eChar p (-(y * ξ)))
              = (g x : ℂ) * (g y : ℂ) * (eChar p (x * ξ) * eChar p (-(y * ξ))) := by ring
          _ = (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) := by rw [hmul]
      have h4 : (‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 4 =
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) *
          ((‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ : ℂ) ^ 2) := by ring
      rw [h4, hsq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hmul : eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ) = eChar p ((x - y + u - v) * ξ) := by
        rw [← eChar_add]; congr 1; ring
      calc
        (g x : ℂ) * (g y : ℂ) * eChar p ((x - y) * ξ) * ((g u : ℂ) * (g v : ℂ) * eChar p ((u - v) * ξ))
            = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
                (eChar p ((x - y) * ξ) * eChar p ((u - v) * ξ)) := by ring
        _ = (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) := by rw [hmul]
    simp_rw [hnorm4]
    rw [Finset.sum_comm]
    have hpull : ∀ x : ZMod p,
        ∑ ξ : ZMod p, ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * eChar p ((x - y + u - v) * ξ) =
        ∑ y : ZMod p, ∑ u : ZMod p, ∑ v : ZMod p,
          (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) * ∑ ξ : ZMod p, eChar p ((x - y + u - v) * ξ) := by
      intro x; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
    simp_rw [hpull, sum_eChar_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft x)
      (fun h₁ => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun y => ∑ u : ZMod p, ∑ v : ZMod p, (g x : ℂ) * (g y : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - y + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.mul_sum]
    rw [← Fintype.sum_equiv (Equiv.addLeft (x + h₁))
      (fun h₂ => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g (x + h₁ + h₂) : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + (x + h₁ + h₂) - v = 0 then (p : ℂ) else 0)
      (fun u => ∑ v : ZMod p, (g x : ℂ) * (g (x + h₁) : ℂ) * (g u : ℂ) * (g v : ℂ) *
        if x - (x + h₁) + u - v = 0 then (p : ℂ) else 0)
      (fun _ => rfl)]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [Finset.sum_eq_single (x + h₂)]
    · have hz : x - (x + h₁) + (x + h₁ + h₂) - (x + h₂) = 0 := by ring
      rw [hz, if_pos rfl]; ring
    · intro v _ hv
      have hne : x - (x + h₁) + (x + h₁ + h₂) - v ≠ 0 := fun h0 => hv (by linear_combination -h0)
      rw [if_neg hne, mul_zero]
    · intro hv; exact (hv (Finset.mem_univ _)).elim
  exact_mod_cast hC

lemma u2_le_fourier_max {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : (Finset.univ : Finset (ZMod p)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨ξ₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2) hne
  refine ⟨ξ₀, ?_⟩
  have h4 := parseval_fourth g
  have h2 := parseval_sq g
  have hsum_g2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          Finset.sum_le_sum fun x _ => by nlinarith [hg x, sq_abs (g x), abs_nonneg (g x)]
      _ = (p : ℝ) := by simp
  have hle : (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by
    calc
      (p : ℝ) * ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)
          = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 4 := h4.symm
      _ = ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmax ξ (Finset.mem_univ ξ)) (sq_nonneg _)
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 *
            ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ)‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) := by rw [h2]
      _ ≤ ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 * ((p : ℝ) * (p : ℝ)) := by gcongr
      _ = (p : ℝ) * ((p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hle hp_pos


lemma u2_le_max_fourier {p : ℕ} [Fact p.Prime] (g : ZMod p → ℝ)
    (hg : ∀ x : ZMod p, |g x| ≤ 1) :
    ∃ ξ₀ : ZMod p,
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
  obtain ⟨ξ₀, hξ₀⟩ := u2_le_fourier_max g hg
  refine ⟨ξ₀, ?_⟩
  have hsum_comm : ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) =
      ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
    calc ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)
        = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := Finset.sum_comm
  rw [hsum_comm]
  exact hξ₀


lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = 1 := one_mul 1

lemma u5_le_deriv3_spectrum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * eChar p (x * ξ h₁ h₂ h₃)‖ ^ 2 := by
  intro g1 g2 g3 g4
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun _ _ => abs_mul_le_one (hf _) (hf _)
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun _ _ _ => abs_mul_le_one (hg1 _ _) (hg1 _ _)
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun _ _ _ _ => abs_mul_le_one (hg2 _ _ _) (hg2 _ _ _)
  have hex : ∀ h₁ h₂ h₃ : ZMod p, ∃ ξ₀ : ZMod p,
      ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * eChar p (x * ξ₀)‖ ^ 2 := by
    intro h₁ h₂ h₃
    obtain ⟨ξ₀, hξ₀⟩ := u2_le_max_fourier (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
    refine ⟨ξ₀, ?_⟩
    have heq : ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) =
        ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) * g3 h₁ h₂ h₃ (x + h₅) * g3 h₁ h₂ h₃ (x + h₄ + h₅) := by
      refine Finset.sum_congr rfl fun h₄ _ => Finset.sum_congr rfl fun h₅ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g4]
      have e : x + h₅ + h₄ = x + h₄ + h₅ := by ring
      rw [e]; ring
    rw [heq]; exact hξ₀
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun h₃ _ => hξ h₁ h₂ h₃


theorem u5_parseval :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
      let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
        (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 :=
  fun _ _ f hf => u5_le_deriv3_spectrum f hf

end Erdos142ProofParsevalU5

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R3.H1 := Erdos142ProofParsevalU5.u5_parseval
