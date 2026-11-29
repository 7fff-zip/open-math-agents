import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
# Gowers `U^3` Non-Uniformity for 4-AP-Free Subsets of `ZMod p`

For any prime `p` and 4-AP-free subset `E ⊆ ZMod p` of density `α = |E| / p`
satisfying `2 ≤ α ^ 3 * p`, the balanced function `f = 1_E - α` has Gowers `U^3`
cube sum at least `p ^ 4 * (α ^ 4 / 8) ^ 8`.

Proof via 3-step Cauchy-Schwarz generalized von Neumann inequality in `ZMod p`
(after ruling out `p = 2, 3` using `2 ≤ α ^ 3 * p`) and 4-term telescoping of
the 4-AP count `Λ(1_E, 1_E, 1_E, 1_E) - Λ(α, α, α, α)`.
-/

namespace Erdos142ProofU3H1

open Finset
open scoped BigOperators

private lemma cs_bounded {ι : Type*} [Fintype ι] (u v : ι → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    (∑ i : ι, u i * v i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, v i ^ 2 := by
  have hcs : (∑ i : ι, u i * v i) ^ 2 ≤ (∑ i : ι, u i ^ 2) * (∑ i : ι, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hu2 : ∑ i : ι, u i ^ 2 ≤ (Fintype.card ι : ℝ) := by
    calc
      ∑ i : ι, u i ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := abs_le.mp (hu i)
        nlinarith
      _ = (Fintype.card ι : ℝ) := by simp
  have hv_nn : 0 ≤ ∑ i : ι, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact hcs.trans (mul_le_mul_of_nonneg_right hu2 hv_nn)

private lemma sum_sq_shift {G : Type*} [AddCommGroup G] [Fintype G] (φ : G → ℝ) :
    (∑ d : G, φ d) ^ 2 = ∑ d : G, ∑ h : G, φ d * φ (d + h) := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  exact (Fintype.sum_equiv (Equiv.addLeft d) _ _ fun _ => rfl).symm

private lemma mul_bij_sum {p : ℕ} [Fact p.Prime] {c : ZMod p} (hc : c ≠ 0) (φ : ZMod p → ℝ) :
    ∑ h : ZMod p, φ (c * h) = ∑ a : ZMod p, φ a :=
  Fintype.sum_equiv (Equiv.mulLeft₀ c hc) _ _ fun _ => rfl

private lemma shift_add_sum {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℝ) :
    ∑ x : G, φ (x + a) = ∑ y : G, φ y :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

private lemma shift_sub_sum {G : Type*} [AddCommGroup G] [Fintype G] (a : G) (φ : G → ℝ) :
    ∑ y : G, φ (y - a) = ∑ x : G, φ x :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ fun _ => rfl

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * 1 := mul_le_mul ha hb (abs_nonneg b) zero_le_one
    _ = 1 := one_mul 1

private lemma gvn3 {p : ℕ} [Fact p.Prime] (f u₁ u₂ u₃ : ZMod p → ℝ)
    (hu₁ : ∀ x, |u₁ x| ≤ 1) (hu₂ : ∀ x, |u₂ x| ≤ 1) (hu₃ : ∀ x, |u₃ x| ≤ 1)
    (c₁ c₂ c₃ : ZMod p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (∑ x : ZMod p, ∑ d : ZMod p,
        f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d)
  let F₁ : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + (-c₁) * h₁)
  let U₂ : ZMod p → ZMod p → ℝ := fun h₁ z => u₂ z * u₂ (z + (c₂ - c₁) * h₁)
  let U₃ : ZMod p → ZMod p → ℝ := fun h₁ z => u₃ z * u₃ (z + (c₃ - c₁) * h₁)
  let T₁ : ℝ := ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d)
  have hstep1 : S ^ 2 ≤ (p : ℝ) * T₁ := by
    have hS_rew : S = ∑ y : ZMod p, u₁ y *
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            u₁ y * (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₁ * d + c₁ * d = y := by ring
        have e2 : y - c₁ * d + c₂ * d = y + (c₂ - c₁) * d := by ring
        have e3 : y - c₁ * d + c₃ * d = y + (c₃ - c₁) * d := by ring
        rw [e1, e2, e3]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs1 : S ^ 2 ≤ (p : ℝ) * ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) ^ 2 := by
      rw [hS_rew]
      simpa [ZMod.card] using cs_bounded u₁
        (fun y => ∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) hu₁
    have hT1_eq : ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) ^ 2 = T₁ := by
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₁ : ZMod p,
            (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d)) *
            (f (y - c₁ * (d + h₁)) * u₂ (y + (c₂ - c₁) * (d + h₁)) * u₃ (y + (c₃ - c₁) * (d + h₁))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
        have e1 : x + c₁ * d - c₁ * d = x := by ring
        have e2 : x + c₁ * d - c₁ * (d + h₁) = x + (-c₁) * h₁ := by ring
        have e3 : x + c₁ * d + (c₂ - c₁) * d = x + c₂ * d := by ring
        have e4 : x + c₁ * d + (c₂ - c₁) * (d + h₁) = x + c₂ * d + (c₂ - c₁) * h₁ := by ring
        have e5 : x + c₁ * d + (c₃ - c₁) * d = x + c₃ * d := by ring
        have e6 : x + c₁ * d + (c₃ - c₁) * (d + h₁) = x + c₃ * d + (c₃ - c₁) * h₁ := by ring
        rw [e1, e2, e3, e4, e5, e6]
        dsimp only [F₁, U₂, U₃]
        ring
      rw [hre]
      dsimp only [T₁]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₁ : ZMod p,
                F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) := Finset.sum_comm
    rwa [hT1_eq] at hcs1
  have hU2 : ∀ h₁ z, |U₂ h₁ z| ≤ 1 := fun h₁ z => abs_mul_le_one (hu₂ _) (hu₂ _)
  have hU3 : ∀ h₁ z, |U₃ h₁ z| ≤ 1 := fun h₁ z => abs_mul_le_one (hu₃ _) (hu₃ _)
  let F₂ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => F₁ h₁ x * F₁ h₁ (x + (-c₂) * h₂)
  let V₃ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ z => U₃ h₁ z * U₃ h₁ (z + (c₃ - c₂) * h₂)
  let T₂ : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d)
  have hstep2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * T₂ := by
    have hT1_rew : T₁ = ∑ q : ZMod p × ZMod p, U₂ q.1 q.2 *
        (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d)) := by
      rw [Fintype.sum_prod_type]
      dsimp only [T₁]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            U₂ h₁ y * (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₂ * d + c₂ * d = y := by ring
        have e2 : y - c₂ * d + c₃ * d = y + (c₃ - c₂) * d := by ring
        rw [e1, e2]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 := by
      rw [hT1_rew]
      have h := cs_bounded (fun q : ZMod p × ZMod p => U₂ q.1 q.2)
        (fun q : ZMod p × ZMod p => ∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d))
        (fun q => hU2 q.1 q.2)
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
      have hprod : ∑ q : ZMod p × ZMod p,
          (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 :=
        Fintype.sum_prod_type _
      rwa [hprod] at h
    have hT2_eq : ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) ^ 2 = T₂ := by
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
            (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d)) *
            (F₁ h₁ (y - c₂ * (d + h₂)) * U₃ h₁ (y + (c₃ - c₂) * (d + h₂))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have e1 : x + c₂ * d - c₂ * d = x := by ring
        have e2 : x + c₂ * d - c₂ * (d + h₂) = x + (-c₂) * h₂ := by ring
        have e3 : x + c₂ * d + (c₃ - c₂) * d = x + c₃ * d := by ring
        have e4 : x + c₂ * d + (c₃ - c₂) * (d + h₂) = x + c₃ * d + (c₃ - c₂) * h₂ := by ring
        rw [e1, e2, e3, e4]
        dsimp only [F₂, V₃]
        ring
      rw [hre]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₂ : ZMod p,
                F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) := Finset.sum_comm
    rwa [hT2_eq] at hcs2
  have hV3 : ∀ h₁ h₂ z, |V₃ h₁ h₂ z| ≤ 1 := fun h₁ h₂ z => abs_mul_le_one (hU3 _ _) (hU3 _ _)
  let U : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
    F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃)
  have hstep3 : T₂ ^ 2 ≤ (p : ℝ) ^ 4 * U := by
    have hT2_rew : T₂ = ∑ q : (ZMod p × ZMod p) × ZMod p, V₃ q.1.1 q.1.2 q.2 *
        (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p, F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p, V₃ h₁ h₂ y * F₂ h₁ h₂ (y - c₃ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₃ * d + c₃ * d = y := by ring
        rw [e1]
        ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs3 : T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 := by
      rw [hT2_rew]
      have h := cs_bounded (fun q : (ZMod p × ZMod p) × ZMod p => V₃ q.1.1 q.1.2 q.2)
        (fun q : (ZMod p × ZMod p) × ZMod p => ∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d))
        (fun q => hV3 q.1.1 q.1.2 q.2)
      have hcard : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]
        ring
      have hprod : ∑ q : (ZMod p × ZMod p) × ZMod p,
          (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rwa [hcard, hprod] at h
    have hU_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d)) ^ 2 = (p : ℝ) * U := by
      dsimp only [U]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₃ : ZMod p,
            F₂ h₁ h₂ (y - c₃ * d) * F₂ h₁ h₂ (y - c₃ * (d + h₃)) =
          ∑ _d : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
            F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₃ _ => ?_
        have e1 : x + c₃ * d - c₃ * d = x := by ring
        have e2 : x + c₃ * d - c₃ * (d + h₃) = x + (-c₃) * h₃ := by ring
        rw [e1, e2]
      rw [hre, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1
      exact Finset.sum_comm
    rw [hU_eq] at hcs3
    calc T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ((p : ℝ) * U) := hcs3
      _ = (p : ℝ) ^ 4 * U := by ring
  have hS8 : S ^ 8 ≤ (p : ℝ) ^ 12 * U := by
    have hS4 : S ^ 4 ≤ (p : ℝ) ^ 4 * T₂ := by
      have h1 : (S ^ 2) ^ 2 ≤ ((p : ℝ) * T₁) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg S) hstep1 2
      have h2 : (p : ℝ) ^ 2 * T₁ ^ 2 ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * T₂) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (p : ℝ))
      nlinarith
    have hS4_nn : 0 ≤ S ^ 4 := by positivity
    have h3 : (S ^ 4) ^ 2 ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 := pow_le_pow_left₀ hS4_nn hS4 2
    have h4 : (p : ℝ) ^ 8 * T₂ ^ 2 ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U) :=
      mul_le_mul_of_nonneg_left hstep3 (by positivity)
    calc S ^ 8 = (S ^ 4) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 8 * T₂ ^ 2 := by nlinarith
      _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 4 * U) := h4
      _ = (p : ℝ) ^ 12 * U := by ring
  have hU_cube : U =
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
    dsimp only [U, F₂, F₁]
    have h1 : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + (-c₁) * h₁) * (f (x + (-c₂) * h₂) * f (x + (-c₂) * h₂ + (-c₁) * h₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + (-c₁) * h₁) *
            (f (x + (-c₃) * h₃ + (-c₂) * h₂) * f (x + (-c₃) * h₃ + (-c₂) * h₂ + (-c₁) * h₁))) =
        ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p, ∑ x : ZMod p,
          f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
          f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) := by
      rw [mul_bij_sum (neg_ne_zero.mpr hc₁) (fun a₁ =>
        ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + (-c₂) * h₂) * f (x + (-c₂) * h₂ + a₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + a₁) *
            (f (x + (-c₃) * h₃ + (-c₂) * h₂) * f (x + (-c₃) * h₃ + (-c₂) * h₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [mul_bij_sum (neg_ne_zero.mpr hc₂) (fun a₂ =>
        ∑ h₃ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + a₂) * f (x + a₂ + a₁))) *
          (f (x + (-c₃) * h₃) * f (x + (-c₃) * h₃ + a₁) *
            (f (x + (-c₃) * h₃ + a₂) * f (x + (-c₃) * h₃ + a₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [mul_bij_sum (neg_ne_zero.mpr hc₃) (fun a₃ =>
        ∑ x : ZMod p,
          (f x * f (x + a₁) * (f (x + a₂) * f (x + a₂ + a₁))) *
          (f (x + a₃) * f (x + a₃ + a₁) * (f (x + a₃ + a₂) * f (x + a₃ + a₂ + a₁))))]
      refine Finset.sum_congr rfl fun a₃ _ => Finset.sum_congr rfl fun x _ => ?_
      have e1 : x + a₂ + a₁ = x + a₁ + a₂ := by ring
      have e2 : x + a₃ + a₁ = x + a₁ + a₃ := by ring
      have e3 : x + a₃ + a₂ = x + a₂ + a₃ := by ring
      have e4 : x + a₂ + a₃ + a₁ = x + a₁ + a₂ + a₃ := by ring
      rw [e1, e2, e3, e4]
      ring
    rw [h1]
    calc
      ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p, ∑ x : ZMod p,
          f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
          f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃)
          = ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ x : ZMod p, ∑ a₃ : ZMod p,
              f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
              f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁ : ZMod p, ∑ x : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p,
            f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
            f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ a₁ : ZMod p, ∑ a₂ : ZMod p, ∑ a₃ : ZMod p,
            f x * f (x + a₁) * f (x + a₂) * f (x + a₁ + a₂) *
            f (x + a₃) * f (x + a₁ + a₃) * f (x + a₂ + a₃) * f (x + a₁ + a₂ + a₃) := Finset.sum_comm
  rwa [hU_cube] at hS8

private lemma natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  exact absurd (Nat.le_of_dvd hn0 hdvd) (by omega)

theorem u3_nonuniformity :
    ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      2 ≤ α ^ 3 * (p : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := by
  intro p hp E hfree α f hdense
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hE_lt : E.card < p := by
    by_contra hge
    push Not at hge
    have huniv : E = Finset.univ := Finset.eq_univ_of_card E (by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle ⊢
      omega)
    have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    exact hfree ⟨0, 1, h1ne0, fun i _ => by rw [huniv]; exact Finset.mem_univ _⟩
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hp_pos]
    exact_mod_cast hE_lt.le
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hcases : p = 2 ∨ p = 3 := by
      have : p ≠ 4 := fun h => by subst h; norm_num at hp_prime
      omega
    rcases hcases with rfl | rfl
    · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hα_bd : α ≤ 1 / 2 := by dsimp only [α]; linarith
      have h3 : α ^ 3 * (2 : ℝ) ≤ (1 / 2 : ℝ) ^ 3 * 2 := by nlinarith [sq_nonneg α]
      norm_num at h3 hdense
      linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_bd : α ≤ 2 / 3 := by dsimp only [α]; linarith
      have h3 : α ^ 3 * (3 : ℝ) ≤ (2 / 3 : ℝ) ^ 3 * 3 := by nlinarith [sq_nonneg α]
      norm_num at h3 hdense
      linarith
  have hc1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hc2 : (2 : ZMod p) ≠ 0 := by
    have h := natCast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
    simpa using h
  have hc3 : (3 : ZMod p) ≠ 0 := by
    have h := natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
    simpa using h
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let cα : ZMod p → ℝ := fun _ => α
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by dsimp only [g]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun _ => by dsimp only [cα]; rw [abs_of_nonneg hα_nn]; exact hα_le1
  let Λ : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → ℝ :=
    fun u₀ u₁ u₂ u₃ => ∑ x : ZMod p, ∑ d : ZMod p,
      u₀ x * u₁ (x + d) * u₂ (x + 2 * d) * u₃ (x + 3 * d)
  have hΛg : Λ g g g g = (E.card : ℝ) := by
    dsimp only [Λ]
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [add_zero, mul_zero, g]
        split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra hm; simp [g, hm] at hne
        have h1 : x + d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h2 : x + 2 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h3 : x + 3 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i
        · simpa using h0
        · simpa using h1
        · simpa using h2
        · simpa using h3
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner, g]
    simp
  have hΛα : Λ cα cα cα cα = (p : ℝ) ^ 2 * α ^ 4 := by
    dsimp only [Λ, cα]
    simp [ZMod.card]
    ring
  have htel : Λ g g g g - Λ cα cα cα cα =
      Λ f g g g + Λ cα f g g + Λ cα cα f g + Λ cα cα cα f := by
    dsimp only [Λ]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    have hf_eq : ∀ z, f z = g z - cα z := fun _ => rfl
    simp only [hf_eq]
    ring
  let U3 : ℝ := ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
    f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
    f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)
  have hB0 : (Λ f g g g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have h := gvn3 f g g g hg_bd hg_bd hg_bd 1 2 3 hc1 hc2 hc3
    simpa only [Λ, one_mul] using h
  have hB1 : (Λ cα f g g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα f g g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) * g (x + 2 * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * f (x + d) * g (x + 2 * d) * g (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) * g (y + 2 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum d]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - d + d = y := by ring
        have e2 : y - d = y + (-1 : ZMod p) * d := by ring
        have e3 : y - d + 2 * d = y + 1 * d := by ring
        have e4 : y - d + 3 * d = y + 2 * d := by ring
        rw [e1, e3, e4, e2]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα g g hcα_bd hg_bd hg_bd (-1) 1 2 (neg_ne_zero.mpr hc1) hc1 hc2
  have hB2 : (Λ cα cα f g) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα cα f g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * f (x + 2 * d) * g (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (2 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - 2 * d = y + (-2 : ZMod p) * d := by ring
        have e2 : y - 2 * d + d = y + (-1 : ZMod p) * d := by ring
        have e3 : y - 2 * d + 2 * d = y := by ring
        have e4 : y - 2 * d + 3 * d = y + 1 * d := by ring
        rw [e2, e3, e4, e1]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα cα g hcα_bd hcα_bd hg_bd (-2) (-1) 1
      (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1) hc1
  have hB3 : (Λ cα cα cα f) ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have heq : Λ cα cα cα f = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-3 : ZMod p) * d) * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) := by
      dsimp only [Λ]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * cα (x + 2 * d) * f (x + 3 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-3 : ZMod p) * d) * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (3 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - 3 * d = y + (-3 : ZMod p) * d := by ring
        have e2 : y - 3 * d + d = y + (-2 : ZMod p) * d := by ring
        have e3 : y - 3 * d + 2 * d = y + (-1 : ZMod p) * d := by ring
        have e4 : y - 3 * d + 3 * d = y := by ring
        rw [e2, e3, e4, e1]
        ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn3 f cα cα cα hcα_bd hcα_bd hcα_bd (-3) (-2) (-1)
      (neg_ne_zero.mpr hc3) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1)
  have hdiff_ge : (p : ℝ) ^ 2 * (α ^ 4 / 2) ≤ Λ cα cα cα cα - Λ g g g g := by
    rw [hΛα, hΛg]
    have hE_eq : (E.card : ℝ) = α * (p : ℝ) := by
      dsimp only [α]
      exact (div_mul_cancel₀ _ hp_pos.ne').symm
    rw [hE_eq]
    have hαp : 2 * (α * (p : ℝ)) ≤ (p : ℝ) ^ 2 * α ^ 4 := by
      have h1 : 2 * (α * (p : ℝ)) ≤ (α ^ 3 * (p : ℝ)) * (α * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right hdense (mul_nonneg hα_nn hp_pos.le)
      linarith
    linarith
  let M : ℝ := max (max |Λ f g g g| |Λ cα f g g|) (max |Λ cα cα f g| |Λ cα cα cα f|)
  have hM_ge : (p : ℝ) ^ 2 * (α ^ 4 / 8) ≤ M := by
    have htri : |Λ g g g g - Λ cα cα cα cα| ≤ 4 * M := by
      rw [htel]
      have h1 : |Λ f g g g + Λ cα f g g + Λ cα cα f g + Λ cα cα cα f| ≤
          |Λ f g g g| + |Λ cα f g g| + |Λ cα cα f g| + |Λ cα cα cα f| := by
        have a := abs_add_le (Λ f g g g + Λ cα f g g + Λ cα cα f g) (Λ cα cα cα f)
        have b := abs_add_le (Λ f g g g + Λ cα f g g) (Λ cα cα f g)
        have c := abs_add_le (Λ f g g g) (Λ cα f g g)
        linarith
      have hm0 : |Λ f g g g| ≤ M := (le_max_left _ _).trans (le_max_left _ _)
      have hm1 : |Λ cα f g g| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hm2 : |Λ cα cα f g| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : |Λ cα cα cα f| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have habs : Λ cα cα cα cα - Λ g g g g ≤ |Λ g g g g - Λ cα cα cα cα| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    linarith
  have hM8 : M ^ 8 ≤ (p : ℝ) ^ 12 * U3 := by
    have hpe : ∀ x : ℝ, |x| ^ 8 = x ^ 8 := fun x => by
      have : (8 : ℕ) = 2 * 4 := rfl
      rw [this, pow_mul, sq_abs, ← pow_mul]
    rcases max_choice (max |Λ f g g g| |Λ cα f g g|) (max |Λ cα cα f g| |Λ cα cα cα f|) with hA | hA <;>
    · dsimp only [M]; rw [hA]
      first
      | (rcases max_choice |Λ f g g g| |Λ cα f g g| with hB | hB <;> rw [hB, hpe] <;> assumption)
      | (rcases max_choice |Λ cα cα f g| |Λ cα cα cα f| with hB | hB <;> rw [hB, hpe] <;> assumption)
  have hpow : ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 ≤ (p : ℝ) ^ 12 * U3 :=
    (pow_le_pow_left₀ (by positivity) hM_ge 8).trans hM8
  have hmul : (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) ≤ (p : ℝ) ^ 12 * U3 := by
    calc (p : ℝ) ^ 12 * ((p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8)
        = ((p : ℝ) ^ 2 * (α ^ 4 / 8)) ^ 8 := by ring
      _ ≤ (p : ℝ) ^ 12 * U3 := hpow
  exact le_of_mul_le_mul_left hmul (by positivity)

end Erdos142ProofU3H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R2_H1_R1_H1_R3.H1 :=
  Erdos142ProofU3H1.u3_nonuniformity
