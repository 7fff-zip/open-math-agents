import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R2
import Mathlib

/-!
# Gowers `U^5` Non-Uniformity for 6-AP-Free Subsets of `ZMod p`

For any prime `p` and 6-AP-free subset `E ⊆ ZMod p` of density `α = |E| / p`
satisfying `2 ≤ α ^ 5 * p`, the balanced function `f = 1_E - α` has Gowers `U^5`
hypercube sum at least `p ^ 6 * (α ^ 6 / 12) ^ 32`.

Proof via 5-step Cauchy-Schwarz generalized von Neumann inequality in `ZMod p`
(after ruling out `p = 2, 3, 5` using `2 ≤ α ^ 5 * p`) and 6-term telescoping of
the 6-AP count `Λ₆(1_E, ..., 1_E) - Λ₆(α, ..., α)`.
-/

namespace Erdos142ProofU5H1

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

private def Δ {p : ℕ} (f : ZMod p → ℝ) (h : ZMod p) (x : ZMod p) : ℝ :=
  f x * f (x + h)

private def u5Sum {p : ℕ} [Fact p.Prime] (f : ZMod p → ℝ) : ℝ :=
  ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
    Δ (Δ (Δ (Δ (Δ f h₁) h₂) h₃) h₄) h₅ x

private lemma gvn5 {p : ℕ} [Fact p.Prime] (f u₁ u₂ u₃ u₄ u₅ : ZMod p → ℝ)
    (hu₁ : ∀ x, |u₁ x| ≤ 1) (hu₂ : ∀ x, |u₂ x| ≤ 1)
    (hu₃ : ∀ x, |u₃ x| ≤ 1) (hu₄ : ∀ x, |u₄ x| ≤ 1) (hu₅ : ∀ x, |u₅ x| ≤ 1)
    (c₁ c₂ c₃ c₄ c₅ : ZMod p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hc₄ : c₄ ≠ 0) (hc₅ : c₅ ≠ 0) :
    (∑ x : ZMod p, ∑ d : ZMod p,
        f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d) *
          u₄ (x + c₄ * d) * u₅ (x + c₅ * d)) ^ 32 ≤
      (p : ℝ) ^ 58 * u5Sum f := by
  let S : ℝ := ∑ x : ZMod p, ∑ d : ZMod p,
    f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d) * u₄ (x + c₄ * d) * u₅ (x + c₅ * d)
  let F₁ : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + (-c₁) * h₁)
  let U₂ : ZMod p → ZMod p → ℝ := fun h₁ z => u₂ z * u₂ (z + (c₂ - c₁) * h₁)
  let U₃ : ZMod p → ZMod p → ℝ := fun h₁ z => u₃ z * u₃ (z + (c₃ - c₁) * h₁)
  let U₄ : ZMod p → ZMod p → ℝ := fun h₁ z => u₄ z * u₄ (z + (c₄ - c₁) * h₁)
  let U₅ : ZMod p → ZMod p → ℝ := fun h₁ z => u₅ z * u₅ (z + (c₅ - c₁) * h₁)
  let T₁ : ℝ := ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d)
  have hstep1 : S ^ 2 ≤ (p : ℝ) * T₁ := by
    have hS_rew : S = ∑ y : ZMod p, u₁ y *
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) *
          u₃ (y + (c₃ - c₁) * d) * u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            f x * u₁ (x + c₁ * d) * u₂ (x + c₂ * d) * u₃ (x + c₃ * d) * u₄ (x + c₄ * d) * u₅ (x + c₅ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            u₁ y * (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) *
              u₃ (y + (c₃ - c₁) * d) * u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₁ * d + c₁ * d = y := by ring
        have e2 : y - c₁ * d + c₂ * d = y + (c₂ - c₁) * d := by ring
        have e3 : y - c₁ * d + c₃ * d = y + (c₃ - c₁) * d := by ring
        have e4 : y - c₁ * d + c₄ * d = y + (c₄ - c₁) * d := by ring
        have e5 : y - c₁ * d + c₅ * d = y + (c₅ - c₁) * d := by ring
        rw [e1, e2, e3, e4, e5]; ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs1 : S ^ 2 ≤ (p : ℝ) * ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) *
          u₃ (y + (c₃ - c₁) * d) * u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) ^ 2 := by
      rw [hS_rew]
      simpa [ZMod.card] using cs_bounded u₁
        (fun y => ∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) *
          u₃ (y + (c₃ - c₁) * d) * u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) hu₁
    have hT1_eq : ∑ y : ZMod p,
        (∑ d : ZMod p, f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) *
          u₃ (y + (c₃ - c₁) * d) * u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) ^ 2 = T₁ := by
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₁ : ZMod p,
            (f (y - c₁ * d) * u₂ (y + (c₂ - c₁) * d) * u₃ (y + (c₃ - c₁) * d) *
              u₄ (y + (c₄ - c₁) * d) * u₅ (y + (c₅ - c₁) * d)) *
            (f (y - c₁ * (d + h₁)) * u₂ (y + (c₂ - c₁) * (d + h₁)) *
              u₃ (y + (c₃ - c₁) * (d + h₁)) * u₄ (y + (c₄ - c₁) * (d + h₁)) *
              u₅ (y + (c₅ - c₁) * (d + h₁))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₁ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => ?_
        have e1 : x + c₁ * d - c₁ * d = x := by ring
        have e2 : x + c₁ * d - c₁ * (d + h₁) = x + (-c₁) * h₁ := by ring
        have e3 : x + c₁ * d + (c₂ - c₁) * d = x + c₂ * d := by ring
        have e4 : x + c₁ * d + (c₂ - c₁) * (d + h₁) = x + c₂ * d + (c₂ - c₁) * h₁ := by ring
        have e5 : x + c₁ * d + (c₃ - c₁) * d = x + c₃ * d := by ring
        have e6 : x + c₁ * d + (c₃ - c₁) * (d + h₁) = x + c₃ * d + (c₃ - c₁) * h₁ := by ring
        have e7 : x + c₁ * d + (c₄ - c₁) * d = x + c₄ * d := by ring
        have e8 : x + c₁ * d + (c₄ - c₁) * (d + h₁) = x + c₄ * d + (c₄ - c₁) * h₁ := by ring
        have e9 : x + c₁ * d + (c₅ - c₁) * d = x + c₅ * d := by ring
        have e10 : x + c₁ * d + (c₅ - c₁) * (d + h₁) = x + c₅ * d + (c₅ - c₁) * h₁ := by ring
        rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
        dsimp only [F₁, U₂, U₃, U₄, U₅]; ring
      rw [hre]
      dsimp only [T₁]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₁ : ZMod p,
                F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₁ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d) := Finset.sum_comm
    rwa [hT1_eq] at hcs1
  have hU2 : ∀ h₁ z, |U₂ h₁ z| ≤ 1 := fun _ _ => abs_mul_le_one (hu₂ _) (hu₂ _)
  have hU3 : ∀ h₁ z, |U₃ h₁ z| ≤ 1 := fun _ _ => abs_mul_le_one (hu₃ _) (hu₃ _)
  have hU4 : ∀ h₁ z, |U₄ h₁ z| ≤ 1 := fun _ _ => abs_mul_le_one (hu₄ _) (hu₄ _)
  have hU5 : ∀ h₁ z, |U₅ h₁ z| ≤ 1 := fun _ _ => abs_mul_le_one (hu₅ _) (hu₅ _)
  let F₂ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => F₁ h₁ x * F₁ h₁ (x + (-c₂) * h₂)
  let V₃ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ z => U₃ h₁ z * U₃ h₁ (z + (c₃ - c₂) * h₂)
  let V₄ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ z => U₄ h₁ z * U₄ h₁ (z + (c₄ - c₂) * h₂)
  let V₅ : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ z => U₅ h₁ z * U₅ h₁ (z + (c₅ - c₂) * h₂)
  let T₂ : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d)
  have hstep2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * T₂ := by
    have hT1_rew : T₁ = ∑ q : ZMod p × ZMod p, U₂ q.1 q.2 *
        (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d) *
          U₄ q.1 (q.2 + (c₄ - c₂) * d) * U₅ q.1 (q.2 + (c₅ - c₂) * d)) := by
      rw [Fintype.sum_prod_type]
      dsimp only [T₁]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            F₁ h₁ x * U₂ h₁ (x + c₂ * d) * U₃ h₁ (x + c₃ * d) * U₄ h₁ (x + c₄ * d) * U₅ h₁ (x + c₅ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            U₂ h₁ y * (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d) *
              U₄ h₁ (y + (c₄ - c₂) * d) * U₅ h₁ (y + (c₅ - c₂) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₂ * d + c₂ * d = y := by ring
        have e2 : y - c₂ * d + c₃ * d = y + (c₃ - c₂) * d := by ring
        have e3 : y - c₂ * d + c₄ * d = y + (c₄ - c₂) * d := by ring
        have e4 : y - c₂ * d + c₅ * d = y + (c₅ - c₂) * d := by ring
        rw [e1, e2, e3, e4]; ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs2 : T₁ ^ 2 ≤ (p : ℝ) ^ 2 * ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d) *
          U₄ h₁ (y + (c₄ - c₂) * d) * U₅ h₁ (y + (c₅ - c₂) * d)) ^ 2 := by
      rw [hT1_rew]
      have h := cs_bounded (fun q : ZMod p × ZMod p => U₂ q.1 q.2)
        (fun q : ZMod p × ZMod p => ∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) *
          U₃ q.1 (q.2 + (c₃ - c₂) * d) * U₄ q.1 (q.2 + (c₄ - c₂) * d) * U₅ q.1 (q.2 + (c₅ - c₂) * d))
        (fun q => hU2 q.1 q.2)
      rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, ← sq] at h
      have hprod : ∑ q : ZMod p × ZMod p,
          (∑ d : ZMod p, F₁ q.1 (q.2 - c₂ * d) * U₃ q.1 (q.2 + (c₃ - c₂) * d) *
            U₄ q.1 (q.2 + (c₄ - c₂) * d) * U₅ q.1 (q.2 + (c₅ - c₂) * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d) *
              U₄ h₁ (y + (c₄ - c₂) * d) * U₅ h₁ (y + (c₅ - c₂) * d)) ^ 2 := Fintype.sum_prod_type _
      rwa [hprod] at h
    have hT2_eq : ∑ h₁ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d) *
          U₄ h₁ (y + (c₄ - c₂) * d) * U₅ h₁ (y + (c₅ - c₂) * d)) ^ 2 = T₂ := by
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₂ : ZMod p,
            (F₁ h₁ (y - c₂ * d) * U₃ h₁ (y + (c₃ - c₂) * d) *
              U₄ h₁ (y + (c₄ - c₂) * d) * U₅ h₁ (y + (c₅ - c₂) * d)) *
            (F₁ h₁ (y - c₂ * (d + h₂)) * U₃ h₁ (y + (c₃ - c₂) * (d + h₂)) *
              U₄ h₁ (y + (c₄ - c₂) * (d + h₂)) * U₅ h₁ (y + (c₅ - c₂) * (d + h₂))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₂ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₂ _ => ?_
        have e1 : x + c₂ * d - c₂ * d = x := by ring
        have e2 : x + c₂ * d - c₂ * (d + h₂) = x + (-c₂) * h₂ := by ring
        have e3 : x + c₂ * d + (c₃ - c₂) * d = x + c₃ * d := by ring
        have e4 : x + c₂ * d + (c₃ - c₂) * (d + h₂) = x + c₃ * d + (c₃ - c₂) * h₂ := by ring
        have e5 : x + c₂ * d + (c₄ - c₂) * d = x + c₄ * d := by ring
        have e6 : x + c₂ * d + (c₄ - c₂) * (d + h₂) = x + c₄ * d + (c₄ - c₂) * h₂ := by ring
        have e7 : x + c₂ * d + (c₅ - c₂) * d = x + c₅ * d := by ring
        have e8 : x + c₂ * d + (c₅ - c₂) * (d + h₂) = x + c₅ * d + (c₅ - c₂) * h₂ := by ring
        rw [e1, e2, e3, e4, e5, e6, e7, e8]
        dsimp only [F₂, V₃, V₄, V₅]; ring
      rw [hre]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₂ : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₂ : ZMod p,
                F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d) := Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₂ : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₂ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
              F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d) := Finset.sum_comm
    rwa [hT2_eq] at hcs2
  have hV3 : ∀ h₁ h₂ z, |V₃ h₁ h₂ z| ≤ 1 := fun _ _ _ => abs_mul_le_one (hU3 _ _) (hU3 _ _)
  have hV4 : ∀ h₁ h₂ z, |V₄ h₁ h₂ z| ≤ 1 := fun _ _ _ => abs_mul_le_one (hU4 _ _) (hU4 _ _)
  have hV5 : ∀ h₁ h₂ z, |V₅ h₁ h₂ z| ≤ 1 := fun _ _ _ => abs_mul_le_one (hU5 _ _) (hU5 _ _)
  let F₃ : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ x => F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃)
  let W₄ : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ z => V₄ h₁ h₂ z * V₄ h₁ h₂ (z + (c₄ - c₃) * h₃)
  let W₅ : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ z => V₅ h₁ h₂ z * V₅ h₁ h₂ (z + (c₅ - c₃) * h₃)
  let T₃ : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d)
  have hstep3 : T₂ ^ 2 ≤ (p : ℝ) ^ 3 * T₃ := by
    have hT2_rew : T₂ = ∑ q : (ZMod p × ZMod p) × ZMod p, V₃ q.1.1 q.1.2 q.2 *
        (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d) * V₄ q.1.1 q.1.2 (q.2 + (c₄ - c₃) * d) *
          V₅ q.1.1 q.1.2 (q.2 + (c₅ - c₃) * d)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [T₂]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            F₂ h₁ h₂ x * V₃ h₁ h₂ (x + c₃ * d) * V₄ h₁ h₂ (x + c₄ * d) * V₅ h₁ h₂ (x + c₅ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            V₃ h₁ h₂ y * (F₂ h₁ h₂ (y - c₃ * d) * V₄ h₁ h₂ (y + (c₄ - c₃) * d) *
              V₅ h₁ h₂ (y + (c₅ - c₃) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₃ * d + c₃ * d = y := by ring
        have e2 : y - c₃ * d + c₄ * d = y + (c₄ - c₃) * d := by ring
        have e3 : y - c₃ * d + c₅ * d = y + (c₅ - c₃) * d := by ring
        rw [e1, e2, e3]; ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs3 : T₂ ^ 2 ≤ (p : ℝ) ^ 3 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d) * V₄ h₁ h₂ (y + (c₄ - c₃) * d) *
          V₅ h₁ h₂ (y + (c₅ - c₃) * d)) ^ 2 := by
      rw [hT2_rew]
      have h := cs_bounded (fun q : (ZMod p × ZMod p) × ZMod p => V₃ q.1.1 q.1.2 q.2)
        (fun q : (ZMod p × ZMod p) × ZMod p =>
          ∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d) * V₄ q.1.1 q.1.2 (q.2 + (c₄ - c₃) * d) *
            V₅ q.1.1 q.1.2 (q.2 + (c₅ - c₃) * d))
        (fun q => hV3 q.1.1 q.1.2 q.2)
      have hcard : (Fintype.card ((ZMod p × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 3 := by
        rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]; ring
      have hprod : ∑ q : (ZMod p × ZMod p) × ZMod p,
          (∑ d : ZMod p, F₂ q.1.1 q.1.2 (q.2 - c₃ * d) * V₄ q.1.1 q.1.2 (q.2 + (c₄ - c₃) * d) *
            V₅ q.1.1 q.1.2 (q.2 + (c₅ - c₃) * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d) * V₄ h₁ h₂ (y + (c₄ - c₃) * d) *
              V₅ h₁ h₂ (y + (c₅ - c₃) * d)) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rwa [hcard, hprod] at h
    have hT3_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₂ h₁ h₂ (y - c₃ * d) * V₄ h₁ h₂ (y + (c₄ - c₃) * d) *
          V₅ h₁ h₂ (y + (c₅ - c₃) * d)) ^ 2 = T₃ := by
      dsimp only [T₃]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₃ : ZMod p,
            (F₂ h₁ h₂ (y - c₃ * d) * V₄ h₁ h₂ (y + (c₄ - c₃) * d) * V₅ h₁ h₂ (y + (c₅ - c₃) * d)) *
            (F₂ h₁ h₂ (y - c₃ * (d + h₃)) * V₄ h₁ h₂ (y + (c₄ - c₃) * (d + h₃)) *
              V₅ h₁ h₂ (y + (c₅ - c₃) * (d + h₃))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p,
            F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₃ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₃ _ => ?_
        have e1 : x + c₃ * d - c₃ * d = x := by ring
        have e2 : x + c₃ * d - c₃ * (d + h₃) = x + (-c₃) * h₃ := by ring
        have e3 : x + c₃ * d + (c₄ - c₃) * d = x + c₄ * d := by ring
        have e4 : x + c₃ * d + (c₄ - c₃) * (d + h₃) = x + c₄ * d + (c₄ - c₃) * h₃ := by ring
        have e5 : x + c₃ * d + (c₅ - c₃) * d = x + c₅ * d := by ring
        have e6 : x + c₃ * d + (c₅ - c₃) * (d + h₃) = x + c₅ * d + (c₅ - c₃) * h₃ := by ring
        rw [e1, e2, e3, e4, e5, e6]
        dsimp only [F₃, W₄, W₅]; ring
      rw [hre]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₃ : ZMod p, F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₃ : ZMod p, F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d) :=
              Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ d : ZMod p, F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d) :=
            Finset.sum_comm
    rwa [hT3_eq] at hcs3
  have hW4 : ∀ h₁ h₂ h₃ z, |W₄ h₁ h₂ h₃ z| ≤ 1 := fun _ _ _ _ => abs_mul_le_one (hV4 _ _ _) (hV4 _ _ _)
  have hW5 : ∀ h₁ h₂ h₃ z, |W₅ h₁ h₂ h₃ z| ≤ 1 := fun _ _ _ _ => abs_mul_le_one (hV5 _ _ _) (hV5 _ _ _)
  let F₄ : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ h₄ x => F₃ h₁ h₂ h₃ x * F₃ h₁ h₂ h₃ (x + (-c₄) * h₄)
  let Z₅ : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun h₁ h₂ h₃ h₄ z => W₅ h₁ h₂ h₃ z * W₅ h₁ h₂ h₃ (z + (c₅ - c₄) * h₄)
  let T₄ : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p,
    F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d)
  have hstep4 : T₃ ^ 2 ≤ (p : ℝ) ^ 4 * T₄ := by
    have hT3_rew : T₃ = ∑ q : ((ZMod p × ZMod p) × ZMod p) × ZMod p,
        W₄ q.1.1.1 q.1.1.2 q.1.2 q.2 *
          (∑ d : ZMod p, F₃ q.1.1.1 q.1.1.2 q.1.2 (q.2 - c₄ * d) * W₅ q.1.1.1 q.1.1.2 q.1.2 (q.2 + (c₅ - c₄) * d)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [T₃]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p, F₃ h₁ h₂ h₃ x * W₄ h₁ h₂ h₃ (x + c₄ * d) * W₅ h₁ h₂ h₃ (x + c₅ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            W₄ h₁ h₂ h₃ y * (F₃ h₁ h₂ h₃ (y - c₄ * d) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * d)) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₄ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₄ * d + c₄ * d = y := by ring
        have e2 : y - c₄ * d + c₅ * d = y + (c₅ - c₄) * d := by ring
        rw [e1, e2]; ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs4 : T₃ ^ 2 ≤ (p : ℝ) ^ 4 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₃ h₁ h₂ h₃ (y - c₄ * d) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * d)) ^ 2 := by
      rw [hT3_rew]
      have h := cs_bounded (fun q : ((ZMod p × ZMod p) × ZMod p) × ZMod p => W₄ q.1.1.1 q.1.1.2 q.1.2 q.2)
        (fun q : ((ZMod p × ZMod p) × ZMod p) × ZMod p =>
          ∑ d : ZMod p, F₃ q.1.1.1 q.1.1.2 q.1.2 (q.2 - c₄ * d) * W₅ q.1.1.1 q.1.1.2 q.1.2 (q.2 + (c₅ - c₄) * d))
        (fun q => hW4 q.1.1.1 q.1.1.2 q.1.2 q.2)
      have hcard : (Fintype.card (((ZMod p × ZMod p) × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
      have hprod : ∑ q : ((ZMod p × ZMod p) × ZMod p) × ZMod p,
          (∑ d : ZMod p, F₃ q.1.1.1 q.1.1.2 q.1.2 (q.2 - c₄ * d) * W₅ q.1.1.1 q.1.1.2 q.1.2 (q.2 + (c₅ - c₄) * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₃ h₁ h₂ h₃ (y - c₄ * d) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * d)) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rwa [hcard, hprod] at h
    have hT4_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₃ h₁ h₂ h₃ (y - c₄ * d) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * d)) ^ 2 = T₄ := by
      dsimp only [T₄]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₄ : ZMod p,
            (F₃ h₁ h₂ h₃ (y - c₄ * d) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * d)) *
            (F₃ h₁ h₂ h₃ (y - c₄ * (d + h₄)) * W₅ h₁ h₂ h₃ (y + (c₅ - c₄) * (d + h₄))) =
          ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₄ : ZMod p,
            F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₄ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₄ _ => ?_
        have e1 : x + c₄ * d - c₄ * d = x := by ring
        have e2 : x + c₄ * d - c₄ * (d + h₄) = x + (-c₄) * h₄ := by ring
        have e3 : x + c₄ * d + (c₅ - c₄) * d = x + c₅ * d := by ring
        have e4 : x + c₄ * d + (c₅ - c₄) * (d + h₄) = x + c₅ * d + (c₅ - c₄) * h₄ := by ring
        rw [e1, e2, e3, e4]
        dsimp only [F₄, Z₅]; ring
      rw [hre]
      calc
        ∑ d : ZMod p, ∑ x : ZMod p, ∑ h₄ : ZMod p, F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d)
            = ∑ x : ZMod p, ∑ d : ZMod p, ∑ h₄ : ZMod p, F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d) :=
              Finset.sum_comm
        _ = ∑ x : ZMod p, ∑ h₄ : ZMod p, ∑ d : ZMod p, F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ h₄ : ZMod p, ∑ x : ZMod p, ∑ d : ZMod p, F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d) :=
            Finset.sum_comm
    rwa [hT4_eq] at hcs4
  have hZ5 : ∀ h₁ h₂ h₃ h₄ z, |Z₅ h₁ h₂ h₃ h₄ z| ≤ 1 := fun _ _ _ _ _ => abs_mul_le_one (hW5 _ _ _ _) (hW5 _ _ _ _)
  let U : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
    F₄ h₁ h₂ h₃ h₄ x * F₄ h₁ h₂ h₃ h₄ (x + (-c₅) * h₅)
  have hstep5 : T₄ ^ 2 ≤ (p : ℝ) ^ 6 * U := by
    have hT4_rew : T₄ = ∑ q : (((ZMod p × ZMod p) × ZMod p) × ZMod p) × ZMod p,
        Z₅ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 *
          (∑ d : ZMod p, F₄ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 (q.2 - c₅ * d)) := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only [T₄]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ => ?_
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p, F₄ h₁ h₂ h₃ h₄ x * Z₅ h₁ h₂ h₃ h₄ (x + c₅ * d) =
          ∑ d : ZMod p, ∑ y : ZMod p, Z₅ h₁ h₂ h₃ h₄ y * F₄ h₁ h₂ h₃ h₄ (y - c₅ * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (c₅ * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e1 : y - c₅ * d + c₅ * d = y := by ring
        rw [e1]; ring
      rw [hre, Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hcs5 : T₄ ^ 2 ≤ (p : ℝ) ^ 5 * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₄ h₁ h₂ h₃ h₄ (y - c₅ * d)) ^ 2 := by
      rw [hT4_rew]
      have h := cs_bounded
        (fun q : (((ZMod p × ZMod p) × ZMod p) × ZMod p) × ZMod p => Z₅ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
        (fun q : (((ZMod p × ZMod p) × ZMod p) × ZMod p) × ZMod p =>
          ∑ d : ZMod p, F₄ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 (q.2 - c₅ * d))
        (fun q => hZ5 q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      have hcard : (Fintype.card ((((ZMod p × ZMod p) × ZMod p) × ZMod p) × ZMod p) : ℝ) = (p : ℝ) ^ 5 := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card,
          Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]; ring
      have hprod : ∑ q : (((ZMod p × ZMod p) × ZMod p) × ZMod p) × ZMod p,
          (∑ d : ZMod p, F₄ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 (q.2 - c₅ * d)) ^ 2 =
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ y : ZMod p,
            (∑ d : ZMod p, F₄ h₁ h₂ h₃ h₄ (y - c₅ * d)) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rwa [hcard, hprod] at h
    have hU_eq : ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ y : ZMod p,
        (∑ d : ZMod p, F₄ h₁ h₂ h₃ h₄ (y - c₅ * d)) ^ 2 = (p : ℝ) * U := by
      dsimp only [U]
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₃ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h₄ _ => ?_
      simp_rw [sum_sq_shift]
      rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ y : ZMod p, ∑ h₅ : ZMod p,
            F₄ h₁ h₂ h₃ h₄ (y - c₅ * d) * F₄ h₁ h₂ h₃ h₄ (y - c₅ * (d + h₅)) =
          ∑ _d : ZMod p, ∑ x : ZMod p, ∑ h₅ : ZMod p,
            F₄ h₁ h₂ h₃ h₄ x * F₄ h₁ h₂ h₃ h₄ (x + (-c₅) * h₅) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_add_sum (c₅ * d)]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₅ _ => ?_
        have e1 : x + c₅ * d - c₅ * d = x := by ring
        have e2 : x + c₅ * d - c₅ * (d + h₅) = x + (-c₅) * h₅ := by ring
        rw [e1, e2]
      rw [hre, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      congr 1; exact Finset.sum_comm
    rw [hU_eq] at hcs5
    calc T₄ ^ 2 ≤ (p : ℝ) ^ 5 * ((p : ℝ) * U) := hcs5
      _ = (p : ℝ) ^ 6 * U := by ring
  have hS32 : S ^ 32 ≤ (p : ℝ) ^ 58 * U := by
    have hS4 : S ^ 4 ≤ (p : ℝ) ^ 4 * T₂ := by
      have h1 := pow_le_pow_left₀ (sq_nonneg S) hstep1 2
      have h2 := mul_le_mul_of_nonneg_left hstep2 (sq_nonneg (p : ℝ))
      nlinarith
    have hS8 : S ^ 8 ≤ (p : ℝ) ^ 11 * T₃ := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ S ^ 4) hS4 2
      have h2 := mul_le_mul_of_nonneg_left hstep3 (by positivity : 0 ≤ (p : ℝ) ^ 8)
      calc S ^ 8 = (S ^ 4) ^ 2 := by ring
        _ ≤ ((p : ℝ) ^ 4 * T₂) ^ 2 := h1
        _ = (p : ℝ) ^ 8 * T₂ ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 8 * ((p : ℝ) ^ 3 * T₃) := h2
        _ = (p : ℝ) ^ 11 * T₃ := by ring
    have hS16 : S ^ 16 ≤ (p : ℝ) ^ 26 * T₄ := by
      have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ S ^ 8) hS8 2
      have h2 := mul_le_mul_of_nonneg_left hstep4 (by positivity : 0 ≤ (p : ℝ) ^ 22)
      calc S ^ 16 = (S ^ 8) ^ 2 := by ring
        _ ≤ ((p : ℝ) ^ 11 * T₃) ^ 2 := h1
        _ = (p : ℝ) ^ 22 * T₃ ^ 2 := by ring
        _ ≤ (p : ℝ) ^ 22 * ((p : ℝ) ^ 4 * T₄) := h2
        _ = (p : ℝ) ^ 26 * T₄ := by ring
    have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ S ^ 16) hS16 2
    have h2 := mul_le_mul_of_nonneg_left hstep5 (by positivity : 0 ≤ (p : ℝ) ^ 52)
    calc S ^ 32 = (S ^ 16) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 26 * T₄) ^ 2 := h1
      _ = (p : ℝ) ^ 52 * T₄ ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 52 * ((p : ℝ) ^ 6 * U) := h2
      _ = (p : ℝ) ^ 58 * U := by ring
  have hF1 : ∀ h₁, F₁ h₁ = Δ f ((-c₁) * h₁) := fun _ => rfl
  have hF2 : ∀ h₁ h₂, F₂ h₁ h₂ = Δ (Δ f ((-c₁) * h₁)) ((-c₂) * h₂) := fun h₁ h₂ =>
    funext fun x => by change F₁ h₁ x * F₁ h₁ (x + (-c₂) * h₂) = _; rw [hF1]; rfl
  have hF3 : ∀ h₁ h₂ h₃, F₃ h₁ h₂ h₃ = Δ (Δ (Δ f ((-c₁) * h₁)) ((-c₂) * h₂)) ((-c₃) * h₃) :=
    fun h₁ h₂ h₃ => funext fun x => by change F₂ h₁ h₂ x * F₂ h₁ h₂ (x + (-c₃) * h₃) = _; rw [hF2]; rfl
  have hF4 : ∀ h₁ h₂ h₃ h₄, F₄ h₁ h₂ h₃ h₄ =
      Δ (Δ (Δ (Δ f ((-c₁) * h₁)) ((-c₂) * h₂)) ((-c₃) * h₃)) ((-c₄) * h₄) :=
    fun h₁ h₂ h₃ h₄ => funext fun x => by change F₃ h₁ h₂ h₃ x * F₃ h₁ h₂ h₃ (x + (-c₄) * h₄) = _; rw [hF3]; rfl
  have hU_cube : U = u5Sum f := by
    have hU1 : U = ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        Δ (Δ (Δ (Δ (Δ f ((-c₁) * h₁)) ((-c₂) * h₂)) ((-c₃) * h₃)) ((-c₄) * h₄)) ((-c₅) * h₅) x := by
      dsimp only [U]
      refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
        Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun h₅ _ => Finset.sum_congr rfl fun x _ => by
          rw [hF4]; rfl
    rw [hU1]; unfold u5Sum
    rw [mul_bij_sum (neg_ne_zero.mpr hc₁) (fun a₁ =>
      ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        Δ (Δ (Δ (Δ (Δ f a₁) ((-c₂) * h₂)) ((-c₃) * h₃)) ((-c₄) * h₄)) ((-c₅) * h₅) x)]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [mul_bij_sum (neg_ne_zero.mpr hc₂) (fun a₂ =>
      ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        Δ (Δ (Δ (Δ (Δ f a₁) a₂) ((-c₃) * h₃)) ((-c₄) * h₄)) ((-c₅) * h₅) x)]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [mul_bij_sum (neg_ne_zero.mpr hc₃) (fun a₃ =>
      ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        Δ (Δ (Δ (Δ (Δ f a₁) a₂) a₃) ((-c₄) * h₄)) ((-c₅) * h₅) x)]
    refine Finset.sum_congr rfl fun a₃ _ => ?_
    rw [mul_bij_sum (neg_ne_zero.mpr hc₄) (fun a₄ =>
      ∑ h₅ : ZMod p, ∑ x : ZMod p,
        Δ (Δ (Δ (Δ (Δ f a₁) a₂) a₃) a₄) ((-c₅) * h₅) x)]
    refine Finset.sum_congr rfl fun a₄ _ => ?_
    exact mul_bij_sum (neg_ne_zero.mpr hc₅) (fun a₅ =>
      ∑ x : ZMod p, Δ (Δ (Δ (Δ (Δ f a₁) a₂) a₃) a₄) a₅ x)
  rwa [hU_cube] at hS32

private lemma natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ n := (ZMod.natCast_eq_zero_iff n p).mp h
  exact absurd (Nat.le_of_dvd hn0 hdvd) (by omega)

theorem u5_nonuniformity :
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
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) := by
  intro p hp E hfree α f g1 g2 g3 g4 hdense
  have hp_prime : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hE_lt : E.card < p := by
    by_contra hge
    push Not at hge
    have huniv : E = Finset.univ := Finset.eq_univ_of_card E (by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle ⊢; omega)
    exact hfree ⟨0, 1, one_ne_zero, fun i _ => by rw [huniv]; exact Finset.mem_univ _⟩
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one hp_pos]; exact_mod_cast hE_lt.le
  have hp7 : 7 ≤ p := by
    by_contra hlt
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have h4 : p ≠ 4 := fun h => by subst h; norm_num at hp_prime
      have h6 : p ≠ 6 := fun h => by subst h; norm_num at hp_prime
      omega
    rcases hcases with rfl | rfl | rfl
    · have hE1 : (E.card : ℝ) ≤ 1 := by exact_mod_cast (show E.card ≤ 1 by omega)
      have hα_bd : α ≤ 1 / 2 := by dsimp only [α]; linarith
      have h5 : α ^ 5 * (2 : ℝ) ≤ (1 / 2 : ℝ) ^ 5 * 2 := by
        have := pow_le_pow_left₀ hα_nn hα_bd 5; linarith
      norm_num at h5 hdense; linarith
    · have hE2 : (E.card : ℝ) ≤ 2 := by exact_mod_cast (show E.card ≤ 2 by omega)
      have hα_bd : α ≤ 2 / 3 := by dsimp only [α]; linarith
      have h5 : α ^ 5 * (3 : ℝ) ≤ (2 / 3 : ℝ) ^ 5 * 3 := by
        have := pow_le_pow_left₀ hα_nn hα_bd 5; linarith
      norm_num at h5 hdense; linarith
    · have hE4 : (E.card : ℝ) ≤ 4 := by exact_mod_cast (show E.card ≤ 4 by omega)
      have hα_bd : α ≤ 4 / 5 := by dsimp only [α]; linarith
      have h5 : α ^ 5 * (5 : ℝ) ≤ (4 / 5 : ℝ) ^ 5 * 5 := by
        have := pow_le_pow_left₀ hα_nn hα_bd 5; linarith
      norm_num at h5 hdense; linarith
  have hc1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hc2 : (2 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_lt (p := p) 2 (by omega) (by omega)
  have hc3 : (3 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  have hc4 : (4 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_lt (p := p) 4 (by omega) (by omega)
  have hc5 : (5 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_lt (p := p) 5 (by omega) (by omega)
  let g : ZMod p → ℝ := fun x => if x ∈ E then (1 : ℝ) else 0
  let cα : ZMod p → ℝ := fun _ => α
  have hg_bd : ∀ x, |g x| ≤ 1 := fun x => by dsimp only [g]; split_ifs <;> norm_num
  have hcα_bd : ∀ x, |cα x| ≤ 1 := fun _ => by dsimp only [cα]; rw [abs_of_nonneg hα_nn]; exact hα_le1
  let Λ : (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → (ZMod p → ℝ) → ℝ :=
    fun u₀ u₁ u₂ u₃ u₄ u₅ => ∑ x : ZMod p, ∑ d : ZMod p,
      u₀ x * u₁ (x + d) * u₂ (x + 2 * d) * u₃ (x + 3 * d) * u₄ (x + 4 * d) * u₅ (x + 5 * d)
  have hΛg : Λ g g g g g g = (E.card : ℝ) := by
    dsimp only [Λ]
    have hinner : ∀ x : ZMod p,
        ∑ d : ZMod p, g x * g (x + d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) * g (x + 5 * d) = g x := by
      intro x
      rw [Finset.sum_eq_single (0 : ZMod p)]
      · simp only [add_zero, mul_zero, g]; split_ifs <;> norm_num
      · intro d _ hd0
        by_contra hne
        have h0 : x ∈ E := by by_contra hm; simp [g, hm] at hne
        have h1 : x + d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h2 : x + 2 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h3 : x + 3 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h4 : x + 4 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        have h5 : x + 5 * d ∈ E := by by_contra hm; simp [g, hm] at hne
        refine hfree ⟨x, d, hd0, fun i hi => ?_⟩
        interval_cases i <;> simp [*]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    simp_rw [hinner, g]; simp
  have hΛα : Λ cα cα cα cα cα cα = (p : ℝ) ^ 2 * α ^ 6 := by
    dsimp only [Λ, cα]; simp [ZMod.card]; ring
  have htel : Λ g g g g g g - Λ cα cα cα cα cα cα =
      Λ f g g g g g + Λ cα f g g g g + Λ cα cα f g g g +
      Λ cα cα cα f g g + Λ cα cα cα cα f g + Λ cα cα cα cα cα f := by
    dsimp only [Λ]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => ?_
    have hf_eq : ∀ z, f z = g z - cα z := fun _ => rfl
    simp only [hf_eq]; ring
  have hg1_eq : ∀ h₁, g1 h₁ = Δ f h₁ := fun _ => rfl
  have hg2_eq : ∀ h₁ h₂, g2 h₁ h₂ = Δ (Δ f h₁) h₂ := fun h₁ h₂ =>
    funext fun x => by change g1 h₁ x * g1 h₁ (x + h₂) = _; rw [hg1_eq]; rfl
  have hg3_eq : ∀ h₁ h₂ h₃, g3 h₁ h₂ h₃ = Δ (Δ (Δ f h₁) h₂) h₃ := fun h₁ h₂ h₃ =>
    funext fun x => by change g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃) = _; rw [hg2_eq]; rfl
  have hg4_eq : ∀ h₁ h₂ h₃ h₄, g4 h₁ h₂ h₃ h₄ = Δ (Δ (Δ (Δ f h₁) h₂) h₃) h₄ := fun h₁ h₂ h₃ h₄ =>
    funext fun x => by change g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄) = _; rw [hg3_eq]; rfl
  have hRHS_eq :
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)) = u5Sum f := by
    unfold u5Sum
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ =>
      Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
      Finset.sum_congr rfl fun h₅ _ => Finset.sum_congr rfl fun x _ => by
        rw [hg4_eq]; rfl
  rw [hRHS_eq]
  set U5 : ℝ := u5Sum f
  have hB0 : (Λ f g g g g g) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    simpa only [Λ, one_mul, U5] using gvn5 f g g g g g hg_bd hg_bd hg_bd hg_bd hg_bd 1 2 3 4 5 hc1 hc2 hc3 hc4 hc5
  have hB1 : (Λ cα f g g g g) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have heq : Λ cα f g g g g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) := by
      dsimp only [Λ]; rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * f (x + d) * g (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) * g (x + 5 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) * g (y + 2 * d) * g (y + 3 * d) * g (y + 4 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum d]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e0 : y - d = y + (-1 : ZMod p) * d := by ring
        have e1 : y - d + d = y := by ring
        have e2 : y - d + 2 * d = y + 1 * d := by ring
        have e3 : y - d + 3 * d = y + 2 * d := by ring
        have e4 : y - d + 4 * d = y + 3 * d := by ring
        have e5 : y - d + 5 * d = y + 4 * d := by ring
        rw [e1, e2, e3, e4, e5, e0]; ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn5 f cα g g g g hcα_bd hg_bd hg_bd hg_bd hg_bd (-1) 1 2 3 4 (neg_ne_zero.mpr hc1) hc1 hc2 hc3 hc4
  have hB2 : (Λ cα cα f g g g) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have heq : Λ cα cα f g g g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) *
          g (x + 1 * d) * g (x + 2 * d) * g (x + 3 * d) := by
      dsimp only [Λ]; rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * f (x + 2 * d) * g (x + 3 * d) * g (x + 4 * d) * g (x + 5 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) *
              g (y + 1 * d) * g (y + 2 * d) * g (y + 3 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (2 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e0 : y - 2 * d = y + (-2 : ZMod p) * d := by ring
        have e1 : y - 2 * d + d = y + (-1 : ZMod p) * d := by ring
        have e2 : y - 2 * d + 2 * d = y := by ring
        have e3 : y - 2 * d + 3 * d = y + 1 * d := by ring
        have e4 : y - 2 * d + 4 * d = y + 2 * d := by ring
        have e5 : y - 2 * d + 5 * d = y + 3 * d := by ring
        rw [e1, e2, e3, e4, e5, e0]; ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn5 f cα cα g g g hcα_bd hcα_bd hg_bd hg_bd hg_bd (-2) (-1) 1 2 3
      (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1) hc1 hc2 hc3
  have hB3 : (Λ cα cα cα f g g) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have heq : Λ cα cα cα f g g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-3 : ZMod p) * d) * cα (x + (-2 : ZMod p) * d) *
          cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) * g (x + 2 * d) := by
      dsimp only [Λ]; rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * cα (x + 2 * d) * f (x + 3 * d) * g (x + 4 * d) * g (x + 5 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-3 : ZMod p) * d) * cα (y + (-2 : ZMod p) * d) *
              cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) * g (y + 2 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (3 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e0 : y - 3 * d = y + (-3 : ZMod p) * d := by ring
        have e1 : y - 3 * d + d = y + (-2 : ZMod p) * d := by ring
        have e2 : y - 3 * d + 2 * d = y + (-1 : ZMod p) * d := by ring
        have e3 : y - 3 * d + 3 * d = y := by ring
        have e4 : y - 3 * d + 4 * d = y + 1 * d := by ring
        have e5 : y - 3 * d + 5 * d = y + 2 * d := by ring
        rw [e1, e2, e3, e4, e5, e0]; ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn5 f cα cα cα g g hcα_bd hcα_bd hcα_bd hg_bd hg_bd (-3) (-2) (-1) 1 2
      (neg_ne_zero.mpr hc3) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1) hc1 hc2
  have hB4 : (Λ cα cα cα cα f g) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have heq : Λ cα cα cα cα f g = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-4 : ZMod p) * d) * cα (x + (-3 : ZMod p) * d) *
          cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) * g (x + 1 * d) := by
      dsimp only [Λ]; rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * cα (x + 2 * d) * cα (x + 3 * d) * f (x + 4 * d) * g (x + 5 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-4 : ZMod p) * d) * cα (y + (-3 : ZMod p) * d) *
              cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) * g (y + 1 * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (4 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e0 : y - 4 * d = y + (-4 : ZMod p) * d := by ring
        have e1 : y - 4 * d + d = y + (-3 : ZMod p) * d := by ring
        have e2 : y - 4 * d + 2 * d = y + (-2 : ZMod p) * d := by ring
        have e3 : y - 4 * d + 3 * d = y + (-1 : ZMod p) * d := by ring
        have e4 : y - 4 * d + 4 * d = y := by ring
        have e5 : y - 4 * d + 5 * d = y + 1 * d := by ring
        rw [e1, e2, e3, e4, e5, e0]; ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn5 f cα cα cα cα g hcα_bd hcα_bd hcα_bd hcα_bd hg_bd (-4) (-3) (-2) (-1) 1
      (neg_ne_zero.mpr hc4) (neg_ne_zero.mpr hc3) (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1) hc1
  have hB5 : (Λ cα cα cα cα cα f) ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have heq : Λ cα cα cα cα cα f = ∑ x : ZMod p, ∑ d : ZMod p,
        f x * cα (x + (-5 : ZMod p) * d) * cα (x + (-4 : ZMod p) * d) *
          cα (x + (-3 : ZMod p) * d) * cα (x + (-2 : ZMod p) * d) * cα (x + (-1 : ZMod p) * d) := by
      dsimp only [Λ]; rw [Finset.sum_comm]
      have hre : ∑ d : ZMod p, ∑ x : ZMod p,
            cα x * cα (x + d) * cα (x + 2 * d) * cα (x + 3 * d) * cα (x + 4 * d) * f (x + 5 * d) =
          ∑ d : ZMod p, ∑ y : ZMod p,
            f y * cα (y + (-5 : ZMod p) * d) * cα (y + (-4 : ZMod p) * d) *
              cα (y + (-3 : ZMod p) * d) * cα (y + (-2 : ZMod p) * d) * cα (y + (-1 : ZMod p) * d) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← shift_sub_sum (5 * d)]
        refine Finset.sum_congr rfl fun y _ => ?_
        have e0 : y - 5 * d = y + (-5 : ZMod p) * d := by ring
        have e1 : y - 5 * d + d = y + (-4 : ZMod p) * d := by ring
        have e2 : y - 5 * d + 2 * d = y + (-3 : ZMod p) * d := by ring
        have e3 : y - 5 * d + 3 * d = y + (-2 : ZMod p) * d := by ring
        have e4 : y - 5 * d + 4 * d = y + (-1 : ZMod p) * d := by ring
        have e5 : y - 5 * d + 5 * d = y := by ring
        rw [e1, e2, e3, e4, e5, e0]; ring
      rw [hre, Finset.sum_comm]
    rw [heq]
    exact gvn5 f cα cα cα cα cα hcα_bd hcα_bd hcα_bd hcα_bd hcα_bd (-5) (-4) (-3) (-2) (-1)
      (neg_ne_zero.mpr hc5) (neg_ne_zero.mpr hc4) (neg_ne_zero.mpr hc3)
      (neg_ne_zero.mpr hc2) (neg_ne_zero.mpr hc1)
  have hdiff_ge : (p : ℝ) ^ 2 * (α ^ 6 / 2) ≤ Λ cα cα cα cα cα cα - Λ g g g g g g := by
    rw [hΛα, hΛg]
    have hE_eq : (E.card : ℝ) = α * (p : ℝ) := by
      dsimp only [α]; exact (div_mul_cancel₀ _ hp_pos.ne').symm
    rw [hE_eq]
    have hαp : 2 * (α * (p : ℝ)) ≤ (p : ℝ) ^ 2 * α ^ 6 := by
      have h1 := mul_le_mul_of_nonneg_right hdense (mul_nonneg hα_nn hp_pos.le)
      linarith
    linarith
  let M1 := max (max |Λ f g g g g g| |Λ cα f g g g g|) |Λ cα cα f g g g|
  let M2 := max (max |Λ cα cα cα f g g| |Λ cα cα cα cα f g|) |Λ cα cα cα cα cα f|
  let M : ℝ := max M1 M2
  have hM_ge : (p : ℝ) ^ 2 * (α ^ 6 / 12) ≤ M := by
    have htri : |Λ g g g g g g - Λ cα cα cα cα cα cα| ≤ 6 * M := by
      rw [htel]
      have a := abs_add_le (Λ f g g g g g + Λ cα f g g g g + Λ cα cα f g g g + Λ cα cα cα f g g + Λ cα cα cα cα f g) (Λ cα cα cα cα cα f)
      have b := abs_add_le (Λ f g g g g g + Λ cα f g g g g + Λ cα cα f g g g + Λ cα cα cα f g g) (Λ cα cα cα cα f g)
      have c := abs_add_le (Λ f g g g g g + Λ cα f g g g g + Λ cα cα f g g g) (Λ cα cα cα f g g)
      have d := abs_add_le (Λ f g g g g g + Λ cα f g g g g) (Λ cα cα f g g g)
      have e := abs_add_le (Λ f g g g g g) (Λ cα f g g g g)
      have hm0 : |Λ f g g g g g| ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      have hm1 : |Λ cα f g g g g| ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
      have hm2 : |Λ cα cα f g g g| ≤ M := (le_max_right _ _).trans (le_max_left _ _)
      have hm3 : |Λ cα cα cα f g g| ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hm4 : |Λ cα cα cα cα f g| ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      have hm5 : |Λ cα cα cα cα cα f| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    have habs : Λ cα cα cα cα cα cα - Λ g g g g g g ≤ |Λ g g g g g g - Λ cα cα cα cα cα cα| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hM32 : M ^ 32 ≤ (p : ℝ) ^ 58 * U5 := by
    have hpe : ∀ x : ℝ, |x| ^ 32 = x ^ 32 := fun x => by
      have : (32 : ℕ) = 2 * 16 := rfl
      rw [this, pow_mul, sq_abs, ← pow_mul]
    rcases max_choice M1 M2 with hTop | hTop
    · dsimp only [M]; rw [hTop]
      rcases max_choice (max |Λ f g g g g g| |Λ cα f g g g g|) |Λ cα cα f g g g| with hA | hA
      · dsimp only [M1]; rw [hA]
        rcases max_choice |Λ f g g g g g| |Λ cα f g g g g| with hB | hB <;> rw [hB, hpe] <;> assumption
      · dsimp only [M1]; rw [hA, hpe]; exact hB2
    · dsimp only [M]; rw [hTop]
      rcases max_choice (max |Λ cα cα cα f g g| |Λ cα cα cα cα f g|) |Λ cα cα cα cα cα f| with hA | hA
      · dsimp only [M2]; rw [hA]
        rcases max_choice |Λ cα cα cα f g g| |Λ cα cα cα cα f g| with hB | hB <;> rw [hB, hpe] <;> assumption
      · dsimp only [M2]; rw [hA, hpe]; exact hB5
  have hlhs_nn : 0 ≤ (p : ℝ) ^ 2 * (α ^ 6 / 12) :=
    mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hα_nn 6) (by norm_num))
  have hpow : ((p : ℝ) ^ 2 * (α ^ 6 / 12)) ^ 32 ≤ (p : ℝ) ^ 58 * U5 :=
    (pow_le_pow_left₀ hlhs_nn hM_ge 32).trans hM32
  have hmul : (p : ℝ) ^ 58 * ((p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32) ≤ (p : ℝ) ^ 58 * U5 := by
    calc (p : ℝ) ^ 58 * ((p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32)
        = ((p : ℝ) ^ 2 * (α ^ 6 / 12)) ^ 32 := by ring
      _ ≤ (p : ℝ) ^ 58 * U5 := hpow
  exact le_of_mul_le_mul_left hmul (pow_pos hp_pos 58)

end Erdos142ProofU5H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H2_R2_H2_R2.H1 := Erdos142ProofU5H1.u5_nonuniformity
