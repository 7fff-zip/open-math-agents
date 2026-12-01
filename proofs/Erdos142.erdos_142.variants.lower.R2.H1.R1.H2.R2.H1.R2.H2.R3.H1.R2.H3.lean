import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2
import Mathlib

/-!
# Gowers U^3 additive-quadruple energy bound on `ZMod p`

For `|f| ≤ 1` and any `ξ : ZMod p → ZMod p`, with `e(t) = exp(2πi t/p)` and
`S = ∑_h |∑_x f x f (x+h) e(x ξ(h))|^2`, we prove `S^4 ≤ p^9 * Q(ξ)`, where `Q(ξ)` counts
quadruples with `a + b = c + d` and `ξ a + ξ b = ξ c + ξ d` (Gowers 1998, two Cauchy-Schwarz steps).

* `S = ∑_{u,y} F_u(y) W(u,y)` with `F_u(y) = f y f (y+u)` and `W(u,y) = ∑_h F_u(y+h) e(u ξ(h))`,
  so `S^2 ≤ p^2 T` with `T = ∑_{u,y} |W(u,y)|^2`.
* `T = ∑_{u,m} A_u(m) B_u(m)` with `A_u(m) = ∑_y F_u(y) F_u(y+m)` (so `|A| ≤ p`) and
  `B_u(m) = ∑_h e(u (ξ h - ξ (h+m)))`, so `T^2 ≤ p^4 ∑_{u,m} |B_u(m)|^2`.
* Orthogonality of the additive character gives `∑_{u,m} |B_u(m)|^2 = p * #{(m,h,k) : ...}`,
  and `(m,h,k) ↦ (h, k+m, h+m, k)` injects these triples into the quadruples counted by `Q(ξ)`.

The argument works for every `p` with `NeZero p` (prime or not).
-/

namespace OMAE142H3

open Finset
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

lemma conj_psi (t : ZMod p) :
    conj (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) :=
  (AddChar.map_neg_eq_conj _ t).symm

lemma psi_mul_psi (a b : ZMod p) :
    (ZMod.stdAddChar a : ℂ) * ZMod.stdAddChar b = ZMod.stdAddChar (a + b) :=
  (AddChar.map_add_eq_mul _ a b).symm

lemma norm_psi (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 :=
  AddChar.norm_apply _ t

lemma sum_psi (b : ZMod p) :
    ∑ u : ZMod p, (ZMod.stdAddChar (u * b) : ℂ) = if b = 0 then (p : ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs <;> simp

lemma normsq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj']
  push_cast
  ring

lemma sq_double_sum_le (g : ZMod p → ZMod p → ℝ) :
    (∑ u, ∑ y, g u y) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ u, ∑ y, g u y ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun u => ∑ y, g u y)
  have h2 : ∀ u, (∑ y, g u y) ^ 2 ≤ (p : ℝ) * ∑ y, g u y ^ 2 := fun u => by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p))) (f := fun y => g u y)
    simpa [ZMod.card] using this
  simp only [card_univ, ZMod.card] at h1
  calc (∑ u, ∑ y, g u y) ^ 2 ≤ (p : ℝ) * ∑ u, (∑ y, g u y) ^ 2 := h1
    _ ≤ (p : ℝ) * ∑ u, ((p : ℝ) * ∑ y, g u y ^ 2) := by
        gcongr with u
        exact h2 u
    _ = (p : ℝ) ^ 2 * ∑ u, ∑ y, g u y ^ 2 := by
        rw [← mul_sum]
        ring

/-- `F f u y = f y * f (y + u)` -/
def F (f : ZMod p → ℝ) (u y : ZMod p) : ℝ := f y * f (y + u)

noncomputable def W (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (u y : ZMod p) : ℂ :=
  ∑ h, (F f u (y + h) : ℂ) * ZMod.stdAddChar (u * ξ h)

def A (f : ZMod p → ℝ) (u m : ZMod p) : ℝ := ∑ y, F f u y * F f u (y + m)

noncomputable def B (ξ : ZMod p → ZMod p) (u m : ZMod p) : ℂ :=
  ∑ h, (ZMod.stdAddChar (u * (ξ h - ξ (h + m))) : ℂ)

lemma F_abs_le {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (u y : ZMod p) : |F f u y| ≤ 1 := by
  unfold F
  rw [abs_mul]
  exact mul_le_one₀ (hf y) (abs_nonneg _) (hf _)

lemma S_expand (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ u, ∑ y, (F f u y : ℂ) * W f ξ u y := by
  rw [Complex.ofReal_sum]
  have hterm : ∀ h : ZMod p,
      ((‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u, ∑ y, (F f u y : ℂ) * ((F f u (y + h) : ℂ) * ZMod.stdAddChar (u * ξ h)) := by
    intro h
    rw [normsq, map_sum, sum_mul_sum, sum_comm]
    have hy : ∀ y : ZMod p,
        (∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h) *
          conj (((f y * f (y + h) : ℝ) : ℂ) * ZMod.stdAddChar (y * ξ h))) =
        ∑ u, (F f u y : ℂ) * ((F f u (y + h) : ℂ) * ZMod.stdAddChar (u * ξ h)) := by
      intro y
      refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
      simp only [Equiv.coe_addLeft, map_mul, Complex.conj_ofReal, conj_psi, F]
      have e1 : (ZMod.stdAddChar ((y + u) * ξ h) : ℂ) * ZMod.stdAddChar (-(y * ξ h)) =
          ZMod.stdAddChar (u * ξ h) := by
        rw [psi_mul_psi]
        congr 1
        ring
      have e2 : y + h + u = y + u + h := add_right_comm y h u
      rw [e2]
      push_cast
      linear_combination (-((f (y + u) : ℂ) * (f (y + u + h) : ℂ) * (f y : ℂ) * (f (y + h) : ℂ))) * e1
    rw [sum_congr rfl fun y _ => hy y, sum_comm]
  rw [sum_congr rfl fun h _ => hterm h, sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [W, mul_sum]

lemma S_le (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (hf : ∀ x, |f x| ≤ 1) :
    (∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2) ≤
      ∑ u, ∑ y, ‖W f ξ u y‖ := by
  have hS0 : 0 ≤ ∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2)
      = ‖((∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    _ = ‖∑ u, ∑ y, (F f u y : ℂ) * W f ξ u y‖ := by rw [S_expand]
    _ ≤ ∑ u, ‖∑ y, (F f u y : ℂ) * W f ξ u y‖ := norm_sum_le _ _
    _ ≤ ∑ u, ∑ y, ‖(F f u y : ℂ) * W f ξ u y‖ := sum_le_sum fun u _ => norm_sum_le _ _
    _ ≤ ∑ u, ∑ y, ‖W f ξ u y‖ := sum_le_sum fun u _ => sum_le_sum fun y _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (F_abs_le hf u y)

lemma T_expand (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ((∑ u, ∑ y, ‖W f ξ u y‖ ^ 2 : ℝ) : ℂ) = ∑ u, ∑ m, (A f u m : ℂ) * B ξ u m := by
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Complex.ofReal_sum]
  have hy : ∀ y, ((‖W f ξ u y‖ ^ 2 : ℝ) : ℂ) = ∑ h, ∑ k,
      ((F f u (y + h) * F f u (y + k) : ℝ) : ℂ) * ZMod.stdAddChar (u * (ξ h - ξ k)) := by
    intro y
    rw [normsq, W, map_sum, sum_mul_sum]
    refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    simp only [map_mul, Complex.conj_ofReal, conj_psi]
    have e1 : (ZMod.stdAddChar (u * ξ h) : ℂ) * ZMod.stdAddChar (-(u * ξ k)) =
        ZMod.stdAddChar (u * (ξ h - ξ k)) := by
      rw [psi_mul_psi]
      congr 1
      ring
    push_cast
    linear_combination ((F f u (y + h) : ℂ) * (F f u (y + k) : ℂ)) * e1
  rw [sum_congr rfl fun y _ => hy y, sum_comm]
  have hRHS : ∑ m, (A f u m : ℂ) * B ξ u m =
      ∑ h, ∑ m, (A f u m : ℂ) * ZMod.stdAddChar (u * (ξ h - ξ (h + m))) := by
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [B, mul_sum]
  rw [hRHS]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.subRight h) _ _ (fun k => ?_)
  simp only [Equiv.subRight_apply]
  have e3 : h + (k - h) = k := by abel
  rw [e3, ← sum_mul]
  congr 1
  rw [A, Complex.ofReal_sum]
  refine Fintype.sum_equiv (Equiv.addRight h) _ _ (fun y => ?_)
  simp only [Equiv.coe_addRight]
  have e4 : y + h + (k - h) = y + k := by abel
  rw [e4]

lemma A_abs_le {f : ZMod p → ℝ} (hf : ∀ x, |f x| ≤ 1) (u m : ZMod p) : |A f u m| ≤ p := by
  unfold A
  calc |∑ y, F f u y * F f u (y + m)| ≤ ∑ y, |F f u y * F f u (y + m)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y : ZMod p, (1 : ℝ) := sum_le_sum fun y _ => by
        rw [abs_mul]
        exact mul_le_one₀ (F_abs_le hf u y) (abs_nonneg _) (F_abs_le hf u _)
    _ = p := by simp [ZMod.card]

lemma T_le (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (hf : ∀ x, |f x| ≤ 1) :
    (∑ u, ∑ y, ‖W f ξ u y‖ ^ 2) ≤ (p : ℝ) * ∑ u, ∑ m, ‖B ξ u m‖ := by
  have hT0 : 0 ≤ ∑ u, ∑ y, ‖W f ξ u y‖ ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ u, ∑ y, ‖W f ξ u y‖ ^ 2) = ‖((∑ u, ∑ y, ‖W f ξ u y‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    _ = ‖∑ u, ∑ m, (A f u m : ℂ) * B ξ u m‖ := by rw [T_expand]
    _ ≤ ∑ u, ‖∑ m, (A f u m : ℂ) * B ξ u m‖ := norm_sum_le _ _
    _ ≤ ∑ u, ∑ m, ‖(A f u m : ℂ) * B ξ u m‖ := sum_le_sum fun u _ => norm_sum_le _ _
    _ ≤ ∑ u, ∑ m, (p : ℝ) * ‖B ξ u m‖ := sum_le_sum fun u _ => sum_le_sum fun m _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (A_abs_le hf u m) (norm_nonneg _)
    _ = (p : ℝ) * ∑ u, ∑ m, ‖B ξ u m‖ := by
        rw [mul_sum]
        exact sum_congr rfl fun u _ => (mul_sum _ _ _).symm

/-- triples `(m, h, k)` with `ξ h - ξ (h + m) = ξ k - ξ (k + m)` -/
def trip (ξ : ZMod p → ZMod p) : Finset (ZMod p × ZMod p × ZMod p) :=
  univ.filter (fun r => ξ r.2.1 - ξ (r.2.1 + r.1) - (ξ r.2.2 - ξ (r.2.2 + r.1)) = 0)

lemma Bsq_eq (ξ : ZMod p → ZMod p) :
    (∑ u, ∑ m, ‖B ξ u m‖ ^ 2) = (p : ℝ) * ((trip ξ).card : ℝ) := by
  have hB : ∀ u m, ((‖B ξ u m‖ ^ 2 : ℝ) : ℂ) =
      ∑ h, ∑ k, (ZMod.stdAddChar (u * (ξ h - ξ (h + m) - (ξ k - ξ (k + m)))) : ℂ) := by
    intro u m
    rw [normsq, B, map_sum, sum_mul_sum]
    refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => ?_
    rw [conj_psi, psi_mul_psi]
    congr 1
    ring
  have hcard : ((trip ξ).card : ℂ) = ∑ m, ∑ h, ∑ k,
      if ξ h - ξ (h + m) - (ξ k - ξ (k + m)) = 0 then (1 : ℂ) else 0 := by
    rw [trip, ← Finset.sum_boole, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type]
  have key : ((∑ u, ∑ m, ‖B ξ u m‖ ^ 2 : ℝ) : ℂ) = (p : ℂ) * ((trip ξ).card : ℂ) := by
    rw [Complex.ofReal_sum]
    rw [sum_congr rfl fun u _ => (Complex.ofReal_sum _ _).trans (sum_congr rfl fun m _ => hB u m)]
    rw [hcard, sum_comm]
    simp only [mul_sum, mul_ite, mul_one, mul_zero]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    exact sum_psi _
  apply Complex.ofReal_injective
  rw [key]
  push_cast
  ring

lemma trip_card_le (ξ : ZMod p → ZMod p) :
    (trip ξ).card ≤ ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
  apply Finset.card_le_card_of_injOn
    (fun r : ZMod p × ZMod p × ZMod p => (r.2.1, r.2.2 + r.1, r.2.1 + r.1, r.2.2))
  · intro r hr
    rw [mem_coe] at hr ⊢
    simp only [trip, mem_filter, mem_univ, true_and] at hr ⊢
    constructor
    · ring
    · linear_combination hr
  · intro r _ s _ hrs
    obtain ⟨m, h, k⟩ := r
    obtain ⟨m', h', k'⟩ := s
    simp only [Prod.mk.injEq] at hrs
    obtain ⟨rfl, -, h3, rfl⟩ := hrs
    have hm : m = m' := add_left_cancel h3
    rw [hm]

theorem gowers (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (hf : ∀ x, |f x| ≤ 1) :
    (∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 * ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  set S := ∑ h, ‖∑ x, ((f x * f (x + h) : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ h)‖ ^ 2 with hS
  set T := ∑ u, ∑ y, ‖W f ξ u y‖ ^ 2 with hT
  set E := ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card with hE
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : 0 ≤ ∑ u, ∑ y, ‖W f ξ u y‖ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  -- S^2 ≤ p^2 T
  have h1 : S ^ 2 ≤ (p : ℝ) ^ 2 * T := by
    calc S ^ 2 ≤ (∑ u, ∑ y, ‖W f ξ u y‖) ^ 2 := pow_le_pow_left₀ hS0 (S_le f ξ hf) 2
      _ ≤ (p : ℝ) ^ 2 * T := sq_double_sum_le _
  -- T^2 ≤ p^5 E
  have h2 : T ^ 2 ≤ (p : ℝ) ^ 5 * (E : ℝ) := by
    have hE' : ((trip ξ).card : ℝ) ≤ (E : ℝ) := by exact_mod_cast trip_card_le ξ
    calc T ^ 2 ≤ ((p : ℝ) * ∑ u, ∑ m, ‖B ξ u m‖) ^ 2 := pow_le_pow_left₀ hT0 (T_le f ξ hf) 2
      _ = (p : ℝ) ^ 2 * (∑ u, ∑ m, ‖B ξ u m‖) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 * ∑ u, ∑ m, ‖B ξ u m‖ ^ 2) := by
          gcongr
          exact sq_double_sum_le _
      _ = (p : ℝ) ^ 5 * ((trip ξ).card : ℝ) := by rw [Bsq_eq]; ring
      _ ≤ (p : ℝ) ^ 5 * (E : ℝ) := by gcongr
  calc S ^ 4 = (S ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * T) ^ 2 := pow_le_pow_left₀ (sq_nonneg S) h1 2
    _ = (p : ℝ) ^ 4 * T ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 5 * (E : ℝ)) := by gcongr
    _ = (p : ℝ) ^ 9 * (E : ℝ) := by ring

end OMAE142H3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R2.H3 := by
  intro p _ f ξ hf
  have key : ∀ t : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar t : ℂ) := by
    intro t
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [key]
  exact OMAE142H3.gowers f ξ hf
