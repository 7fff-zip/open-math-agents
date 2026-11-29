import OMAStatements.S_mo_439891
import Mathlib

/-!
Disproof of the statement for MathOverflow 439891, with n = 2.

For n = 2 the equation is 0 = w'' (t^2 - t) + w' (3 t^2 - 2) + w t. The power series
w = sum of a m * t^m with a 0 = 1, a 1 = 0 and
(m + 2) (m + 3) a (m + 2) = (m + 1) m a (m + 1) + (3 m + 1) a m
solves it. All coefficients lie in [0, 1], so the series and its termwise derivatives converge
on (-1, 1); Dk k is the coefficient sequence of the k-th derivative, bounded by (m + k)^k, and
F k is its sum. Termwise differentiation (hasDerivAt_tsum_of_isPreconnected on a ball of radius
r < 1) gives F k' = F (k + 1) on (-1, 1), hence F 0 is C^2 there. The equation is checked by
writing every term as a series in t^(m + 2) plus finitely many initial terms. Finally
F 0 0 = a 0 = 1, so the solution is not zero.
-/

namespace MO439891

open Set Topology

/-- Coefficients of the power series solution for `n = 2`:
`(m + 2) (m + 3) a (m + 2) = (m + 1) m a (m + 1) + (3 m + 1) a m`, `a 0 = 1`, `a 1 = 0`. -/
noncomputable def a : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | (m + 2) => (((m : ℝ) + 1) * (m : ℝ) * a (m + 1) + (3 * (m : ℝ) + 1) * a m) /
      (((m : ℝ) + 2) * ((m : ℝ) + 3))

lemma a_zero : a 0 = 1 := by rw [a]

lemma a_one : a 1 = 0 := by rw [a]

lemma a_succ_succ (m : ℕ) : a (m + 2) =
    (((m : ℝ) + 1) * (m : ℝ) * a (m + 1) + (3 * (m : ℝ) + 1) * a m) /
      (((m : ℝ) + 2) * ((m : ℝ) + 3)) := by rw [a]

lemma a_bd : ∀ m : ℕ, (0 ≤ a m ∧ a m ≤ 1) ∧ (0 ≤ a (m + 1) ∧ a (m + 1) ≤ 1) := by
  intro m
  induction m with
  | zero => rw [a_zero, a_one]; norm_num
  | succ m ih =>
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := ih
    refine ⟨⟨h3, h4⟩, ?_⟩
    rw [a_succ_succ]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) hm) (sub_nonneg.2 h4),
        mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ) + 1) (sub_nonneg.2 h2)]

/-- `Dk k` is the coefficient sequence of the `k`-th derivative of the series with coefficients
`a`. -/
noncomputable def Dk : ℕ → ℕ → ℝ
  | 0, m => a m
  | (k + 1), m => ((m : ℝ) + 1) * Dk k (m + 1)

lemma Dk_zero (m : ℕ) : Dk 0 m = a m := by rw [Dk]

lemma Dk_succ (k m : ℕ) : Dk (k + 1) m = ((m : ℝ) + 1) * Dk k (m + 1) := by rw [Dk]

lemma Dk_bd (k : ℕ) : ∀ m : ℕ, |Dk k m| ≤ ((m : ℝ) + k) ^ k := by
  induction k with
  | zero =>
    intro m
    rw [Dk_zero, pow_zero]
    exact abs_le.2 ⟨by linarith [(a_bd m).1.1], (a_bd m).1.2⟩
  | succ k ih =>
    intro m
    rw [Dk_succ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), pow_succ']
    have h1 := ih (m + 1)
    push_cast at h1 ⊢
    have h2 : ((m : ℝ) + 1 + k) ^ k = ((m : ℝ) + (k + 1)) ^ k := by ring
    rw [h2] at h1
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    calc ((m : ℝ) + 1) * |Dk k (m + 1)| ≤ ((m : ℝ) + 1) * ((m : ℝ) + (k + 1)) ^ k :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ((m : ℝ) + (k + 1)) * ((m : ℝ) + (k + 1)) ^ k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma summ_bound (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + k) ^ k * r ^ m) := by
  have h := (summable_nat_add_iff k).2 (summable_pow_mul_geometric_of_norm_lt_one k (r := r)
    (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1))
  have h2 := h.mul_left ((r⁻¹) ^ k)
  refine h2.congr (fun m => ?_)
  have hr : (r⁻¹) ^ k * r ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0.ne', one_pow]
  push_cast
  rw [pow_add]
  linear_combination (((m : ℝ) + k) ^ k * r ^ m) * hr

lemma summ_abs (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable (fun m : ℕ => |Dk k m| * r ^ m) :=
  Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => mul_le_mul_of_nonneg_right (Dk_bd k m) (by positivity)) (summ_bound k h0 h1)

lemma summ (k : ℕ) {t : ℝ} (ht : |t| < 1) : Summable (fun m : ℕ => Dk k m * t ^ m) := by
  obtain ⟨r, hr1, hr2⟩ := exists_between ht
  have h0 : 0 < r := lt_of_le_of_lt (abs_nonneg t) hr1
  refine Summable.of_norm_bounded (summ_abs k h0 hr2) (fun m => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  gcongr

/-- The sum of the `k`-th derivative series. -/
noncomputable def F (k : ℕ) (t : ℝ) : ℝ := ∑' m : ℕ, Dk k m * t ^ m

lemma hasDerivAt_F (k : ℕ) {t : ℝ} (ht : |t| < 1) : HasDerivAt (F k) (F (k + 1) t) t := by
  obtain ⟨r, hr1, hr2⟩ := exists_between ht
  have h0 : 0 < r := lt_of_le_of_lt (abs_nonneg t) hr1
  have hu : Summable (fun m : ℕ => |Dk k m| * ((m : ℝ) * r ^ (m - 1))) := by
    rw [← summable_nat_add_iff 1]
    refine (summ_abs (k + 1) h0 hr2).congr (fun m => ?_)
    rw [Dk_succ, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      Nat.add_sub_cancel]
    push_cast
    ring
  have hb : ∀ (m : ℕ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) r →
      ‖Dk k m * ((m : ℝ) * y ^ (m - 1))‖ ≤ |Dk k m| * ((m : ℝ) * r ^ (m - 1)) := by
    intro m y hy
    have hy' : |y| ≤ r := by
      have := mem_ball_zero_iff.1 hy
      rw [Real.norm_eq_abs] at this
      exact this.le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    gcongr
  have htb : t ∈ Metric.ball (0 : ℝ) r := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact hr1
  have hs0 : Summable (fun m : ℕ => Dk k m * (0 : ℝ) ^ m) := summ k (by simp)
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun (m : ℕ) (s : ℝ) => Dk k m * s ^ m)
    (g' := fun (m : ℕ) (s : ℝ) => Dk k m * ((m : ℝ) * s ^ (m - 1))) (y₀ := 0) (y := t)
    hu Metric.isOpen_ball (convex_ball (0 : ℝ) r).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (Dk k m)) hb (Metric.mem_ball_self h0) hs0 htb
  have hs : Summable (fun m : ℕ => Dk k m * ((m : ℝ) * t ^ (m - 1))) :=
    Summable.of_norm_bounded hu (fun m => hb m t htb)
  have e : ∑' m : ℕ, Dk k m * ((m : ℝ) * t ^ (m - 1)) = F (k + 1) t := by
    rw [hs.tsum_eq_zero_add, F]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    refine tsum_congr (fun m => ?_)
    rw [Dk_succ]
    push_cast
    ring
  rw [e] at key
  exact key

lemma abs_lt_of_mem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : |t| < 1 := abs_lt.2 ⟨ht.1, ht.2⟩

lemma deriv_F (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : deriv (F k) t = F (k + 1) t :=
  (hasDerivAt_F k (abs_lt_of_mem ht)).deriv

lemma deriv_deriv_F (k : ℕ) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv (F k)) t = F (k + 2) t := by
  have e : deriv (F k) =ᶠ[𝓝 t] F (k + 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact deriv_F k hs
  rw [e.deriv_eq]
  exact deriv_F (k + 1) ht

lemma differentiableOn_F (k : ℕ) : DifferentiableOn ℝ (F k) (Ioo (-1 : ℝ) 1) :=
  fun _ ht => (hasDerivAt_F k (abs_lt_of_mem ht)).differentiableAt.differentiableWithinAt

lemma contDiffOn_F : ContDiffOn ℝ 2 (F 0) (Ioo (-1 : ℝ) 1) := by
  have h0 : ContDiffOn ℝ 0 (F 2) (Ioo (-1 : ℝ) 1) :=
    contDiffOn_zero.2 (differentiableOn_F 2).continuousOn
  have h1 : ContDiffOn ℝ 1 (F 1) (Ioo (-1 : ℝ) 1) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨differentiableOn_F 1, by simp, ?_⟩
    exact h0.congr (fun t ht => deriv_F 1 ht)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨differentiableOn_F 0, by simp, ?_⟩
  exact h1.congr (fun t ht => deriv_F 0 ht)

lemma D1 (m : ℕ) : Dk 1 m = ((m : ℝ) + 1) * a (m + 1) := by rw [Dk_succ, Dk_zero]

lemma D2 (m : ℕ) : Dk 2 m = ((m : ℝ) + 1) * (((m : ℝ) + 2) * a (m + 2)) := by
  rw [Dk_succ, D1]
  push_cast
  ring

lemma rec_zero (m : ℕ) :
    Dk 2 m - Dk 2 (m + 1) + 3 * Dk 1 m - 2 * Dk 1 (m + 2) + Dk 0 (m + 1) = 0 := by
  rw [D2, D2, D1, D1, Dk_zero, a_succ_succ (m + 1)]
  push_cast
  have h2 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 1 + 3 ≠ 0 := by positivity
  field_simp
  ring

lemma a_two : a 2 = 1 / 6 := by
  rw [a_succ_succ 0, a_zero, a_one]
  norm_num

lemma hD20 : Dk 2 0 = 1 / 3 := by
  rw [D2, a_two]
  norm_num

lemma hD10 : Dk 1 0 = 0 := by
  rw [D1, a_one]
  norm_num

lemma hD11 : Dk 1 1 = 1 / 3 := by
  rw [D1, a_two]
  norm_num

lemma hD00 : Dk 0 0 = 1 := by rw [Dk_zero, a_zero]

lemma shift_hasSum (x : ℕ → ℝ) (t S : ℝ) (j : ℕ) (h : HasSum (fun m : ℕ => x m * t ^ m) S) :
    HasSum (fun m : ℕ => x m * t ^ (m + j)) (S * t ^ j) := by
  have h2 := h.mul_right (t ^ j)
  have e : (fun m : ℕ => x m * t ^ (m + j)) = fun m : ℕ => x m * t ^ m * t ^ j := by
    funext m
    ring
  rw [e]
  exact h2

lemma tail1 (y : ℕ → ℝ) (S : ℝ) (h : HasSum y S) : HasSum (fun m : ℕ => y (m + 1)) (S - y 0) := by
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simpa using h2

lemma tail2 (y : ℕ → ℝ) (S : ℝ) (h : HasSum y S) :
    HasSum (fun m : ℕ => y (m + 2)) (S - (y 0 + y 1)) := by
  have h2 := (hasSum_nat_add_iff' 2).2 h
  simpa [Finset.sum_range_succ] using h2

lemma ode {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 = F 2 t * (t ^ 2 - t) + F 1 t * (3 * t ^ 2 - 2) + F 0 t * t := by
  have hlt := abs_lt_of_mem ht
  have hA : HasSum (fun m : ℕ => Dk 0 m * t ^ m) (F 0 t) := (summ 0 hlt).hasSum
  have hB : HasSum (fun m : ℕ => Dk 1 m * t ^ m) (F 1 t) := (summ 1 hlt).hasSum
  have hC : HasSum (fun m : ℕ => Dk 2 m * t ^ m) (F 2 t) := (summ 2 hlt).hasSum
  have T1 : HasSum (fun m : ℕ => Dk 2 m * t ^ (m + 2)) (F 2 t * t ^ 2) :=
    shift_hasSum (Dk 2) t (F 2 t) 2 hC
  have T2 : HasSum (fun m : ℕ => Dk 2 (m + 1) * t ^ (m + 1 + 1))
      (F 2 t * t ^ 1 - Dk 2 0 * t ^ (0 + 1)) :=
    tail1 (fun m : ℕ => Dk 2 m * t ^ (m + 1)) _ (shift_hasSum (Dk 2) t (F 2 t) 1 hC)
  have T3 : HasSum (fun m : ℕ => Dk 1 m * t ^ (m + 2)) (F 1 t * t ^ 2) :=
    shift_hasSum (Dk 1) t (F 1 t) 2 hB
  have T4 : HasSum (fun m : ℕ => Dk 1 (m + 2) * t ^ (m + 2))
      (F 1 t - (Dk 1 0 * t ^ 0 + Dk 1 1 * t ^ 1)) :=
    tail2 (fun m : ℕ => Dk 1 m * t ^ m) _ hB
  have T5 : HasSum (fun m : ℕ => Dk 0 (m + 1) * t ^ (m + 1 + 1))
      (F 0 t * t ^ 1 - Dk 0 0 * t ^ (0 + 1)) :=
    tail1 (fun m : ℕ => Dk 0 m * t ^ (m + 1)) _ (shift_hasSum (Dk 0) t (F 0 t) 1 hA)
  have tot := (((T1.sub T2).add (T3.mul_left 3)).sub (T4.mul_left 2)).add T5
  have hz : ∀ m : ℕ, Dk 2 m * t ^ (m + 2) - Dk 2 (m + 1) * t ^ (m + 1 + 1)
      + 3 * (Dk 1 m * t ^ (m + 2)) - 2 * (Dk 1 (m + 2) * t ^ (m + 2))
      + Dk 0 (m + 1) * t ^ (m + 1 + 1) = 0 := by
    intro m
    linear_combination t ^ (m + 2) * rec_zero m
  simp only [hz] at tot
  have hv := tot.unique hasSum_zero
  rw [hD20, hD10, hD11, hD00] at hv
  linear_combination (-1 : ℝ) * hv

lemma F_zero_zero : F 0 0 = 1 := by
  rw [F, tsum_eq_single 0 (fun m hm => by simp [hm]), hD00]
  norm_num

end MO439891

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439891.main) := by
  intro h
  have h1 := h 2 le_rfl (MO439891.F 0) MO439891.contDiffOn_F (fun t ht => ?_) 0 (by norm_num)
  · rw [MO439891.F_zero_zero] at h1
    norm_num at h1
  · rw [MO439891.deriv_deriv_F 0 ht, MO439891.deriv_F 0 ht]
    have h2 := MO439891.ode ht
    push_cast
    linear_combination h2
