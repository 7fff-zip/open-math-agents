import OMAStatements.S_mo_238320
import Mathlib

namespace OMA.P238320

open Real OMA.S_mo_238320

/-- The test function: `f(1) = 1`, `f(n) = 0` otherwise. -/
def f1 (n : ℕ) : ℂ := if n = 1 then 1 else 0

lemma f1_decay : ExpDecay f1 := by
  refine ⟨Real.exp 1, 1, one_pos, fun n => ?_⟩
  unfold f1
  split_ifs with h
  · subst h
    simp only [Nat.cast_one, mul_one, norm_one, ← Real.exp_add]
    norm_num
  · simp only [norm_zero]
    positivity

lemma F_f1 (x : ℝ) : F f1 x = Complex.exp (2 * π * Complex.I * (x : ℂ)) := by
  unfold F
  rw [tsum_eq_single 0]
  · simp [f1]
  · intro n hn
    simp [f1, hn]

lemma inner_sum (x : ℝ) (q : ℕ) :
    ∑ a ∈ Finset.range (q + 1), F f1 (x + (a : ℝ) / ((q + 1 : ℕ) : ℝ))
      = if q = 0 then Complex.exp (2 * π * Complex.I * (x : ℂ)) else 0 := by
  simp only [F_f1]
  have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have key : ∀ a : ℕ, Complex.exp (2 * π * Complex.I * ((x + (a : ℝ) / ((q + 1 : ℕ) : ℝ) : ℝ) : ℂ))
      = Complex.exp (2 * π * Complex.I * (x : ℂ)) *
        Complex.exp (2 * π * Complex.I / ((q + 1 : ℕ) : ℂ)) ^ a := by
    intro a
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  simp only [key, ← Finset.mul_sum]
  split_ifs with h0
  · subst h0
    simp
  · have hprim := Complex.isPrimitiveRoot_exp (q + 1) (Nat.succ_ne_zero q)
    rw [hprim.geom_sum_eq_zero (by omega), mul_zero]

lemma G_f1 (x : ℝ) : G f1 x = Complex.exp (2 * π * Complex.I * (x : ℂ)) := by
  unfold G
  simp only [inner_sum]
  rw [tsum_eq_single 0]
  · simp
  · intro q hq
    simp [hq]

end OMA.P238320

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238320.main) := by
  intro h
  have e := h OMA.P238320.f1 OMA.P238320.f1_decay (1 / 2) 0
  rw [OMA.P238320.G_f1, OMA.P238320.G_f1] at e
  have e2 : Complex.exp (2 * Real.pi * Complex.I * (((0 : ℝ) + ((1 / 2 : ℚ) : ℝ) : ℝ) : ℂ)) = -1 := by
    rw [← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [e2] at e
  norm_num at e
