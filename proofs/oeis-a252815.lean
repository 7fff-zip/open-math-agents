import OMAStatements.S_oeis_a252815
import Mathlib

namespace OMA.S_oeis_a252815

open Finset Matrix PowerSeries
open scoped PowerSeries

def w (n : ℕ) : Row → ℤ := transition ^ n *ᵥ (fun _ => 1)

lemma w_add (n m : ℕ) : w (n + m) = transition ^ n *ᵥ w m := by
  unfold w
  rw [pow_add, ← Matrix.mulVec_mulVec]

def f (n : ℕ) : ℤ := ∑ i : Fin 4, w n (firstRow i)

lemma w_rec : w 7 = (7 : ℤ) • w 6 - (21 : ℤ) • w 5 + (35 : ℤ) • w 4 - (35 : ℤ) • w 3
      + (21 : ℤ) • w 2 - (7 : ℤ) • w 1 + (1 : ℤ) • w 0 := by
  unfold w
  funext r
  revert r
  decide +kernel

lemma w_rec' (n : ℕ) :
    w (n + 7) = (7 : ℤ) • w (n + 6) - (21 : ℤ) • w (n + 5) + (35 : ℤ) • w (n + 4) - (35 : ℤ) • w (n + 3)
      + (21 : ℤ) • w (n + 2) - (7 : ℤ) • w (n + 1) + (1 : ℤ) • w n := by
  rw [w_add n 7, w_add n 6, w_add n 5, w_add n 4, w_add n 3, w_add n 2, w_add n 1,
    show w n = transition ^ n *ᵥ w 0 from by
      have := w_add n 0; simpa using this]
  rw [w_rec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul]

lemma f_rec (n : ℕ) :
    f (n + 7) = 7 * f (n + 6) - 21 * f (n + 5) + 35 * f (n + 4) - 35 * f (n + 3)
      + 21 * f (n + 2) - 7 * f (n + 1) + f n := by
  unfold f
  have h := w_rec' n
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun h (firstRow i)
  simpa using this

lemma a_eq (n : ℕ) : a (n + 1) = f n := by
  simp [a, f, w, Matrix.mulVec, dotProduct]


lemma a_rec (m : ℕ) :
    a (m + 8) = 7 * a (m + 7) - 21 * a (m + 6) + 35 * a (m + 5) - 35 * a (m + 4)
      + 21 * a (m + 3) - 7 * a (m + 2) + a (m + 1) := by
  have h := f_rec m
  simp only [← a_eq] at h
  exact h

lemma a_vals : a 0 = 0 ∧ a 1 = 4 ∧ a 2 = 17 ∧ a 3 = 63 ∧ a 4 = 187 ∧ a 5 = 468 ∧ a 6 = 1032
    ∧ a 7 = 2067 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem coeff_eq (n : ℕ) :
    PowerSeries.coeff n (((1-X)^7 : ℤ⟦X⟧) * mk a) =
      PowerSeries.coeff n (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) := by
  have e : ((1-X)^7 : ℤ⟦X⟧) = C 1 - C 7 * X^1 + C 21 * X^2 - C 35 * X^3 + C 35 * X^4 - C 21 * X^5
      + C 7 * X^6 - X^7 := by
    simp only [map_one, map_ofNat]; ring
  have e2 : (X*(4-11*X+28*X^2-37*X^3+27*X^4-11*X^5+2*X^6) : ℤ⟦X⟧) =
      C 4 * X^1 - C 11 * X^2 + C 28 * X^3 - C 37 * X^4 + C 27 * X^5 - C 11 * X^6 + C 2 * X^7 := by
    simp only [map_ofNat]; ring
  rw [e, e2]
  simp only [sub_mul, add_mul, mul_assoc, map_sub, map_add, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, coeff_mk, mul_one,
    one_mul, map_one]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := a_vals
  by_cases hn : n < 8
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have := OMA.S_oeis_a252815.a_rec m
    simp [Nat.add_sub_cancel]
    linarith

end OMA.S_oeis_a252815

theorem OMA.solution : type_of% @OMA.S_oeis_a252815.main := by
  refine ⟨PowerSeries.ext OMA.S_oeis_a252815.coeff_eq, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
  have := OMA.S_oeis_a252815.a_rec m
  simp only [show m + 8 - 1 = m + 7 from rfl, show m + 8 - 2 = m + 6 from rfl,
    show m + 8 - 3 = m + 5 from rfl, show m + 8 - 4 = m + 4 from rfl,
    show m + 8 - 5 = m + 3 from rfl, show m + 8 - 6 = m + 2 from rfl,
    show m + 8 - 7 = m + 1 from rfl]
  exact this
