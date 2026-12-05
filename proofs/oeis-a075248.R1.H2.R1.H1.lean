import OMAReductions.R_oeis_a075248_R1_H2_R1
import Mathlib

/-!
Step `H1` of `oeis-a075248.R1.H2.R1`: the divisor criterion. Write `n + d = 5 x`, `n x = u a = v b`
and `u + v = d t`. Then `(x, a t, b t)` works: `1/(a t) + 1/(b t) = (u + v)/(n x t) = d/(n x)`, and
`1/x + d/(n x) = (n + d)/(n x) = 5/n`. In integers, `u v (5 x y z - n (x y + y z + z x))` is an explicit
combination of the four defining equations, and `u v ≠ 0`.
-/

namespace OMA.Proof_oeis_a075248_R1_H2_R1_H1

theorem crit (n d u v : ℕ) (hn : 0 < n) (_hd : 0 < d) (h5 : 5 ∣ n + d)
    (hu : u ∣ n * ((n + d) / 5)) (hv : v ∣ n * ((n + d) / 5)) (huv : d ∣ u + v) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 5 * x * y * z = n * (x * y + y * z + z * x) := by
  obtain ⟨x, hx⟩ := h5
  have hxdiv : (n + d) / 5 = x := by omega
  rw [hxdiv] at hu hv
  have hx0 : 0 < x := by omega
  have hN : 0 < n * x := Nat.mul_pos hn hx0
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  obtain ⟨t, ht⟩ := huv
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
  refine ⟨x, a * t, b * t, hx0, Nat.mul_pos ha0 ht0, Nat.mul_pos hb0 ht0, ?_⟩
  have key : ((u : ℤ) * v) * ((5 * x * (a * t) * (b * t) : ℕ) -
      (n * (x * (a * t) + a * t * (b * t) + b * t * x) : ℕ) : ℤ) = 0 := by
    have e1 : (u : ℤ) * a = n * x := by exact_mod_cast ha.symm
    have e2 : (v : ℤ) * b = n * x := by exact_mod_cast hb.symm
    have e3 : (u : ℤ) + v = d * t := by exact_mod_cast ht
    have e4 : (n : ℤ) + d = 5 * x := by exact_mod_cast hx
    push_cast
    linear_combination (-(t : ℤ) ^ 2 * (u * a) * (v * b)) * e4 +
      ((t : ℤ) ^ 2 * d * (v * b) - n * x * t * v) * e1 +
      ((t : ℤ) ^ 2 * d * (n * x) - n * x * t * u) * e2 - ((n : ℤ) * x) ^ 2 * t * e3
  have huv0 : ((u : ℤ) * v) ≠ 0 := by positivity
  have hz := (mul_eq_zero.mp key).resolve_left huv0
  have h2 : ((5 * x * (a * t) * (b * t) : ℕ) : ℤ) =
      (n * (x * (a * t) + a * t * (b * t) + b * t * x) : ℕ) := by
    linarith
  exact_mod_cast h2

end OMA.Proof_oeis_a075248_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a075248_R1_H2_R1.H1 := by
  intro n d u v hn hd h5 hu hv huv
  exact OMA.Proof_oeis_a075248_R1_H2_R1_H1.crit n d u v hn hd h5 hu hv huv
