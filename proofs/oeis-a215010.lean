import OMAStatements.S_oeis_a215010
import Mathlib

/-!
Disproof: a convex equiangular 12-gon whose side lengths are 1, 2, ..., 12.

Counterclockwise, the sides are (1, 2, 11, 12, 3, 4, 7, 8, 5, 6, 9, 10), that is `t = d = 1` and
`m = (0, 1, 10, 11, 2, 3, 6, 7, 4, 5, 8, 9)`: on the even positions the offsets are twice the hexagon
solution (0, 5, 1, 3, 2, 4) of the entry, and on the odd positions they are the same plus one. With
`ζ = exp(2πi/12)` the closing condition is `∑ s_k ζ^k = 0`, and indeed
`∑ s_k x^k = c(x) (1 + x^6) + e(x) (1 + x^4 + x^8)` with `c = 1 + 2x + 5x^2 + 6x^3 + 3x^4 + 4x^5`
and `e = 6x^2 + 6x^3`, while `ζ^6 = -1` and `ζ^8 + ζ^4 + 1 = 0` since `ζ` is a primitive 12th root
of unity. So hexagons are not the only such polygons (the same doubling works for every n = 6j).
-/

namespace OMA.A215010Disproof

open OMA.S_oeis_a215010

/-- The side lengths, as a function on `ℕ`. -/
def sN (k : ℕ) : ℕ := [1, 2, 11, 12, 3, 4, 7, 8, 5, 6, 9, 10].getD k 0

/-- The side lengths of the 12-gon. -/
def s (k : Fin 12) : ℕ := sN k.val

/-- The offsets `m`. -/
def σf : Fin 12 → Fin 12 := ![0, 1, 10, 11, 2, 3, 6, 7, 4, 5, 8, 9]

/-- Their inverse. -/
def σi : Fin 12 → Fin 12 := ![0, 1, 4, 5, 8, 9, 6, 7, 10, 11, 2, 3]

/-- The permutation of offsets. -/
def σ : Equiv.Perm (Fin 12) := ⟨σf, σi, by decide, by decide⟩

theorem hpos : ∀ k, 0 < s k := by decide

theorem hAP : IsArithProgPerm 12 s :=
  ⟨1, 1, by norm_num, by norm_num, σ, by decide⟩

theorem hclose : ClosesEquiangular 12 s := by
  unfold ClosesEquiangular
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 12) with hζ
  have hp : IsPrimitiveRoot ζ 12 := by
    have := Complex.isPrimitiveRoot_exp 12 (by norm_num)
    simpa using this
  have hpow : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / ((12 : ℕ) : ℂ)) = ζ ^ k := by
    intro k
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h12 : ζ ^ 12 = 1 := hp.pow_eq_one
  have h6 : ζ ^ 6 + 1 = 0 := by
    have hne : ζ ^ 6 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hm : (ζ ^ 6 - 1) * (ζ ^ 6 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have h3 : ζ ^ 8 + ζ ^ 4 + 1 = 0 := by
    have hne : ζ ^ 4 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have hm : (ζ ^ 4 - 1) * (ζ ^ 8 + ζ ^ 4 + 1) = 0 := by linear_combination h12
    rcases mul_eq_zero.mp hm with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact h
  have hterm : ∀ k : Fin 12, ((s k : ℕ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / ((12 : ℕ) : ℂ)) =
      (sN (k : ℕ) : ℂ) * ζ ^ (k : ℕ) := fun k => by rw [hpow]; rfl
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => (sN k : ℂ) * ζ ^ k) 12]
  have e0 : sN 0 = 1 := rfl
  have e1 : sN 1 = 2 := rfl
  have e2 : sN 2 = 11 := rfl
  have e3 : sN 3 = 12 := rfl
  have e4 : sN 4 = 3 := rfl
  have e5 : sN 5 = 4 := rfl
  have e6 : sN 6 = 7 := rfl
  have e7 : sN 7 = 8 := rfl
  have e8 : sN 8 = 5 := rfl
  have e9 : sN 9 = 6 := rfl
  have e10 : sN 10 = 9 := rfl
  have e11 : sN 11 = 10 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9,
    e10, e11]
  push_cast
  linear_combination (1 + 2 * ζ + 5 * ζ ^ 2 + 6 * ζ ^ 3 + 3 * ζ ^ 4 + 4 * ζ ^ 5) * h6 +
    (6 * ζ ^ 2 + 6 * ζ ^ 3) * h3

end OMA.A215010Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a215010.main) := by
  intro h
  have := h 12 OMA.A215010Disproof.s (by norm_num) OMA.A215010Disproof.hpos
    OMA.A215010Disproof.hclose OMA.A215010Disproof.hAP
  norm_num at this
