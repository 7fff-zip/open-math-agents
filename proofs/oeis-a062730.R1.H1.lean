import OMAReductions.R_oeis_a062730_R1

/-!
# oeis-a062730.R1.H1: three consecutive binomial coefficients in arithmetic progression

Write `A = C(r, i)`, `B = C(r, i + 1)`, `C = C(r, i + 2)` and `x = r - i`. The ratio identities
`B * (i + 1) = A * x` and `C * (i + 2) = B * (x - 1)` together with `2 B = A + C` give, after
multiplying the progression by `x * (i + 2)` and cancelling `B > 0`,
`(i + 1) (i + 2) + x (x - 1) = 2 x (i + 2)`, which is exactly `r + 2 = (r - 2 i - 2) ^ 2`.
So `r + 2` is the square of `|r - 2 i - 2|`.
-/

namespace OMAProof.A062730H1

lemma key (r i A B C : ℤ) (E1 : B * (i + 1) = A * (r - i)) (E2 : C * (i + 2) = B * (r - i - 1))
    (H : 2 * B = A + C) : B * ((r + 2) - (r - 2 * i - 2) ^ 2) = 0 := by
  linear_combination (-(i + 2)) * E1 + (r - i) * E2 + (r - i) * (i + 2) * H

end OMAProof.A062730H1

theorem OMA.solution : OMA.R_oeis_a062730_R1.H1 := by
  intro r i _ hir hAB _ hap
  have e1 := Nat.choose_succ_right_eq r i
  have e2 := Nat.choose_succ_right_eq r (i + 1)
  have hB : 0 < r.choose (i + 1) := by omega
  have hx : ((r - i : ℕ) : ℤ) = (r : ℤ) - i := by
    rw [Nat.cast_sub (by omega)]
  have hx2 : ((r - (i + 1) : ℕ) : ℤ) = (r : ℤ) - i - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have E1 : (r.choose (i + 1) : ℤ) * (i + 1) = (r.choose i : ℤ) * ((r : ℤ) - i) := by
    rw [← hx]
    exact_mod_cast e1
  have E2 : (r.choose (i + 2) : ℤ) * (i + 2) = (r.choose (i + 1) : ℤ) * ((r : ℤ) - i - 1) := by
    rw [← hx2]
    exact_mod_cast e2
  have H : 2 * (r.choose (i + 1) : ℤ) = r.choose i + r.choose (i + 2) := by
    exact_mod_cast hap
  have hk := OMAProof.A062730H1.key r i _ _ _ E1 E2 H
  have hB' : (r.choose (i + 1) : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
  have hsq : (r : ℤ) + 2 = ((r : ℤ) - 2 * i - 2) ^ 2 := by
    have := (mul_eq_zero.1 hk).resolve_left hB'
    linarith
  refine ⟨((r : ℤ) - 2 * i - 2).natAbs, ?_⟩
  have h4 : ((r + 2 : ℕ) : ℤ) = ((((r : ℤ) - 2 * i - 2).natAbs * ((r : ℤ) - 2 * i - 2).natAbs : ℕ) : ℤ) := by
    push_cast
    rw [abs_mul_abs_self, ← sq]
    exact hsq
  exact_mod_cast h4
