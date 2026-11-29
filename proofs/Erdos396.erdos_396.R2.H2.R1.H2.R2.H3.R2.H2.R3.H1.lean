import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3
import Mathlib

/-! Large-prime digit transfer. For a prime `p` with `p ^ 2 ≤ 2 * N` and `N < p ^ 2`, `N` has two
base-`p` digits and one of them is at least `p / 2`, so the digit test holds with `r = 0` or `r = 1`.
When `p ^ 2 ≤ N` the second hypothesis gives it. The counting half holds because every such `A` is a
subset of the filtered set. -/

namespace Digit396

/-- If `p ^ 2 ≤ 2 * N < 2 * p ^ 2`, one of the two base-`p` digits of `N` is at least `p / 2`. -/
theorem digit_of_lt_sq {p N : ℕ} (hp : 2 ≤ p) (h2 : p ^ 2 ≤ 2 * N) (hlt : N < p ^ 2) :
    ∃ r : ℕ, p ≤ 2 * ((N / p ^ r) % p) := by
  by_cases h : p ≤ 2 * (N / p)
  · refine ⟨1, ?_⟩
    have hq : N / p < p := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    rw [pow_one, Nat.mod_eq_of_lt hq]
    exact h
  · refine ⟨0, ?_⟩
    rw [pow_zero, Nat.div_one]
    have hd := Nat.div_add_mod N p
    by_contra hc
    have hc' : 2 * (N % p) < p := Nat.lt_of_not_le hc
    have h1 : 2 * (N / p) + 1 ≤ p := Nat.lt_of_not_le h
    have h3 : p * (2 * (N / p) + 1) ≤ p * p := Nat.mul_le_mul_left p h1
    nlinarith

end Digit396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3.H1 := by
  intro k B M m C _ _ I _ ha hb
  refine ⟨?_, ?_⟩
  · intro t ht p hp hBp hpC i hi hdiv
    by_cases hsq : p ^ 2 ≤ M * (t + 1) - 1
    · exact hb t ht p hp hBp hpC hsq i hi hdiv
    · exact Digit396.digit_of_lt_sq hp.two_le (ha t ht p hp hBp i hi hdiv) (Nat.lt_of_not_le hsq)
  · classical
    intro L hL A hA hAP
    refine le_trans (Finset.card_le_card ?_) hL
    intro t htA
    exact Finset.mem_filter.mpr ⟨hA htA, hAP t htA⟩
