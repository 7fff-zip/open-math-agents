import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
import Mathlib

/-!
# Minus-One Power Equation and 2-Adic Divisibility of `p - 1` (`R3`)

For an odd prime `p`, if `(q : ZMod p)` has nonzero multiplicative order dividing `2 * e`
but not dividing `e`, then `(q : ZMod p) ^ e = -1` (since `ZMod p` is a field, `x ^ 2 = 1`
and `x ≠ 1` force `x = -1`) and `2 ^ (padicValNat 2 e + 1) ∣ p - 1`. Applying this to both
`q` and `r` yields the combined 2-adic constraint
`2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R3

/-- Order-parity condition in the field `ZMod p` implies `(q : ZMod p) ^ e = -1` and
`2 ^ (padicValNat 2 e + 1) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod p) ≠ 0 →
    orderOf (q : ZMod p) ∣ 2 * e →
    ¬ orderOf (q : ZMod p) ∣ e →
    (q : ZMod p) ^ e = -1 ∧ 2 ^ (padicValNat 2 e + 1) ∣ p - 1

/-- Common-divisor odd-prime bound equipped with `(q : ZMod p) ^ e_q = -1`,
`(r : ZMod p) ^ e_r = -1`, and `2 ^ (max (v_2(e_q)) (v_2(e_r)) + 1) ∣ p - 1`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r →
      orderOf (q : ZMod p) ≠ 0 →
      orderOf (q : ZMod p) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod p) ∣ n.factorization q →
      orderOf (r : ZMod p) ≠ 0 →
      orderOf (r : ZMod p) ∣ 2 * n.factorization r →
      ¬ orderOf (r : ZMod p) ∣ n.factorization r →
      (q : ZMod p) ^ n.factorization q = -1 →
      (r : ZMod p) ^ n.factorization r = -1 →
      2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H2 := by
  intro hneg hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn => ?_⟩
  obtain ⟨heq, h2q⟩ := hneg p q (n.factorization q) hp hodd hq0 hq2 hqn
  obtain ⟨her, h2r⟩ := hneg p r (n.factorization r) hp hodd hr0 hr2 hrn
  have hmax : 2 ^ (max (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) + 1) ∣ p - 1 := by
    rcases le_total (padicValNat 2 (n.factorization q)) (padicValNat 2 (n.factorization r)) with hle | hle
    · rw [max_eq_right hle]; exact h2r
    · rw [max_eq_left hle]; exact h2q
  exact hB n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn heq her hmax

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R3
