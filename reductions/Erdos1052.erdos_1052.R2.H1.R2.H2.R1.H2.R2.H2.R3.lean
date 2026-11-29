import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Euler Totient Divisibility and Coprimality for Prime-Power Depth Bound (`R3`)

For an odd prime `p` and `1 ≤ k`, if `(q : ZMod (p ^ k))` has nonzero multiplicative order
dividing `2 * r` without dividing `r`, then `q` is a unit modulo `p ^ k` (hence `Nat.Coprime q p`)
and by Euler's theorem `orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3

/-- Nonzero order dividing `2 * r` (and not `r`) in `ZMod (p ^ k)` forces `Nat.Coprime q p`
and `orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k)`. -/
def H1 : Prop :=
  ∀ p k q r : ℕ, p.Prime → p ≠ 2 → 1 ≤ k →
    orderOf (q : ZMod (p ^ k)) ≠ 0 →
    orderOf (q : ZMod (p ^ k)) ∣ 2 * r →
    ¬ orderOf (q : ZMod (p ^ k)) ∣ r →
    Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ k)) ∣ Nat.totient (p ^ k)

/-- Uniform prime-power depth bound equipped with coprimality and Euler totient divisibility. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      ¬ (orderOf (q : ZMod (p ^ (D + 1))) ≠ 0 ∧
         orderOf (q : ZMod (p ^ (D + 1))) ∣ 2 * (n.factorization q % Nat.totient (p ^ (D + 1))) ∧
         ¬ orderOf (q : ZMod (p ^ (D + 1))) ∣ (n.factorization q % Nat.totient (p ^ (D + 1))) ∧
         Nat.Coprime q p ∧
         orderOf (q : ZMod (p ^ (D + 1))) ∣ Nat.totient (p ^ (D + 1)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro heuler hcore
  obtain ⟨D, hD⟩ := hcore
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp => ?_⟩
  rintro ⟨ho0, ho2, hon⟩
  obtain ⟨hcop, htot⟩ := heuler p (D + 1) q
    (n.factorization q % Nat.totient (p ^ (D + 1))) hp hodd (Nat.succ_pos D) ho0 ho2 hon
  exact hD n hn hcard p hp hodd q hq hqp ⟨ho0, ho2, hon, hcop, htot⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3
