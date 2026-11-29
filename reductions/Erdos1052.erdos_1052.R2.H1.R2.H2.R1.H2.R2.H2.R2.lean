import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2
import Mathlib

/-!
# Exact 2-Adic Valuation Lock for Prime-Power Depth Bound (`R2`)

Whenever a nonzero natural number `d` divides `2 * r` without dividing `r`, its 2-adic valuation
is locked to `2 ∣ d ∧ padicValNat 2 d = padicValNat 2 r + 1`. Applying this to
`d = orderOf (q : ZMod (p ^ (D + 1)))` equips `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H2`
with the exact 2-adic order lock.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R2

/-- Exact 2-adic valuation jump for divisors of `2 * r` not dividing `r`. -/
def H1 : Prop :=
  ∀ d r : ℕ, d ≠ 0 → d ∣ 2 * r → ¬ d ∣ r →
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 r + 1

/-- Uniform prime-power depth bound equipped with the exact 2-adic order lock. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, q ≠ p →
      ¬ (orderOf (q : ZMod (p ^ (D + 1))) ≠ 0 ∧
         orderOf (q : ZMod (p ^ (D + 1))) ∣ 2 * (n.factorization q % Nat.totient (p ^ (D + 1))) ∧
         ¬ orderOf (q : ZMod (p ^ (D + 1))) ∣ (n.factorization q % Nat.totient (p ^ (D + 1))) ∧
         2 ∣ orderOf (q : ZMod (p ^ (D + 1))) ∧
         padicValNat 2 (orderOf (q : ZMod (p ^ (D + 1)))) =
           padicValNat 2 (n.factorization q % Nat.totient (p ^ (D + 1))) + 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2.H2 := by
  intro hlock hcore
  obtain ⟨D, hD⟩ := hcore
  refine ⟨D, fun n hn hcard p hp hodd q hq hqp => ?_⟩
  rintro ⟨ho0, ho2, hon⟩
  obtain ⟨h2d, hv2⟩ := hlock (orderOf (q : ZMod (p ^ (D + 1))))
    (n.factorization q % Nat.totient (p ^ (D + 1))) ho0 ho2 hon
  exact hD n hn hcard p hp hodd q hq hqp ⟨ho0, ho2, hon, h2d, hv2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R2
