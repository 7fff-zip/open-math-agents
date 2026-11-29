import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
import Mathlib

/-!
# Fermat Divisibility and Coprimality for Mod-`p` Multiplicative Orders (`R2`)

For an odd prime `p`, if `(q : ZMod p)` has nonzero multiplicative order dividing `2 * e`
but not dividing `e`, then `Nat.Coprime q p` and `orderOf (q : ZMod p) ∣ p - 1` by Fermat's
little theorem. Applying this to both `q` and `r` equips
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H2` with coprimality and Fermat divisibility.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R2

/-- Nonzero order dividing `2 * e` in `ZMod p` forces `Nat.Coprime q p` and
`orderOf (q : ZMod p) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod p) ≠ 0 →
    orderOf (q : ZMod p) ∣ 2 * e →
    ¬ orderOf (q : ZMod p) ∣ e →
    Nat.Coprime q p ∧ orderOf (q : ZMod p) ∣ p - 1

/-- Common-divisor odd-prime bound equipped with coprimality and Fermat divisibility for both
`q` and `r`. -/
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
      Nat.Coprime q p → orderOf (q : ZMod p) ∣ p - 1 →
      Nat.Coprime r p → orderOf (r : ZMod p) ∣ p - 1 →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H2 := by
  intro hfermat hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn => ?_⟩
  obtain ⟨hcq, hfq⟩ := hfermat p q (n.factorization q) hp hodd hq0 hq2 hqn
  obtain ⟨hcr, hfr⟩ := hfermat p r (n.factorization r) hp hodd hr0 hr2 hrn
  exact hB n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn hcq hfq hcr hfr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R2
