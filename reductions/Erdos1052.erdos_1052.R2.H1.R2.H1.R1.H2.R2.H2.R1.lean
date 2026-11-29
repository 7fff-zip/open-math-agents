import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2
import Mathlib

/-!
# Exact 2-Adic Valuation Lock for Mod-`p` Multiplicative Orders (`R1`)

Whenever a nonzero natural number `d` satisfies `d ∣ 2 * e` and `¬ d ∣ e`, its 2-adic valuation
satisfies `2 ∣ d` and `padicValNat 2 d = padicValNat 2 e + 1`. Applying this simultaneously to
both prime factors `q` and `r` equips `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H2` with
exact 2-adic order locks for both `orderOf (q : ZMod p)` and `orderOf (r : ZMod p)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1

/-- Exact 2-adic valuation jump for divisors of `2 * e` not dividing `e`. -/
def H1 : Prop :=
  ∀ d e : ℕ, d ≠ 0 → d ∣ 2 * e → ¬ d ∣ e →
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 e + 1

/-- Common-divisor odd-prime bound equipped with exact 2-adic valuation locks on both
`orderOf (q : ZMod p)` and `orderOf (r : ZMod p)`. -/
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
      2 ∣ orderOf (q : ZMod p) →
      padicValNat 2 (orderOf (q : ZMod p)) = padicValNat 2 (n.factorization q) + 1 →
      2 ∣ orderOf (r : ZMod p) →
      padicValNat 2 (orderOf (r : ZMod p)) = padicValNat 2 (n.factorization r) + 1 →
      p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2.H2 := by
  intro hlock hcore
  obtain ⟨B, hB⟩ := hcore
  refine ⟨B, fun n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn => ?_⟩
  obtain ⟨h2q, hvq⟩ := hlock (orderOf (q : ZMod p)) (n.factorization q) hq0 hq2 hqn
  obtain ⟨h2r, hvr⟩ := hlock (orderOf (r : ZMod p)) (n.factorization r) hr0 hr2 hrn
  exact hB n hn hcard p hp hodd q hq r hr hqr hq0 hq2 hqn hr0 hr2 hrn h2q hvq h2r hvr

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R1
