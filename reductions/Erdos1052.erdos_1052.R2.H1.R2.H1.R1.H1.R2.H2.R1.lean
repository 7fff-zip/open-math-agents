import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2
import Mathlib

/-!
# Exact 2-Adic Valuation Lock for Mod-`p ^ 2` Multiplicative Orders (`R1`)

Whenever a nonzero natural number `d` satisfies `d ∣ 2 * e` and `¬ d ∣ e`, its 2-adic valuation
is forced to satisfy `2 ∣ d` and `padicValNat 2 d = padicValNat 2 e + 1` (in particular `e ≠ 0`).
Applying this to `d = orderOf (q : ZMod (p ^ 2))` equips the odd-prime bound in
`OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H2` with the exact 2-adic order lock.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1

/-- Exact 2-adic valuation jump for divisors of `2 * e` not dividing `e`. -/
def H1 : Prop :=
  ∀ d e : ℕ, d ≠ 0 → d ∣ 2 * e → ¬ d ∣ e →
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 e + 1

/-- Odd-prime bound equipped with the exact 2-adic valuation lock on `orderOf (q : ZMod (p ^ 2))`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      2 ∣ orderOf (q : ZMod (p ^ 2)) →
      padicValNat 2 (orderOf (q : ZMod (p ^ 2))) = padicValNat 2 (n.factorization q) + 1 →
      p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H2 := by
  intro hlock hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard p hp hodd q hq hne0 hd2 hnd => ?_⟩
  obtain ⟨h2d, hv2⟩ := hlock (orderOf (q : ZMod (p ^ 2))) (n.factorization q) hne0 hd2 hnd
  exact hA n hn hcard p hp hodd q hq hne0 hd2 hnd h2d hv2

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1
