import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Exact 2-Adic Valuation Lock for Mod-`p` Order-Parity Source Count (`R2`)

Whenever a nonzero natural number `d` divides `2 * r` without dividing `r`, its 2-adic valuation
satisfies `2 ∣ d` and `padicValNat 2 d = padicValNat 2 r + 1`. Intersecting the source filter
in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2` with this exact 2-adic lock preserves
the set identically while exposing the 2-adic structure of `orderOf (q : ZMod p)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2

open scoped Classical

/-- Exact 2-adic valuation jump for divisors of `2 * r` not dividing `r`. -/
def H1 : Prop :=
  ∀ d r : ℕ, d ≠ 0 → d ∣ 2 * r → ¬ d ∣ r →
    2 ∣ d ∧ padicValNat 2 d = padicValNat 2 r + 1

/-- Uniform source-count bound refined with the exact 2-adic valuation lock on `orderOf (q : ZMod p)`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        2 ∣ orderOf (q : ZMod p) ∧
        padicValNat 2 (orderOf (q : ZMod p)) =
          padicValNat 2 (n.factorization q % (p - 1)) + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1.H2 := by
  intro hlock hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hsub :
      n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1))) ⊆
      n.primeFactors.filter (fun q => q ≠ p ∧
        orderOf (q : ZMod p) ≠ 0 ∧
        orderOf (q : ZMod p) ∣ 2 * (n.factorization q % (p - 1)) ∧
        ¬ orderOf (q : ZMod p) ∣ (n.factorization q % (p - 1)) ∧
        2 ∣ orderOf (q : ZMod p) ∧
        padicValNat 2 (orderOf (q : ZMod p)) =
          padicValNat 2 (n.factorization q % (p - 1)) + 1) := by
    intro q hq
    obtain ⟨hqn, hqp, ho0, ho2, hon⟩ := Finset.mem_filter.mp hq
    obtain ⟨h2d, hv2⟩ := hlock (orderOf (q : ZMod p)) (n.factorization q % (p - 1)) ho0 ho2 hon
    exact Finset.mem_filter.mpr ⟨hqn, hqp, ho0, ho2, hon, h2d, hv2⟩
  exact (Finset.card_le_card hsub).trans (hK n hn hcard p hp hodd)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R1_H2_R2
