import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2
import Mathlib

/-!
# Euler Totient Divisibility and Coprimality for Mod-`p ^ 2` Orders (`R2`)

For an odd prime `p`, if `(q : ZMod (p ^ 2))` has nonzero multiplicative order dividing `2 * e`
but not dividing `e`, then `q` is a unit modulo `p ^ 2` (so `Nat.Coprime q p`), and by
Lagrange's theorem in `(ZMod (p ^ 2))ˣ` its order divides `φ(p ^ 2) = p * (p - 1)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2

/-- Nonzero order dividing `2 * e` in `ZMod (p ^ 2)` forces `Nat.Coprime q p` and
`orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1)`. -/
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod (p ^ 2)) ≠ 0 →
    orderOf (q : ZMod (p ^ 2)) ∣ 2 * e →
    ¬ orderOf (q : ZMod (p ^ 2)) ∣ e →
    Nat.Coprime q p ∧ orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1)

/-- Odd-prime bound equipped with coprimality `Nat.Coprime q p` and Euler totient
divisibility `orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      orderOf (q : ZMod (p ^ 2)) ≠ 0 →
      orderOf (q : ZMod (p ^ 2)) ∣ 2 * n.factorization q →
      ¬ orderOf (q : ZMod (p ^ 2)) ∣ n.factorization q →
      Nat.Coprime q p →
      orderOf (q : ZMod (p ^ 2)) ∣ p * (p - 1) →
      p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2.H2 := by
  intro heuler hcore
  obtain ⟨A, hA⟩ := hcore
  refine ⟨A, fun n hn hcard p hp hodd q hq hne0 hd2 hnd => ?_⟩
  obtain ⟨hcop, htot⟩ := heuler p q (n.factorization q) hp hodd hne0 hd2 hnd
  exact hA n hn hcard p hp hodd q hq hne0 hd2 hnd hcop htot

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2
