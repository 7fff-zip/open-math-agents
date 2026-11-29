import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# 2-Adic Valuation Obstruction on Even-Residue Sources (`R2`)

For an odd prime `p`, whenever `p ∣ 1 + q ^ r`, the 2-adic valuation of the multiplicative
order of `q` modulo `p` forces `2 ^ (padicValNat 2 r + 1) ∣ p - 1`. In particular, every
even-residue source in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2` satisfies
`2 ^ (padicValNat 2 r + 1) ∣ p - 1` (strengthening `4 ∣ p - 1` whenever `2 ∣ r`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

/-- For an odd prime `p`, `p ∣ 1 + q ^ r` forces `2 ^ (padicValNat 2 r + 1) ∣ p - 1`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r → 2 ^ (padicValNat 2 r + 1) ∣ p - 1

/-- Parity-split source-count bound with the exact 2-adic divisibility `2 ^ (v_2(r) + 1) ∣ p - 1`
imposed on every even-residue source. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card +
      (if p % 4 = 1 then
        (n.primeFactors.filter (fun q => q ≠ p ∧
          Even (n.factorization q % (p - 1)) ∧
          2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
          p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card
       else 0) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2 := by
  classical
  intro h2adic hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have heven_eq :
      n.primeFactors.filter (fun q => q ≠ p ∧
        Even (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) =
      n.primeFactors.filter (fun q => q ≠ p ∧
        Even (n.factorization q % (p - 1)) ∧
        2 ^ (padicValNat 2 (n.factorization q % (p - 1)) + 1) ∣ p - 1 ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) := by
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨hqp, hev, hdvd⟩
      exact ⟨hqp, hev, h2adic p q (n.factorization q % (p - 1)) hp hodd hdvd, hdvd⟩
    · rintro ⟨hqp, hev, _, hdvd⟩
      exact ⟨hqp, hev, hdvd⟩
  rw [heven_eq]
  exact hK n hn hcard p hp hodd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2
