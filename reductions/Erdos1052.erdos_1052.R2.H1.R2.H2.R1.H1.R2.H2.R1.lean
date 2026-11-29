import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2
import Mathlib

/-!
# Positivity and Coprimality Refinement for Parity-Split Source Counts (`R1`)

Every prime-power source `q` with `p ∣ 1 + q ^ r` for an odd prime `p` automatically satisfies
`0 < r` and `Nat.Coprime q p`. We refine both the odd-residue and even-residue source filters
in `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2` with these explicit invariants.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1

/-- Any odd prime divisor `p` of `1 + q ^ r` forces `0 < r` and `Nat.Coprime q p`. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r → 0 < r ∧ Nat.Coprime q p

/-- Parity-split source-count bound with explicit reduced-exponent positivity and coprimality. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧ Nat.Coprime q p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card +
      (if p % 4 = 1 then
        (n.primeFactors.filter (fun q => q ≠ p ∧
          0 < n.factorization q % (p - 1) ∧ Nat.Coprime q p ∧
          Even (n.factorization q % (p - 1)) ∧
          p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card
       else 0) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2.H2 := by
  classical
  intro hpos hcore
  obtain ⟨K, hK⟩ := hcore
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  have hodd_eq :
      n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) =
      n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧ Nat.Coprime q p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) := by
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨hqp, ho, hdvd⟩
      obtain ⟨hgt, hcop⟩ := hpos p q (n.factorization q % (p - 1)) hp hodd hdvd
      exact ⟨hqp, hgt, hcop, ho, hdvd⟩
    · rintro ⟨hqp, _, _, ho, hdvd⟩
      exact ⟨hqp, ho, hdvd⟩
  have heven_eq :
      n.primeFactors.filter (fun q => q ≠ p ∧
        Even (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) =
      n.primeFactors.filter (fun q => q ≠ p ∧
        0 < n.factorization q % (p - 1) ∧ Nat.Coprime q p ∧
        Even (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1))) := by
    apply Finset.filter_congr
    intro q _
    constructor
    · rintro ⟨hqp, hev, hdvd⟩
      obtain ⟨hgt, hcop⟩ := hpos p q (n.factorization q % (p - 1)) hp hodd hdvd
      exact ⟨hqp, hgt, hcop, hev, hdvd⟩
    · rintro ⟨hqp, _, _, hev, hdvd⟩
      exact ⟨hqp, hev, hdvd⟩
  rw [hodd_eq, heven_eq]
  exact hK n hn hcard p hp hodd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1
