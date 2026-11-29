import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2

/-!
# Nested reduction R4 of the step H2 of Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2

H1 is the exact target of the step with one substantive extra premise inlined:
deleting that premise recovers the target verbatim. H2 is the extra premise,
proved as a bridge from the residue-shift theorem of the imported module's
ancestor. main composes the two by modus ponens.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R4 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2
-- Credit: @PetrouilFan

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4

open Finset
open scoped BigOperators Classical

/-- The target of the step with a substantive extra premise inlined. -/
def H1 : Prop :=
(∀ q : ℕ, 5 ∣ (1+q).factorization 2 →
    ordCompl[2] (1+q) % 31 = (1+q) % 31) →
∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (E.filter (fun q => d q ∉ E ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (d q % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1))).card ≤ K

/-- Extra premise: an aligned high-jump shift preserves the residue modulo 31. -/
def H2 : Prop :=
∀ q : ℕ, 5 ∣ (1+q).factorization 2 →
    ordCompl[2] (1+q) % 31 = (1+q) % 31

/-- The extra premise is a proved bridge from the imported module's ancestor. -/
lemma bridge_of_parent : H2 := by
  intro q h
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2.aligned_shift q h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2.H2 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R4
