import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3
import Mathlib

/-!
H1 says that an integer whose least prime factor exceeds D is coprime to
D factorial, with the unit case handled separately. H2 retains the open
occupied-shift count, using this single factorial-coprimality condition
instead of the least-prime-factor cutoff. Main applies H1 to show every
shift counted by the parent is still counted. The arithmetic count bound
remains an independent hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2
open scoped Classical

def H1 : Prop :=
  ∀ m D : ℕ, D < m.minFac → Nat.Coprime m D.factorial

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        Nat.Coprime (ordCompl[2] (1 + p)) D.factorial)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro sieve core c hc hpower
  obtain ⟨D, B, hB⟩ := core c hc hpower
  refine ⟨D, B, ?_⟩
  intro a S b u ha hsize hinter support balance
  have hsub : S.filter (fun p =>
      (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
      D < (ordCompl[2] (1 + p)).minFac) ⊆
      S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1 + q) = 1 ∧ q ∣ 1 + p)).Nonempty ∧
        Nat.Coprime (ordCompl[2] (1 + p)) D.factorial) := by
    intro p hp
    obtain ⟨hpS, occupied, rough⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hpS, occupied, sieve _ D rough⟩
  exact (Finset.card_le_card hsub).trans (hB a S ha hsize hinter support balance)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2
