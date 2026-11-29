import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H1_R1

-- Count the primes supplied by the factor belonging to the power of two.
def H1 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R →
      ((S.filter (fun p => q ∣ p + 1)).filter (fun p =>
        q ^ q < p ∧ p ∣ 1 + 2 ^ n.factorization 2)).card ≤ K

-- Count the remaining primes supplied by odd prime powers other than the power of q.
def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card → q ∈ R →
      ((S.filter (fun p => q ∣ p + 1)).filter (fun p =>
        q ^ q < p ∧ ¬ p ∣ 1 + 2 ^ n.factorization 2 ∧
          (∃ r ∈ R, r ≠ q ∧ p ∣ 1 + r ^ n.factorization r))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1.H1 := by
  classical
  intro h₁ h₂ q
  obtain ⟨K₁, h₁⟩ := h₁ q
  obtain ⟨K₂, h₂⟩ := h₂ q
  refine ⟨K₁ + K₂, ?_⟩
  intro n hn S R hS hq
  let T := S.filter (fun p => q ∣ p + 1)
  let A := T.filter (fun p => q ^ q < p ∧ p ∣ 1 + 2 ^ n.factorization 2)
  let B := T.filter (fun p => q ^ q < p ∧ ¬ p ∣ 1 + 2 ^ n.factorization 2 ∧
    (∃ r ∈ R, r ≠ q ∧ p ∣ 1 + r ^ n.factorization r))
  calc
    _ ≤ (A ∪ B).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hpT, hpLarge, r, _, hrq, hr, hpDiv⟩ := Finset.mem_filter.mp hp
      by_cases hpTwo : p ∣ 1 + 2 ^ n.factorization 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpT, hpLarge, hpTwo⟩)
      · have hrR : r ∈ R := hr.resolve_left (fun h => hpTwo (h ▸ hpDiv))
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hpT, hpLarge, hpTwo, r, hrR, hrq, hpDiv⟩)
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ K₁ + K₂ := Nat.add_le_add (h₁ n hn hS hq) (h₂ n hn hS hq)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R1_H1_R1
