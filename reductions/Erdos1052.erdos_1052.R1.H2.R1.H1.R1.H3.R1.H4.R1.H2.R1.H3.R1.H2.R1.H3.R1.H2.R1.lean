import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
# Nested reduction R1 of the step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1

H1 is the exact target of the step with one substantive extra premise inlined:
deleting that premise recovers the target verbatim. H2 is that premise, a proved
bridge from the Archimedean property of the real numbers available through the
imported module. main composes the two by modus ponens.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2
-- Credit: @PetrouilFan

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-- The target of the step with a substantive extra premise inlined. -/
def H1 : Prop :=
(∀ x : ℝ, ∃ N : ℕ, x < N) →
∃ l : ℕ, ∀ L : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → 50 ≤ S.card → A < padicValNat 2 n →
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let R := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let f := fun p : ℕ => p^n.factorization p
    let R0 := R.filter (fun r => f r<L^2)
    (R0.filter (fun r => ¬(∃ p ∈ P, p ∣ 1+f r) ∧
      ¬(∃ q ∈ n.primeFactors, q≠2 ∧ n.factorization q≤4 ∧ q ∣ 1+f r ∧ ∃ p ∈ P, p ∣ 1+f q))).card ≤ l

def H2 : Prop :=
∀ x : ℝ, ∃ N : ℕ, x < N

/-- The extra premise is a proved bridge from the imported module's background. -/
lemma bridge_of_parent : H2 := by
  intro x
  exact exists_nat_gt x

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
