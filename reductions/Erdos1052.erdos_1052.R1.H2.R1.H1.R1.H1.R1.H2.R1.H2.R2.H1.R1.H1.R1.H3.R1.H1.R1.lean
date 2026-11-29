import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1

/-- The supported profile containing both 23 and 53. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 512 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ) ⊆ P → 3 ∉ P → 257 ∉ P →
    (Odd a ∨ 1048576 ∣ a) →
    (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p) →
    23 ∈ P → 53 ∈ P → 31 ∉ P → False

/-- The supported profile containing 31 and none of 23, 47, or 61. -/
def H2 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 512 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ) ⊆ P → 3 ∉ P → 257 ∉ P →
    (Odd a ∨ 1048576 ∣ a) →
    (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p) →
    31 ∈ P → 23 ∉ P → 47 ∉ P → 61 ∉ P → False

/-- The supported profile containing both 31 and 61, with neither 53 nor 71. -/
def H3 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 512 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    ({5,7,11,13,17,19,43,103,617,773,398581} : Finset ℕ) ⊆ P → 3 ∉ P → 257 ∉ P →
    (Odd a ∨ 1048576 ∣ a) →
    (2^a+1)*(1+3^13)*(∏ p ∈ P, (p+1)) = 2^(a+1)*3^13*(∏ p ∈ P, p) →
    31 ∈ P → 23 ∉ P → 47 ∉ P → 61 ∈ P → 53 ∉ P → 71 ∉ P → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1.H1 := by
  intro first second third a P large primes fixed no3 no257 parity balance side
  constructor
  · intro has23 has53
    have no31 : 31 ∉ P := (side.resolve_right (fun h => h.2 has23)).2
    exact first a P large primes fixed no3 no257 parity balance has23 has53 no31
  · intro has31
    have no23 : 23 ∉ P := (side.resolve_left (fun h => h.2 has31)).2
    by_cases has47 : 47 ∈ P
    · exact Or.inl has47
    · right
      have has61 : 61 ∈ P := by
        by_contra no61
        exact second a P large primes fixed no3 no257 parity balance has31 no23 has47 no61
      refine ⟨has61, ?_⟩
      by_contra absent
      exact third a P large primes fixed no3 no257 parity balance has31 no23 has47 has61
        (fun h => absent (Or.inl h)) (fun h => absent (Or.inr h))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R1_H1_R1