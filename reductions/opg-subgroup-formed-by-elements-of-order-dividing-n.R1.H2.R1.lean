import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1

/-!
# Elements of order dividing `n`: split off abelian groups

H1 is the case of an abelian group: there `x ↦ x ^ n` is a homomorphism, so the solutions of
`x ^ n = 1` form a subgroup (its kernel) with no assumption on their number.
H2 is the remaining case of a non-abelian group.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1

/-- Abelian groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 0 < n → n ∣ Fintype.card G →
    (¬ ∃ (L : Subgroup G) (K : Subgroup L) (p a : ℕ),
      K.Normal ∧ p.Prime ∧ n = p ^ (a + 1) * Nat.card K ∧ n ∣ Nat.card L) →
    {x : G | x ^ n = 1}.ncard = n →
    (∀ a b : G, a * b = b * a) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

/-- The remaining case: non-abelian groups. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ), 0 < n → n ∣ Fintype.card G →
    (¬ ∃ (L : Subgroup G) (K : Subgroup L) (p a : ℕ),
      K.Normal ∧ p.Prime ∧ n = p ^ (a + 1) * Nat.card K ∧ n ∣ Nat.card L) →
    {x : G | x ^ n = 1}.ncard = n →
    (∃ a b : G, a * b ≠ b * a) →
    ∃ H : Subgroup G, ∀ x : G, x ∈ H ↔ x ^ n = 1

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1.H2 := by
  intro h1 h2 G _ _ n hn hdvd hno hcard
  by_cases h : ∀ a b : G, a * b = b * a
  · exact h1 G n hn hdvd hno hcard h
  · push_neg at h
    exact h2 G n hn hdvd hno hcard h

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R1
