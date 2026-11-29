import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3

/-!
# Reduction of step H3 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3`

H1 is the target with one substantive extra premise, `q.Prime`; deleting that premise
recovers the target verbatim. H2 is the proved bridge handling the complementary case:
a non-prime index has zero factorization, hence bound zero. The main theorem feeds the
prime case to H1 and the non-prime case to H2, so both hypotheses are load-bearing.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R3.H3
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3

/-- The hard part: the valuation bound at a prime index q in the exponent. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → n.factorization 5 = 4 →
    Even (padicValNat 2 n) → 128 ≤ padicValNat 2 n →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (padicValNat 2 n).factorization q ≤ K

/-- Proved bridge: a non-prime index has zero factorization, so the bound is zero. -/
def H2 : Prop := ∀ (q : ℕ), ¬ q.Prime → ∀ (a : ℕ), a.factorization q = 0

lemma nonprime_factorization_zero : H2 := by
  intro q hq a
  exact Nat.factorization_eq_zero_of_not_prime a hq

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 q
  by_cases hqp : q.Prime
  · obtain ⟨K, hK⟩ := h1 q hqp
    refine ⟨K, ?_⟩
    intro n hn hs h5 he h128 hr
    exact hK n hn hs h5 he h128 hr
  · refine ⟨0, ?_⟩
    intro n hn hs h5 he h128 hr
    simp [h2 q hqp (padicValNat 2 n)]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R3_H3_R3
