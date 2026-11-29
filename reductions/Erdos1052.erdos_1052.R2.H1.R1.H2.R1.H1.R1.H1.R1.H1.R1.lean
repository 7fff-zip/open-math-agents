import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1`

The target is the uniform bound `q ≤ B` for a repeated odd prime `q` whose full
prime power `q ^ n.factorization q` divides the shift `p + 1` of a simple prime
`p` whose complementary order divides the repeated core `c`.  All such `n`
already satisfy `4 ≤ n.factorization 2`.

We split on the next threshold of the two-adic valuation.  H1 is the target
verbatim together with one substantive extra premise, `5 ≤ n.factorization 2`:
the large-exponent case, which is the open bottleneck.  Deleting that single
premise recovers the target verbatim.  H2 is the proved complementary bridge:
with `¬ 5 ≤ n.factorization 2` the valuation is `4`, hence `< 5`, and the merged
lemma `small_two_exponent` classifies such unitary perfect numbers as
`6`, `60` or `90`; a prime factor of any of these is at most `90`.  `main`
composes the two branches with `max` and a `by_cases` on the valuation.
-/

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-- The open part: the uniform bound at two-adic valuation at least five. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ^ n.factorization q ∣ p + 1 →
    5 ≤ n.factorization 2 → q ≤ B

/-- Proved bridge: valuation four forces `n ∈ {6, 60, 90}`, hence `q ≤ 90`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ r ∈ R, r ^ n.factorization r
    let T := S.filter (fun p => 1 < ordCompl[2] (p + 1) ∧ ordCompl[2] (p + 1) ∣ c)
    4 ≤ S.card → R.Nonempty → 4 ≤ n.factorization 2 →
    ∀ p ∈ T, ∀ q ∈ R, 2 * q ^ n.factorization q ∣ p + 1 →
    ¬ 5 ≤ n.factorization 2 → q ≤ B

lemma two_power_bound : H2 := by
  classical
  refine ⟨90, ?_⟩
  intro n hn S R c T hs hr hv p hp q hq hdiv hsmall
  have ha : n.factorization 2 < 5 := by omega
  have hnclass : n = 6 ∨ n = 60 ∨ n = 90 :=
    OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn ha
  have hpq : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
  have hqle : q ≤ n := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hpq)
  rcases hnclass with h6 | h60 | h90
  · subst n; omega
  · subst n; omega
  · subst n; omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 hsmall
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := hsmall
  refine ⟨max B1 B2, ?_⟩
  intro n hn S R c T hs hr hv p hp q hq hdiv
  by_cases hbig : 5 ≤ n.factorization 2
  · exact (hB1 n hn hs hr hv p hp q hq hdiv hbig).trans (Nat.le_max_left B1 B2)
  · exact (hB2 n hn hs hr hv p hp q hq hdiv hbig).trans (Nat.le_max_right B1 B2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
