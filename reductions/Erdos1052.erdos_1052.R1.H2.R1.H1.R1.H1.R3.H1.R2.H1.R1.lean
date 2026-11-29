import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2`

The target is the split 2-adic valuation accounting for a unitary perfect `n` whose odd
part is not squarefree.  We split on the structural family in which `3` is the only
repeated odd prime (`honly3`), the family isolated by the imported `...R3` reduction.

H1 is the target with one substantive extra premise, `¬ honly3`: at least one odd prime
other than `3` is repeated (or `3` is not repeated).  Deleting that premise recovers the
target verbatim.  H2 is the proved complementary bridge: under `honly3` the repeated-prime
set `Q` is exactly `{3}`, the simple-prime set `P` is `(primeFactors.erase 2).erase 3`,
and the imported sibling's `budget_peel_three` gives the exact valuation equation; the
two set facts give the cardinal and divisibility clauses.  `main` composes by `by_cases`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H1
-- Credit: @PetrouilFan
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H1_R1

/-- The open part: the valuation accounting when the repeated odd primes are not just `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (¬ (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧ (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2)

/-- Proved bridge: the pure-3-core complement, where `3` is the only repeated odd prime. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∑ p ∈ P, (p + 1).factorization 2) + (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      padicValNat 2 n + 1 ∧
    1 ≤ Q.card ∧ (∀ q ∈ Q, 2 ≤ n.factorization q) ∧
    (∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2)

lemma pure_three_core : H2 := by
  intro n hn hnsq honly
  dsimp only
  set P : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hP
  set Q : Finset ℕ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hQ
  have hn0 : n ≠ 0 := hn.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((honly 3).mpr rfl).2.2
  have h3e : 2 ≤ n.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp (by simpa using h3sq)
  have hPeq : P = (n.primeFactors.erase 2).erase 3 := by
    rw [hP]
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hpS, hp2, hpe⟩
      refine ⟨?_, hp2, hpS⟩
      intro hp3
      subst p
      omega
    · rintro ⟨hp3, hp2, hpS⟩
      refine ⟨hpS, hp2, ?_⟩
      have hpprime := Nat.prime_of_mem_primeFactors hpS
      have hpdvd := Nat.dvd_of_mem_primeFactors hpS
      have hge1 : 1 ≤ n.factorization p := hpprime.factorization_pos_of_dvd hn0 hpdvd
      by_contra hne
      have hge2 : 2 ≤ n.factorization p := by omega
      have hp2dvd : p ^ 2 ∣ n := (hpprime.pow_dvd_iff_le_factorization hn0).mpr hge2
      exact hp3 ((honly p).mp ⟨hpprime, hp2, hp2dvd⟩)
  have hQeq : Q = {3} := by
    rw [hQ]
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hqS, hq2, hqne⟩
      have hqprime := Nat.prime_of_mem_primeFactors hqS
      have hqdvd := Nat.dvd_of_mem_primeFactors hqS
      have hge1 : 1 ≤ n.factorization q := hqprime.factorization_pos_of_dvd hn0 hqdvd
      have hge2 : 2 ≤ n.factorization q := by omega
      have hq2dvd : q ^ 2 ∣ n := (hqprime.pow_dvd_iff_le_factorization hn0).mpr hge2
      exact (honly q).mp ⟨hqprime, hq2, hq2dvd⟩
    · intro hq3
      subst q
      have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨Nat.prime_three, (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans h3sq, hn0⟩
      exact ⟨h3mem, by decide, by omega⟩
  have hcard : 1 ≤ Q.card := by
    rw [hQeq]
    simp
  have hclause3 : ∀ q ∈ Q, 2 ≤ n.factorization q := by
    intro q hq
    rw [hQeq] at hq
    simp at hq
    subst q
    exact h3e
  have hclause4 : ∀ q ∈ Q, 1 ≤ (1 + q ^ n.factorization q).factorization 2 := by
    intro q hq
    rw [hQeq] at hq
    simp at hq
    subst q
    have hpowmod : (3 ^ n.factorization 3) % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have hsummod : (1 + 3 ^ n.factorization 3) % 2 = 0 := by
      rw [Nat.add_mod, hpowmod]
    have hdvd : 2 ∣ 1 + 3 ^ n.factorization 3 := Nat.dvd_of_mod_eq_zero hsummod
    have hne : 1 + 3 ^ n.factorization 3 ≠ 0 := by positivity
    exact Nat.prime_two.factorization_pos_of_dvd hne hdvd
  have hsumP : (∑ p ∈ P, (p + 1).factorization 2) =
      ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 := by
    rw [hPeq]
    apply Finset.sum_congr rfl
    intro p hp
    rw [add_comm]
  have hsumQ : (∑ q ∈ Q, (1 + q ^ n.factorization q).factorization 2) =
      (1 + 3 ^ n.factorization 3).factorization 2 := by
    rw [hQeq]
    simp
  have hb := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.budget_peel_three hn honly
  refine ⟨?_, hcard, hclause3, hclause4⟩
  rw [hsumP, hsumQ]
  simpa [add_comm] using hb.symm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2.H1 := by
  intro h1 h2 n hn hnsq
  by_cases h : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3
  · exact h2 n hn hnsq h
  · exact h1 n hn hnsq h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H1_R1
