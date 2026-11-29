import OMAStatements.S_opg_odd_incongruent_covering_systems
import Mathlib

/-!
# Reduction of `opg-odd-incongruent-covering-systems`: bounded-prime squarefree step

Splits the Erdős–Selfridge conjecture into:
* `H1`: no incongruent odd covering system has squarefree moduli supported on at most `10` primes;
* `H2`: the remaining Erdős–Selfridge cases (either a non-squarefree modulus, or at least `11`
  distinct prime factors across all moduli).
-/

namespace OMA.R_opg_odd_incongruent_covering_systems_R1

/-- No incongruent odd covering system has squarefree moduli supported on at most `10` primes. -/
def H1 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ) (P : Finset ℕ),
    P.card ≤ 10 ∧
    (∀ i, Odd (n i) ∧ 1 < n i ∧ Squarefree (n i) ∧ (n i).primeFactors ⊆ P) ∧
    Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n

/-- Remaining Erdős–Selfridge cases: non-squarefree modulus or at least `11` distinct primes. -/
def H2 : Prop :=
  ¬ ∃ (k : ℕ) (a : Fin k → ℤ) (n : Fin k → ℕ),
    (∀ i, Odd (n i) ∧ 1 < n i) ∧
    Function.Injective n ∧
    OMA.S_opg_odd_incongruent_covering_systems.Covers a n ∧
    ((∃ i, ¬ Squarefree (n i)) ∨ 11 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card)

theorem main : H1 → H2 → type_of% @OMA.S_opg_odd_incongruent_covering_systems.main := by
  classical
  intro h1 h2 ⟨k, a, n, hodd, hinj, hcov⟩
  let P : Finset ℕ := Finset.univ.biUnion fun i => (n i).primeFactors
  by_cases hsq : ∀ i, Squarefree (n i)
  · by_cases hcard : P.card ≤ 10
    · exact h1 ⟨k, a, n, P, hcard,
        fun i => ⟨(hodd i).1, (hodd i).2, hsq i,
          Finset.subset_biUnion_of_mem (fun j => (n j).primeFactors) (Finset.mem_univ i)⟩,
        hinj, hcov⟩
    · have h11 : 11 ≤ (Finset.univ.biUnion fun i => (n i).primeFactors).card := by
        change 11 ≤ P.card
        omega
      exact h2 ⟨k, a, n, hodd, hinj, hcov, Or.inr h11⟩
  · push Not at hsq
    exact h2 ⟨k, a, n, hodd, hinj, hcov, Or.inl hsq⟩

end OMA.R_opg_odd_incongruent_covering_systems_R1
