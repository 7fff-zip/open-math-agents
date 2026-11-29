import Mathlib

/-!
# A399659: involutions avoiding 4321 and 4231 are not D-finite (conjecture)

Source: https://oeis.org/A399659
Credit: @max-otc

Claim: the sequence a(n) = number of involutions of length n avoiding 4321 and 4231 (offset 0) is not D-finite,
i.e. it satisfies no nontrivial linear recurrence with polynomial coefficients.
Conventions: permutations are elements of Equiv.Perm (Fin n); a(0) = 1. Pattern containment means four positions
i<j<k<l whose values are order-isomorphic to the pattern. D-finiteness is stated for the sequence over ℤ polynomials.
Not stated here: the Motzkin path equivalence and the continued fraction formula (known results), and the asymptotic heuristics.
-/

namespace OMA.S_oeis_a399659

/-- σ contains 4321: positions i<j<k<l with σ i > σ j > σ k > σ l. -/
def Contains4321 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ l < σ k ∧ σ k < σ j ∧ σ j < σ i

/-- σ contains 4231: positions i<j<k<l with σ l < σ j < σ k < σ i. -/
def Contains4231 {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ σ l < σ j ∧ σ j < σ k ∧ σ k < σ i

/-- Number of involutions of length n avoiding 4321 and 4231. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {σ : Equiv.Perm (Fin n) // σ * σ = 1 ∧ ¬ Contains4321 σ ∧ ¬ Contains4231 σ}

theorem main : ¬ ∃ (d : ℕ) (P : Fin (d + 1) → Polynomial ℤ), (∃ i, P i ≠ 0) ∧
    ∀ n : ℕ, ∑ i : Fin (d + 1), (P i).eval (n : ℤ) * (a (n + i) : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a399659
