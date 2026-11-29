import Mathlib

/-!
# OEIS A275148: record positions of the least k with m + k^2 prime

Source: https://oeis.org/A275148
Credit: Sudharsan Rajendiran

A085099(n) is the least natural number k (k >= 1) such that k^2 + n is prime, and A275148 lists the
positions m of its records. Charles R Greathouse IV (Jul 2016): on the Bunyakovsky conjecture
A085099(n) exists for each n, and hence this sequence is infinite since A085099 is unbounded.
We state: the Bunyakovsky conjecture implies that for every n >= 1 some k >= 1 makes n + k^2 prime,
and that the set of record positions is infinite.

Conventions: A085099(n) = `sInf` of the admissible k (the data a(2) = 1 shows k = 0 is excluded);
m >= 1 is a record position iff A085099(j) < A085099(m) for all 1 <= j < m. The Bunyakovsky
conjecture: an irreducible polynomial in ℤ[X] with positive leading coefficient whose values have
no common prime divisor takes prime values at infinitely many natural numbers.
-/

namespace OMA.S_oeis_a275148

/-- The Bunyakovsky conjecture. -/
def Bunyakovsky : Prop :=
  ∀ f : Polynomial ℤ, Irreducible f → 0 < f.leadingCoeff →
    (∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬ (p : ℤ) ∣ f.eval x) →
    Set.Infinite {x : ℕ | Prime (f.eval (x : ℤ))}

/-- A085099(n): the least k >= 1 such that n + k^2 is prime. -/
noncomputable def A085099 (n : ℕ) : ℕ := sInf {k : ℕ | 1 ≤ k ∧ (n + k ^ 2).Prime}

/-- `m` is a term of A275148: a record position of A085099. -/
def IsRecord (m : ℕ) : Prop := 1 ≤ m ∧ ∀ j : ℕ, 1 ≤ j → j < m → A085099 j < A085099 m

theorem main : Bunyakovsky →
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime) ∧ Set.Infinite {m : ℕ | IsRecord m} := by
  sorry

end OMA.S_oeis_a275148
