import Mathlib
namespace OMA.S_oeis_a378722

/-- Required squarefree modulus after the term x. At x=1 this is one. -/
noncomputable def modulus (x : ℕ) : ℕ := UniqueFactorizationMonoid.radical (x / x.minFac)

/-- Least positive multiple of d which has not occurred in the existing list. -/
noncomputable def next (d : ℕ) (history : List ℕ) : ℕ :=
  sInf {y : ℕ | 0 < y ∧ d ∣ y ∧ y ∉ history}

/-- The newest term is at the head. Index zero corresponds to OEIS index one. -/
noncomputable def history : ℕ → List ℕ
  | 0 => [1]
  | n+1 => next (modulus ((history n).headD 1)) (history n) :: history n

noncomputable def a (n : ℕ) : ℕ := (history n).headD 1

/-- Sycamore's greedy sequence exhausts the positive integers, and its prime
subsequence consists of every prime in strictly increasing order. -/
theorem main :
    a 0=1 ∧ a 1=2 ∧ (∀ i, 0<a i) ∧ Function.Injective a ∧
    (∀ x, 0<x → ∃ i, a i=x) ∧
    (∀ M, ∃ i, M < a i ∧ (a i).Prime) ∧
    (∀ i j, i<j → (a i).Prime → (a j).Prime → a i<a j) := by
  sorry

end OMA.S_oeis_a378722
