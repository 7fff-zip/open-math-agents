import Mathlib

/-!
# A160322: a(n) = min(A160198(n), A160267(n)).

Source: https://oeis.org/A160322
Credit: @Aryan-Poonacha

State n represents the odd integer 2n+1. The map step applies the
reduced Collatz map and converts back to a state. Reaching state zero
is the odd-iterate form of the Collatz conjecture. The minimum in
Shevelev's question ranges over first drops that exist, equivalently
using infinity for a sequence that never drops.
-/

namespace OMA.S_oeis_a160322

def step (n : ℕ) : ℕ :=
  ((3 * n + 2) / 2 ^ (3 * n + 2).factorization 2 - 1) / 2

def firstDrop (A : ℕ → ℕ) (n k : ℕ) : Prop :=
  IsLeast {j : ℕ | A (step^[j] n) < A n} k

theorem main :
    (∃ T : ℕ, 0 < T ∧ ∃ A : Fin T → ℕ → ℕ,
      (∀ i, A i 0 = 0 ∧ ∀ n : ℕ, 0 < n → 0 < A i n) ∧
      ∀ n : ℕ, 0 < n → IsLeast {k : ℕ | ∃ i, firstDrop (A i) n k} 1) ∧
    ((∀ n : ℕ, ∃ k : ℕ, step^[k] n = 0) →
      ∃ A : ℕ → ℕ, A 0 = 0 ∧ ∀ n : ℕ, 0 < n → A (step n) < A n) := by
  sorry

end OMA.S_oeis_a160322
