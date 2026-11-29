import Mathlib

/-!
# OEIS A298483: Multiples of prime starts of Möbius disagreement triples

Sources: https://oeis.org/A298483 and https://oeis.org/A101455

The character is the nonprincipal Dirichlet character modulo 4.
Each witness is in a triple starting strictly after the prime's own
triple, as required by the three inequalities between sequence indices.
-/

namespace OMA.S_oeis_a298483

def character (n : ℕ) : ℤ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

def IsStart (n : ℕ) : Prop :=
  0 < n ∧ ∀ i < 3, ArithmeticFunction.moebius (n + i) ≠ character (n + i)

theorem main :
    ∀ p : ℕ, p.Prime → IsStart p →
      (∃ m r : ℕ, p < m ∧ IsStart m ∧ r % 4 = 1 ∧ m = p * r) ∧
      (∃ m r : ℕ, p < m ∧ IsStart m ∧ Even r ∧ Squarefree r ∧ m + 1 = p * r) ∧
      ∃ m r : ℕ, p < m ∧ IsStart m ∧ r.Prime ∧ m + 2 = p * r := by
  sorry

end OMA.S_oeis_a298483
