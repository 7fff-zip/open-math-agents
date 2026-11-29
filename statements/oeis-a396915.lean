import Mathlib

/-!
# OEIS A396915: composite squarefree k with k' + 2k a perfect square

Source: https://oeis.org/A396915
Credit: Sudharsan Rajendiran

A396915 lists the composite squarefree numbers k such that k' + 2k is a perfect square, where k' is
the arithmetic derivative of k (A003415): 130, 145, 305, 689, ... The OEIS entry states that the
sequence is conjecturally infinite (supported by a Bunyakovsky-type heuristic for terms 5q).

Conventions: the arithmetic derivative of `k` is `∑_{p ∣ k prime} v_p(k) * (k / p)`; composite means
`1 < k` and `k` not prime. The conjecture is stated as `Set.Infinite`.
-/

namespace OMA.S_oeis_a396915

/-- The arithmetic derivative (A003415): `k' = ∑_{p ∣ k} v_p(k) * (k / p)`. -/
def arithDeriv (k : ℕ) : ℕ :=
  ∑ p ∈ k.primeFactors, k.factorization p * (k / p)

/-- `k` is a term of A396915: composite, squarefree, and `k' + 2k` is a perfect square. -/
def IsTerm (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ Squarefree k ∧ IsSquare (arithDeriv k + 2 * k)

theorem main : Set.Infinite {k : ℕ | IsTerm k} := by
  sorry

end OMA.S_oeis_a396915
