import Mathlib

/-!
# A305398: lim inf a(n) = infinity

Source: https://oeis.org/A305398

Credit: @max-otc

Claim: with a(n) = index of the least prime not dividing p-1, where p = A073918(n), we have lim inf a(n) = infinity. This is stated as `Filter.Tendsto a atTop atTop`, which is equivalent.
Conventions: offset 0. A073918(n) is the least prime p with p-1 squarefree and having exactly n prime factors. The index of a prime q is `Nat.primeCounting q`, so the index of 2 is 1.
Not stated here: the equivalence with the A073918 conjecture (prime(m)# divides A073918(k)-1 for all k ≥ K(m)). Existence of such primes for each n is assumed implicitly through `sInf`.
-/

namespace OMA.S_oeis_a305398

/-- A073918(n): least prime p with p-1 squarefree with exactly n prime factors. -/
noncomputable def A073918 (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = n}

/-- A305398(n): index of the least prime not dividing A073918(n) - 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.primeCounting (sInf {q : ℕ | q.Prime ∧ ¬ q ∣ (A073918 n - 1)})

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a305398
