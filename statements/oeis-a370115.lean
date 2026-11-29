import Mathlib

/-!
# OEIS A370115: nonzero terms are squarefree

Source: https://oeis.org/A370115

Credit: @max-otc

Conjecture: every nonzero k that is a multiple of A276086(A003415(k)) is squarefree.
Conventions: A003415 is the arithmetic derivative, defined by n * sum e/p over prime powers p^e exactly dividing n, so it is 0 at 0 and 1.
A276086(m) is the product of prime(i)^(digit i of m in primorial base), with i starting at 0 for prime 2.
Not stated here: the remark that many terms also lie in A368703.
-/

namespace OMA.S_oeis_a370115

/-- Arithmetic derivative (A003415). -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p * n.factorization p

/-- Mixed-radix helper: at position i, the digit is m mod prime(i), contributing prime(i)^digit. -/
noncomputable def expAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, i, m =>
      (Nat.nth Nat.Prime i) ^ (m % Nat.nth Nat.Prime i) *
        expAux fuel (i + 1) (m / Nat.nth Nat.Prime i)

/-- Primorial base exp-function (A276086). -/
noncomputable def primExp (m : ℕ) : ℕ := expAux m 0 m

/-- A327859(n) = A276086(A003415(n)). -/
noncomputable def a327859 (n : ℕ) : ℕ := primExp (arithDeriv n)

theorem main : ∀ k : ℕ, 0 < k → a327859 k ∣ k → Squarefree k := by
  sorry

end OMA.S_oeis_a370115
