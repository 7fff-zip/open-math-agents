import Mathlib

/-!
# MathOverflow 502003: a generalization of the Euler product formula

Source: https://mathoverflow.net/questions/502003
Credit: Sudharsan Rajendiran

For a non-empty set of primes `A`, let `A^⊗` be the set of positive integers all of whose prime
divisors lie in `A` (so `1 ∈ A^⊗`). The question proposes that for every real `a` with
`0 < a < min A` and every real `s > 1`,
`∏_{p ∈ A} 1/(1 - (a/p)^s) = ∑_{n ∈ A^⊗} (a^Ω(n)/n)^s`, where `Ω(n)` counts prime factors with
multiplicity.

Conventions: `A : Set ℕ` (possibly infinite); `a < min A` is `∀ p ∈ A, a < p`. The product and
sum are unconditional (`HasProd`, `HasSum` over the subtypes), and the statement says both
converge to the same real number. Real powers are `Real.rpow`; `Ω` is
`ArithmeticFunction.cardFactors`.
-/

namespace OMA.S_mo_502003

/-- `A^⊗`: positive integers all of whose prime divisors lie in `A`. -/
def otimes (A : Set ℕ) : Set ℕ := {n | 0 < n ∧ ∀ p, p.Prime → p ∣ n → p ∈ A}

theorem main :
    ∀ A : Set ℕ, A.Nonempty → (∀ p ∈ A, p.Prime) → ∀ a s : ℝ, 0 < a → (∀ p ∈ A, a < p) →
      1 < s → ∃ L : ℝ,
        HasProd (fun p : A => 1 / (1 - (a / (p : ℝ)) ^ s)) L ∧
        HasSum (fun n : otimes A =>
          (a ^ (ArithmeticFunction.cardFactors (n : ℕ)) / (n : ℝ)) ^ s) L := by
  sorry

end OMA.S_mo_502003
