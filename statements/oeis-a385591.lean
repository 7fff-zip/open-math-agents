import Mathlib

/-!
# OEIS A385591: numbers k such that both k^3 - 1 and k^3 + 1 are triprimes

Source: https://oeis.org/A385591
Credit: Sudharsan Rajendiran

A385591 lists the numbers `k` such that `k^3 - 1` and `k^3 + 1` each have exactly 3 prime factors,
counted with multiplicity. The entry remarks that the generalized Bunyakovsky conjecture implies that
there are infinitely many `j` such that `6 + 7j`, `32 + 35j`, `1225j^2 + 2205j + 993` and
`175j^2 + 305j + 133` are all prime; for such `j`, `31 + 35j` is a term; thus the conjecture implies
the sequence is infinite. We state both implications (from the hypothesis) as a conjunction.

Conventions: the generalized Bunyakovsky conjecture (Schinzel's Hypothesis H) is: for every finite
family of irreducible polynomials `f_i ∈ ℤ[X]` with positive leading coefficients such that no prime
divides `∏ f_i(m)` for every integer `m`, there are infinitely many natural numbers `m` at which all
`f_i(m)` are (positive) primes. Triprime means `Ω = 3` (`ArithmeticFunction.cardFactors`).
-/

namespace OMA.S_oeis_a385591

/-- The generalized Bunyakovsky conjecture (Schinzel's Hypothesis H). -/
def GenBunyakovsky : Prop :=
  ∀ (k : ℕ) (f : Fin k → Polynomial ℤ),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (f i).eval m) →
    Set.Infinite {m : ℕ | ∀ i, 0 < (f i).eval (m : ℤ) ∧ ((f i).eval (m : ℤ)).natAbs.Prime}

/-- The terms of A385591: `k` with `k^3 - 1` and `k^3 + 1` both having exactly 3 prime factors
counted with multiplicity. -/
def S : Set ℕ :=
  {k | ArithmeticFunction.cardFactors (k ^ 3 - 1) = 3 ∧ ArithmeticFunction.cardFactors (k ^ 3 + 1) = 3}

theorem main :
    GenBunyakovsky →
      Set.Infinite {j : ℕ | (6 + 7 * j).Prime ∧ (32 + 35 * j).Prime ∧
        (1225 * j ^ 2 + 2205 * j + 993).Prime ∧ (175 * j ^ 2 + 305 * j + 133).Prime} ∧
      Set.Infinite S := by
  sorry

end OMA.S_oeis_a385591
