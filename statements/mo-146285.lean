import Mathlib

/-!
# Two formulas for the resistance of the n-dimensional cube

Source: https://mathoverflow.net/questions/146285
Credit: the question author on MathOverflow

The resistance between opposite vertices of the `n`-dimensional unit-resistor cube is
`R_n = Σ_{k=0}^{n-1} 1/((n-k) C(n,k)) = (1/n) Σ_{k=0}^{n-1} 1/C(n-1,k)`, and the question states that
also `R_n = (1/2^n) Σ_{k=1}^{n} 2^k/k`, because both sums satisfy `R_n = 1/n + R_{n-1}/2`. The question
then uses these formulas to evaluate the 2-adic logarithm at `-2`, and asks why the 2-adic
logarithm arises in this combinatorial problem.

Formalization notes:
* The formalized claim is the stated pair of identities for the three expressions of `R_n`, for
  every `n ≥ 1`, as rational numbers. The interpretive questions (why the 2-adic logarithm appears,
  other connections between combinatorics and p-adic objects) are not mathematical statements and
  are not formalized; neither is the physical derivation of `R_n` as a resistance.
-/

namespace OMA.S_mo_146285

/-- For every `n ≥ 1`: `Σ_{k<n} 1/((n-k) C(n,k)) = (1/n) Σ_{k<n} 1/C(n-1,k)` and
`Σ_{k<n} 1/((n-k) C(n,k)) = (1/2^n) Σ_{k=1}^{n} 2^k/k`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / n * ∑ k ∈ Finset.range n, (1 : ℚ) / ((n - 1).choose k)) ∧
    (∑ k ∈ Finset.range n, (1 : ℚ) / (((n - k : ℕ) : ℚ) * (n.choose k : ℚ))
      = 1 / 2 ^ n * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / k) := by
  sorry

end OMA.S_mo_146285
