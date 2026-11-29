import Mathlib

/-!
# A107861: number of distinct subset sums of the n-th roots of unity

Source: https://oeis.org/A107861
Credit: @max-otc

Claim: (1) for prime n, a(n) = 2^n - 1; (2) for n ≥ 1, a(2^n) = 3^(2^(n-1)); (3) for n ≥ 1, n divides a(n) - 1.
Convention: offset 1; a(n) is the number of distinct complex values of sums over subsets of {exp(2πik/n) : 0 ≤ k < n}.
Not stated here: the vague remark that David W. Wilson's conjectured formula for A103314 may also apply to this sequence.
-/

namespace OMA.S_oeis_a107861

open Complex

/-- Number of distinct sums of subsets of the n-th roots of unity. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Set.range (fun S : Finset (Fin n) =>
    ∑ k ∈ S, Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / n))).ncard

theorem main :
    (∀ p : ℕ, p.Prime → a p = 2 ^ p - 1) ∧
    (∀ n : ℕ, 1 ≤ n → a (2 ^ n) = 3 ^ (2 ^ (n - 1))) ∧
    (∀ n : ℕ, 1 ≤ n → n ∣ a n - 1) := by
  sorry

end OMA.S_oeis_a107861
