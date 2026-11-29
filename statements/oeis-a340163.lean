import Mathlib

/-!
# A340163: the threshold in a generalized Ramanujan root inequality

Source: https://oeis.org/A340163
Credit: @luciusacarr

The entry defines, for n ≥ 1, a(n) = the smallest integer k such that for all m ≥ k:

  m^(1/n) + (m+1)^(1/n) ≥ (2^n*m + 2^(n-1) - 1)^(1/n)

(data 0, 0, 1, 2, 3, 7, 14, 28, ...), and records the conjecture: For k>1, a(n) <= ceiling(2^(k-3)).

Reading of the source:
* The letter k in the conjecture is the index n of the sequence (the entry's only parameter; the
  data satisfy a(n) ≤ ceiling(2^(n-3)) for every listed n ≥ 2, e.g. a(4) = 2 ≤ 2, a(6) = 7 ≤ 8,
  a(25) = 4026532 ≤ 2^22). So the claim is: for every n > 1, a(n) ≤ ceiling(2^(n-3)). For n = 2 the
  bound is ceiling(1/2) = 1, so `2^(n-3)` is a real power with integer exponent.
* The roots are real n-th roots of nonnegative reals, `Real.rpow` with exponent 1/n. The variables
  k and m range over the nonnegative integers (the roots of negative m are not real; the data
  start with a(1) = a(2) = 0). a(n) is the infimum of the set of admissible thresholds k; for each
  n > 1 the claim implies that set is nonempty.
-/

namespace OMA.S_oeis_a340163

/-- The inequality m^(1/n) + (m+1)^(1/n) ≥ (2^n*m + 2^(n-1) - 1)^(1/n). -/
def Ineq (n m : ℕ) : Prop :=
  (m : ℝ) ^ ((1 : ℝ) / n) + ((m : ℝ) + 1) ^ ((1 : ℝ) / n) ≥
    ((2 : ℝ) ^ n * m + 2 ^ (n - 1) - 1) ^ ((1 : ℝ) / n)

/-- a(n): the smallest k such that the inequality holds for all m ≥ k. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | ∀ m : ℕ, k ≤ m → Ineq n m}

theorem main : ∀ n : ℕ, 1 < n → a n ≤ ⌈(2 : ℝ) ^ ((n : ℤ) - 3)⌉₊ := by
  sorry

end OMA.S_oeis_a340163
