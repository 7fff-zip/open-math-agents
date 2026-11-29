import Mathlib

/-!
# OEIS A159629: slowest increasing sequence starting at 4 with A002828(a(n)) = A002828(n)

Source: https://oeis.org/A159629
Credit: @max-otc

Conjecture: for every m > 2 there is an index N such that the minimal increasing recursive sequence S_m
beginning with m^2, subject to A002828(S_m(n)) = A002828(n), coincides with a(n) for all n > N.
Conventions: sequences are indexed from n = 1. In Lean, `seq s k` is the term with index k+1, so
`seq s (n-1)` is the term with index n. The recursion is S(n+1) = min {l > S(n) : A002828(l) = A002828(n+1)}.
-/

namespace OMA.S_oeis_a159629

/-- A002828: least number of squares summing to n. -/
noncomputable def c (n : ℕ) : ℕ := sInf {k : ℕ | ∃ f : Fin k → ℕ, ∑ i, (f i) ^ 2 = n}

/-- The slowest increasing sequence starting at s; `seq s k` is the term with index k+1. -/
noncomputable def seq (s : ℕ) : ℕ → ℕ
  | 0 => s
  | k + 1 => sInf {l : ℕ | seq s k < l ∧ c l = c (k + 2)}

theorem main : ∀ m : ℕ, 2 < m → ∃ N : ℕ, ∀ n : ℕ, N < n →
    seq (m ^ 2) (n - 1) = seq 4 (n - 1) := by
  sorry

end OMA.S_oeis_a159629
