import Mathlib

/-!
# OEIS A213014: zeros following the initial 1 in the n-th absolute difference of primes

Source: https://oeis.org/A213014
Credit: Sudharsan Rajendiran

A213014(n) (offset 1) is the number of zeros following the initial 1 in the `n`-th row of iterated
absolute differences of the primes (row 0 is `2, 3, 5, 7, 11, ...`, row `n+1` lists the absolute
differences of consecutive terms of row `n`; tables A036261/A036262). The entry notes
(M. F. Hasler) that Gilbreath's conjecture would be violated if the initial 1 were not always
followed by some number (`≥ 0`) of zeros and then a 2 as the first term `> 1`. We state this
conjectured shape, which makes A213014 well defined: for every `n ≥ 1`, row `n` starts with 1,
and after it comes a (possibly empty) run of zeros followed by a 2.

Conventions: rows are indexed by `i : ℕ` from 0; `Nat.nth Nat.Prime i` is the `i`-th prime
(0-indexed, so it is 2 for `i = 0`); the absolute difference of naturals is `Nat.dist`.
-/

namespace OMA.S_oeis_a213014

/-- `d n i`: the `i`-th term (0-indexed) of the `n`-th iterated absolute difference of the primes. -/
noncomputable def d : ℕ → ℕ → ℕ
  | 0, i => Nat.nth Nat.Prime i
  | n + 1, i => Nat.dist (d n (i + 1)) (d n i)

/-- For every `n ≥ 1`, row `n` is `1, 0, ..., 0, 2, ...` (a possibly empty run of zeros after the
initial 1, then a 2). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      d n 0 = 1 ∧ ∃ j : ℕ, 1 ≤ j ∧ (∀ i, 1 ≤ i → i < j → d n i = 0) ∧ d n j = 2 := by
  sorry

end OMA.S_oeis_a213014
