import Mathlib

/-!
# OEIS A088252: primes 1 + d, ..., 1 + n d in arithmetic progression starting at 1

Source: https://oeis.org/A088252
Credit: Sudharsan Rajendiran

Row `n` of the triangle behind A088252 (offset 1) is the smallest set of `n` primes that are the
2nd to `(n+1)`th terms of an arithmetic progression with first term `1`, i.e. `1 + d, 1 + 2d, ...,
1 + n d` for the least common difference `d` (for example `331, 661, 991, 1321` for `n = 4`); the
sequence is the leading diagonal `1 + n d`. The comments record the conjectures:
(1) the sequence is infinite, i.e. for every `n ≥ 1` such a progression exists;
(2) for every `n` there are infinitely many such arithmetic progressions.

Reading chosen for (2): in the context of the triangle, an arithmetic progression with `n`
successive primes is read as one with first term `1` whose next `n` terms are all prime, so (2)
says that for every `n ≥ 1` the set of common differences `d` with `1 + k d` prime for all
`1 ≤ k ≤ n` is infinite. We state both conjectures as a conjunction.
-/

namespace OMA.S_oeis_a088252

/-- `d` is a valid common difference for row `n`: the terms `1 + k d`, `1 ≤ k ≤ n`, are all
prime. -/
def Good (n d : ℕ) : Prop := ∀ k : ℕ, 1 ≤ k → k ≤ n → (1 + k * d).Prime

/-- Conjectures (1) and (2): for every `n ≥ 1` a valid common difference exists, and there are
infinitely many of them. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ d : ℕ, Good n d) ∧
      (∀ n : ℕ, 1 ≤ n → Set.Infinite {d : ℕ | Good n d}) := by
  sorry

end OMA.S_oeis_a088252
