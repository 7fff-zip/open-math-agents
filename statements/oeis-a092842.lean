import Mathlib

/-!
# OEIS A092842: Inverse of the prime-product rearrangement A073666

Source: https://oeis.org/A092842
Credit: Sudharsan Rajendiran

A073666 is the rearrangement of the natural numbers with `b(1) = 1` and, for `x > 1`, `b(x)` the least
positive integer not yet used such that `b(x - 1) b(x) + 1` is prime. A092842(n) is the solution `x`
of `b(x) = n` (unique, since the terms of A073666 are distinct). Farideh Firoozbakht conjectured
(Apr 15 2004) that this sequence is infinite, i.e. that A092842(n) exists for every `n`: every
positive integer occurs in A073666. We state: for every `n ≥ 1` there is `x ≥ 1` with `b(x) = n`.

Conventions: `pre k` is the list `[b(1), ..., b(k + 1)]`, built by structural recursion; the next
term is `sInf` of the set of admissible values (nonempty by Dirichlet's theorem, so `sInf` is the
least one); `b x = (pre (x - 1)).getD (x - 1) 0` for `x ≥ 1`.
-/

namespace OMA.S_oeis_a092842

/-- The first `k + 1` terms `[b(1), ..., b(k + 1)]` of A073666. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => [1]
  | k + 1 =>
    pre k ++ [sInf {m : ℕ | 0 < m ∧ m ∉ pre k ∧ ((pre k).getLastD 1 * m + 1).Prime}]

/-- A073666(x) for `x ≥ 1`. -/
noncomputable def b (x : ℕ) : ℕ := (pre (x - 1)).getD (x - 1) 0

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 1 ≤ x ∧ b x = n := by
  sorry

end OMA.S_oeis_a092842
