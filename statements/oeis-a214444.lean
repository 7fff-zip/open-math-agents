import Mathlib

/-!
# OEIS A214444: Arithmetic mean of next a(n) successive squares is prime

Source: https://oeis.org/A214444
Credit: Sudharsan Rajendiran

A214444 cuts the sequence of squares `0^2, 1^2, 2^2, ...` greedily into consecutive blocks: a(n) is
the least length `L ≥ 1` such that the arithmetic mean of the next `L` squares (starting right after
the previous block) is a prime (in particular an integer). A214451 is the same construction starting
from `1^2` (squares of positive integers). The entry conjectures that for some `k` and `x`,
`a(n) = A214451(n + x)` for all `n > k`.

Conventions: both sequences have offset 1. `S s L = s^2 + (s+1)^2 + ... + (s+L-1)^2`; the mean is
prime iff `L ∣ S s L` and `S s L / L` is prime. `start s0 n` is the first base of block `n + 1`. We
state the conjecture as: the two sequences agree from some index on, after a shift, i.e. there are
`k, m ≥ 1` with `a (k + i) = b (m + i)` for all `i` (equivalent to the stated form, allowing the shift
`x` to be any integer).
-/

namespace OMA.S_oeis_a214444

/-- Sum of the `L` consecutive squares `s^2, ..., (s+L-1)^2`. -/
def S (s L : ℕ) : ℕ := ∑ i ∈ Finset.range L, (s + i) ^ 2

/-- Least block length `L ≥ 1` starting at base `s` whose mean of squares is a prime. -/
noncomputable def len (s : ℕ) : ℕ :=
  sInf {L : ℕ | 0 < L ∧ L ∣ S s L ∧ (S s L / L).Prime}

/-- `start s0 n`: base of block `n + 1` when the blocks start at base `s0`. -/
noncomputable def start (s0 : ℕ) : ℕ → ℕ
  | 0 => s0
  | n + 1 => start s0 n + len (start s0 n)

/-- A214444(n) for `n ≥ 1`: blocks of squares starting at `0^2`. -/
noncomputable def a (n : ℕ) : ℕ := len (start 0 (n - 1))

/-- A214451(n) for `n ≥ 1`: blocks of squares starting at `1^2`. -/
noncomputable def b (n : ℕ) : ℕ := len (start 1 (n - 1))

theorem main : ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ ∀ i : ℕ, a (k + i) = b (m + i) := by
  sorry

end OMA.S_oeis_a214444
