import Mathlib

/-!
# A291139: primes of the form `floor(k^(3/2))`

Source: https://oeis.org/A291139
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A291139 (offset 1) lists the primes of the form `floor(k^(3/2))` for some integer `k`:
2, 5, 11, 31, 41, 89, 103, 181, 281, 311, 353, 419, 769, ... For instance
`floor(2^(3/2)) = 2`, `floor(3^(3/2)) = 5` and `floor(5^(3/2)) = 11`. It is not known whether
the sequence is infinite.

Conjecture (Charles R Greathouse IV, Oct 14 2017): `a(n) ~ (1.5 n log n)^1.5`.

Formalization notes:
* `floor(k^(3/2))` is the integer square root of `k^3`, written `Nat.sqrt (k ^ 3)`.
* `a n` for `n >= 1` is `Nat.nth` of the membership predicate at index `n - 1`. The exponent
  1.5 is `3/2`.
* The companion estimate of the same comment (about `x^(2/3)/log x` terms up to `x`) is not
  stated separately.
-/

namespace OMA.S_oeis_a291139

/-- `p` is a prime of the form `⌊k^(3/2)⌋`. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, p = Nat.sqrt (k ^ 3)

/-- A291139(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth InSeq (n - 1)

/-- `a(n) ~ (1.5 n log n)^1.5`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => ((3 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ)) ^ ((3 : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a291139
