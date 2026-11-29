import Mathlib

/-!
# Record values in two-term prime progressions

Source: https://oeis.org/A190423
Credit: @stoyanov-x

For a prime `p`, consider the least `k` for which `p + k` and `p + 2k` are
both prime. OEIS A190423 lists the primes `p` at which this least value sets a
new record as `p` runs through the primes. The source conjectures that the
record-setting sequence is infinite.
-/

namespace OMA.S_oeis_a190423

/-- `k` gives a two-term arithmetic progression of primes beginning at `p`. -/
def works (p k : ℕ) : Prop :=
  1 ≤ k ∧ (p + k).Prime ∧ (p + 2 * k).Prime

/-- `k` is the least value that works for `p`. -/
def leastWorks (p k : ℕ) : Prop :=
  works p k ∧ ∀ j : ℕ, j < k → ¬ works p j

/-- Every smaller prime has some working value below `k`. -/
def improvesBelow (p k : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q < p → ∃ j : ℕ, j < k ∧ works q j

/-- `p` sets a new record for the least working value. Primes with no working
value impose no condition, so this predicate does not assume an unproved
existence statement. -/
def isRecord (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, leastWorks p k ∧ improvesBelow p k

/-- **OEIS A190423 conjecture.** Infinitely many primes set new records. -/
theorem main : Set.Infinite {p : ℕ | isRecord p} := by
  sorry

end OMA.S_oeis_a190423
