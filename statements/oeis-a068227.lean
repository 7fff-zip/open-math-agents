import Mathlib
/-
# A068227: genity sequence of the primes

Source: https://oeis.org/A068227

For the `n`-th prime `p`, the genity value is
`g(p) = ((p mod 4) + (p mod 6)) / 2`, which lies in `{1, 2, 3, 4}` and
depends only on `p` modulo `12`.  Dickson's conjecture implies that
every finite sequence of values from `{1, 2, 3, 4}` occurs infinitely
often among these values.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that pattern conjecture: every finite pattern with entries in
`{1, 2, 3, 4}` has infinitely many starting positions in the genity
sequence.  An independent sieve computation reproduced all `10000`
published terms exactly; all `4 ^ L` patterns of length `L` occurred
among the first `300000` primes for `L <= 4`, and among the first
`1000000` primes for `L <= 6`.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a068227

/-- The `n`-th prime number (so `nthPrime 1 = 2`). -/
noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- The genity value `((p mod 4) + (p mod 6)) / 2` of a prime. -/
def genity (p : ℕ) : ℕ := (p % 4 + p % 6) / 2

/-- Conjecture: every finite sequence of values in `{1, 2, 3, 4}`
occurs infinitely often as consecutive terms of the genity sequence. -/
theorem main :
    ∀ (k : ℕ) (f : Fin k → ℕ),
      (∀ i : Fin k, f i = 1 ∨ f i = 2 ∨ f i = 3 ∨ f i = 4) →
      Set.Infinite {m : ℕ | 1 ≤ m ∧
        ∀ i : Fin k, genity (nthPrime (m + i.val)) = f i} := by
  sorry

end OMA.S_oeis_a068227
