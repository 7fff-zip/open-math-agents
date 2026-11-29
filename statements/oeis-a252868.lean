import Mathlib

/-!
# OEIS A252868: the squarefree version of A252867 is a permutation of the squarefree numbers

Source: https://oeis.org/A252868
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A252868 (offset 1): `a(n) = n` if `n ≤ 3`, otherwise the first squarefree number not occurring
earlier having at least one common factor with `a(n-2)`, but none with `a(n-1)`; the squarefree
numbers are ordered by their occurrence in A019565. Data: `1, 2, 3, 10, 21, 5, 6, 35, 22, 15, …`.
The entry states: this is a permutation of the squarefree numbers (N. J. A. Sloane: at present
only a conjecture).

Conventions:
* A019565 lists the squarefree numbers as `A019565(s) = ∏_{i : bit i of s is 1} prime(i+1)`.
  Its inverse on squarefree `m` is `index m = ∑_{p ∣ m prime} 2^(π(p) - 1)`, where `π(p) - 1` is
  `Nat.count Nat.Prime p` (the number of primes below `p`). "First in the order of occurrence
  in A019565" means: least `index`. `index` is injective on squarefree numbers, so the choice
  is unique.
* "At least one common factor with `x`" means `¬ Nat.Coprime m x`; "none with `y`" means
  `Nat.Coprime m y`.
* The squarefree numbers are `{m | Squarefree m}` (this includes `1` and excludes `0`).
* The sequence is `a : ℕ → ℕ` with offset 1 (`a 0` is ignored), specified relationally. It is
  determined by recursion on `n`, granted that a candidate exists at every step, which the
  source takes for granted. "A permutation of the squarefree numbers" means that `a` is
  injective on `n ≥ 1` with image exactly the squarefree numbers.
-/

namespace OMA.S_oeis_a252868

/-- Position of a squarefree number in A019565: `∑_{p ∣ m} 2^(number of primes below p)`. -/
def index (m : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors, 2 ^ Nat.count Nat.Prime p

/-- Admissible values for `a n` (`n ≥ 4`): squarefree, unused, sharing a factor with
`a (n-2)` and coprime to `a (n-1)`. -/
def Candidate (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  Squarefree m ∧ (∀ j, 1 ≤ j → j < n → a j ≠ m) ∧
    ¬ Nat.Coprime m (a (n - 2)) ∧ Nat.Coprime m (a (n - 1))

/-- `a` satisfies the defining rule of A252868 (offset 1). -/
def IsA252868 (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ 3 → a n = n) ∧
    ∀ n, 4 ≤ n → Candidate a n (a n) ∧ ∀ m, Candidate a n m → index (a n) ≤ index m

/-- A252868 is a permutation of the squarefree numbers. -/
theorem main : ∀ a : ℕ → ℕ, IsA252868 a →
    Set.InjOn a {n | 1 ≤ n} ∧ a '' {n | 1 ≤ n} = {m | Squarefree m} := by
  sorry

end OMA.S_oeis_a252868
