import Mathlib

/-!
# OEIS A269458: primes where the counts of negabinary evil and odious primes are equal

Source: https://oeis.org/A269458
Credit: Sudharsan Rajendiran

A269458 lists the primes `p` such that the number of negabinary evil primes not exceeding `p` equals
the number of negabinary odious primes not exceeding `p`: `3, 53, 61, 71, 89, 101, 107, 7121, ...`.
A prime is negabinary evil (A268272) if its base `-2` representation has an even number of digits
`1`, and negabinary odious (A268273) otherwise. Vladimir Shevelev conjectured (Feb 2016) that the
sequence is infinite.

Conventions: the number of digits `1` in the negabinary representation of `n` is computed by the
digit recursion `n = r + (-2) * n'` with digit `r = n mod 2 ∈ {0, 1}` and next value `n' = -(n - r)/2`, run with
fuel `2n + 2` (more than enough for the recursion to reach `0`).
-/

namespace OMA.S_oeis_a269458

/-- Number of digits `1` produced by `f` steps of the negabinary digit recursion starting at `n`. -/
def nbOnes : ℕ → ℤ → ℕ
  | 0, _ => 0
  | f + 1, n => (n % 2).toNat + nbOnes f (-((n - n % 2) / 2))

/-- The number of digits `1` in the negabinary (base `-2`) representation of `n`. -/
def nbWeight (n : ℕ) : ℕ :=
  nbOnes (2 * n + 2) n

/-- The number of negabinary evil primes `≤ p`. -/
def evilCount (p : ℕ) : ℕ :=
  ((Finset.range (p + 1)).filter (fun q => q.Prime ∧ Even (nbWeight q))).card

/-- The number of negabinary odious primes `≤ p`. -/
def odiousCount (p : ℕ) : ℕ :=
  ((Finset.range (p + 1)).filter (fun q => q.Prime ∧ ¬ Even (nbWeight q))).card

theorem main : Set.Infinite {p : ℕ | p.Prime ∧ evilCount p = odiousCount p} := by
  sorry

end OMA.S_oeis_a269458
