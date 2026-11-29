import Mathlib

/-!
# OEIS A268790: magic sums of 3 X 3 magic squares composed of primes

Source: https://oeis.org/A268790
Credit: Sudharsan Rajendiran

A268790 lists the magic sums of 3 X 3 magic squares whose nine entries are distinct primes.
Robert Israel (Feb 16 2016) observed that all terms are 3 times odd primes and conjectured that
`3 * p` is a term for every prime `p > 859` (verified for all primes below 100000).

We state: for every prime `p > 859` there is a 3 X 3 magic square of nine distinct primes with
magic sum `3 * p`.

Conventions: a square is `M : Fin 3 → Fin 3 → ℕ`; it is magic with sum `s` if every row, every
column and both main diagonals sum to `s`; the entries are pairwise distinct, i.e. the map
`(i, j) ↦ M i j` is injective; every entry is prime.
-/

namespace OMA.S_oeis_a268790

/-- `M` is a 3 X 3 magic square of distinct primes with magic sum `s`. -/
def IsPrimeMagic (M : Fin 3 → Fin 3 → ℕ) (s : ℕ) : Prop :=
  Function.Injective (fun ij : Fin 3 × Fin 3 => M ij.1 ij.2) ∧
  (∀ i j, (M i j).Prime) ∧
  (∀ i, ∑ j, M i j = s) ∧
  (∀ j, ∑ i, M i j = s) ∧
  ∑ i, M i i = s ∧
  ∑ i : Fin 3, M i (Fin.rev i) = s

/-- Conjecture (R. Israel): for every prime `p > 859`, `3 * p` is the magic sum of a 3 X 3 magic
square of distinct primes. -/
theorem main : ∀ p : ℕ, p.Prime → 859 < p → ∃ M : Fin 3 → Fin 3 → ℕ, IsPrimeMagic M (3 * p) := by
  sorry

end OMA.S_oeis_a268790
