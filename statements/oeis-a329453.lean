import Mathlib

/-!
# OEIS A329453: exactly two primes among the pairwise sums of any five consecutive terms

Source: https://oeis.org/A329453
Credit: Sudharsan Rajendiran

A329453 is the lexicographically earliest sequence of distinct nonnegative integers such that for
every `n ≥ 0` there are exactly two primes in `{a(n+i) + a(n+j) : 0 ≤ i < j ≤ 4}`, that is, exactly
two primes among the 10 pairwise sums of any five consecutive terms (offset 0). The OEIS entry
(Eric Angelini and M. F. Hasler, November 2019) conjectures that it is a permutation of the
nonnegative integers.

Conventions: sequences are `f : ℕ → ℕ` indexed from 0. `Good f` says that `f` is an infinite
sequence of distinct terms in which every window of five consecutive terms has exactly two pairs
`i < j` with prime sum. Lexicographically earliest is realised greedily: `terms k = [a(0), ...,
a(k-1)]` and `a(k)` is the least `v` such that some good sequence extends `terms k` with `f k = v`.
The definition reproduces the listed data (checked numerically by a lexicographic depth-first
search). The conjecture is stated as `Function.Bijective a`.
-/

namespace OMA.S_oeis_a329453

/-- The number of pairs `0 ≤ i < j ≤ 4` with `f (n + i) + f (n + j)` prime. -/
def primePairs (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f` is an infinite sequence of distinct nonnegative integers in which every five consecutive
terms have exactly two prime pairwise sums. -/
def Good (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primePairs f n = 2

/-- `terms k = [a(0), ..., a(k-1)]`, built by the lexicographically earliest choice. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++
      [sInf {v | ∃ f, Good f ∧ (∀ i < k, f i = (terms k).getD i 0) ∧ f k = v}]

/-- A329453(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329453
