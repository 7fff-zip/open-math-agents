import Mathlib

/-!
# OEIS A329573: twelve primes among pairwise sums of any 7 consecutive terms (positive variant)

Source: https://oeis.org/A329573
Credit: Sudharsan Rajendiran

A329573 is the lexicographically earliest sequence of distinct positive integers such that, for
all `n ≥ 1`, exactly 12 of the 21 sums `a(n+i) + a(n+j)` with `0 ≤ i < j < 7` are prime (counted
with multiplicity). Eric Angelini and M. F. Hasler conjecture (2019) that it is a permutation of the
positive integers; we state that conjecture.

Conventions: candidate sequences are `f : ℕ → ℕ` with `f i` standing for the term with index
`i + 1`. A sequence is valid if it is injective, has positive values, and every window
`f n, ..., f (n+6)` has exactly twelve prime pairwise sums. Lexicographically earliest is encoded
literally (as in the approved A329425 statement): a finite list `l` is extendable if some valid
sequence starts with `l`, and each term is the least value keeping the prefix extendable. `a n`
uses the OEIS offset 1, and the permutation claim is `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.
-/

namespace OMA.S_oeis_a329573

/-- The number of pairs `i < j` in `Fin 7` with `f (n + i) + f (n + j)` prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f` has distinct positive terms and every 7 consecutive terms have exactly twelve prime
pairwise sums. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ (∀ n, 0 < f n) ∧ ∀ n, primeSums f n = 12

/-- The list `l` (read as `a(1), a(2), ...`) is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(1), ..., a(k)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329573(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a329573
