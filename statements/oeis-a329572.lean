import Mathlib

/-!
# OEIS A329572: twelve primes among pairwise sums of any 7 consecutive terms (nonnegative variant)

Source: https://oeis.org/A329572
Credit: Sudharsan Rajendiran

A329572 is the lexicographically earliest sequence of distinct nonnegative integers such that, for
all `n ≥ 0`, exactly 12 of the 21 sums `a(n+i) + a(n+j)` with `0 ≤ i < j < 7` are prime (counted
with multiplicity). Eric Angelini and M. F. Hasler conjecture (2019) that it is a permutation of the
nonnegative integers; we state that conjecture.

Conventions: sequences are `f : ℕ → ℕ` indexed from 0 (offset 0). A sequence is valid if it is
injective and every window `f n, ..., f (n+6)` has exactly twelve prime pairwise sums.
Lexicographically earliest is encoded literally (as in the approved A329425 statement): a finite
list `l` is extendable if some valid sequence starts with `l`, and each term is the least value
keeping the prefix extendable. The permutation claim is `Function.Bijective a`.
-/

namespace OMA.S_oeis_a329572

/-- The number of pairs `i < j` in `Fin 7` with `f (n + i) + f (n + j)` prime. -/
def primeSums (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 7 × Fin 7)).filter
    (fun p => p.1 < p.2 ∧ (f (n + p.1) + f (n + p.2)).Prime)).card

/-- `f` has distinct terms and every 7 consecutive terms have exactly twelve prime pairwise
sums. -/
def Valid (f : ℕ → ℕ) : Prop :=
  Function.Injective f ∧ ∀ n, primeSums f n = 12

/-- The list `l` (read as `a(0), a(1), ...`) is the beginning of some valid sequence. -/
def Extendable (l : List ℕ) : Prop :=
  ∃ f : ℕ → ℕ, Valid f ∧ ∀ i < l.length, f i = l.getD i 0

/-- `terms k` = `[a(0), ..., a(k-1)]`: each term is the least value keeping the prefix
extendable. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [sInf {m : ℕ | Extendable (terms k ++ [m])}]

/-- A329572(n). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n + 1)).getD n 0

theorem main : Function.Bijective a := by
  sorry

end OMA.S_oeis_a329572
