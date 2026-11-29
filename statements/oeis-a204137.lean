import Mathlib

/-!
# OEIS A204137: absolute-difference triangle over a greedy row of primes with all entries distinct

Source: https://oeis.org/A204137
Credit: Sudharsan Rajendiran

A204137 is the triangle `T(r+1,c) = |T(r,c) - T(r,c+1)|` of positive integers such that `T(r,c)` is
prime iff `r = 1`, and no number occurs twice. For each `n > 0`, `T(1,n) = A203985(n)` is the smallest
prime such that the constraints are satisfied for `r + c ≤ n + 1`. It is conjectured (OEIS entry)
that the first row of the table is a permutation of the primes and that the whole table is a
permutation of the positive integers.

Conventions: rows and columns are 0-indexed here (`r = 0` is the first row). `tab R r c` is the
difference triangle over a first row `R : ℕ → ℕ`. `Valid L` says that for the first row given by the
list `L` (of length `n`, padded with `0`), all entries with `r + c < n` are positive, are prime iff
`r = 0`, and are pairwise distinct. The first row is built greedily: `row n` is the least prime `p`
such that `Valid` holds after appending `p` to the previous `n` row entries.
-/

namespace OMA.S_oeis_a204137

/-- The absolute-difference triangle over the first row `R`. -/
def tab (R : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, c => R c
  | r + 1, c => Int.natAbs ((tab R r c : ℤ) - tab R r (c + 1))

/-- The constraints for the antidiagonals determined by the first-row prefix `L`. -/
def Valid (L : List ℕ) : Prop :=
  (∀ r c, r + c < L.length →
      0 < tab (fun i => L.getD i 0) r c ∧ ((tab (fun i => L.getD i 0) r c).Prime ↔ r = 0)) ∧
  ∀ r c r' c', r + c < L.length → r' + c' < L.length →
      tab (fun i => L.getD i 0) r c = tab (fun i => L.getD i 0) r' c' → r = r' ∧ c = c'

/-- The first `n` entries of the first row (A203985), built greedily. -/
noncomputable def rowList : ℕ → List ℕ
  | 0 => []
  | n + 1 => rowList n ++ [sInf {p : ℕ | p.Prime ∧ Valid (rowList n ++ [p])}]

/-- The first row: `row c = T(1, c+1) = A203985(c+1)`. -/
noncomputable def row (c : ℕ) : ℕ :=
  (rowList (c + 1)).getLastD 0

/-- The table A204137 (0-indexed): `T r c`. -/
noncomputable def T (r c : ℕ) : ℕ :=
  tab row r c

/-- Conjecture: the first row is a permutation of the primes and the whole table is a permutation
of the positive integers (injectivity holds by construction; we state surjectivity). -/
theorem main :
    (∀ p : ℕ, p.Prime → ∃ c, row c = p) ∧ (∀ m : ℕ, 0 < m → ∃ r c, T r c = m) := by
  sorry

end OMA.S_oeis_a204137
