import Mathlib

/-!
# OEIS A329412: Exactly two prime pairwise sums among any four consecutive terms

Source: https://oeis.org/A329412
Credit: Sudharsan Rajendiran

A329412 (offset 1) is the lexicographically earliest sequence of distinct positive numbers such that
among the pairwise sums of any four consecutive terms there are exactly two prime sums. M. F. Hasler
(Nov 15 2019) conjectured that it is a permutation of the positive integers. We state this as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`.

Conventions: as in the PARI program of the entry, the sequence is built greedily: the first three
terms are the least unused positive integers, and each later term is the least unused positive
integer `m` such that the four terms ending at `m` have exactly two prime sums among their six
pairwise sums (sums over pairs of positions). `tab N` is the list of the first `N` terms. The
definition reproduces all listed data of A329412 (checked numerically).
-/

namespace OMA.S_oeis_a329412

/-- The number of prime sums among the six pairwise sums of `w, x, y, z`. -/
def primeSums (w x y z : ℕ) : ℕ :=
  ((([w + x, w + y, w + z, x + y, x + z, y + z] : List ℕ).filter (fun s => decide s.Prime))).length

/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 3 then sInf {m : ℕ | 1 ≤ m ∧ m ∉ l}
  else sInf {m : ℕ | 1 ≤ m ∧ m ∉ l ∧
    primeSums (l.getD (l.length - 3) 0) (l.getD (l.length - 2) 0) (l.getD (l.length - 1) 0) m = 2}

/-- The list of the first `N` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | N + 1 => tab N ++ [next (tab N)]

/-- A329412(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a329412
