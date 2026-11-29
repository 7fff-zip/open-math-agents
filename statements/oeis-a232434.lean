import Mathlib

/-!
# OEIS A232434: Limit of rows in triangle A232433 when read in reverse order

Source: https://oeis.org/A232434
Credit: Sudharsan Rajendiran

A232433 is the triangle whose e.g.f. `A(x,q) = ∑ P_n(q) x^n / n!` satisfies
`A(x,q) = exp(∫ A(x,q) A(q x,q) dx)`, i.e. `A(0,q) = 1` and `d/dx A(x,q) = A(x,q)^2 A(q x,q)`.
Comparing coefficients of `x^n / n!` this is `P_0 = 1` and
`P_(n+1) = ∑_(i+j+k=n) n!/(i! j! k!) P_i P_j q^k P_k`; row `n` of the triangle lists the
coefficients of `P_n` (of degree `n(n-1)/2`). A232434 is the limit of the rows read in reverse
order: its `(m+1)`-st term (offset 1) is the eventual value of the coefficient of
`q^(n(n-1)/2 - m)` in `P_n`.

Wouter Meeussen conjectured (Apr 07 2014) that this limit equals the sum of `f(λ)` over all
partitions `λ` of `m`, where `f(∅) = 1` and `f(λ) = binomial(i+j, j) f(μ) f(ν)`, with `(i, j)` the
(1-based) row and column of a box of the Young diagram of `λ` maximizing `i + j`, `μ` the
diagram with the first `i` rows removed and `ν` the diagram with the first `j` columns removed.
The data index is shifted by one (the empty partition gives the first term `1`), so we state:
for every `m`, the coefficient of `q^(n(n-1)/2 - m)` in `P_n` is eventually equal to
`∑_(λ ⊢ m) f(λ)`. This includes the existence of the limit.

Conventions: a partition is a nonincreasing list of positive parts (row lengths). A maximizing box
is the end of a row; when several boxes attain the maximum we take the one in the lowest row
(largest `i`); taking the highest one instead gives the same values in our numerical checks.
`f` is computed with a fuel argument equal to the number of boxes, which is enough since both
`μ` and `ν` have fewer boxes than `λ`.
-/

namespace OMA.S_oeis_a232434

open Polynomial

/-- The list `[P_0, ..., P_n]` of row polynomials of A232433. -/
noncomputable def rows : ℕ → List (Polynomial ℕ)
  | 0 => [1]
  | n + 1 =>
    let L := rows n
    L ++ [∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ((Nat.choose n i * Nat.choose (n - i) j : ℕ) : Polynomial ℕ) *
        L.getD i 0 * L.getD j 0 * (X ^ (n - i - j) * L.getD (n - i - j) 0)]

/-- `P_n`, the generating polynomial of row `n` of A232433. -/
noncomputable def P (n : ℕ) : Polynomial ℕ := (rows n).getD n 0

/-- `i + λ_i` for the 1-based row index `i` of the partition `l`. -/
def score (l : List ℕ) (i : ℕ) : ℕ := i + l.getD (i - 1) 0

/-- The maximal value of `i + j` over the boxes `(i, j)` of `l`. -/
def maxScore (l : List ℕ) : ℕ := (Finset.Icc 1 l.length).sup (score l)

/-- The row `i` of the chosen box: the largest row whose end box maximizes `i + j`. -/
def bi (l : List ℕ) : ℕ :=
  ((Finset.Icc 1 l.length).filter (fun i => score l i = maxScore l)).sup id

/-- The column `j` of the chosen box (the end of row `bi l`). -/
def bj (l : List ℕ) : ℕ := l.getD (bi l - 1) 0

/-- The recursion for `f` with a fuel argument. -/
def fF : ℕ → List ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, l =>
    if l = [] then 1 else
      Nat.choose (bi l + bj l) (bj l) * fF fuel (l.drop (bi l)) *
        fF fuel ((l.map (fun p => p - bj l)).filter (fun p => 0 < p))

/-- Meeussen's weight `f(λ)` of a partition given by its nonincreasing list of parts. -/
def f (l : List ℕ) : ℕ := fF l.sum l

theorem main :
    ∀ m : ℕ, ∀ᶠ n in Filter.atTop,
      (P n).coeff (n * (n - 1) / 2 - m) =
        ∑ p : Nat.Partition m, f (p.parts.sort (· ≥ ·)) := by
  sorry

end OMA.S_oeis_a232434
