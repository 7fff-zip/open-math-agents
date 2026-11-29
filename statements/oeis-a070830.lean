import Mathlib

/-!
# OEIS A070830: Number of wide partitions of n

Source: https://oeis.org/A070830
Credit: Sudharsan Rajendiran

A070830(n) counts the wide partitions of `n`. The entry notes (N. J. A. Sloane, Nov 21 2013) that
the Wide Partition Conjecture (Chow, Fan, Goemans and Vondrak, Wide partitions, Latin tableaux and
Rota's basis conjecture, Adv. Appl. Math. 31 (2003), conjecture attributed there to Taylor and Chow)
is still unsolved. We state that conjecture: an integer partition `λ` is wide if and only if there
is a tableau of shape `λ` whose `i`-th row consists exactly of the integers `1, ..., λ_i` and whose
columns have pairwise distinct entries.

Conventions (following Chow et al.):
* a subpartition of `λ` is a submultiset `μ` of the multiset of parts of `λ`;
* `λ` is wide if every subpartition `μ` dominates its conjugate `μ'`. Since the sum of the first `k`
  parts of `μ'` is `Σ_{p ∈ μ} min p k`, and the sum of the `k` largest parts of `μ` is the largest
  sum of at most `k` of its parts, `μ ≥ μ'` in dominance order means: for every `k` there is a
  submultiset `ν ≤ μ` with at most `k` elements and `Σ_{p ∈ μ} min p k ≤ Σ ν`;
* a tableau of shape `λ` is given by row lengths `l : Fin r → ℕ`, weakly decreasing, whose multiset
  is the multiset of parts of `λ`, and entries `T i j` for the cells `j < l i` of row `i`
  (columns are indexed by `j`, left-justified, as in a Young diagram).
-/

namespace OMA.S_oeis_a070830

/-- The sum of the first `k` parts of the conjugate of `μ`: `Σ_{p ∈ μ} min p k`. -/
def conjPartialSum (μ : Multiset ℕ) (k : ℕ) : ℕ :=
  (μ.map fun p => min p k).sum

/-- `μ` dominates its conjugate `μ'`: for every `k`, the sum of the `k` largest parts of `μ`
(the largest sum of at most `k` parts) is at least the sum of the first `k` parts of `μ'`. -/
def DominatesConj (μ : Multiset ℕ) : Prop :=
  ∀ k : ℕ, ∃ ν ≤ μ, Multiset.card ν ≤ k ∧ conjPartialSum μ k ≤ ν.sum

/-- A partition (given by its multiset of parts) is wide if every subpartition dominates its
conjugate. -/
def IsWide (lam : Multiset ℕ) : Prop :=
  ∀ μ ≤ lam, DominatesConj μ

/-- A partition (given by its multiset of parts) is Latin if there is a tableau of its shape whose
`i`-th row contains exactly the integers `1, ..., l i` and whose columns have distinct entries. -/
def IsLatin (lam : Multiset ℕ) : Prop :=
  ∃ (r : ℕ) (l : Fin r → ℕ) (T : Fin r → ℕ → ℕ), Antitone l ∧
    Multiset.map l Finset.univ.val = lam ∧
    (∀ i, (Finset.range (l i)).image (T i) = Finset.Icc 1 (l i)) ∧
    ∀ i i' : Fin r, ∀ j : ℕ, i ≠ i' → j < l i → j < l i' → T i j ≠ T i' j

/-- The Wide Partition Conjecture: a partition is wide if and only if it is Latin. -/
theorem main : ∀ (n : ℕ) (p : Nat.Partition n), IsWide p.parts ↔ IsLatin p.parts := by
  sorry

end OMA.S_oeis_a070830
