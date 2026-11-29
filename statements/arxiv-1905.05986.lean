import Mathlib

/-!
# Edge disjoint caterpillar realizations of tree degree sequences without common leaves

Source: https://arxiv.org/abs/1905.05986
Credit: Sudharsan Rajendiran

A tree degree sequence of length `n` is a list of `n` positive integers summing to `2n - 2`. A
`k × n` tree degree matrix `D` (each row a tree degree sequence) has no common leaves if every vertex
(column) is a leaf (has a `1`) in at most one row. Conjecture 1 of the paper (Edge Disjoint
Caterpillar Realizations) states that every tree degree matrix without common leaves has a
caterpillar realization: there are pairwise edge disjoint caterpillars `T_1, ..., T_k` on the common
labeled vertex set `{1, ..., n}` such that vertex `j` has degree `D i j` in `T_i`. (In particular
the degree sequences have edge disjoint realizations, as stated in the abstract.) The authors prove
it for `k ≤ 4` and for `n ≥ max(22k - 11, 396)`.

Conventions: vertices are `Fin n`, rows are indexed by `Fin k`. The row-sum condition
`∑ j, D i j = 2n - 2` is written `∑ j, D i j + 2 = 2 * n`. A caterpillar is a tree whose non-leaf
vertices (those of degree at least 2) form a path; we state this as: the graph is a tree and some
path of it passes through every vertex of degree at least 2 (for a tree this is equivalent, since
the non-leaf vertices span a subtree). Degrees are `(T.neighborSet v).ncard`.
-/

namespace OMA.S_arxiv_1905_05986

/-- The degree of `v` in a graph on `Fin n`. -/
noncomputable def deg {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (T.neighborSet v).ncard

/-- A caterpillar: a tree in which some path contains every vertex of degree at least 2. -/
def IsCaterpillar {n : ℕ} (T : SimpleGraph (Fin n)) : Prop :=
  T.IsTree ∧ ∃ (u w : Fin n) (p : T.Walk u w), p.IsPath ∧ ∀ v, 2 ≤ deg T v → v ∈ p.support

theorem main :
    ∀ (n k : ℕ) (D : Fin k → Fin n → ℕ), (∀ i j, 0 < D i j) →
      (∀ i, ∑ j, D i j + 2 = 2 * n) →
      (∀ (j : Fin n) (i l : Fin k), D i j = 1 → D l j = 1 → i = l) →
      ∃ T : Fin k → SimpleGraph (Fin n), (∀ i, IsCaterpillar (T i)) ∧
        (∀ i j, deg (T i) j = D i j) ∧
        ∀ i l, i ≠ l → Disjoint (T i).edgeSet (T l).edgeSet := by
  sorry

end OMA.S_arxiv_1905_05986
