import Mathlib

/-!
# Arc-disjoint hamiltonian paths in products of three directed cycles

Source: arXiv:2203.11017
Credit: @jarrettbranch

The paper shows that the Cartesian product of two directed cycles (of length at least two), and of
any four or more, has two arc-disjoint hamiltonian paths, *but some cases remain open for the
Cartesian product of three directed cycles.* The statement below is the three-cycle case in full.

Conventions:
* The product `C_a □ C_b □ C_c` has vertex set `ZMod a × ZMod b × ZMod c`, with an arc from `v` to
  `v + e_i` for each of the three unit vectors `e_i`.
* A hamiltonian path is a bijection `f : Fin N ≃ V` (`N = abc`) such that consecutive vertices are
  joined by an arc. Two such paths are arc-disjoint when no arc `(u, v)` is traversed by both.
* `main` states that the conclusion holds for all `a, b, c ≥ 2`.
-/

namespace OMA.S_arxiv_2203_11017

/-- The vertex set of `C_a □ C_b □ C_c`. -/
abbrev V (a b c : ℕ) := ZMod a × ZMod b × ZMod c

/-- `(u, v)` is an arc of `C_a □ C_b □ C_c`. -/
def Arc {a b c : ℕ} (u v : V a b c) : Prop :=
  v - u = (1, 0, 0) ∨ v - u = (0, 1, 0) ∨ v - u = (0, 0, 1)

/-- `f` is a hamiltonian path. -/
def IsHamPath {a b c : ℕ} (f : Fin (a * b * c) ≃ V a b c) : Prop :=
  ∀ i j : Fin (a * b * c), j.val = i.val + 1 → Arc (f i) (f j)

/-- The open case of arXiv:2203.11017: two arc-disjoint hamiltonian paths exist. -/
theorem main : ∀ a b c : ℕ, 2 ≤ a → 2 ≤ b → 2 ≤ c → ∃ f g : Fin (a * b * c) ≃ V a b c,
    IsHamPath f ∧ IsHamPath g ∧ ∀ i j i' j' : Fin (a * b * c), j.val = i.val + 1 →
      j'.val = i'.val + 1 → ¬ (f i = g i' ∧ f j = g j') := by
  sorry

end OMA.S_arxiv_2203_11017
