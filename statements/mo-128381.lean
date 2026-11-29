import Mathlib

/-!
# MO 128381: minimal spanning trees in the unit square under squared distance

Source: https://mathoverflow.net/questions/128381
Credit: Sudharsan Rajendiran

For points `x, y ∈ [0,1]^2` let `d(x,y) = ‖x - y‖₂^2`. For a finite `P ⊆ [0,1]^2` let `f(P)` be the
total `d`-length of a minimal spanning tree of `P`. The asker asks for `sup_P f(P)` and conjectures
that the supremum is a maximum equal to `3`, attained by the four corners
`S = {(0,0), (0,1), (1,0), (1,1)}`. We state: `3` is the greatest value of `f(P)` over finite
`P ⊆ [0,1]^2` (the further uniqueness belief is not included).

Conventions: points are in `ℝ × ℝ` and `[0,1]^2` is `Set.Icc (0,0) (1,1)` (componentwise order).
A spanning tree of `P` is a `SimpleGraph` on the subtype of `P` that is a tree; its length is
`(1/2) Σ_{x,y adjacent} d(x,y)` (each edge counted twice in the ordered double sum). `f(P)` is the
infimum of these lengths (for `P = ∅` there is no tree and `sInf ∅ = 0`).
-/

namespace OMA.S_mo_128381

open Classical

/-- The squared Euclidean distance on `ℝ × ℝ`. -/
noncomputable def d (x y : ℝ × ℝ) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

/-- The `d`-length of a graph on the points of `P`. -/
noncomputable def len (P : Finset (ℝ × ℝ)) (G : SimpleGraph P) : ℝ :=
  (∑ x : P, ∑ y : P, if G.Adj x y then d x.1 y.1 else 0) / 2

/-- `f(P)`: the length of a minimal spanning tree of `P`. -/
noncomputable def f (P : Finset (ℝ × ℝ)) : ℝ :=
  sInf {w : ℝ | ∃ G : SimpleGraph P, G.IsTree ∧ w = len P G}

/-- The four corners of the unit square. -/
noncomputable def S : Finset (ℝ × ℝ) :=
  {(0, 0), (0, 1), (1, 0), (1, 1)}

theorem main :
    IsGreatest {v : ℝ | ∃ P : Finset (ℝ × ℝ),
      (∀ p ∈ P, p ∈ Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1)) ∧ v = f P} 3 := by
  sorry

end OMA.S_mo_128381
