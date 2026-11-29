import Mathlib

/-!
# Random spanning trees: E[S_T(v)] * E[S_T(v)/D_T(v)] ≥ 0

Source: https://mathoverflow.net/questions/444965
Credit: @max-otc

Claim: for every finite connected simple graph G, every vertex v and every f : V → {-1,1}, with T a uniformly random spanning tree of G, E[S_T(v)] * E[S_T(v)/D_T(v)] ≥ 0.
Conventions: V is a finite type, spanning trees are subgraphs T ≤ G with T.IsTree, and the expectation is the average over all of them, computed in ℝ. f is ℤ-valued with f x = 1 or f x = -1.
If |V| = 1 then S = 0, so the product is 0 regardless of the Lean value of 0/0.
-/

namespace OMA.S_mo_444965

open Classical

/-- The finite set of spanning trees of G, as subgraphs of G that are trees. -/
noncomputable def trees {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (SimpleGraph V) :=
  Finset.univ.filter (fun T : SimpleGraph V => T ≤ G ∧ T.IsTree)

/-- Degree of v in T. -/
noncomputable def D {V : Type} [Fintype V] (T : SimpleGraph V) (v : V) : ℝ :=
  ((Finset.univ.filter (fun w => T.Adj v w)).card : ℝ)

/-- Sum of f over the neighbours of v in T. -/
noncomputable def S {V : Type} [Fintype V] (f : V → ℤ) (T : SimpleGraph V) (v : V) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w => T.Adj v w), (f w : ℝ)

/-- Expectation of g over a uniformly random spanning tree of G. -/
noncomputable def E {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (g : SimpleGraph V → ℝ) : ℝ :=
  (∑ T ∈ trees G, g T) / ((trees G).card : ℝ)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (v : V) (f : V → ℤ), (∀ x, f x = 1 ∨ f x = -1) →
      0 ≤ E G (fun T => S f T v) * E G (fun T => S f T v / D T v) := by
  sorry

end OMA.S_mo_444965
