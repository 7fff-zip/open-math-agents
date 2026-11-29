import Mathlib

/-!
# An extremal sum for hypergraph degrees

Source: https://mathoverflow.net/questions/299895
Credit: @marcusbuffett

For a hypergraph H = (V, E) of rank r, the question asks for the largest c with
  sum over e in E of (sum over v in e of deg v) / (max over v in e of deg v) ≥ c · sum over v of deg v.
The answer (from a comment of Fedor Petrov, accepted by the asker) is c = 1/r: the bound holds
with c = 1/r for every rank-r hypergraph, and for every c > 1/r a star (d edges of size r
sharing one common vertex) violates it.

Here a hypergraph is a finite vertex type with a finite set of edges, and rank r means every edge
is nonempty with at most r vertices.
-/

open Finset

namespace OMA.S_mo_299895

/-- The degree of a vertex: the number of edges containing it. -/
def deg {V : Type} [DecidableEq V] (E : Finset (Finset V)) (v : V) : ℕ :=
  (E.filter (fun e => v ∈ e)).card

/-- The left-hand side: the sum over edges of (sum of degrees in e) / (max degree in e). -/
noncomputable def lhs {V : Type} [DecidableEq V] (E : Finset (Finset V)) : ℝ :=
  ∑ e ∈ E, (∑ v ∈ e, (deg E v : ℝ)) / ((e.sup (deg E) : ℕ) : ℝ)

/-- A hypergraph of rank `r`: every edge is nonempty with at most `r` vertices. -/
def IsRank {V : Type} (r : ℕ) (E : Finset (Finset V)) : Prop :=
  ∀ e ∈ E, e.Nonempty ∧ e.card ≤ r


theorem main : ∀ r : ℕ, 1 ≤ r →
    (∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (Finset V)), IsRank r E →
      (1 / (r : ℝ)) * ∑ v, (deg E v : ℝ) ≤ lhs E) ∧
    (∀ c : ℝ, 1 / (r : ℝ) < c → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (E : Finset (Finset V)), IsRank r E ∧ lhs E < c * ∑ v, (deg E v : ℝ)) := by
  sorry

end OMA.S_mo_299895
