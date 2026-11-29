import Mathlib

/-!
# Nonexistence of some cubic edge-girth-regular graphs

Source: arXiv:2401.08271
Credit: @jarrettbranch

An `egr(v, k, g, λ)` graph is a `k`-regular graph of girth `g` on `v` vertices in which every edge
lies in exactly `λ` cycles of length `g`; `n(k, g, λ)` is the least such `v` (or `∞` if there is
none). Based on computations, the paper conjectures
*n(3,7,6) = n(3,8,10) = n(3,8,12) = n(3,8,14) = ∞*.

Conventions:
* Graphs are finite simple graphs on `Fin v`. A cycle of length `g` is identified with its edge set:
  a `g`-element set of edges equal to `p.edges.toFinset` for a cycle walk `p` (`p.IsCycle`).
* `main` states that for `(g, λ) ∈ {(7,6), (8,10), (8,12), (8,14)}` there is no cubic graph of girth
  `g` in which every edge lies in exactly `λ` cycles of length `g`.
-/

namespace OMA.S_arxiv_2401_08271

/-- The edge sets of the cycles of length `g` of `G`. -/
def cyclesOfLength {v : ℕ} (G : SimpleGraph (Fin v)) (g : ℕ) : Set (Finset (Sym2 (Fin v))) :=
  {C | C.card = g ∧ ∃ (u : Fin v) (p : G.Walk u u), p.IsCycle ∧ p.edges.toFinset = C}

/-- `G` is an edge-girth-regular graph with parameters `(k, g, λ)`. -/
def IsEgr {v : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (k g l : ℕ) : Prop :=
  G.IsRegularOfDegree k ∧ G.egirth = g ∧
    ∀ e ∈ G.edgeSet, Nat.card {C // C ∈ cyclesOfLength G g ∧ e ∈ C} = l

/-- The conjecture of arXiv:2401.08271. -/
theorem main : ∀ g l : ℕ, (g, l) ∈ ({(7, 6), (8, 10), (8, 12), (8, 14)} : Finset (ℕ × ℕ)) →
    ∀ (v : ℕ) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj], ¬ IsEgr G 3 g l := by
  sorry

end OMA.S_arxiv_2401_08271
