import Mathlib

/-!
# Sheehan's conjecture: no uniquely hamiltonian 4-regular graphs

Source: https://mathoverflow.net/questions/270479
Credit: @jarrettbranch

The question recalls: *Sheehan conjectured that there are no 4-regular graphs that are uniquely
hamiltonian (i.e. have exactly one hamilton cycle)*, and asks for heuristic arguments either way.

Conventions:
* Graphs are finite simple graphs on `Fin n`. A hamilton cycle is identified with its edge set: the
  set of edges `p.edges.toFinset` of a closed walk `p` with `p.IsHamiltonianCycle`.
* `main` states Sheehan's conjecture: no 4-regular graph has exactly one hamilton cycle.
-/

namespace OMA.S_mo_270479

/-- The edge sets of the hamilton cycles of `G`. -/
def hamCycles {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Finset (Sym2 (Fin n))) :=
  {C | ∃ (u : Fin n) (p : G.Walk u u), p.IsHamiltonianCycle ∧ p.edges.toFinset = C}

/-- Sheehan's conjecture. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.IsRegularOfDegree 4 →
    ¬ ∃! C, C ∈ hamCycles G := by
  sorry

end OMA.S_mo_270479
