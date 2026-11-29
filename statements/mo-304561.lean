import Mathlib

/-! Source: https://mathoverflow.net/questions/304561 -/

open Finset

namespace OMA.S_mo_304561

/-- Counts the negative, zero, and positive eigenvalues of the adjacency matrix. -/
noncomputable def inertia {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Fin 3 → ℕ := by
  classical
  let e := (G.isHermitian_adjMatrix ℝ).eigenvalues
  exact fun k => (univ.filter fun j =>
    if k = 0 then e j < 0 else if k = 1 then e j = 0 else 0 < e j).card

/-- Subgraphs carry their own vertex sets, including isolated vertices. -/
noncomputable def subInertia {V : Type*} [Finite V] {G : SimpleGraph V}
    (H : G.Subgraph) : Fin 3 → ℕ := by
  letI := Fintype.ofFinite H.verts
  letI : DecidableEq H.verts := Classical.decEq _
  letI : DecidableRel H.coe.Adj := Classical.decRel _
  exact inertia H.coe

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      ∃ F : Finset G.Subgraph,
        (F : Set G.Subgraph).PairwiseDisjoint (fun H => H.verts) ∧
        (∀ H ∈ F, H ≠ ⊤) ∧ (∀ k, inertia G k = ∑ H ∈ F, subInertia H k) := by sorry

end OMA.S_mo_304561
