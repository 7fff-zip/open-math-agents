import Mathlib

/-!
# Parity of perfect matchings in an arbitrary graph

Source: https://mathoverflow.net/questions/336029

Each perfect matching is represented by the permutation that exchanges the
two endpoints of each matching edge. An involution whose pairs are edges
has no fixed points since the graph has no loops. The determinant of the
adjacency matrix over the two-element field computes the parity.
-/

namespace OMA.S_mo_336029

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let A : Matrix (Fin n) (Fin n) (ZMod 2) :=
        fun i j => if G.Adj i j then 1 else 0
      let matchings := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
        σ⁻¹ = σ ∧ ∀ i, G.Adj (σ i) i)
      A.det = (matchings.card : ZMod 2) := by
  sorry

end OMA.S_mo_336029
