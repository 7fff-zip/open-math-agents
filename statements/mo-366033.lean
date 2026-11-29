import Mathlib

/-!
# Face and nonface vectors of a simplicial complex

Source: https://mathoverflow.net/questions/366033

A nonface is any subset of the vertices that is absent from the complex.
In dimension k, it is counted among the subsets of cardinality k + 1.
-/

namespace OMA.S_mo_366033

theorem main :
    ∀ (n k : ℕ) (K : AbstractSimplicialComplex (Fin n))
      [DecidablePred (fun s => s ∈ K.faces)],
      let candidates := (Finset.univ : Finset (Fin n)).powersetCard (k + 1)
      (candidates.filter (fun s => s ∉ K.faces)).card =
        n.choose (k + 1) - (candidates.filter (fun s => s ∈ K.faces)).card := by
  sorry

end OMA.S_mo_366033
