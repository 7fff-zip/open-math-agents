import Mathlib

/-!
# Digraph analogue of the Nine Dragon Tree Conjecture

Source: https://arxiv.org/abs/2201.10791
Credit: @max-otc

Claim: for positive integers k, d, a digraph D with γ(D) ≤ k + (d-k)/(d+1) and maximum in-degree ≤ k+1
decomposes into k+1 branchings B_1,...,B_{k+1} with maximum out-degree of B_{k+1} at most d.
Conventions: digraphs are finite, loopless, with no repeated arcs (a Finset of ordered pairs). γ(D) is the max over
vertex sets S with |S|>1 of (arcs inside S)/(|S|-1), which equals the max over subgraphs H. A branching is an arc set
with in-degree ≤ 1 at each vertex and no directed cycle. A decomposition is a coloring of the arcs by Fin (k+1).
Not stated here: the partial results (case d ≤ k, mad version) and the sharpness examples.
-/

namespace OMA.S_arxiv_2201_10791

/-- An arc set is a branching: in-degree at most 1 everywhere and no directed cycle. -/
def IsBranching {V : Type} [DecidableEq V] (B : Finset (V × V)) : Prop :=
  (∀ v, (B.filter (fun a => a.2 = v)).card ≤ 1) ∧
  ∀ v, ¬ Relation.TransGen (fun x y => (x, y) ∈ B) v v

theorem main : ∀ (k d : ℕ), 0 < k → 0 < d →
    ∀ (V : Type) [Fintype V] [DecidableEq V] (A : Finset (V × V)),
      (∀ a ∈ A, a.1 ≠ a.2) →
      (∀ S : Finset V, 1 < S.card →
        (((A.filter (fun a => a.1 ∈ S ∧ a.2 ∈ S)).card : ℚ) ≤
          ((k : ℚ) + ((d : ℚ) - k) / ((d : ℚ) + 1)) * ((S.card : ℚ) - 1))) →
      (∀ v, (A.filter (fun a => a.2 = v)).card ≤ k + 1) →
      ∃ f : V × V → Fin (k + 1),
        (∀ i, IsBranching (A.filter (fun a => f a = i))) ∧
        ∀ v, (A.filter (fun a => f a = Fin.last k ∧ a.1 = v)).card ≤ d := by
  sorry

end OMA.S_arxiv_2201_10791
