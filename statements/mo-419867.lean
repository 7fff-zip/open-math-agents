import Mathlib

/-!
# A Hadwiger-type conjecture on connected hypergraphs

Source: https://mathoverflow.net/questions/419867
Credit: Sudharsan Rajendiran

A hypergraph `H = (V, E)` with `V` nonempty is connected if for every `S ⊆ V` with
`∅ ≠ S ≠ V` some edge meets both `S` and `V \ S`; a subset `T ⊆ V` is connected if the induced
hypergraph `(T, {e ∩ T : e ∈ E})` is connected. `H` is colorable with `κ` colors if there is a map
`c : V → κ` that is non-constant on every edge with more than one element. The conjecture: if `V` is
nonempty and `H` is not colorable with `κ` colors (`κ` a nonempty cardinal), then there is a
collection `S` of `κ` nonempty, connected, pairwise disjoint subsets of `V` such that any two distinct
members of `S` are met by a common edge. We state the conjecture as asked.

Conventions: edges are arbitrary subsets of `V` (`E : Set (Set V)`); the cardinal `κ` is represented
by a nonempty type `K` in the same universe as `V`, and the collection `S` by a family `B : K → Set V`
(indexed by `κ`; pairwise disjoint nonempty sets are automatically distinct). For `T` connected we
use that `e ∩ T` meets `S ⊆ T` and `T \ S` iff `e` does.
-/

universe u

namespace OMA.S_mo_419867

/-- The subset `T` is connected in the hypergraph with edge set `E`. -/
def ConnectedSet {V : Type u} (E : Set (Set V)) (T : Set V) : Prop :=
  T.Nonempty ∧ ∀ S ⊆ T, S.Nonempty → S ≠ T → ∃ e ∈ E, (e ∩ S).Nonempty ∧ (e ∩ (T \ S)).Nonempty

/-- The hypergraph is colorable with colors from `K`: some coloring is non-constant on every edge
with more than one element. -/
def Colorable {V : Type u} (E : Set (Set V)) (K : Type u) : Prop :=
  ∃ c : V → K, ∀ e ∈ E, ¬ e.Subsingleton → ∃ x ∈ e, ∃ y ∈ e, c x ≠ c y

theorem main :
    ∀ (V K : Type u) (E : Set (Set V)), Nonempty V → Nonempty K → ¬ Colorable E K →
      ∃ B : K → Set V, (∀ i, ConnectedSet E (B i)) ∧
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
        ∀ i j, i ≠ j → ∃ e ∈ E, (e ∩ B i).Nonempty ∧ (e ∩ B j).Nonempty := by
  sorry

end OMA.S_mo_419867
