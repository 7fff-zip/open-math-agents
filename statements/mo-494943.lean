import Mathlib

/-!
# Partitioning a 5-out-regular digraph on 30 nodes into three self-satisfying parts

Source: https://mathoverflow.net/questions/494943
Credit: Sudharsan Rajendiran

The question: consider directed simple graphs with `30` nodes and outdegree `5`. Can the nodes
of every such graph be partitioned into three non-overlapping sets of the same size (`10` each)
so that in each set all the nodes have at least one of their out-neighbors in the same set?
(Seifert showed the answer is no for outdegree at most `4` and yes for outdegree at least `8`.)
We state the affirmative answer for outdegree `5`.

Conventions:
- The nodes are `Fin 30`. A directed simple graph with outdegree `5` is given by its
  out-neighborhoods `out v : Finset (Fin 30)` with `v ∉ out v` (no loops) and `(out v).card = 5`;
  multiple arcs cannot occur, while arcs in both directions between two nodes are allowed.
- A partition into three sets of size `10` is a map `f : Fin 30 → Fin 3` whose fibres all have
  `10` elements; the node `v` lies in the part `f v`.
-/

namespace OMA.S_mo_494943

/-- `out` describes a directed simple graph on `Fin 30` in which every node has outdegree `5`. -/
def IsOutRegular5 (out : Fin 30 → Finset (Fin 30)) : Prop :=
  ∀ v, v ∉ out v ∧ (out v).card = 5

/-- `f` is a partition of the nodes into three parts of size `10` in which every node has an
out-neighbor in its own part. -/
def IsGoodPartition (out : Fin 30 → Finset (Fin 30)) (f : Fin 30 → Fin 3) : Prop :=
  (∀ i : Fin 3, (Finset.univ.filter fun v => f v = i).card = 10) ∧
    ∀ v, ∃ w ∈ out v, f w = f v

/-- Every directed simple graph on `30` nodes with outdegree `5` has such a partition. -/
theorem main : ∀ out : Fin 30 → Finset (Fin 30), IsOutRegular5 out →
    ∃ f : Fin 30 → Fin 3, IsGoodPartition out f := by
  sorry

end OMA.S_mo_494943
