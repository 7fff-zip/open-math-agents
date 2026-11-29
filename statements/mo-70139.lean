import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Maps.Basic

/-!
# Topology on extensions of topological groups

Source: https://mathoverflow.net/questions/70139

Let `G` and `H` be topological groups and let `1 → G → E → H → 1` be an extension of abstract
groups. The first question asks whether `E` can always be given a topology that makes it an
extension of topological groups (and whether such a topology is unique).

Stated here is the existence part: for every extension of abstract groups, given by an injective
homomorphism `i : G → E` and a surjective homomorphism `p : E → H` whose kernel is the image of
`i`, there is a topology on `E` that makes `E` a topological group, makes `i` a topological
embedding, and makes `p` a continuous open map. The second question, on smooth structures for
extensions of Lie groups, is not stated here.
-/

namespace OMA.S_mo_70139

theorem main :
    ∀ (G H E : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group E]
      (i : G →* E) (p : E →* H),
      Function.Injective i → Function.Surjective p → p.ker = i.range →
      ∃ t : TopologicalSpace E,
        @IsTopologicalGroup E t _ ∧ @Topology.IsEmbedding G E _ t i ∧
          @Continuous E H t _ p ∧ @IsOpenMap E H t _ p := by
  sorry

end OMA.S_mo_70139
