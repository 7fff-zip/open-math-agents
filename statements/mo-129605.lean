import Mathlib

/-!
# A conjecture on closed discrete subset

Source: https://mathoverflow.net/questions/129605
(also posted as https://math.stackexchange.com/questions/380022)

The conjecture asked about: let `X` be a Hausdorff space. If `S ⊆ X` is an uncountable closed
discrete subset of `X`, and for any point `x ∈ X` there exists an open set `U_x` such that
the closure of `U_x` meets `S` in at most one point, then could we obtain an uncountable
collection of disjoint open sets in `X`? The question asks whether this is right or wrong;
`main` states the affirmative answer (every such `X` fails the countable chain condition).

Formalisation notes.
* `U_x` is read as an open neighbourhood of `x`, as in the answers. Without `x ∈ U_x` the
  hypothesis is empty (take `U_x = ∅`), so this is the reading under which the question has
  content; it is a stronger hypothesis, so `main` is the weaker of the two claims.
* Hausdorff is `T2Space X`. Closed discrete is `IsClosed S` together with the subspace
  topology on `S` being discrete. Uncountable is `¬ S.Countable`. At most one point is
  `Set.Subsingleton`.
* A collection of disjoint open sets is a set `F` of open sets of `X` that are pairwise
  disjoint. Its members are required to be nonempty, as in the countable chain condition; this
  changes nothing, since a pairwise disjoint family contains the empty set at most once.
* `X` ranges over `Type`.
-/

namespace OMA.S_mo_129605

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] (S : Set X),
      ¬ S.Countable → IsClosed S → DiscreteTopology S →
      (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ (closure U ∩ S).Subsingleton) →
      ∃ F : Set (Set X), ¬ F.Countable ∧ (∀ U ∈ F, IsOpen U ∧ U.Nonempty) ∧
        F.PairwiseDisjoint id := by
  sorry

end OMA.S_mo_129605
