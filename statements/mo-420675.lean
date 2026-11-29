import Mathlib

/-! MathOverflow 420675. The epimorphism is categorical. In Mathlib's
order on ring topologies, the finer topology is the smaller element. -/
namespace OMA.S_mo_420675

universe u

theorem main :
    ∀ (R S : Type u) [Ring R] [Ring S] (t : RingTopology R)
      (q : R →+* S), CategoryTheory.Epi (RingCat.ofHom q) →
      ∃ u : RingTopology S,
        @Continuous R S t.toTopologicalSpace u.toTopologicalSpace q ∧
        ∀ v : RingTopology S, @Continuous R S t.toTopologicalSpace v.toTopologicalSpace q →
          u ≤ v := by sorry

end OMA.S_mo_420675
