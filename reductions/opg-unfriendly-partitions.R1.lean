import OMAStatements.S_opg_unfriendly_partitions

/-!
# Unfriendly partitions of countable graphs: split off graphs with finitely many edges

H1 is the case of finitely many edges. Among all 2-colourings, take one minimising the number of
monochromatic ordered adjacent pairs (a finite count). If some vertex had more neighbours of its
own colour than of the other, recolouring it would lower that count, so the minimiser is
unfriendly. H2 is the remaining case: infinitely many edges.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_unfriendly_partitions_R1

open OMA.S_opg_unfriendly_partitions

/-- Graphs with finitely many edges. -/
def H1 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.edgeSet.Finite →
    ∃ c : V → Bool, IsUnfriendly G c

/-- The remaining case: infinitely many edges. -/
def H2 : Prop :=
  ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), G.edgeSet.Infinite →
    ∃ c : V → Bool, IsUnfriendly G c

theorem main : H1 → H2 → type_of% @OMA.S_opg_unfriendly_partitions.main := by
  intro h1 h2 V _ _ G
  by_cases h : G.edgeSet.Finite
  · exact h1 V G h
  · exact h2 V G h

end OMA.R_opg_unfriendly_partitions_R1
