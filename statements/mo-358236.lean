import Mathlib

/-!
# Compact `T₀` spaces whose closed subsets are locally connected

Source: https://mathoverflow.net/questions/358236

Question (MathOverflow 358236). Let `X` be a compact `T₀` topological space such that every closed
subset of `X` is locally connected. Is there a characterization of such spaces? The asker guesses
that `X` is Noetherian (every ascending chain of open sets stabilizes), but cannot prove it.

`main` states the asker's guess: every compact `T₀` space whose closed subsets are all locally
connected (in the subspace topology) is a Noetherian space.

Translation choices:
* "Every closed subset is locally connected" is `LocallyConnectedSpace C` for every closed
  `C : Set X`, with the subspace topology.
* "Noetherian" is Mathlib's `TopologicalSpace.NoetherianSpace` (well-foundedness of the open sets
  under `>`, i.e. the ascending chain condition on open sets, as in the question).
-/

namespace OMA.S_mo_358236

/-- The asker's guess: such spaces are Noetherian. -/
theorem main : ∀ (X : Type) [TopologicalSpace X], T0Space X → CompactSpace X →
    (∀ C : Set X, IsClosed C → LocallyConnectedSpace C) →
    TopologicalSpace.NoetherianSpace X := by
  sorry

end OMA.S_mo_358236
