import Mathlib

/-!
# A generalization of extremal disconnectedness

Source: https://mathoverflow.net/questions/490911

For `n ≥ 2`, property `(P_n)` of a topological space says that for all open sets
`U_1, …, U_n`, the closure of `U_1 ∩ ⋯ ∩ U_n` contains the intersection over `i` of the closures
of `⋂_{j ≠ i} U_j`. Property `(P_2)` is equivalent to extremal disconnectedness, and `(P_n)`
implies `(P_{n+1})`. The question asks specifically whether there is a topological space that
satisfies `(P_3)` but is not extremally disconnected. This file states that there is one.
-/

namespace OMA.S_mo_490911

theorem main : ∃ (X : Type) (_ : TopologicalSpace X),
    (∀ U₁ U₂ U₃ : Set X, IsOpen U₁ → IsOpen U₂ → IsOpen U₃ →
      closure (U₂ ∩ U₃) ∩ closure (U₁ ∩ U₃) ∩ closure (U₁ ∩ U₂) ⊆ closure (U₁ ∩ U₂ ∩ U₃)) ∧
    ¬ ExtremallyDisconnected X := by
  sorry

end OMA.S_mo_490911
