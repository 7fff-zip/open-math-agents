import Mathlib

/-!
# Linearly Lindelöf spaces with Lindelöf degree of uncountable cofinality

Source: https://mathoverflow.net/questions/140312
Credit: @LordMike

"A space is linearly Lindelöf iff every open cover $C$ has a subcover $S$ with
$\operatorname{cf} (|S|)= \aleph_{0}$.
Question. Is there a linearly Lindelöf space $X$ with $\operatorname{cf} (L(X))> \aleph_{0}$
(where $L$ is the cardinal function Lindelöf degree)?"

Reading used here: the question is asked for all topological spaces (no separation axiom), as an
existence claim in ZFC, stated affirmatively. Linearly Lindelöf is taken in the standard sense,
every open cover has a subcover of cofinality at most `ℵ₀`, so that finite subcovers
(cofinality 1) are allowed; read literally with `= ℵ₀` no space would qualify, since the
cover `{X}` has only itself as subcover. The Lindelöf degree `L(X)` is the least cardinal `κ`
such that every open cover has a subcover of cardinality at most `κ`. Spaces are taken in
`Type`, which is enough for the question's examples such as `ℵ_{ω₁}`.
-/

namespace OMA.S_mo_140312

theorem main : ∃ (X : Type) (_ : TopologicalSpace X),
    (∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ (Cardinal.mk S).ord.cof ≤ Cardinal.aleph0) ∧
    Cardinal.aleph0 < (sInf {κ : Cardinal | ∀ C : Set (Set X), (∀ U ∈ C, IsOpen U) →
      ⋃₀ C = Set.univ → ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ κ}).ord.cof := by
  sorry

end OMA.S_mo_140312
