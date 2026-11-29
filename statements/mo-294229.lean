import Mathlib

/-!
# The automorphism tower of the cyclic group of order 41 diverges

Source: https://mathoverflow.net/questions/294229
Credit: Sudharsan Rajendiran

Iterating `G ↦ Aut(G)` on isomorphism classes of finite groups, a group is static, periodic
(enters a cycle of length at least 2) or divergent (never enters a cycle, and therefore grows
without bound). The asker computes
`C₄₁ ↦ C₄₀ ↦ C₄ × C₂ × C₂ ↦ D₄ ↦ ...` and conjectures that `C₄₁` diverges. We state this
conjecture.

Conventions: the cyclic group `C₄₁` is `Multiplicative (ZMod 41)`. The iterates are
`tower G 0 = G` and `tower G (k + 1) = MulAut (tower G k)`, each carried with its group structure.
Entering a cycle means that two iterates are isomorphic (`Aut` preserves isomorphism, so the
sequence of isomorphism classes is then eventually periodic); divergence is: no two distinct
iterates are isomorphic.
-/

namespace OMA.S_mo_294229

/-- The automorphism tower `G, Aut(G), Aut(Aut(G)), ...` with its group structures. -/
def tower (G : Type) [Group G] : ℕ → Σ T : Type, Group T
  | 0 => ⟨G, inferInstance⟩
  | k + 1 =>
    letI := (tower G k).2
    ⟨MulAut (tower G k).1, inferInstance⟩

/-- The `i`-th and `j`-th iterates of `Aut` on `G` are isomorphic groups. -/
def IterIso (G : Type) [Group G] (i j : ℕ) : Prop :=
  letI := (tower G i).2
  letI := (tower G j).2
  Nonempty ((tower G i).1 ≃* (tower G j).1)

theorem main :
    ∀ i j : ℕ, i < j → ¬ IterIso (Multiplicative (ZMod 41)) i j := by
  sorry

end OMA.S_mo_294229
