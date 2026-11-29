import OMAReductions.R_RingelConjecture_ringel_conjecture_R1

/-!
# The Graceful Tree Conjecture (Ringel R1.H1): split off paths

H1 is the case where the tree is a path `v₀ — v₁ — ⋯ — v_m`. The zigzag labelling
`0, m, 1, m - 1, 2, …` (label `k/2` at even positions, `m - ⌊k/2⌋` at odd ones) gives the edge
`v_k v_{k+1}` the difference `m - k`, so the edge differences are exactly `1, …, m`.
H2 is the open case of trees that are not paths.
-/

-- Credit: @dogaozden

namespace OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1

open SimpleGraph

/-- Paths are graceful. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u) →
    (∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card)

/-- The open case: trees that are not paths. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    ¬ (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u) →
    (∃ f : V → ℕ,
      Function.Injective f ∧
      (∀ v, f v ≤ T.edgeFinset.card) ∧
      T.edgeFinset.image (fun e =>
        e.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)),
                fun u v => by
                  show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
                  rw [← Int.natAbs_neg, neg_sub]⟩) = Finset.Icc 1 T.edgeFinset.card)

theorem main : H1 → H2 → OMA.R_RingelConjecture_ringel_conjecture_R1.H1 := by
  intro h1 h2 V _ _ T _ hT
  by_cases hp : (∃ e : V ≃ Fin (Fintype.card V), ∀ u v, T.Adj u v ↔ (e u : ℕ) + 1 = e v ∨ (e v : ℕ) + 1 = e u)
  · exact h1 T hT hp
  · exact h2 T hT hp

end OMA.R_RingelConjecture_ringel_conjecture_R1_H1_R1
