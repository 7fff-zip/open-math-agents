import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R1

/-!
# Kotzig's conjecture, trees with a branch vertex (R1.H2): split off the stars

H1 is the star case: a tree with a vertex `c` adjacent to every other vertex is the star `K_{1,n}`.
Label `c` by `0` and the leaves by `1, …, n`; the shift by `i` uses the edges `{i, i + ℓ}`,
`1 ≤ ℓ ≤ n`, of `K_{2n+1}`. Every edge `{a, b}` of `K_{2n+1}` has exactly one cyclic length
`ℓ ∈ {1, …, n}` (either `b - a` or `a - b` modulo `2n + 1`), so these `2n + 1` shifted stars
partition the edges (Rosa 1967 for stars).
H2 is the remaining open case: trees with a vertex of degree at least 3 that are not stars.
-/

-- Credit: @dogaozden

namespace OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1

open SimpleGraph

/-- Kotzig's conjecture for stars. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ (n : ℕ), T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- The open remainder: trees with a vertex of degree at least 3 that are not stars. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (∃ v, 2 < (T.neighborSet v).ncard) →
    (¬ ∃ c : V, ∀ v, v ≠ c → T.Adj c v) →
    ∀ (n : ℕ), T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      (∀ i v, f i v = f 0 v + i) ∧
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → OMA.R_KotzigConjecture_kotzig_conjecture_R1.H2 := by
  intro h1 h2
  unfold OMA.R_KotzigConjecture_kotzig_conjecture_R1.H2
  intro V _ T hT hdeg n hn
  by_cases hs : ∃ c : V, ∀ v, v ≠ c → T.Adj c v
  · exact h1 T hT hdeg hs n hn
  · exact h2 T hT hdeg hs n hn

end OMA.R_KotzigConjecture_kotzig_conjecture_R1_H2_R1
