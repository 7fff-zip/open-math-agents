import FormalConjectures.Paper.RingelConjecture

/-!
# RingelConjecture.ringel_conjecture: split off the stars

H1 is the case where T is a star K_{1,n}: the 2n+1 rotations of the star centred at i with leaves
i+1, …, i+n (mod 2n+1) decompose K_{2n+1}.
H2 is the open case of trees that are not stars.
-/

-- Credit: @dogaozden

namespace OMA.R_RingelConjecture_ringel_conjecture_R2

/-- T is a star with centre c. -/
def H1 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V) (c : V),
    (∀ u v, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

/-- The open case: trees that are not stars. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ c : V, ∀ u v, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)) →
    ∀ n : ℕ, T.edgeSet.ncard = n →
    ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
      Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
      ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1)))

theorem main : H1 → H2 → type_of% @RingelConjecture.ringel_conjecture := by
  intro h1 h2 V _ T hT n hn
  by_cases hs : ∃ c : V, ∀ u v, T.Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c)
  · obtain ⟨c, hc⟩ := hs
    exact h1 T c hc n hn
  · exact h2 T hT hs n hn

end OMA.R_RingelConjecture_ringel_conjecture_R2
