import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

/-!
# Sumner's universal tournament conjecture: split off the stars

H1 is the case where the oriented tree is an out-star or an in-star: a tournament on 2n - 2
vertices has (n-1)(2n-3) arcs, so some vertex has out-degree (and some vertex has in-degree)
at least n - 1, which hosts the star.
H2 is the open case of oriented trees that are neither out-stars nor in-stars.
-/

-- Credit: @dogaozden

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2

open SumnerUniversalTournamentConjecture

/-- The oriented tree is an out-star or an in-star centred at some vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

/-- The open case: oriented trees that are neither out-stars nor in-stars. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

theorem main : H1 → H2 → type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  intro h1 h2 n hn W _ _ D _ hW hT V _ _ G _ hV hG
  by_cases hs : ∃ c : W, (∀ u v, D.Adj u v ↔ u = c ∧ v ≠ c) ∨ (∀ u v, D.Adj u v ↔ v = c ∧ u ≠ c)
  · exact h1 n hn D hW hT hs G hV hG
  · exact h2 n hn D hW hT hs G hV hG

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R2
