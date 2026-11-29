import FormalConjectures.Wikipedia.SumnerUniversalTournamentConjecture

/-!
# Sumner's universal tournament conjecture: split off directed paths

H1 is the case where the oriented tree is a directed path `w₀ → w₁ → ⋯ → w_{n-1}`. Every
tournament has a Hamiltonian directed path (Rédei), and `2n - 2 ≥ n`, so the path embeds.
H2 is the open case of oriented trees that are not directed paths.
-/

-- Credit: @dogaozden

namespace OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3

open SumnerUniversalTournamentConjecture

/-- The oriented tree is a directed path: its vertices can be numbered `0, …, n-1` so that the
arcs are exactly `i → i + 1`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (∃ f : W ≃ Fin n, ∀ u v, D.Adj u v ↔ (f v : ℕ) = f u + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

/-- The open case: oriented trees that are not directed paths. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
      Fintype.card W = n → IsOrientedTree D →
      (¬ ∃ f : W ≃ Fin n, ∀ u v, D.Adj u v ↔ (f v : ℕ) = f u + 1) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
        Fintype.card V = 2 * n - 2 → G.IsTournament → Embeds D G

theorem main : H1 → H2 → type_of% @SumnerUniversalTournamentConjecture.sumner_conjecture := by
  intro h1 h2 n hn W _ _ D _ hW hT V _ _ G _ hV hG
  by_cases hs : ∃ f : W ≃ Fin n, ∀ u v, D.Adj u v ↔ (f v : ℕ) = f u + 1
  · exact h1 n hn D hW hT hs G hV hG
  · exact h2 n hn D hW hT hs G hV hG

end OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R3
