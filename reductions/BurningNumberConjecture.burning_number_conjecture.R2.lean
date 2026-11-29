import FormalConjectures.Paper.BurningNumberConjecture

/-!
# Burning number conjecture: graphs with a Hamiltonian path

H1 is the burning number conjecture for connected graphs that have a Hamiltonian path (an
enumeration of the vertices in which consecutive vertices are adjacent). Such a graph burns at
least as fast as its spanning path, and a path on `n ≤ k^2` vertices burns in `k` rounds by
lighting, in round `i`, the centre of the next block of `2(k - 1 - i) + 1` consecutive vertices.
H2 is the conjecture for connected graphs without a Hamiltonian path.
-/

-- Credit: @dogaozden

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R2

open BurningNumberConjecture

/-- Connected graphs with a Hamiltonian path. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    (∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → G.Adj (f i) (f j)) →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

/-- The open part: connected graphs without a Hamiltonian path. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    (¬ ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → G.Adj (f i) (f j)) →
    burningNumber G ≤ ⌈Real.sqrt (Fintype.card V)⌉₊

theorem main : H1 → H2 → type_of% @BurningNumberConjecture.burning_number_conjecture := by
  intro h1 h2 V _ G hc
  by_cases h : ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → G.Adj (f i) (f j)
  · exact h1 G hc h
  · exact h2 G hc h

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R2
