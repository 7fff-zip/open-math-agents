import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2607_09563

/-- The chromatic symmetric function restricted to the first q colors. -/
noncomputable def chromaticTruncation {n : ℕ} (q : ℕ) (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin q) ℕ :=
  ∑ f : G.Coloring (Fin q), ∏ v : Fin n, MvPolynomial.X (f v)

def UnicyclicOfGirth {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℕ) : Prop :=
  G.Connected ∧ G.edgeSet.ncard = n ∧ G.girth = c

/-- Corollary 4.14, chromatically indistinguishable unicyclic graphs of each girth. -/
theorem main :
    ∀ c : ℕ, 3 ≤ c →
      ∃ (n : ℕ) (G H : SimpleGraph (Fin n)),
        UnicyclicOfGirth G c ∧ UnicyclicOfGirth H c ∧
        ¬ Nonempty (G ≃g H) ∧
        ∀ q : ℕ, chromaticTruncation q G = chromaticTruncation q H := by
  sorry

end OMA.S_arxiv_2607_09563
