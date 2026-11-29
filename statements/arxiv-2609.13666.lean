import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2609_13666

def Wheel (k : ℕ) : SimpleGraph (Unit ⊕ Fin (2 * k)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr i, Sum.inr j => (SimpleGraph.cycleGraph (2 * k)).Adj i j
    | _, _ => False

def IsWheelFree {n : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ¬ ∃ e : (Unit ⊕ Fin (2 * k)) ↪ Fin n,
    ∀ u v, (Wheel k).Adj u v → G.Adj (e u) (e v)

/-- A clique joined to q independent vertices and a final vertex with r clique neighbors. -/
def ExtremalGraph (k q r : ℕ) : SimpleGraph (Fin k ⊕ (Fin q ⊕ Unit)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl _, Sum.inl _ => True
    | Sum.inl _, Sum.inr (Sum.inl _) => True
    | Sum.inl i, Sum.inr (Sum.inr _) => i.val < r
    | _, _ => False

noncomputable def spectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact sSup {a : ℝ | ∃ x : V → ℝ, (∑ v : V, x v ^ 2) = 1 ∧
    a = dotProduct x ((G.adjMatrix ℝ).mulVec x)}

/-- Theorem 1.2, the sharp bound and its equality case in each nonzero residue class. -/
theorem main :
    ∀ k : ℕ, 3 ≤ k → ∃ m₀ : ℕ,
      ∀ (q r : ℕ), 1 ≤ r → r < k →
      let m := k.choose 2 + k * q + r
      m₀ ≤ m → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        G.Connected → G.edgeSet.ncard = m → IsWheelFree k G →
        spectralRadius G ≤ spectralRadius (ExtremalGraph k q r) ∧
          (spectralRadius G = spectralRadius (ExtremalGraph k q r) ↔
            Nonempty (G ≃g ExtremalGraph k q r)) := by
  sorry

end OMA.S_arxiv_2609_13666
