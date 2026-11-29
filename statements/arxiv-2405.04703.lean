import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_arxiv_2405_04703

noncomputable def lazyMass {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n)
    (p : ℝ) (z : Fin n) : ℝ := by
  classical
  exact if z = x then p else if G.Adj x z then
    (1 - p) / ((Finset.univ.filter (G.Adj x)).card : ℝ) else 0

noncomputable def transportDistance {n : ℕ} (G : SimpleGraph (Fin n))
    (μ ν : Fin n → ℝ) : ℝ :=
  sInf {cost : ℝ | ∃ plan : Fin n → Fin n → ℝ,
    (∀ a b, 0 ≤ plan a b) ∧
    (∀ a, (∑ b, plan a b) = μ a) ∧
    (∀ b, (∑ a, plan a b) = ν b) ∧
    cost = ∑ a, ∑ b, (G.dist a b : ℝ) * plan a b}

def HasEdgeCurvature {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n) (k : ℝ) : Prop :=
  Tendsto (fun p : ℝ => (1 - transportDistance G (lazyMass G x p) (lazyMass G y p)) / (1 - p))
    (𝓝[Set.Ico 0 1] 1) (𝓝 k)

def BonnetMyersSharpDiameterTwo {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  (∀ x y, G.Adj x y → ∃ k : ℝ, 1 ≤ k ∧ HasEdgeCurvature G x y k) ∧
    ∃ x y, G.Adj x y ∧ HasEdgeCurvature G x y 1

/-- The diameter-two Bonnet–Myers sharp graphs are complete graphs minus a matching. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected → G.diam = 2 →
      (BonnetMyersSharpDiameterTwo G ↔
        ∀ x y z, x ≠ y → x ≠ z → ¬ G.Adj x y → ¬ G.Adj x z → y = z) := by
  sorry

end OMA.S_arxiv_2405_04703
