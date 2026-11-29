import OMAReductions.R_arxiv_1810_06660_R2
import Mathlib

/-! A cubelike graph has an optimal edge coloring. Each allowed nonzero
binary difference is a perfect matching, even when the generating set does
not span the cube. Thus only graphs without a binary Cayley presentation
remain in the dense regular case. -/
namespace OMA.R_arxiv_1810_06660_R2_H1_R1

def H1 : Prop := ∀ (n k d : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    0 < k → G.IsRegularOfDegree k → ∀ (f : Fin n ≃ (Fin d → ZMod 2))
    (S : Finset (Fin d → ZMod 2)),
    (∀ u v, G.Adj u v ↔ f u + f v ∈ S) → G.lineGraph.Colorable k

def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.IsRegularOfDegree k → 16 ≤ n → n ≤ 2*k → Even n →
    (∀ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
    ¬ ∀ u v, G.Adj u v ↔ f u + f v ∈ S) → G.lineGraph.Colorable k

theorem main : H1 → H2 → OMA.R_arxiv_1810_06660_R2.H1 := by
  intro h1 h2 n k G inst hreg hn hden he
  classical
  by_cases h : ∃ (d : ℕ) (f : Fin n ≃ (Fin d → ZMod 2)) (S : Finset (Fin d → ZMod 2)),
    ∀ u v, G.Adj u v ↔ f u + f v ∈ S
  · obtain ⟨d,f,S,hs⟩ := h
    exact h1 n k d G (by omega) hreg f S hs
  · exact h2 n k G hreg hn hden he fun d f S hs => h ⟨d,f,S,hs⟩
end OMA.R_arxiv_1810_06660_R2_H1_R1
