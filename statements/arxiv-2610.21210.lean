import Mathlib

/-!
# Minimum order of a planar hypohamiltonian graph

Source: https://arxiv.org/html/2610.21210, Conjecture 1.6

Planarity of a finite simple graph is expressed by a straight-line planar
drawing, using Fáry's theorem. A hypohamiltonian graph has no Hamiltonian
cycle, but deleting any vertex leaves a Hamiltonian graph.
-/

namespace OMA.S_arxiv_2610_21210

def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b →
      p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

def IsHypohamiltonian {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ≤ n ∧ ¬ G.IsHamiltonian ∧ ∀ v, (G.induce {w | w ≠ v}).IsHamiltonian

theorem main :
    IsLeast {n : ℕ | ∃ G : SimpleGraph (Fin n),
      IsPlanar G ∧ IsHypohamiltonian G} 34 := by
  sorry

end OMA.S_arxiv_2610_21210
