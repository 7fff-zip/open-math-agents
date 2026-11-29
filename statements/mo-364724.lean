import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Antipodal vertices in spectral graph embeddings

Source: https://mathoverflow.net/questions/364724
Credit: @marcusbuffett

This asks whether the sign conclusion holds even when the graph is
vertex-transitive and the antipodal map is a graph automorphism. In a
connected regular graph, the second-largest adjacency eigenvalue is the
greatest eigenvalue on the orthogonal complement of the constant functions.
-/

open scoped BigOperators

namespace OMA.S_mo_364724

/-- A walk from `u` to `v` of length at most `d`. -/
def within {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | d + 1, u, v => decide (u = v) ||
      (List.finRange n).any fun w => decide (G.Adj u w) && within G d w v

def action {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℝ) (u : Fin n) : ℝ :=
  ∑ v, if G.Adj u v then f v else 0

def IsSecondEigenvector {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → ℝ) : Prop :=
  ∃ θ : ℝ, f ≠ 0 ∧ (∑ v, f v) = 0 ∧ (∀ v, action G f v = θ * f v) ∧
    ∀ (μ : ℝ) (g : Fin n → ℝ), g ≠ 0 → (∑ v, g v) = 0 →
      (∀ v, action G g v = μ * g v) → μ ≤ θ

theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a : G ≃g G),
      (∀ u v, ∃ t : G ≃g G, t u = v) →
      (∀ u, ∃ d : ℕ, within G (d + 1) u (a u) = true ∧
        within G d u (a u) = false ∧ ∀ v, v ≠ a u → within G d u v = true) →
      ∀ f, IsSecondEigenvector G f → ∀ u, f u = -f (a u) := by
  sorry

end OMA.S_mo_364724
