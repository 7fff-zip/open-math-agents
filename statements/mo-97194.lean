import Mathlib

/-!
# A special 1-factorization of regular bipartite graphs

Source: https://mathoverflow.net/questions/97194
Credit: Sudharsan Rajendiran

Let `n = 2k + 1`, `|X| = |Y| = n` and `G = (X, Y, E)` a `(k+1)`-regular bipartite graph. Let `M`
be a perfect matching of `G` such that every 4-cycle of `G` meets `M` in at most one edge. The
question asks: does `G` always have a 1-factorization `M, M_1, ..., M_k` such that `M ∪ M_i` is a
Hamiltonian cycle for each `1 ≤ i ≤ k`? We state the affirmative answer.

Conventions: `X = Y = Fin n` and `G` is given by its biadjacency relation `adj x y` (`x ∈ X`,
`y ∈ Y`); regularity counts neighbours on both sides. A perfect matching is a permutation `μ` with
`adj x (μ x)` for all `x` (`x` is matched to `μ x`). Two edges of `M` in a 4-cycle are opposite
edges `x₁ μ x₁`, `x₂ μ x₂`, so the 4-cycle condition says that there are no distinct `x₁, x₂` with
`adj x₁ (μ x₂)` and `adj x₂ (μ x₁)`. The matchings `M_1, ..., M_k` are permutations `σ i`; the
factorization condition says every edge lies in exactly one of `M, M_1, ..., M_k`. The union of the
disjoint perfect matchings `μ` and `σ i` is a Hamiltonian cycle of the bipartite graph iff the
permutation `x ↦ μ⁻¹ (σ i x)` of `X` is a single cycle through all `n` vertices.
-/

namespace OMA.S_mo_97194

/-- `adj` is `(k+1)`-regular on both sides. -/
def Regular {n : ℕ} (adj : Fin n → Fin n → Prop) (d : ℕ) : Prop :=
  (∀ x, {y | adj x y}.ncard = d) ∧ ∀ y, {x | adj x y}.ncard = d

/-- `μ` is a perfect matching of `G` such that every 4-cycle meets it in at most one edge. -/
def GoodMatching {n : ℕ} (adj : Fin n → Fin n → Prop) (μ : Equiv.Perm (Fin n)) : Prop :=
  (∀ x, adj x (μ x)) ∧ ∀ x₁ x₂, x₁ ≠ x₂ → ¬ (adj x₁ (μ x₂) ∧ adj x₂ (μ x₁))

/-- `μ, σ 0, ..., σ (k-1)` form a 1-factorization of `G`: they are perfect matchings of `G`, pairwise
edge-disjoint, and together cover every edge. -/
def OneFactorization {n k : ℕ} (adj : Fin n → Fin n → Prop) (μ : Equiv.Perm (Fin n))
    (σ : Fin k → Equiv.Perm (Fin n)) : Prop :=
  (∀ i x, adj x (σ i x)) ∧ (∀ i x, σ i x ≠ μ x) ∧ (∀ i j x, i ≠ j → σ i x ≠ σ j x) ∧
    ∀ x y, adj x y → y = μ x ∨ ∃ i, y = σ i x

theorem main :
    ∀ (k : ℕ) (adj : Fin (2 * k + 1) → Fin (2 * k + 1) → Prop) (μ : Equiv.Perm (Fin (2 * k + 1))),
      Regular adj (k + 1) → GoodMatching adj μ →
      ∃ σ : Fin k → Equiv.Perm (Fin (2 * k + 1)), OneFactorization adj μ σ ∧
        ∀ i, (μ⁻¹ * σ i).IsCycle ∧ (μ⁻¹ * σ i).support = Finset.univ := by
  sorry

end OMA.S_mo_97194
