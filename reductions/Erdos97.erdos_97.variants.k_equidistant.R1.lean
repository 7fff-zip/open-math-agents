import FormalConjectures.ErdosProblems.«97»

-- Reduction Erdos97.erdos_97.variants.k_equidistant.R1 of Erdős Problem 97 (k-equidistant)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Similarity-normalized coordinate reduction of Erdős Problem 97 (`k_equidistant`)

Generalizing the planar similarity reduction of `Erdos97.erdos_97`, any nonempty finite
convex-independent set `A ⊆ ℝ²` with the `k`-equidistant property (`k ≥ 1`) has `A.card ≥ k + 1`
(since any `p₀ ∈ A` has at least `k` points at distance `r₀ > 0`, none equal to `p₀`). Translating
`p₀ ↦ (0, 0)`, scaling by `1 / r₀`, and rotating an `r₀`-equidistant neighbor `q₁` to `(1, 0)`
reduces `Erdos97.erdos_97.variants.k_equidistant` losslessly to a normalized polynomial coordinate
system over `Fin n → ℝ` (`k + 1 ≤ n`) with `(x 0, y 0) = (0, 0)`, `(x 1, y 1) = (1, 0)`, `s 0 = 1`,
squared-distance `k`-equidistance, and explicit barycentric convex independence.
-/

namespace OMA.R_Erdos97_erdos_97_variants_k_equidistant_R1

open EuclideanGeometry

/-- Bridge: `A.card ≥ k + 1`, planar similarity normalization (`p₀ ↦ (0, 0)`, `r₀ ↦ 1`,
`q₁ ↦ (1, 0)`), and barycentric `ConvexIndep` unpacking reduce `k_equidistant` to pure coordinate
equations over `Fin n → ℝ`. -/
def H1 : Prop :=
  (∃ k : ℕ, ∃ (hk : 1 ≤ k), ∀ (n : ℕ) (hn : k + 1 ≤ n) (x y s : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    x ⟨1, by omega⟩ = 1 → y ⟨1, by omega⟩ = 0 →
    s ⟨0, by omega⟩ = 1 → (∀ i, 0 < s i) →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ¬ (∀ i : Fin n,
      k ≤ (Finset.univ.filter fun j : Fin n => (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).card)) →
  ∃ k : ℕ, ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬ Erdos97.HasNEquidistantProperty k A

/-- Open core: there exists `k ≥ 1` such that no similarity-normalized convex-independent
configuration of `n ≥ k + 1` distinct points `(x i, y i) ∈ ℝ²` (`(x 0, y 0) = (0, 0)`,
`(x 1, y 1) = (1, 0)`, `s 0 = 1`, `s i > 0`) gives every point `i` at least `k` points `j`
satisfying `(x i - x j) ^ 2 + (y i - y j) ^ 2 = s i`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∃ (hk : 1 ≤ k), ∀ (n : ℕ) (hn : k + 1 ≤ n) (x y s : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    x ⟨1, by omega⟩ = 1 → y ⟨1, by omega⟩ = 0 →
    s ⟨0, by omega⟩ = 1 → (∀ i, 0 < s i) →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ¬ (∀ i : Fin n,
      k ≤ (Finset.univ.filter fun j : Fin n => (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).card)

theorem main : H1 → H2 → type_of% @Erdos97.erdos_97.variants.k_equidistant :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos97_erdos_97_variants_k_equidistant_R1
