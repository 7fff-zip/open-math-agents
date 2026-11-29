import FormalConjectures.ErdosProblems.«97»

-- Reduction Erdos97.erdos_97.R1 of Erdős Problem 97
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Similarity-normalized coordinate reduction of Erdős Problem 97

Any nonempty finite convex-independent point set `A ⊆ ℝ²` with the 4-equidistant property has at
least 5 points (since any `p₀ ∈ A` has 4 distinct points at distance `r₀ > 0`, none equal to `p₀`).
Applying the planar similarity (translation by `-p₀`, scaling by `1 / r₀`, and orthogonal rotation
sending one `r₀`-equidistant neighbor `q₁` to `(1, 0)`) preserves distances up to scale and
convex independence, reducing Erdős Problem 97 losslessly to a normalized polynomial coordinate
system over `Fin n → ℝ` (`n ≥ 5`) with `(x 0, y 0) = (0, 0)`, `(x 1, y 1) = (1, 0)`, `s 0 = 1`,
squared-distance 4-equidistance, and explicit barycentric non-membership (no `ℝ²`, `Finset ℝ²`,
`dist`, `convexHull`, `ConvexIndep`, or `HasNEquidistantProperty`).
-/

namespace OMA.R_Erdos97_erdos_97_R1

open EuclideanGeometry

/-- Bridge: `A.card ≥ 5`, planar similarity normalization (`p₀ ↦ (0, 0)`, `r₀ ↦ 1`, `q₁ ↦ (1, 0)`),
and barycentric unpacking of `ConvexIndep` reduce `Erdos97.erdos_97` to pure coordinate equations
over `Fin n → ℝ`. -/
def H1 : Prop :=
  (∀ (n : ℕ) (hn : 5 ≤ n) (x y s : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    x ⟨1, by omega⟩ = 1 → y ⟨1, by omega⟩ = 0 →
    s ⟨0, by omega⟩ = 1 → (∀ i, 0 < s i) →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ¬ (∀ i : Fin n,
      4 ≤ (Finset.univ.filter fun j : Fin n => (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).card)) →
  ∀ A : Finset ℝ², A.Nonempty → ConvexIndep A → ¬ Erdos97.HasNEquidistantProperty 4 A

/-- Open core: there is no similarity-normalized convex-independent configuration of `n ≥ 5`
distinct points `(x i, y i) ∈ ℝ²` with `(x 0, y 0) = (0, 0)`, `(x 1, y 1) = (1, 0)`, and squared
radii `s i > 0` (`s 0 = 1`) such that every point `i` has at least 4 points `j` satisfying
`(x i - x j) ^ 2 + (y i - y j) ^ 2 = s i`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 5 ≤ n) (x y s : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    x ⟨1, by omega⟩ = 1 → y ⟨1, by omega⟩ = 0 →
    s ⟨0, by omega⟩ = 1 → (∀ i, 0 < s i) →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ¬ (∀ i : Fin n,
      4 ≤ (Finset.univ.filter fun j : Fin n => (x i - x j) ^ 2 + (y i - y j) ^ 2 = s i).card)

theorem main : H1 → H2 → type_of% @Erdos97.erdos_97 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos97_erdos_97_R1
