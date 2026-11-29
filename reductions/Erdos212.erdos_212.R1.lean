import FormalConjectures.ErdosProblems.«212»

-- Reduction Erdos212.erdos_212.R1 of Erdős Problem 212
-- Credit: @Oceanswave

/-!
# Countable Coordinate & Rational-Disk Density Reduction of Erdős Problem 212

Reduces Erdős Problem 212
(`∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast`)
into two exact, lossless components:
1. `H1`: **Gaussian-Rational Approximation & Squared-Distance Extraction Bridge** — embeds real
   coordinate sequences `x, y : ℕ → ℝ` into `ℂ` via `z n = ⟨x n, y n⟩`, proves `Dense (Set.range z)`
   by approximating arbitrary `w : ℂ` with Gaussian rationals `p + q * I` (`exists_rat_btwn`) and
   invoking the rational-disk hitting condition, and extracts exact rational distances
   `dist (z m) (z n) = (r : ℝ)` from `(x m - x n) ^ 2 + (y m - y n) ^ 2 = (r : ℝ) ^ 2` (`0 ≤ r : ℚ`).
2. `H2`: **Countable Rational-Distance Coordinate Core** — eliminates `ℂ`, `Dense`, `Set.Pairwise`,
   `dist`, and `Set.range Rat.cast` completely: there exist `x, y : ℕ → ℝ` hitting every rational
   open disk `(x n - p)^2 + (y n - q)^2 < 1 / k^2` (`p, q : ℚ`, `k ≥ 1`) such that every squared
   pairwise distance `(x m - x n)^2 + (y m - y n)^2` is the square of a nonnegative rational `r : ℚ`.
-/

namespace OMA.R_Erdos212_erdos_212_R1

/-- Gaussian-rational approximation and squared-distance extraction bridge: countable real
coordinate sequences hitting every rational disk with rational pairwise distances imply
`Erdos212.erdos_212`. -/
def H1 : Prop :=
  (∃ x y : ℕ → ℝ,
    (∀ p q : ℚ, ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ,
      (x n - (p : ℝ)) ^ 2 + (y n - (q : ℝ)) ^ 2 < 1 / ((k : ℝ) ^ 2)) ∧
    (∀ m n : ℕ, ∃ r : ℚ, 0 ≤ r ∧ (x m - x n) ^ 2 + (y m - y n) ^ 2 = (r : ℝ) ^ 2)) →
  ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast

/-- Countable rational-distance coordinate core: there exist `x, y : ℕ → ℝ` hitting every
rational disk of radius `1 / k` (`k ≥ 1`) with `(x m - x n) ^ 2 + (y m - y n) ^ 2 = (r : ℝ) ^ 2`
for some `0 ≤ r : ℚ` for all `m, n`. -/
def H2 : Prop :=
  ∃ x y : ℕ → ℝ,
    (∀ p q : ℚ, ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ,
      (x n - (p : ℝ)) ^ 2 + (y n - (q : ℝ)) ^ 2 < 1 / ((k : ℝ) ^ 2)) ∧
    (∀ m n : ℕ, ∃ r : ℚ, 0 ≤ r ∧ (x m - x n) ^ 2 + (y m - y n) ^ 2 = (r : ℝ) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos212.erdos_212 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos212_erdos_212_R1
