import OMAReductions.R_Erdos686_erdos_686_variants_square_R1

/-!
# Erdős Problem 686 (squares), beyond `(4s + 6)^2`: split off the squares `(4(2s + 3)^2 - 1)^2`

A length-two representation `N = (m + 1)(m + 2) / ((n + 1)(n + 2))` with `N = a^2` is a solution
of the Pell equation `X^2 - ((2n + 3)^2 - 1) Y^2 = 1` with `X = 2m + 3`, `Y = a`, whose fundamental
solution is `(2n + 3, 1)`. The second solution `Y = 2(2n + 3)` gives the family `(4s + 6)^2`
already split off in `Erdos686.erdos_686.variants.square.R1`. The third solution
`Y = 4x^2 - 1`, `X = 4x^3 - 3x` with `x = 2n + 3` gives the family
`N = (4(2s + 3)^2 - 1)^2` with `n = s` and `m = 16s^3 + 72s^2 + 105s + 48`
(for `s = 0`: `1225 = (49 · 50) / (1 · 2)`), by the identity
`x^2 (4x^2 - 3)^2 - 1 = (4x^2 - 1)^2 (x^2 - 1)`.
H1 records this family; H2 is every other square, which still contains `N = 4` and `N = 25`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1

/-- The squares `(4(2s + 3)^2 - 1)^2`. -/
def H1 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (∃ s : ℕ, N = (4 * (2 * s + 3) ^ 2 - 1) ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- Every square outside both families. -/
def H2 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (¬ ∃ s : ℕ, N = (4 * s + 6) ^ 2) →
    (¬ ∃ s : ℕ, N = (4 * (2 * s + 3) ^ 2 - 1) ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1.H2 := by
  intro h1 h2 N hN hsq h0
  by_cases h : ∃ s : ℕ, N = (4 * (2 * s + 3) ^ 2 - 1) ^ 2
  · exact h1 N hN hsq h
  · exact h2 N hN hsq h0 h

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1
