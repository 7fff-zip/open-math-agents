import FormalConjectures.ErdosProblems.«686»

/-!
# Erdős Problem 686 (squares): split off the squares of numbers `≡ 2 (mod 4)`, `≥ 6`

For `N = (4s + 6)^2 = 4(2s + 3)^2` there is a length-two representation with `n = s` and
`m = (2s + 3)^2 - 2`:
`(m + 1)(m + 2) = ((2s+3)^2 - 1)(2s+3)^2 = (2s+2)(2s+4)(2s+3)^2 = 4(2s+3)^2 (s+1)(s+2)`,
so `N = (m+1)(m+2) / ((n+1)(n+2))` with `m ≥ n + 2`. A brute-force search over `k ≤ 8`
confirms these are the first square values of length-two ratios (36, 100, 196, 324, …; the
sporadic 1225 = (49·50)/(1·2) is the next one). H1 records this family; H2 is every other
square, which contains the open cases `N = 4` and `N = 25`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos686_erdos_686_variants_square_R1

/-- The squares `(4s + 6)^2`. -/
def H1 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (∃ s : ℕ, N = (4 * s + 6) ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- Every other square. -/
def H2 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (¬ ∃ s : ℕ, N = (4 * s + 6) ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.square := by
  intro h1 h2 N hN hsq
  by_cases h : ∃ s : ℕ, N = (4 * s + 6) ^ 2
  · exact h1 N hN hsq h
  · exact h2 N hN hsq h

end OMA.R_Erdos686_erdos_686_variants_square_R1
