import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1

/-!
# Erdős Problem 686 (squares): split off every square root on a Pell chain

Write `x = 2n + 3` and `D = x^2 - 1 = 4(n + 1)(n + 2)`. Since `(m + 1)(m + 2) = ((2m + 3)^2 - 1)/4`,
a length-two representation `a^2 = (m + 1)(m + 2) / ((n + 1)(n + 2))` is a solution `X = 2m + 3`,
`Y = a` of the Pell equation `X^2 - D Y^2 = 1`. Its solutions are the iterates of
`(X, Y) ↦ (x X + D Y, X + x Y)` from `(1, 0)`: `Y = 1, 2x, 4x^2 - 1, 4x(2x^2 - 1), …`.
Every `X` on such a chain is odd, and `a = Y ≥ 2` forces `X ≥ 2n + 7`, i.e. `m ≥ n + 2`.
So every square `a^2 ≥ 2` with `a` on one of these chains (for some `n`) is a ratio of length two;
the families `(4s + 6)^2` and `(4(2s + 3)^2 - 1)^2` split off earlier are the second and third
terms. H1 records all chains; H2 is every square whose root lies on no chain (it contains
`N = 4` and `N = 25`), where a representation needs length at least three.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1

/-- Squares whose root is on a Pell chain (the Pell step for `x = 2n + 3`, `D = 4(n + 1)(n + 2)`). -/
def H1 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (∃ n j : ℕ, N = ((fun z : ℕ × ℕ => ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2))^[j] (1, 0)).2 ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- Every other square. -/
def H2 : Prop :=
  ∀ N ≥ (2 : ℕ), IsSquare N → (¬ ∃ s : ℕ, N = (4 * s + 6) ^ 2) →
    (¬ ∃ s : ℕ, N = (4 * (2 * s + 3) ^ 2 - 1) ^ 2) →
    (¬ ∃ n j : ℕ, N = ((fun z : ℕ × ℕ => ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2))^[j] (1, 0)).2 ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1.H2 := by
  intro h1 h2 N hN hsq h0 h0'
  by_cases h : ∃ n j : ℕ, N = ((fun z : ℕ × ℕ => ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2))^[j] (1, 0)).2 ^ 2
  · exact h1 N hN hsq h
  · exact h2 N hN hsq h0 h0' h

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1
