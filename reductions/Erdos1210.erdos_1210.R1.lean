import FormalConjectures.ErdosProblems.«1210»

-- Reduction Erdos1210.erdos_1210.R1 of Erdős Problem 1210
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reflected pure-ℚ reciprocal-sum reduction of Erdős Problem 1210

Substituting `b = n - a` reflects any pairwise coprime subset `A ⊆ [1, n)` bijectively onto
`B ⊆ [1, n)` with `∑ a ∈ A, 1 / (n - a) = ∑ b ∈ B, 1 / b`. Splitting off `b = 1` (which
contributes at most `1`, absorbed into the additive constant `C + 1`), replacing `C : ℝ` by an
integer `C : ℕ`, and transporting the finite rational inequality from `ℚ` to `ℝ` eliminates `ℝ`,
real subtraction `(n : ℝ) - a`, and the `b = 1` boundary case losslessly.
-/

namespace OMA.R_Erdos1210_erdos_1210_R1

open Finset

/-- Bridge: reflection `b = n - a`, splitting off `b = 1`, and `ℚ ↪ ℝ` order embedding reduce
`Erdos1210.erdos_1210` to a pure-`ℚ` reciprocal-sum bound on `B ⊆ [2, n)`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ n : ℕ, ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    ∑ b ∈ B, (1 : ℚ) / (b : ℚ) ≤ (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ)) →
  ∃ C : ℝ, ∀ n : ℕ, ∀ A : Finset ℕ,
    (∀ a ∈ A, 1 ≤ a ∧ a < n) →
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.Coprime b) →
    ∑ a ∈ A, (1 / ((n : ℝ) - a)) ≤ (∑ p ∈ (range n).filter Prime, (1 / (p : ℝ))) + C

/-- Open core: there exists `C : ℕ` such that for every `n : ℕ` and every `B ⊆ [2, n)` whose
reflected elements `n - b` are pairwise coprime, `∑_{b ∈ B} 1 / b ≤ ∑_{p < n prime} 1 / p + C`
in `ℚ`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ∀ B : Finset ℕ,
    (∀ b ∈ B, 2 ≤ b ∧ b < n) →
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → (n - x).Coprime (n - y)) →
    ∑ b ∈ B, (1 : ℚ) / (b : ℚ) ≤ (∑ p ∈ (range n).filter Nat.Prime, (1 : ℚ) / (p : ℚ)) + (C : ℚ)

theorem main : H1 → H2 → type_of% @Erdos1210.erdos_1210 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1210_erdos_1210_R1
