import FormalConjectures.ErdosProblems.«91»

-- Reduction Erdos91.erdos_91.R1 of Erdős Problem 91
-- Credit: @Oceanswave

/-!
# `sInf`-Free & Origin-Anchored Non-Similar Minimizers Reduction of Erdős Problem 91

Reduces Erdős Problem 91 (`∀ᶠ n : ℕ in atTop, ¬ Erdos91.UniqueMinimizer n`) into two exact,
lossless components:
1. `H1`: **`minimalDistinctDistances` `sInf`-Elimination & `UniqueMinimizer`-Contradiction Bridge** —
   proves that universal distinct-distance minimality over all `n`-point sets `C : Finset ℝ²`
   implies `distinctDistances A = minimalDistinctDistances ℝ² n` via `IsLeast.csInf_eq` (and
   hence `Erdos91.IsOptimal A n`), and uses a pair of non-similar origin-anchored minimizers to
   refute `Erdos91.UniqueMinimizer n`.
2. `H2`: **Origin-Anchored `sInf`-Free Non-Similar Minimizers Core** — eliminates `UniqueMinimizer`,
   `IsOptimal`, `minimalDistinctDistances`, `sInf`, and `Filter.atTop` completely, while anchoring
   both point sets at the origin (`0 ∈ A ∧ 0 ∈ B`): eventually every `n` admits two `n`-point sets
   `A, B : Finset ℝ²` with `0 ∈ A`, `0 ∈ B`, minimizing `distinctDistances` among all `n`-point
   sets, with no `DilationEquiv` mapping `A` onto `B`.
-/

namespace OMA.R_Erdos91_erdos_91_R1

open Finset EuclideanGeometry Filter

/-- `minimalDistinctDistances` `sInf`-elimination and `UniqueMinimizer`-contradiction bridge:
existence of two origin-anchored non-similar minimizers for large `n` implies `Erdos91.erdos_91`. -/
def H1 : Prop :=
  (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ (0 : ℝ²) ∈ A ∧ (0 : ℝ²) ∈ B ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances A ≤ distinctDistances C) ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances B ≤ distinctDistances C) ∧
    ¬ ∃ f : ℝ² ≃ᵈ ℝ², (f '' (A : Set ℝ²)) = (B : Set ℝ²)) →
  ∀ᶠ n : ℕ in atTop, ¬ Erdos91.UniqueMinimizer n

/-- Origin-anchored `sInf`-free non-similar minimizers core: there exists `N` such that for all
`n ≥ N`, there are two `n`-point configurations `A, B : Finset ℝ²` containing `0`, each
minimizing `distinctDistances` among all `n`-point sets, that are not related by any `DilationEquiv`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ A B : Finset ℝ²,
    A.card = n ∧ B.card = n ∧ (0 : ℝ²) ∈ A ∧ (0 : ℝ²) ∈ B ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances A ≤ distinctDistances C) ∧
    (∀ C : Finset ℝ², C.card = n → distinctDistances B ≤ distinctDistances C) ∧
    ¬ ∃ f : ℝ² ≃ᵈ ℝ², (f '' (A : Set ℝ²)) = (B : Set ℝ²)

theorem main : H1 → H2 → type_of% @Erdos91.erdos_91 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos91_erdos_91_R1
