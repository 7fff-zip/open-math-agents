import FormalConjectures.ErdosProblems.«123»

-- Reduction Erdos123.erdos_123.variants.powers_2_3_5_snug.R1 of Erdős Problem 123 (snug 5-smooth)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ cleared-denominator reduction of Erdős Problem 123 (snug 5-smooth sums)

Unpacking the pointwise submonoid product `powers 2 * powers 3 * powers 5` into explicit powers
`2 ^ a * 3 ^ b * 5 ^ c`, discretizing `ε > 0` to `1 / k` (`k ≥ 1`), and clearing denominators in
`IsSnug ε A` yields an equivalent pure-`ℕ` condition `∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x` with
no `Submonoid`, `IsSnug`, `Finset.min'`, `ℝ`, or `Filter`.
-/

namespace OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1

open Submonoid
open scoped Pointwise

/-- Bridge: 5-smooth submonoid unpacking and cleared-denominator snugness (`k * y < (k + 1) * x`)
imply the real `IsSnug ε A` formulation for all `ε > 0`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, ∃ a b c : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x) ∧
      ∑ x ∈ A, x = n) →
  ∀ ε > (0 : ℝ), Filter.Eventually (fun n : ℕ =>
    ∃ A : Finset ℕ,
      (A : Set ℕ) ⊆ (powers 2 : Set ℕ) * (powers 3 : Set ℕ) * (powers 5 : Set ℕ) ∧
      Erdos123.IsSnug ε A ∧ ∑ x ∈ A, x = n) Filter.atTop

/-- Open core: for every `k ≥ 1`, every sufficiently large `n` is the sum of a finite set `A` of
distinct 5-smooth integers `2 ^ a * 3 ^ b * 5 ^ c` satisfying `k * y < (k + 1) * x` for all
`x, y ∈ A`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, ∃ a b c : ℕ, x = 2 ^ a * 3 ^ b * 5 ^ c) ∧
      (∀ x ∈ A, ∀ y ∈ A, k * y < (k + 1) * x) ∧
      ∑ x ∈ A, x = n

theorem main : H1 → H2 → type_of% @Erdos123.erdos_123.variants.powers_2_3_5_snug :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos123_erdos_123_variants_powers_2_3_5_snug_R1
