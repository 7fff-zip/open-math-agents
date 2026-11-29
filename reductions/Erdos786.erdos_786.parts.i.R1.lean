import FormalConjectures.ErdosProblems.«786»

-- Reduction Erdos786.erdos_786.parts.i.R1 of Erdős Problem 786 — i
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ Cauchy-density and disjoint-product reduction of Erdős Problem 786 (i)

For every `ε ∈ (0, 1]`:
1. Discretizing `ε` to `1 / k` (`k ≥ 1`) and requiring lower density `≥ 1 - 1 / (2 * k) > 1 - ε`
   together with the pure-`ℕ` cleared-denominator Cauchy condition on `c N = ((range N).filter (· ∈ A)).card`
   synthesizes a unique limit density `δ > 1 - ε` with `A.HasDensity δ` by Cauchy completeness of `ℝ`.
2. Since `0 ∉ A`, cancelling common factors `a ∩ b` reduces `A.IsMulCardSet` to checking equal
   products only on **disjoint** finite subsets `Disjoint a b`.

This eliminates `ε`, `∃ δ : ℝ`, `HasDensity`, `Tendsto`, `ℝ`, and common factors in `IsMulCardSet`.
-/

namespace OMA.R_Erdos786_erdos_786_parts_i_R1

open Erdos786
open scoped Classical

/-- Bridge: Cauchy completeness for `partialDensity` and `a ∩ b` factor cancellation reduce
`Erdos786.erdos_786.parts.i` to a pure-`ℕ` counting and disjoint-product statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ A : Set ℕ, 0 ∉ A ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 * k - 1) * N ≤ 2 * k * ((Finset.range N).filter (· ∈ A)).card) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range M).filter (· ∈ A)).card * N ≤
        m * ((Finset.range N).filter (· ∈ A)).card * M + M * N) ∧
    (∀ a b : Finset ℕ, (a : Set ℕ) ⊆ A → (b : Set ℕ) ⊆ A → Disjoint a b →
      a.prod id = b.prod id → a.card = b.card)) →
  ∀ ε > (0 : ℝ), ε ≤ 1 →
    ∃ (A : Set ℕ) (δ : ℝ), 0 ∉ A ∧ 1 - ε < δ ∧ A.HasDensity δ ∧ A.IsMulCardSet

/-- Open core: for every `k ≥ 1`, there exists `A ⊆ ℕ \ {0}` whose prefix counts
`c N = |A ∩ [0, N)|` satisfy `2k * c N ≥ (2k - 1) * N` eventually, the pure-`ℕ` Cauchy condition
`m * c M * N ≤ m * c N * M + M * N`, and equal products only for disjoint subsets of equal size. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ A : Set ℕ, 0 ∉ A ∧
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (2 * k - 1) * N ≤ 2 * k * ((Finset.range N).filter (· ∈ A)).card) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ M : ℕ, N₀ ≤ M → ∀ N : ℕ, N₀ ≤ N →
      m * ((Finset.range M).filter (· ∈ A)).card * N ≤
        m * ((Finset.range N).filter (· ∈ A)).card * M + M * N) ∧
    (∀ a b : Finset ℕ, (a : Set ℕ) ⊆ A → (b : Set ℕ) ⊆ A → Disjoint a b →
      a.prod id = b.prod id → a.card = b.card)

theorem main : H1 → H2 → type_of% @Erdos786.erdos_786.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos786_erdos_786_parts_i_R1
