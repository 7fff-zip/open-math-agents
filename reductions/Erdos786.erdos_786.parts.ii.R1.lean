import FormalConjectures.ErdosProblems.«786»

-- Reduction Erdos786.erdos_786.parts.ii.R1 of Erdős Problem 786 — ii
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Pure-ℕ disjoint-product and `o(1)`-synthesis reduction of Erdős Problem 786 (ii)

For any family of subsets `A ⊆ [1, N + 1]`:
1. Since `0 ∉ A`, cancelling the intersection `a ∩ b` shows `A.IsMulCardSet` reduces to checking
   equal products only on **disjoint** subsets `Disjoint a b`.
2. Using `Nat.findGreatest` on the threshold sequence `N₀ k`, uniform pure-`ℕ` density bounds
   `(k - 1) * N ≤ k * A.card` synthesize a single sequence `A : ℕ → Set ℕ` and an explicit
   error function `f N = 1 - (A N).ncard / N` with `f =o[atTop] 1`.

This eliminates `∃ A : ℕ → Set ℕ`, `∃ f : ℕ → ℝ`, `=o[atTop]`, `Set.ncard`, `ℝ`, and common
factors in `IsMulCardSet` completely.
-/

namespace OMA.R_Erdos786_erdos_786_parts_ii_R1

open Filter Erdos786

/-- Bridge: `Nat.findGreatest` sequence synthesis, `=o[atTop]` error construction, and `a ∩ b`
factor cancellation reduce `Erdos786.erdos_786.parts.ii` to pure-`ℕ` `Finset ℕ` existence. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
      (k - 1) * N ≤ k * A.card ∧
      ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card) →
  ∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)),
    ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧ (A N).IsMulCardSet

/-- Open core: for every `k ≥ 1`, for all sufficiently large `N`, there is a subset
`A ⊆ {1, ..., N + 1}` with `k * A.card ≥ (k - 1) * N` such that no two disjoint subsets of `A`
of different cardinalities have the same product. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ,
      (∀ x ∈ A, 1 ≤ x ∧ x ≤ N + 1) ∧
      (k - 1) * N ≤ k * A.card ∧
      ∀ a b : Finset ℕ, a ⊆ A → b ⊆ A → Disjoint a b → a.prod id = b.prod id → a.card = b.card

theorem main : H1 → H2 → type_of% @Erdos786.erdos_786.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos786_erdos_786_parts_ii_R1
