import FormalConjectures.ErdosProblems.«1206»

-- Reduction Erdos1206.erdos_1206.parts.ii.R1 of Erdős Problem 1206 (part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Positive-Density Cube-Sidon Reduction of Erdős Problem 1206 (part ii)

Reduces Erdős Problem 1206 part (ii) (`∃ A : Set ℕ, A.Infinite ∧ 0 < A.lowerDensity ∧ IsSidon ((· ^ 3) '' A)`)
into two exact, lossless components:
1. `H1`: **Cube-Injectivity, Infinitude-from-Density & `liminf` Lower-Density Bridge** — proves
   that any set `A : Set ℕ` satisfying an eventual linear counting bound `N ≤ K * ((range N).filter (· ∈ A)).card`
   is automatically infinite (`A.Infinite`) and has strictly positive lower density `0 < A.lowerDensity`
   (bridging `Set.partialDensity` to `Finset.range` counts and bounding `Filter.liminf` below by `1 / K`),
   and transfers the preimage cube-Sidon condition to `IsSidon ((fun a => a ^ 3) '' A)`.
2. `H2`: **Pure-`ℕ` Linear-Count Cube-Sidon Core** — eliminates `A.Infinite`, `Set.lowerDensity`,
   `Filter.liminf`, `Set.partialDensity`, `ℝ`, and `IsSidon` completely: there exist `A : Set ℕ`
   and `K ≥ 1`, `N0` such that `∀ a b c d ∈ A, a^3 + b^3 = c^3 + d^3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)`
   and `∀ N ≥ N0, N ≤ K * ((Finset.range N).filter (· ∈ A)).card`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R1

open scoped Classical

/-- Cube-injectivity, infinitude-from-density, and `liminf` lower-density bridge: a pure-`ℕ`
linear-count cube-Sidon set implies `Erdos1206.erdos_1206.parts.ii`. -/
def H1 : Prop :=
  (∃ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
      N ≤ K * ((Finset.range N).filter (· ∈ A)).card) →
  ∃ A : Set ℕ, A.Infinite ∧ 0 < A.lowerDensity ∧ IsSidon ((fun a : ℕ => a ^ 3) '' A)

/-- Pure-`ℕ` linear-count cube-Sidon core: there exist `A : Set ℕ` and `K ≥ 1`, `N0` such that `A`
has no nontrivial cube-sum collisions and satisfies `N ≤ K * ((Finset.range N).filter (· ∈ A)).card`
for all `N ≥ N0`. -/
def H2 : Prop :=
  ∃ A : Set ℕ,
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    ∃ K N0 : ℕ, 1 ≤ K ∧ ∀ N : ℕ, N0 ≤ N →
      N ≤ K * ((Finset.range N).filter (· ∈ A)).card

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1206_erdos_1206_parts_ii_R1
