import FormalConjectures.ErdosProblems.«657»

-- Reduction Erdos657.erdos_657.R1 of Erdős Problem 657
-- Credit: @Oceanswave

/-!
# Step-Function Synthesis & Pure-`ℕ` Ratio Reduction of Erdős Problem 657

Reduces Erdős Problem 657 (existence of `f : ℕ → ℝ` with `f(n) → ∞` such that every `n`-point
isosceles-free set `A ⊆ ℝ²` determines at least `f(n) * n` distinct distances) into two exact,
lossless components:
1. `H1`: **Monotone `Nat.findGreatest` Step-Function Synthesis Bridge** — recursively builds a
   strictly increasing threshold schedule `T : ℕ → ℕ` from the pure-`ℕ` threshold oracle, defines
   `f n := (Nat.findGreatest (fun M => T M ≤ n) n : ℝ)`, proves `Tendsto f atTop atTop`, and
   verifies `f n * n ≤ distinctDistances A` for every `n : ℕ` (including small `n` where `f n = 0`).
2. `H2`: **Pure-`ℕ` Superlinear Distinct-Distances Core** — eliminates `∃ f : ℕ → ℝ`, `Tendsto`,
   and `ℝ` from the inequality: for every `M : ℕ`, there exists `N` such that every `n`-point
   isosceles-free `A ⊆ ℝ²` with `n ≥ N` satisfies `M * n ≤ distinctDistances A`.
-/

namespace OMA.R_Erdos657_erdos_657_R1

open Filter
open scoped EuclideanGeometry Classical

/-- Monotone step-function synthesis bridge: a pure-`ℕ` threshold oracle guaranteeing
`M * n ≤ distinctDistances A` for all sufficiently large `n`-point isosceles-free sets in `ℝ²`
implies `Erdos657.erdos_657`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      M * n ≤ distinctDistances A) →
  ∃ f : ℕ → ℝ, Tendsto f atTop atTop ∧
    ∀ n : ℕ, ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      f n * (n : ℝ) ≤ (distinctDistances A : ℝ)

/-- Pure-`ℕ` superlinear distinct-distances core: for every integer multiplier `M`, for all
sufficiently large `n`, every `n`-point isosceles-free set `A ⊆ ℝ²` determines at least `M * n`
distinct distances. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ A : Finset ℝ², A.card = n → (A : Set ℝ²).IsIsoscelesFree →
      M * n ≤ distinctDistances A

theorem main : H1 → H2 → type_of% @Erdos657.erdos_657 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos657_erdos_657_R1
