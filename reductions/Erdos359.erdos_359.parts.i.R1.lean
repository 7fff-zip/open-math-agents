import FormalConjectures.ErdosProblems.«359»

-- Reduction Erdos359.erdos_359.parts.i.R1 of Erdős Problem 359 (part i)
-- Credit: @Oceanswave

/-!
# Dyadic-Subsequence & Pure-`ℕ` Monotone Reduction of Erdős Problem 359 (part i)

Reduces Erdős Problem 359 part (i)
(`∀ A : ℕ → ℕ, IsGoodFor A 1 → atTop.Tendsto (fun k ↦ (A k : ℝ) / k) atTop`) into two exact,
lossless components:
1. `H1`: **Monotone Dyadic-Interval Squeezing Bridge** — exploits strict monotonicity of `A` from
   `IsGoodFor A 1` to bound `A k / k ≥ A (2 ^ m) / (2 * 2 ^ m)` across each dyadic block
   `2 ^ m ≤ k < 2 ^ (m + 1)` (with `m = Nat.log 2 k`), lifting pure-`ℕ` lower bounds
   `M * 2 ^ m ≤ A (2 ^ m)` along the exponentially sparse dyadic subsequence into full divergence
   `A k / k → ∞`.
2. `H2`: **Pure-`ℕ` Dyadic-Subsequence Growth Core** — eliminates `ℝ`, division, `Tendsto`, and
   all non-dyadic indices completely: for every `A` with `IsGoodFor A 1` and every `M : ℕ`,
   eventually `M * 2 ^ m ≤ A (2 ^ m)`.
-/

namespace OMA.R_Erdos359_erdos_359_parts_i_R1

open Filter

/-- Monotone dyadic-interval squeezing bridge: pure-`ℕ` lower bounds along `k = 2 ^ m` imply
`Erdos359.erdos_359.parts.i`. -/
def H1 : Prop :=
  (∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ M : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    M * 2 ^ m ≤ A (2 ^ m)) →
  ∀ (A : ℕ → ℕ), Erdos359.IsGoodFor A 1 → atTop.Tendsto (fun k ↦ (A k : ℝ) / k) atTop

/-- Pure-`ℕ` dyadic-subsequence growth core: for every `A` satisfying `Erdos359.IsGoodFor A 1`
and every `M : ℕ`, for all sufficiently large `m`, `M * 2 ^ m ≤ A (2 ^ m)`. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ M : ℕ, ∃ m0 : ℕ, ∀ m : ℕ, m0 ≤ m →
    M * 2 ^ m ≤ A (2 ^ m)

theorem main : H1 → H2 → type_of% @Erdos359.erdos_359.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos359_erdos_359_parts_i_R1
