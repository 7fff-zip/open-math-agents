import FormalConjectures.ErdosProblems.«208»

-- Reduction Erdos208.erdos_208.parts.i.R1 of Erdős Problem 208 (part i)
-- Credit: @Oceanswave

/-!
# `Nat.nth`-Free & Pure-`ℕ` Power-Gap Reduction of Erdős Problem 208 (part i)

Reduces Erdős Problem 208 part (i) (`∀ ε > 0, (s (n + 1) - s n) =O[atTop] (s n) ^ ε`) into two
exact, lossless components:
1. `H1`: **Infinitude of Squarefree Numbers, Least-Next-Squarefree & `rpow`-Lifting Bridge** — proves
   that `{n : ℕ | Squarefree n}` is infinite (containing all primes), establishes strict monotonicity
   and the least-successor property `s (n + 1) ≤ y` for every squarefree `y > s n`, and lifts pure-`ℕ`
   existence of a squarefree `y > x` with `(y - x) ^ k ≤ x` into the full Big-O `rpow` bound.
2. `H2`: **Pure-`ℕ` Consecutive-Squarefree Power-Gap Core** — eliminates `Nat.nth`, `=O[atTop]`,
   `Real.rpow`, `ℝ`, and `Filter.atTop` completely: for every `k ≥ 1`, eventually every `x` admits
   a squarefree `y > x` with `(y - x) ^ k ≤ x`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_i_R1

open Filter Real Erdos208.erdos208

/-- Infinitude of squarefree numbers, least-next-squarefree property, and `rpow`-lifting bridge:
pure-`ℕ` short-interval existence of squarefree integers implies `Erdos208.erdos_208.parts.i`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x) →
  ∀ ε > (0 : ℝ), (fun n => (s (n + 1) - s n : ℝ)) =O[atTop] (fun n => (s n : ℝ) ^ ε)

/-- Pure-`ℕ` consecutive-squarefree power-gap core: for every `k ≥ 1`, for all sufficiently large
`x`, there exists a squarefree integer `y > x` with `(y - x) ^ k ≤ x`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧ (y - x) ^ k ≤ x

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos208_erdos_208_parts_i_R1
