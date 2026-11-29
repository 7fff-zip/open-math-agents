import FormalConjectures.ErdosProblems.«208»

-- Reduction Erdos208.erdos_208.parts.ii.R1 of Erdős Problem 208 (part ii)
-- Credit: @Oceanswave

/-!
# `o(1)`-Synthesis & `Nat.nth`-Free Short-Interval Reduction of Erdős Problem 208 (part ii)

Reduces Erdős Problem 208 part (ii)
(`∃ c =o[atTop] 1, ∀ᶠ n, s(n+1) - s(n) ≤ (1 + c n) * (π^2/6) * log(s n) / log(log(s n))`)
into two exact, lossless components:
1. `H1`: **`Nat.nth Squarefree` Least-Successor Property & Explicit `o(1)`-Error Synthesis Bridge** —
   proves infinitude of squarefree integers and strict monotonicity/least-successor minimality of
   `s = Nat.nth Squarefree`, synthesizes the explicit nonnegative excess error sequence
   `c n = max 0 (((s (n + 1) - s n) * log (log (s n))) / ((π ^ 2 / 6) * log (s n)) - 1)`, and
   proves `c =o[atTop] 1` from rational-precision short-interval existence of squarefree numbers.
2. `H2`: **`Nat.nth`-Free & `o(1)`-Free Squarefree Short-Interval Core** — eliminates `∃ c : ℕ → ℝ`,
   `=o[atTop]`, and `Nat.nth Squarefree` completely: for every `k ≥ 1`, eventually every `x : ℕ`
   admits a squarefree `y > x` with `y - x ≤ (1 + 1/k) * (π^2 / 6) * log x / log (log x)`.
-/

namespace OMA.R_Erdos208_erdos_208_parts_ii_R1

open Filter Real Erdos208.erdos208

/-- `Nat.nth Squarefree` least-successor property and explicit `o(1)`-error synthesis bridge:
short-interval existence of squarefree integers implies `Erdos208.erdos_208.parts.ii`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧
      ((y - x : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (x : ℝ) / log (log (x : ℝ))) →
  ∃ (c : ℕ → ℝ), (c =o[atTop] (1 : ℕ → ℝ)) ∧ ∀ᶠ n in atTop,
    s (n + 1) - s n ≤ (1 + (c n)) * (π ^ 2 / 6) * log (s n) / log (log (s n))

/-- `Nat.nth`-free and `o(1)`-free squarefree short-interval core: for every `k ≥ 1`, for all
sufficiently large `x`, there exists a squarefree `y > x` with
`y - x ≤ (1 + 1 / k) * (π ^ 2 / 6) * log x / log (log x)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    ∃ y : ℕ, x < y ∧ Squarefree y ∧
      ((y - x : ℕ) : ℝ) ≤ (1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * log (x : ℝ) / log (log (x : ℝ))

theorem main : H1 → H2 → type_of% @Erdos208.erdos_208.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos208_erdos_208_parts_ii_R1
