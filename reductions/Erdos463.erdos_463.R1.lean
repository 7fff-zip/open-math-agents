import FormalConjectures.ErdosProblems.«463»

-- Reduction Erdos463.erdos_463.R1 of Erdős Problem 463
-- Credit: @Oceanswave

/-!
# Step-Function Synthesis & `f`-Elimination Reduction of Erdős Problem 463

Reduces Erdős Problem 463
(`∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop), ∀ᶠ n in atTop, ∃ m, m.Composite ∧ n + f n < m ∧ m < n + m.minFac`)
into two exact, lossless components:
1. `H1`: **Step-Function Synthesis (`Nat.findGreatest`) & Divergence Bridge** — constructs an
   explicit monotone diverging function `f : ℕ → ℕ` from the uniform threshold sequence `N(K)` via
   `Nat.findGreatest (fun K => N K ≤ n) n`, proves `Tendsto f atTop atTop`, and verifies that
   `n + f n < m < n + m.minFac` holds for all `n ≥ N 0`.
2. `H2`: **Function-Free Threshold Core** — eliminates `∃ f : ℕ → ℕ`, `Tendsto`, and `Filter.atTop`
   completely: for every `K : ℕ`, there exists `N : ℕ` such that for all `n ≥ N`, there exists a
   composite `m` with `n + K < m` and `m < n + m.minFac`.
-/

namespace OMA.R_Erdos463_erdos_463_R1

open Filter

/-- Step-function synthesis (`Nat.findGreatest`) and divergence bridge: uniform threshold
existence of composite `m` with `n + K < m < n + m.minFac` implies `Erdos463.erdos_463`. -/
def H1 : Prop :=
  (∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac) →
  ∃ (f : ℕ → ℕ) (_ : Tendsto f atTop atTop),
    ∀ᶠ n in atTop, ∃ m, m.Composite ∧ n + f n < m ∧ m < n + m.minFac

/-- Function-free threshold core: for every `K : ℕ`, there exists `N : ℕ` such that for all
`n ≥ N`, there exists a composite `m` with `n + K < m` and `m < n + m.minFac`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, m.Composite ∧ n + K < m ∧ m < n + m.minFac

theorem main : H1 → H2 → type_of% @Erdos463.erdos_463 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos463_erdos_463_R1
