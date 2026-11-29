import FormalConjectures.ErdosProblems.«962»

-- Reduction Erdos962.erdos_962.R1 of Erdős Problem 962
-- Credit: @Oceanswave

/-!
# Explicit `o(1)` Error-Function & `Nat.findGreatest` Elimination for Erdős Problem 962

Reduces Erdős Problem 962 (`∃ ε → 0, ∀ᶠ n, log (k n) ≤ (log n)^(1/2 + ε n)`) into two exact,
lossless components:
1. `H1`: **Step-Function `o(1)` Construction & `findGreatest` Bridge** — constructs an explicit
   vanishing sequence `ε : ℕ → ℝ` via a monotone threshold schedule from the discrete `1 / d`
   upper bounds on `Erdos962Prop n r` and unpacks `Erdos962.k n = Nat.findGreatest ...`.
2. `H2`: **Discrete Exponent `1/2 + 1/d` Upper-Bound Core** — for every `d ≥ 1`, eventually in `n`,
   every `r` satisfying `Erdos962Prop n r` obeys `log r ≤ (log n)^(1/2 + 1/d)`.
-/

namespace OMA.R_Erdos962_erdos_962_R1

open Filter Real
open scoped Classical

/-- Step-function `o(1)` construction and `Nat.findGreatest` bridge: uniform eventual bounds
`log r ≤ (log n)^(1/2 + 1/d)` for all `r` satisfying `Erdos962Prop n r` imply `Erdos962.erdos_962`. -/
def H1 : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))) →
  ∃ ε : ℕ → ℝ,
    (∀ δ > (0 : ℝ), ∀ᶠ n : ℕ in atTop, |ε n| < δ) ∧
    ∀ᶠ n : ℕ in atTop,
      Real.log (Erdos962.k n : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + ε n)

/-- Discrete exponent `1/2 + 1/d` upper-bound core: for every `d ≥ 1`, for all sufficiently large
`n`, any `r` with `m + 1, …, m + r` (`m ≤ n`) each having a prime factor `> r` satisfies
`log r ≤ (log n)^(1/2 + 1/d)`. -/
def H2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
    Erdos962.Erdos962Prop n r →
    Real.log (r : ℝ) ≤ Real.rpow (Real.log (n : ℝ)) ((1 : ℝ) / 2 + (1 : ℝ) / (d : ℝ))

theorem main : H1 → H2 → type_of% @Erdos962.erdos_962 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos962_erdos_962_R1
