import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1
import Mathlib

/-!
# Super-polylogarithmic saving for progressions of length at least five, up to a constant factor

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R1.H1.R1.H2` (for every `k ≥ 5` some `A > 1`, `c > 0` with
`r k N ≤ N * exp (-c * (log (log N)) ^ A)` for all large `N`) to:

1. `H1` (absorbing the constant): for every real `C`, `c > 0` and `A > 0`, eventually in `N`,
   `C * N * exp (-c * (log (log N)) ^ A) ≤ N * exp (-(c / 2) * (log (log N)) ^ A)`,
   because `(log (log N)) ^ A → ∞`, so `C * exp (-(c / 2) * (log (log N)) ^ A) ≤ 1` eventually.
2. `H2` (the saving with an implied constant): for every `k ≥ 5` some `A > 1`, `c > 0` and `C` with
   `r k N ≤ C * N * exp (-c * (log (log N)) ^ A)` for all large `N`.

`main` takes `A` and `c / 2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2

open Erdos142 Filter Real
open scoped Topology

/-- A constant factor is absorbed by halving the constant in the exponent. -/
def H1 : Prop :=
  ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)

/-- The super-polylogarithmic saving for every length `k ≥ 5` with an implied constant. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, C, hA, hc, hev⟩ := h2 k hk
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [hev, h1 C c A hc (by linarith)] with N hN hC
  exact hN.trans hC

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R1_H1_R1_H2_R2
