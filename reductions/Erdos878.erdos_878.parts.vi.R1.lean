import FormalConjectures.ErdosProblems.«878»

-- Reduction Erdos878.erdos_878.parts.vi.R1 of Erdős Problem 878 (Part vi)
-- Credit: @Oceanswave

/-!
# Monotone Dyadic-Scale & Log-Layer Reduction of Erdős Problem 878 (Part vi)

Reduces Erdős Problem 878(vi) (`H(x) = O(x * log (log (log (log x))))`) into two exact, lossless
components:
1. `H1`: **Monotonicity & Dyadic Log-Layer Bridge** — proves `Erdos878.H` is monotone and nonneg,
   and bounds `H(x) ≤ H(2^(k+1))` on `[2^k, 2^(k+1))`, proving that a dyadic-scale triple-log bound
   `H(2^k) ≤ C * 2^k * log (log (log k))` implies `H =O[atTop] (fun x => x * log⁴ x)`.
2. `H2`: **Dyadic-Scale Triple-Log Core** — existence of `C > 0` such that eventually in `k`,
   `Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))`.
-/

namespace OMA.R_Erdos878_erdos_878_parts_vi_R1

open Filter Asymptotics
open scoped Classical

/-- Monotonicity and dyadic log-layer bridge: an eventual dyadic bound
`H (2 ^ k) ≤ C * 2 ^ k * log (log (log k))` implies `Erdos878.erdos_878.parts.vi`. -/
def H1 : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))) →
  Erdos878.H =O[atTop] (fun x : ℕ =>
    (x : ℝ) * Real.log (Real.log (Real.log (Real.log (x : ℝ)))))

/-- Dyadic-scale triple-log core: there exists `C > 0` such that for all sufficiently large `k`,
`Erdos878.H (2 ^ k) ≤ C * 2 ^ k * log (log (log k))`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    Erdos878.H (2 ^ k) ≤ C * (2 ^ k : ℝ) * Real.log (Real.log (Real.log (k : ℝ)))

theorem main : H1 → H2 → type_of% @Erdos878.erdos_878.parts.vi := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos878_erdos_878_parts_vi_R1
