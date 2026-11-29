import FormalConjectures.ErdosProblems.«400»

-- Reduction Erdos400.erdos_400.parts.ii.R1 of Erdős Problem 400 (Part ii)
-- Credit: @Oceanswave

/-!
# Intrinsic Normal-Order (`c log n` ↔ `c log x`) Reduction of Erdős Problem 400 (Part ii)

Reduces Erdős Problem 400(ii) (almost all `n ≤ x` satisfy `g_k(n) = c_k log x + o(log x)`) into
two exact, lossless components:
1. `H1`: **Hardy–Ramanujan Window-Truncation & Log-Replacement Bridge** — splits `[1, x]` at
   `x / log x` (whose left tail has density `≤ 1 / log x → 0`, while on `(x / log x, x]` we have
   `0 ≤ log x - log n ≤ log (log x) = o(log x)`), proving that the intrinsic normal-order
   statement `|g_k(n) - c log n| ≤ ε log n` implies the endpoint form `|g_k(n) - c log x| ≤ ε log x`.
2. `H2`: **Intrinsic Normal-Order Core** — for every `k ≥ 2`, there exists `c : ℝ` such that `g_k(n)`
   has normal order `c * Real.log n`.
-/

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1

open Filter Finset
open scoped Topology Classical

/-- Window-truncation and log-replacement bridge: normal order `c * Real.log n` for `Erdos400.g k n`
implies the endpoint concentration `|g_k(n) - c * Real.log x| ≤ ε * Real.log x` for almost all
`n ∈ Icc 1 x`. -/
def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ))).card : ℝ) / (x : ℝ))
      atTop (𝓝 1)) →
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (x : ℝ)| ≤ ε * Real.log (x : ℝ))).card : ℝ) / (x : ℝ))
      atTop (𝓝 1)

/-- Intrinsic normal-order core: for every `k ≥ 2`, there exists `c : ℝ` such that for every
`ε > 0`, the proportion of `n ∈ [1, x]` satisfying `|g_k(n) - c * Real.log n| ≤ ε * Real.log n`
tends to `1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, ∀ ε : ℝ, 0 < ε →
    Tendsto (fun x : ℕ =>
      (((Icc 1 x).filter (fun n =>
        |(Erdos400.g k n : ℝ) - c * Real.log (n : ℝ)| ≤ ε * Real.log (n : ℝ))).card : ℝ) / (x : ℝ))
      atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @Erdos400.erdos_400.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos400_erdos_400_parts_ii_R1
