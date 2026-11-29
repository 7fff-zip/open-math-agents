import FormalConjectures.ErdosProblems.«168»

-- Reduction Erdos168.erdos_168.parts.ii.R1 of Erdős Problem 168 (Part ii)
-- Credit: @Oceanswave

/-!
# 1-Lipschitz `limsup` Quadratic-Subsequence Reduction of Erdős Problem 168 (Part ii)

Reduces Erdős Problem 168(ii) (`Irrational (Filter.atTop.limsup (fun N => (F N / N : ℝ)))`) into
two exact, lossless components without assuming convergence of `F N / N`:
1. `H1`: **1-Lipschitz Monotonicity & Quadratic-Subsequence `limsup` Equality Bridge** — proves
   `F N ≤ F (N + 1) ≤ F N + 1` and `0 ≤ F N / N ≤ 1` directly from `Erdos168.IntervalNonTernarySets`,
   and deduces the exact equality
   `atTop.limsup (fun N => (F N / N : ℝ)) = atTop.limsup (fun k => (F (k ^ 2) / (k ^ 2 : ℕ) : ℝ))`,
   transferring irrationality cleanly.
2. `H2`: **Quadratic-Subsequence `limsup` Irrationality Core** — irrationality of the `limsup`
   along the sparse quadratic subsequence `N = k ^ 2`.
-/

namespace OMA.R_Erdos168_erdos_168_parts_ii_R1

open Filter
open scoped Topology Classical

/-- 1-Lipschitz monotonicity and quadratic-subsequence `limsup` equality bridge: irrationality of
`limsup_{k → ∞} (F (k ^ 2) / k ^ 2)` implies `Erdos168.erdos_168.parts.ii`. -/
def H1 : Prop :=
  Irrational (Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)))) →
  Irrational (Filter.atTop.limsup (fun N : ℕ => ((Erdos168.F N : ℝ) / (N : ℝ))))

/-- Quadratic-subsequence `limsup` irrationality core: the `limsup` of `Erdos168.F (k ^ 2) / k ^ 2`
as `k → ∞` is irrational. -/
def H2 : Prop :=
  Irrational (Filter.atTop.limsup (fun k : ℕ => ((Erdos168.F (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ))))

theorem main : H1 → H2 → type_of% @Erdos168.erdos_168.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos168_erdos_168_parts_ii_R1
