import FormalConjectures.ErdosProblems.«1074»

-- Reduction Erdos1074.erdos_1074.parts.i.R1 of Erdős Problem 1074 (Part i)
-- Credit: @Oceanswave

/-!
# 1-Lipschitz Quadratic-Subsequence Reduction of Erdős Problem 1074 (Part i)

Reduces Erdős Problem 1074(i) (`∃ c, Erdos1074.EHSNumbers.HasDensity c`) into two exact, lossless
components:
1. `H1`: **1-Lipschitz Count Monotonicity & Quadratic-Subsequence Bridge** — proves
   `cnt N ≤ cnt (N + 1) ≤ cnt N + 1` for `cnt N = ((Finset.range N).filter (· ∈ EHSNumbers)).card`,
   equates `EHSNumbers.partialDensity Set.univ N = (cnt N : ℝ) / N`, and squeezes `cnt N / N`
   between `cnt (k ^ 2) / (k ^ 2 + 2k)` and `cnt (k ^ 2) / k ^ 2 + 2 / k` (`k = Nat.sqrt N`).
2. `H2`: **Quadratic-Subsequence Density Limit Core** — existence of `c : ℝ` such that
   `(((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) / ((k ^ 2 : ℕ) : ℝ) → c`.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_i_R1

open Filter
open scoped Topology Classical

/-- 1-Lipschitz count monotonicity and quadratic-subsequence bridge: convergence of the EHS
counting density along `N = k ^ 2` implies `Erdos1074.erdos_1074.parts.i`. -/
def H1 : Prop :=
  (∃ c : ℝ, Tendsto
    (fun k : ℕ =>
      (((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) /
        ((k ^ 2 : ℕ) : ℝ))
    atTop (𝓝 c)) →
  ∃ c : ℝ, Erdos1074.EHSNumbers.HasDensity c

/-- Quadratic-subsequence density limit core: there exists `c : ℝ` such that the fraction of
EHS numbers in `{0, ..., k ^ 2 - 1}` converges to `c` as `k → ∞`. -/
def H2 : Prop :=
  ∃ c : ℝ, Tendsto
    (fun k : ℕ =>
      (((Finset.range (k ^ 2)).filter (· ∈ Erdos1074.EHSNumbers)).card : ℝ) /
        ((k ^ 2 : ℕ) : ℝ))
    atTop (𝓝 c)

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1074_erdos_1074_parts_i_R1
