import FormalConjectures.ErdosProblems.«1062»

-- Reduction Erdos1062.erdos_1062.parts.ii.R1 of Erdős Problem 1062 (Part ii)
-- Credit: @Oceanswave

/-!
# 1-Lipschitz Monotonicity & Quadratic-Subsequence Reduction of Erdős Problem 1062 (Part ii)

Reduces Erdős Problem 1062(ii) (`∃ l, Tendsto (fun n => (f n : ℝ) / n) atTop (𝓝 l) ∧ Irrational l`)
into two exact, lossless components:
1. `H1`: **1-Lipschitz Monotonicity & Quadratic-Subsequence Bridge** — proves
   `f n ≤ f (n + 1) ≤ f n + 1` for the extremal fork-free function `Erdos1062.f`, whence for every
   `k^2 ≤ n < (k + 1)^2` one has `f(k^2) / (k^2 + 2k) ≤ f(n) / n ≤ f(k^2) / k^2 + 2 / k`; thus
   convergence along the sparse quadratic subsequence `n = k^2` implies full convergence of `f n / n`.
2. `H2`: **Quadratic-Subsequence Limit & Irrationality Core** — existence of an irrational `l` with
   `Tendsto (fun k => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l)`.
-/

namespace OMA.R_Erdos1062_erdos_1062_parts_ii_R1

open Filter
open scoped Topology Classical

/-- 1-Lipschitz monotonicity and quadratic-subsequence bridge: convergence of `f (k ^ 2) / k ^ 2`
to an irrational limit `l` implies `Erdos1062.erdos_1062.parts.ii`. -/
def H1 : Prop :=
  (∃ l : ℝ, Tendsto (fun k : ℕ => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l) ∧
    Irrational l) →
  ∃ l : ℝ, Tendsto (fun n : ℕ => (Erdos1062.f n : ℝ) / (n : ℝ)) atTop (𝓝 l) ∧ Irrational l

/-- Quadratic-subsequence limit and irrationality core: there exists an irrational real number `l`
such that `Erdos1062.f (k ^ 2) / k ^ 2 → l` as `k → ∞`. -/
def H2 : Prop :=
  ∃ l : ℝ, Tendsto (fun k : ℕ => (Erdos1062.f (k ^ 2) : ℝ) / ((k ^ 2 : ℕ) : ℝ)) atTop (𝓝 l) ∧
    Irrational l

theorem main : H1 → H2 → type_of% @Erdos1062.erdos_1062.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1062_erdos_1062_parts_ii_R1
