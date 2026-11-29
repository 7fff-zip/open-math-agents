import FormalConjectures.ErdosProblems.«483»

-- Reduction Erdos483.erdos_483.R1 of Erdős Problem 483
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Exact-Threshold Exponential Schur Reduction of Erdős Problem 483

Reduces Erdős Problem 483 (`∃ C > (0 : ℝ), ∀ k > 0, ∃ N < C ^ k, Erdos483.Forces k N`) into two
exact, lossless components:
1. `H1`: **Integer-Base Lifting (`C + 1`) & `ℝ`-Elimination Bridge** — upgrades a pure-`ℕ` base
   `C ≥ 2` with `∀ k ≥ 1, Erdos483.Forces k (C ^ k)` into a real base `C + 1 > 0` satisfying
   `(C ^ k : ℝ) < (C + 1 : ℝ) ^ k` and `Forces k (C ^ k)` for all `k > 0`.
2. `H2`: **Pure-`ℕ` Exact-Power Schur-Forcing Core** — eliminates `ℝ`, real powers, and the
   existential threshold `∃ N : ℕ` completely: there exists `C : ℕ` with `2 ≤ C` such that for
   every `k ≥ 1`, `Erdos483.Forces k (C ^ k)`.
-/

namespace OMA.R_Erdos483_erdos_483_R1

/-- Integer-base lifting (`C + 1`) and `ℝ`-elimination bridge: `∃ C ≥ 2, ∀ k ≥ 1, Forces k (C ^ k)`
implies `Erdos483.erdos_483`. -/
def H1 : Prop :=
  (∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → Erdos483.Forces k (C ^ k)) →
  ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 0 < k → ∃ N : ℕ, (N : ℝ) < C ^ k ∧ Erdos483.Forces k N

/-- Pure-`ℕ` exact-power Schur-forcing core: there exists `C : ℕ` with `2 ≤ C` such that for every
`k ≥ 1`, every `k`-coloring of `{1, ..., C ^ k}` contains a monochromatic Schur triple `a + b = c`. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → Erdos483.Forces k (C ^ k)

theorem main : H1 → H2 → type_of% @Erdos483.erdos_483 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos483_erdos_483_R1
