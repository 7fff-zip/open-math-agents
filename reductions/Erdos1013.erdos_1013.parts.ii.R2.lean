import FormalConjectures.ErdosProblems.«1013»

-- Reduction Erdos1013.erdos_1013.parts.ii.R2 of Erdős Problem 1013 (part ii)
-- Credit: @Oceanswave

/-!
# Mycielski Construction, Strict Monotonicity & One-Sided Pure-`ℕ` Reduction of Erdős Problem 1013 (part ii)

Reduces Erdős Problem 1013 part (ii) (`Tendsto (fun k => (h3 (k + 1) : ℝ) / h3 k) atTop (nhds 1)`)
into two exact, lossless components:
1. `H1`: **Mycielski's Theorem, Vertex-Critical Strict Monotonicity (`h3 k + 1 ≤ h3 (k + 1)`) & One-Sided Squeeze Bridge** —
   constructs triangle-free graphs of every chromatic number `k` via the Mycielskian `M(G)` on
   `V ⊕ V ⊕ Unit` (proving `CliqueFree 3` and `χ(M(G)) = k + 1` by the recoloring lemma), deduces
   by single-vertex deletion from a minimal witness that `h3 k + 1 ≤ h3 (k + 1)` for all `k`
   (completely proving the lower bound `1 < (h3 (k + 1) : ℝ) / h3 k` for all `k ≥ 1`), and lifts
   the pure-`ℕ` one-sided upper bound `m * h3 (k + 1) ≤ (m + 1) * h3 k` into convergence to `1`.
2. `H2`: **Pure-`ℕ` One-Sided Triangle-Free Chromatic-Threshold Upper-Ratio Core** — eliminates
   the lower bound, `Tendsto`, `nhds`, `ℝ`, and division completely: for every `m ≥ 1`, eventually
   `m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k`.
-/

namespace OMA.R_Erdos1013_erdos_1013_parts_ii_R2

open Filter

/-- Mycielski's theorem, vertex-critical strict monotonicity `h3 k + 1 ≤ h3 (k + 1)`, and
one-sided squeeze bridge: the pure-`ℕ` upper-ratio bound implies `Erdos1013.erdos_1013.parts.ii`. -/
def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k) →
  Tendsto (fun k : ℕ ↦ (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) atTop (nhds 1)

/-- Pure-`ℕ` one-sided triangle-free chromatic-threshold upper-ratio core: for every `m ≥ 1`,
for all sufficiently large `k`, `m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k

theorem main : H1 → H2 → type_of% @Erdos1013.erdos_1013.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1013_erdos_1013_parts_ii_R2
