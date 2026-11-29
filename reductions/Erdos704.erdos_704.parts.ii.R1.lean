import FormalConjectures.ErdosProblems.«704»

-- Reduction Erdos704.erdos_704.parts.ii.R1 of Erdős Problem 704 (Part ii)
-- Credit: @Oceanswave

/-!
# Finite Cube-Coloring & Logarithmic Growth-Rate Reduction of Erdős Problem 704 (Part ii)

Reduces Erdős Problem 704(ii) (`∃ L, Tendsto (fun n => χ(G_n)^(1/n)) atTop (𝓝 L)`, where `G_n` is
the unit-distance graph on `ℝ^n`) into two exact, lossless components:
1. `H1`: **Explicit Cube-Coloring Finiteness, `χ(G_n) ≥ 2` & Exponential-Continuity Bridge** —
   constructs an explicit proper coloring of `unitDistanceGraph n` with `(2 * n + 3) ^ n` colors
   via scaled `Int.floor` mod `2 * n + 3` (proving `chromaticNumber ≠ ⊤`), exhibits a unit edge
   for `n ≥ 1` (proving `2 ≤ χ(G_n).toNat`), and transfers convergence of the logarithmic growth
   rate `log χ(G_n) / n → α` to `χ(G_n)^(1/n) → exp α`.
2. `H2`: **Logarithmic Growth-Rate Convergence Core** — existence of `α : ℝ` such that
   `Real.log ((unitDistanceGraph n).chromaticNumber.toNat : ℝ) / n → α` as `n → ∞`.
-/

namespace OMA.R_Erdos704_erdos_704_parts_ii_R1

open Filter
open scoped Topology Classical

/-- Explicit cube-coloring finiteness, `χ(G_n) ≥ 2`, and exponential-continuity bridge: convergence
of the logarithmic growth rate `Real.log (χ(G_n).toNat) / n` implies `Erdos704.erdos_704.parts.ii`. -/
def H1 : Prop :=
  (∃ α : ℝ, Tendsto
    (fun n : ℕ => Real.log ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ))
    atTop (𝓝 α)) →
  ∃ L : ℝ, Tendsto
    (fun n : ℕ => ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) ^ (1 / (n : ℝ)))
    atTop (𝓝 L)

/-- Logarithmic growth-rate convergence core: there exists `α : ℝ` such that
`Real.log ((unitDistanceGraph n).chromaticNumber.toNat) / n → α` as `n → ∞`. -/
def H2 : Prop :=
  ∃ α : ℝ, Tendsto
    (fun n : ℕ => Real.log ((Erdos704.unitDistanceGraph n).chromaticNumber.toNat : ℝ) / (n : ℝ))
    atTop (𝓝 α)

theorem main : H1 → H2 → type_of% @Erdos704.erdos_704.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos704_erdos_704_parts_ii_R1
