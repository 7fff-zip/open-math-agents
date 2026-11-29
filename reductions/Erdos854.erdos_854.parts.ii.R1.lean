import FormalConjectures.ErdosProblems.«854»

-- Reduction Erdos854.erdos_854.parts.ii.R1 of Erdős Problem 854 (Part ii)
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Pointwise Gap-Bound Reduction of Erdős Problem 854 (Part ii)

Reduces Erdős Problem 854(ii) (`∃ c > 0, ∀ᶠ k, c * maxGap (kthPrimorial k) ≤ (gapSet (kthPrimorial k)).card`)
into two exact, lossless components:
1. `H1`: **Supremum & Rational-Constant Bridge** — eliminates `maxGap` (`Finset.sup`), real
   constants `c > 0`, and real casts by proving that a uniform integer multiplier `D ≥ 1` bounding
   every individual gap `g ∈ gapSet (kthPrimorial k)` by `D * (gapSet (kthPrimorial k)).card`
   implies `Erdos854.erdos_854.parts.ii`.
2. `H2`: **Pure-`ℕ` Pointwise Gap-Count Core** — existence of `D ≥ 1` such that eventually every
   gap `g ∈ gapSet (kthPrimorial k)` satisfies `g ≤ D * (gapSet (kthPrimorial k)).card`.
-/

namespace OMA.R_Erdos854_erdos_854_parts_ii_R1

open Filter
open scoped Classical

/-- Supremum and rational-constant bridge: an integer constant `D ≥ 1` such that eventually every
gap `g ∈ gapSet (kthPrimorial k)` satisfies `g ≤ D * (gapSet (kthPrimorial k)).card` implies
`Erdos854.erdos_854.parts.ii`. -/
def H1 : Prop :=
  (∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ g ∈ Erdos854.gapSet (Erdos854.kthPrimorial k),
      g ≤ D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card) →
  ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    c * (Erdos854.maxGap (Erdos854.kthPrimorial k) : ℝ) ≤
      ((Erdos854.gapSet (Erdos854.kthPrimorial k)).card : ℝ)

/-- Pure-`ℕ` pointwise gap-count core: there exists `D ≥ 1` such that for all sufficiently large
`k`, every coprime-residue gap `g` of the `k`-th primorial satisfies
`g ≤ D * (gapSet (kthPrimorial k)).card`. -/
def H2 : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧ ∀ᶠ k : ℕ in atTop,
    ∀ g ∈ Erdos854.gapSet (Erdos854.kthPrimorial k),
      g ≤ D * (Erdos854.gapSet (Erdos854.kthPrimorial k)).card

theorem main : H1 → H2 → type_of% @Erdos854.erdos_854.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos854_erdos_854_parts_ii_R1
