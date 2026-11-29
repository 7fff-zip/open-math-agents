import FormalConjectures.ErdosProblems.«1154»

-- Reduction Erdos1154.erdos_1154.parts.i.R1 of Erdős Problem 1154 (part i)
-- Credit: @Oceanswave

/-!
# Endpoint Resolution (`a = 0, 1`) & Open-Interval Reduction of Erdős Problem 1154 (part i)

Reduces Erdős Problem 1154 part (i)
(`∀ a ∈ Set.Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, MeasureTheory.dimH (R : Set ℝ) = a`)
into two exact, lossless components:
1. `H1`: **Boundary Subring Resolution (`ℤ` for `dimH = 0`, `ℝ` for `dimH = 1`) & `ENNReal.ofReal` Bridge** —
   resolves `a = 0` unconditionally via the minimal subring `⊥ : Subring ℝ` (showing it is countable
   as a subset of `Set.range ((↑) : ℤ → ℝ)`, hence `dimH = 0`), resolves `a = 1` unconditionally
   via `⊤ : Subring ℝ` (`Real.dimH_univ`), and converts every interior value `a ∈ Ioo (0 : ℝ≥0∞) 1`
   via `a.toReal ∈ (0, 1)` with `ENNReal.ofReal a.toReal = a`.
2. `H2`: **Interior Real Hausdorff-Dimension Subring Core** — eliminates `a = 0`, `a = 1`, `Icc`,
   and raw `ℝ≥0∞` quantification: for every real `x` with `0 < x` and `x < 1`, there exists
   `R : Subring ℝ` with `MeasureTheory.dimH (R : Set ℝ) = ENNReal.ofReal x`.
-/

namespace OMA.R_Erdos1154_erdos_1154_parts_i_R1

open scoped ENNReal
open Set MeasureTheory

/-- Boundary subring resolution (`a = 0` via `⊥`, `a = 1` via `⊤`) and `ENNReal.ofReal` bridge:
realizing all interior dimensions `x ∈ (0, 1)` implies `Erdos1154.erdos_1154.parts.i`. -/
def H1 : Prop :=
  (∀ x : ℝ, 0 < x → x < 1 → ∃ R : Subring ℝ, dimH (R : Set ℝ) = ENNReal.ofReal x) →
  ∀ a ∈ Icc (0 : ℝ≥0∞) 1, ∃ R : Subring ℝ, dimH (R : Set ℝ) = a

/-- Interior real Hausdorff-dimension subring core: for every `x : ℝ` with `0 < x < 1`, there
exists a subring `R : Subring ℝ` with `dimH (R : Set ℝ) = ENNReal.ofReal x`. -/
def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 → ∃ R : Subring ℝ, dimH (R : Set ℝ) = ENNReal.ofReal x

theorem main : H1 → H2 → type_of% @Erdos1154.erdos_1154.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1154_erdos_1154_parts_i_R1
