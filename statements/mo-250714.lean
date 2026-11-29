import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Can a bounded open set in `ℝⁿ` be always approximated from outside with a finite union of dyadic cubes?

Source: https://mathoverflow.net/questions/250714 (KPU, 25 September 2016).
Credit: @yhay81

The question asks whether, for every bounded open set `S ⊆ ℝⁿ` and every `ε > 0`, there are
finitely many closed dyadic cubes `C₁, …, C_K` with `S ⊆ C₁ ∪ ⋯ ∪ C_K` and
`μ(C₁ ∪ ⋯ ∪ C_K) < μ(S) + ε`, where `μ` is Lebesgue measure.
Here `ℝⁿ` is `Fin n → ℝ` with its Lebesgue measure `volume`, for every dimension `n ≥ 1`.
A closed dyadic cube is `∏ᵢ [mᵢ / 2ᵏ, (mᵢ + 1) / 2ᵏ]` with `k ∈ ℤ` and `m ∈ ℤⁿ`, as on the
linked Wikipedia page. The finite family is indexed by `Fin K`; allowing `K = 0` only makes
the claim easier to satisfy.
-/

namespace OMA.S_mo_250714

open MeasureTheory

/-- The closed dyadic cube `∏ᵢ [mᵢ / 2ᵏ, (mᵢ + 1) / 2ᵏ]` in `ℝⁿ`. -/
def dyadicCube (n : ℕ) (k : ℤ) (m : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i => Set.Icc ((m i : ℝ) / 2 ^ k) (((m i : ℝ) + 1) / 2 ^ k)

/-- Every bounded open set can be approximated from outside by finitely many dyadic cubes. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ S : Set (Fin n → ℝ), IsOpen S → Bornology.IsBounded S →
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ c : Fin K → ℤ × (Fin n → ℤ),
        S ⊆ ⋃ j, dyadicCube n (c j).1 (c j).2 ∧
          volume (⋃ j, dyadicCube n (c j).1 (c j).2) < volume S + ENNReal.ofReal ε := by
  sorry

end OMA.S_mo_250714
