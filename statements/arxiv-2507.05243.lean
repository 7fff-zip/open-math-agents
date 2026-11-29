import Mathlib

open MeasureTheory
open scoped BigOperators ENNReal

namespace OMA.S_arxiv_2507_05243

universe u

noncomputable def regularCoefficient {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (a b : G → ℂ) (s : G) : ℂ :=
  ∫ t, a (s⁻¹ * t) * b t ∂μ

noncomputable def fourierNorm {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f : G → ℂ) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ a b : G → ℂ,
    MemLp a 2 μ ∧ MemLp b 2 μ ∧ f = regularCoefficient μ a b ∧
    c = eLpNorm a 2 μ * eLpNorm b 2 μ}

noncomputable def projectiveNorm {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (D : G → G → ℂ) : ℝ≥0∞ :=
  sInf {c : ℝ≥0∞ | ∃ (k : ℕ) (a b : Fin k → G → ℂ),
    (∀ i, fourierNorm μ (a i) < ⊤ ∧ fourierNorm μ (b i) < ⊤) ∧
    (∀ x y, D x y = ∑ i, a i x * b i y) ∧
    c = ∑ i, fourierNorm μ (a i) * fourierNorm μ (b i)}

def ApproximateDiagonalBound {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) (C : ℝ≥0∞) : Prop :=
  C < ⊤ ∧
    ∀ S : Finset (G → ℂ), (∀ a ∈ S, fourierNorm μ a < ⊤) →
      ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ D : G → G → ℂ, projectiveNorm μ D ≤ C ∧
          ∀ a ∈ S,
            projectiveNorm μ (fun x y => a x * D x y - D x y * a y) < ε ∧
              fourierNorm μ (fun x => a x * D x x - a x) < ε

noncomputable def amenabilityConstant {G : Type u} [Group G] [MeasurableSpace G]
    (μ : Measure G) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ApproximateDiagonalBound μ C}

def PositiveInvariantKernel {H : Type u} [Group H]
    (K : (H × Bool) → (H × Bool) → ℂ) : Prop :=
  (∀ x y, K x y = star (K y x)) ∧
  (∀ (g : H) (x y : H × Bool), K (g * x.1, x.2) (g * y.1, y.2) = K x y) ∧
  ∀ (n : ℕ) (points : Fin n → H × Bool) (c : Fin n → ℂ),
    0 ≤ (∑ i, ∑ j, star (c i) * c j * K (points i) (points j)).re

noncomputable def stieltjesNorm {H : Type u} [Group H] (f : H → ℂ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | C < ⊤ ∧
    ∃ K : (H × Bool) → (H × Bool) → ℂ, PositiveInvariantKernel K ∧
      (∀ x, K (1, false) (x, true) = f x) ∧
      (∀ i : Bool, ENNReal.ofReal (K (1, i) (1, i)).re ≤ C)}

noncomputable def antiDiagonalIndicator {G : Type u} [Group G] (p : G × G) : ℂ := by
  classical
  exact if p.2 = p.1⁻¹ then 1 else 0

/-- The Fourier algebra amenability constant equals the Fourier anti-diagonal constant. -/
theorem main :
    ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G), μ.IsHaarMeasure → μ.Regular →
      amenabilityConstant μ = stieltjesNorm (antiDiagonalIndicator (G := G)) := by
  sorry

end OMA.S_arxiv_2507_05243
