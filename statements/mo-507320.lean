import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
Source: https://mathoverflow.net/questions/507320

Convergent power series are represented by analytic germs at the origin.
The two coordinates of differential are the coefficients in the coordinate
cotangent basis. The full-rank condition is imposed on a punctured neighborhood.
-/
namespace OMA.S_mo_507320

open Filter Topology

abbrev Point := ℂ × ℂ

noncomputable def differential (g : Point → ℂ) (z : Point) : Point :=
  (deriv (fun x => g (x, z.2)) z.1, deriv (fun y => g (z.1, y)) z.2)

def InGermIdeal {k : ℕ} (f : Fin k → Point → ℂ) (g : Point → ℂ) : Prop :=
  ∃ a : Fin k → Point → ℂ, (∀ i, AnalyticAt ℂ (a i) 0) ∧
    ∀ᶠ z in 𝓝 (0 : Point), g z = ∑ i, a i z * f i z

def InDifferentialModule {k : ℕ} (f : Fin k → Point → ℂ) (g : Point → ℂ) : Prop :=
  ∃ a : Fin k → Point → ℂ, (∀ i, AnalyticAt ℂ (a i) 0) ∧
    ∀ᶠ z in 𝓝 (0 : Point), differential g z = ∑ i, a i z • differential (f i) z

theorem main : ∀ (k : ℕ) (f : Fin k → Point → ℂ),
    (∀ i, AnalyticAt ℂ (f i) 0) →
    (∀ᶠ z in 𝓝 (0 : Point), ((∀ i, f i z = 0) ↔ z = 0)) →
    ((∀ g : Point → ℂ, AnalyticAt ℂ g 0 → InGermIdeal f g → InDifferentialModule f g) ↔
      (∀ᶠ z in 𝓝 (0 : Point), z ≠ 0 →
        ∀ v : Point, ∃ c : Fin k → ℂ, ∑ i, c i • differential (f i) z = v)) := by sorry

end OMA.S_mo_507320
