import Mathlib

/-!
# Lévy's continuity theorem for signed measures

Source: https://mathoverflow.net/questions/64314

Question (MathOverflow 64314). Lévy's theorem: if `(μ_n)` are probability measures on `ℝ^d` whose
Fourier transforms converge pointwise to a function `f` continuous at `0`, then `f` is the Fourier
transform of a (unique) probability measure `μ` and `μ_n → μ` weakly. Is there a version for
signed bounded measures on `ℝ^d`?

`main` states the direct analogue for bounded signed measures on `ℝ` (`d = 1`): if the Fourier
transforms of bounded signed measures `μ_n` converge pointwise to a function `f` that is continuous
at `0`, then some bounded signed measure `μ` has Fourier transform `f` and `μ_n → μ` weakly.

Translation choices:
* A bounded signed measure is written as a difference `P - N` of two finite (positive) measures
  (every bounded signed measure is of this form, e.g. by the Jordan decomposition). Its Fourier
  transform is `charFun P - charFun N`, where `charFun P t = ∫ exp(i t x) dP(x)`, and its
  integral against `g` is `∫ g dP - ∫ g dN`; neither depends on the chosen decomposition.
* Weak convergence `μ_n → μ` means `∫ g dμ_n → ∫ g dμ` for every bounded continuous `g : ℝ → ℝ`.
* The uniqueness part of Lévy's theorem is dropped from the conclusion (this only weakens the
  claim).
-/

namespace OMA.S_mo_64314

open MeasureTheory Filter Topology

/-- The signed-measure analogue of Lévy's continuity theorem (on `ℝ`). -/
theorem main : ∀ (P N : ℕ → Measure ℝ), (∀ n, IsFiniteMeasure (P n)) →
    (∀ n, IsFiniteMeasure (N n)) → ∀ f : ℝ → ℂ,
    (∀ t, Tendsto (fun n => charFun (P n) t - charFun (N n) t) atTop (𝓝 (f t))) →
    ContinuousAt f 0 →
    ∃ P₀ N₀ : Measure ℝ, IsFiniteMeasure P₀ ∧ IsFiniteMeasure N₀ ∧
      (∀ t, charFun P₀ t - charFun N₀ t = f t) ∧
      ∀ g : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun n => (∫ x, g x ∂(P n)) - ∫ x, g x ∂(N n)) atTop
          (𝓝 ((∫ x, g x ∂P₀) - ∫ x, g x ∂N₀)) := by
  sorry

end OMA.S_mo_64314
