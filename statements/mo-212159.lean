import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Can I use Birkhoff's ergodic theorem for a vector valued process?

Source: https://mathoverflow.net/questions/212159 (Samrat Mukhopadhyay, 23 July 2015)

Credit: @yhay81

Let `(u_n)` be a stationary real process, `f : ℝ^(L+1) → [0, ∞)` and `g : ℝ → ℝ` smooth, and
write `𝐮_k = (u_k, u_{k-1}, …, u_{k-L})`. The question asks whether, almost surely,
`(1/n) ∑_{k=1}^n g (f 𝐮_k) → E (g (f 𝐮_L))`.

The process is indexed by `ℤ` so that `𝐮_k` makes sense for every `k ≥ 1`, and stationarity is
stated as invariance of the law of the whole path under every time shift. The vector `𝐮_k` is
the function `j ↦ u (k - j)` on `Fin (L + 1)`, and smooth means `C^∞`
(`ContDiff ℝ (⊤ : ℕ∞) g`). No ergodicity is assumed, as in the question;
the answer on MathOverflow says the claim needs it.
-/

namespace OMA.S_mo_212159

open MeasureTheory Filter Topology

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (u : ℤ → Ω → ℝ), (∀ n, Measurable (u n)) →
      (∀ m : ℤ, μ.map (fun ω n => u (n + m) ω) = μ.map (fun ω n => u n ω)) →
      ∀ (L : ℕ) (f : (Fin (L + 1) → ℝ) → ℝ) (g : ℝ → ℝ), (∀ v, 0 ≤ f v) →
      ContDiff ℝ (⊤ : ℕ∞) g →
      ∀ᵐ ω ∂μ, Tendsto
        (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n,
          g (f (fun j : Fin (L + 1) => u ((k : ℤ) - (j : ℕ)) ω)))
        atTop (𝓝 (∫ ω', g (f (fun j : Fin (L + 1) => u ((L : ℤ) - (j : ℕ)) ω')) ∂μ)) := by
  sorry

end OMA.S_mo_212159
