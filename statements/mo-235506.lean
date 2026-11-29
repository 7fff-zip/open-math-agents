import Mathlib

namespace OMA.S_mo_235506

open Complex Filter Topology

/-- MathOverflow 235506, "The boundedness of an entire function along the imaginary axis"
https://mathoverflow.net/questions/235506

Let `f` be entire with `f(w) = ∑ aₙ (-w)ⁿ / n!` where `aₙ → A`, and suppose `w f(w) → 0` as
`|w| → ∞` with `|arg w| < π/2` (read along each ray `w = r e^{iθ}`, `|θ| < π/2`, as for the
asker's prototype `e^{-w}`). The question asks whether `f(ix)` must then be bounded for
`x > 0`. We state that claim. -/
theorem main : ∀ (f : ℂ → ℂ) (a : ℕ → ℂ) (A : ℂ),
    Differentiable ℂ f →
    (∀ w, f w = ∑' n, a n * (-w) ^ n / (n.factorial : ℂ)) →
    Tendsto a atTop (𝓝 A) →
    (∀ θ : ℝ, |θ| < Real.pi / 2 →
      Tendsto (fun r : ℝ => (r * exp (θ * I)) * f (r * exp (θ * I))) atTop (𝓝 0)) →
    ∃ C : ℝ, ∀ x : ℝ, 0 < x → ‖f (x * I)‖ < C := by
  sorry

end OMA.S_mo_235506
