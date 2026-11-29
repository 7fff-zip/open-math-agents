import Mathlib

/-!
# Uniform decay rates of sup-norm approximants on the right half-plane

Source: https://mathoverflow.net/questions/92680 (Eric, 30 March 2012).
Credit: @yhay81

Let `ℂ₊ = {z | 0 < re z}` be the open right half-plane and let `A` be the algebra of functions
`f ∈ H^∞(ℂ₊) ∩ C(closure ℂ₊)` such that `|f z| ≤ M (1 + |z|)^(-ε)` for some `ε > 0`, `M > 0`.
The question: if `f ∈ A` and `f_n ∈ A` with `f_n → f` in sup norm on `ℂ₊`, are the decay rates
of the `f_n` necessarily uniform, i.e. is there one pair `ε, M > 0` with
`|f_n z| ≤ M (1 + |z|)^(-ε)` for all `n`?

Membership in `A` is written out: `f` is complex differentiable on the open half-plane, continuous
on the closed half-plane, and satisfies the decay bound on the closed half-plane (which also gives
boundedness). Sup-norm convergence is `TendstoUniformlyOn` on the open half-plane. The decay bound
in the conclusion is asked on the closed half-plane, matching the definition of `A`.
Stated here is the positive answer, that the decay rates are always uniform.
-/

namespace OMA.S_mo_92680

/-- If `f_n → f` uniformly on the right half-plane, with all functions in `A`, then the `f_n`
satisfy a common decay bound `M (1 + |z|)^(-ε)`. -/
theorem main :
    ∀ (f : ℂ → ℂ) (F : ℕ → ℂ → ℂ),
      (DifferentiableOn ℂ f {z | 0 < z.re} ∧ ContinuousOn f {z | 0 ≤ z.re} ∧
        ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ M * (1 + ‖z‖) ^ (-ε)) →
      (∀ n, DifferentiableOn ℂ (F n) {z | 0 < z.re} ∧ ContinuousOn (F n) {z | 0 ≤ z.re} ∧
        ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ z : ℂ, 0 ≤ z.re → ‖F n z‖ ≤ M * (1 + ‖z‖) ^ (-ε)) →
      TendstoUniformlyOn F f Filter.atTop {z | 0 < z.re} →
        ∃ ε > (0 : ℝ), ∃ M > (0 : ℝ), ∀ n, ∀ z : ℂ, 0 ≤ z.re →
          ‖F n z‖ ≤ M * (1 + ‖z‖) ^ (-ε) := by
  sorry

end OMA.S_mo_92680
