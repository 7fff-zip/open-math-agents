import Mathlib

namespace OMA.S_mo_441068

open Filter Topology

/-- MathOverflow 441068, "When does $\lim_{s\to 1_-} (1-s)\sum_{n=0}^\infty a_ns^n$ exist?"
https://mathoverflow.net/questions/441068

For a sequence of positive reals `aₙ ≤ 1`, the function `f_a(s) = (1-s) ∑ aₙ sⁿ` is bounded by
`1` on `[0,1)`. The asker notes that "one would be tempted to conjecture that the limit
[as `s → 1⁻`] always exists". We state that conjecture: for every such sequence the left limit
of `f_a` at `1` exists. -/
theorem main : ∀ a : ℕ → ℝ, (∀ n, 0 < a n ∧ a n ≤ 1) →
    ∃ L : ℝ, Tendsto (fun s : ℝ => (1 - s) * ∑' n, a n * s ^ n) (𝓝[<] 1) (𝓝 L) := by
  sorry

end OMA.S_mo_441068
