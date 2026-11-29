import Mathlib

/-!
# $(n+1)!_\mathbb{P}$ and the Euler-Mascheroni constant

Source: https://mathoverflow.net/questions/226307
Credit: @Aryan-Poonacha

-/

namespace OMA.S_mo_226307

open Filter Topology

/-- The summand before the prime sum is split. The argument of the floor
is nonnegative at every prime, so its natural floor equals its integer floor. -/
noncomputable def primeTerm (n p : ℕ) : ℝ :=
  if p.Prime then Real.log p * (⌊(n : ℝ) / (p - 1 : ℝ) + n / (p - 1 : ℝ)^2⌋₊ : ℝ)
  else 0

/-- The original S_n of the question, with the floor outside the addition. -/
noncomputable def tail (n : ℕ) : ℝ :=
  (∑' p : ℕ, if n < p then primeTerm n p else 0) / n

theorem main : Tendsto tail atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < n → (∑' p : ℕ, primeTerm n p) / n =
      (∑ p ∈ Finset.range (n+1), primeTerm n p) / n + tail n := by
  sorry

end OMA.S_mo_226307
