import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inequality on the Kullback-Leibler divergence

Source: https://mathoverflow.net/questions/357664
Credit: @marcusbuffett

For positive scalar inputs, KL is the extended divergence in equations (6)
and (7) of the cited paper (https://arxiv.org/abs/1912.00610). This scalar
formula is also the divergence between Poisson laws with the given means.
Weights lie in the unit interval and have a positive total.
-/

namespace OMA.S_mo_357664

noncomputable def arithmetic (x y a b : ℝ) : ℝ := (a * x + b * y) / (a + b)

noncomputable def geometric (x y a b : ℝ) : ℝ := x ^ (a / (a + b)) * y ^ (b / (a + b))

noncomputable def harmonic (x y a b : ℝ) : ℝ := x * y * (a + b) / (a * y + b * x)

noncomputable def kl (s t : ℝ) : ℝ := s * Real.log (s / t) + t - s

noncomputable def cost (x y a b s : ℝ) : ℝ := a * kl s x + b * kl s y

theorem main : ∀ x y a b : ℝ,
    0 < y → y ≤ x → 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 < a + b →
    cost x y a b (geometric x y a b) ≤ cost x y a b (arithmetic x y a b) ∧
    cost x y a b (harmonic x y a b) ≤ cost x y a b (geometric x y a b) := by
  sorry

end OMA.S_mo_357664
