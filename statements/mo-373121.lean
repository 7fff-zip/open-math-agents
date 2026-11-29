import Mathlib

open scoped BigOperators

/-!
# Samples needed to estimate the squared distance of two Bernoulli parameters

Source: https://mathoverflow.net/questions/373121
Credit: @marcusbuffett

Read the guarantee as uniform in both unknown parameters, with independent
samples from each law. For accuracy `ε ^ 2`, the lower bound is proportional
to `ε⁻⁴ * log (1 / δ)` as the failure probability decreases. In particular
it rules out the proposed inverse-square rate, even at failure probability
`1 / 4`.
-/

namespace OMA.S_mo_373121

def weight (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def mass {m : ℕ} (p : ℝ) (x : Fin m → Bool) : ℝ :=
  ∏ i, weight p (x i)

noncomputable def jointMass {m : ℕ} (p q : ℝ)
    (s : (Fin m → Bool) × (Fin m → Bool)) : ℝ :=
  mass p s.1 * mass q s.2

noncomputable def success {m : ℕ} (estimate : (Fin m → Bool) × (Fin m → Bool) → ℝ)
    (ε p q : ℝ) : ℝ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s => |estimate s - (p - q) ^ 2| < ε ^ 2),
    jointMass p q s

theorem main : ∀ (m : ℕ) (estimate : (Fin m → Bool) × (Fin m → Bool) → ℝ) (ε δ : ℝ),
    0 < ε → ε ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
    (∀ p q : ℝ, p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
      1 - δ ≤ success estimate ε p q) →
    Real.log ((1 - δ) ^ 2 / δ) ≤ 128 * (m : ℝ) * ε ^ 4 := by
  sorry

end OMA.S_mo_373121
