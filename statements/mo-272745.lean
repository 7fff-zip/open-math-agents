import Mathlib

/-!
# Sharp spectral rate for a preconditioned proximal step

Use orthonormal eigen-coordinates of the positive definite step matrix C. For two resolvent outputs, d is their difference and u is the difference of the associated graph values of T. Strong monotonicity gives the displayed pairing inequality, and the input difference is d+Cu. The squared inverse-metric distance contracts by the reciprocal of (1+σ λ_min)². For T=σI each individual eigenmode attains its own factor, including the slowest.

Source: https://mathoverflow.net/questions/272745
Credit: @marcusbuffett
-/

namespace OMA.S_mo_272745

noncomputable def energy {n : ℕ} (L d : Fin n → ℝ) : ℝ := ∑ i, (d i)^2 / L i

def mode {n : ℕ} (j : Fin n) (i : Fin n) : ℝ := if i = j then 1 else 0

theorem main : ∀ (n : ℕ) (L : Fin n → ℝ) (σ m : ℝ), 0 < σ → 0 < m →
    (∀ i, m ≤ L i) →
    (∀ d u : Fin n → ℝ, σ * (∑ i, (d i)^2) ≤ ∑ i, u i * d i →
      (1+σ*m)^2 * energy L d ≤ energy L (fun i => d i + L i * u i)) ∧
    (∀ j : Fin n, 0 < energy L (mode j) ∧
      energy L (fun i => mode j i + L i * (σ * mode j i)) =
        (1+σ*L j)^2 * energy L (mode j)) := by sorry

end OMA.S_mo_272745
