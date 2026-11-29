import Mathlib

/-!
# Steepest descent with an upper bound on step length

Source: https://mathoverflow.net/questions/271172

A cap on the Euclidean step length does not guarantee convergence to a local
minimum. For any positive cap there is a smooth objective with a global
minimum for which an exact line search from a nonstationary point reaches
a saddle point.
-/

open scoped ContDiff Topology

namespace OMA.S_mo_271172

theorem main :
    let gradient := fun (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) =>
      (deriv (fun x => f (x, z.2)) z.1, deriv (fun y => f (z.1, y)) z.2)
    let normSq := fun (z : ℝ × ℝ) => z.1 ^ 2 + z.2 ^ 2
    ∀ δ : ℝ, 0 < δ →
      ∃ (f : ℝ × ℝ → ℝ) (x : ℕ → ℝ × ℝ) (z : ℝ × ℝ),
        ContDiff ℝ ∞ f ∧ (∃ p, ∀ q, f p ≤ f q) ∧ gradient f (x 0) ≠ 0 ∧
        (∀ k, ∃ a : ℝ, 0 ≤ a ∧ normSq (a • gradient f (x k)) ≤ δ ^ 2 ∧
          x (k + 1) = x k - a • gradient f (x k) ∧
          ∀ b : ℝ, 0 ≤ b → normSq (b • gradient f (x k)) ≤ δ ^ 2 →
            f (x (k + 1)) ≤ f (x k - b • gradient f (x k))) ∧
        Filter.Tendsto x Filter.atTop (𝓝 z) ∧ ¬IsLocalMin f z := by
  sorry

end OMA.S_mo_271172
