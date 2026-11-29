import Mathlib

/-!
# MathOverflow 281419: Steady state Kalman filter

Source: https://mathoverflow.net/questions/281419

The asker considers the covariance recursion of a time-invariant Kalman filter,
  P'_t = F P_{t-1} F^T + Q,
  P_t = (I - P'_t H^T (R + H P'_t H^T)^{-1} H) P'_t,
and states: "I believe that the series converges under reasonable assumtions to the solution of
the equation", where "all P_t, Q and R are symetric possitive definite and all eigenvalues of F
are less or equal to" one (read in absolute value, as in the answers).

Formalization:
* The state has dimension `n` and the observation dimension `m`; `F Q : n × n`, `H : m × n`,
  `R : m × m`, real matrices. `kalmanStep` is one step of the recursion (Mathlib's `⁻¹` on
  matrices; `R + H P' Hᵀ` is invertible whenever `R` is positive definite and `P'` positive
  semidefinite).
* The eigenvalue condition: every complex eigenvalue `μ` of `F` has `‖μ‖ ≤ 1`.
* `main` is the asker's belief under exactly these assumptions: starting from any positive
  definite `P_0`, the iterates `P_t` converge to a positive definite limit.
-/

namespace OMA.S_mo_281419

open Matrix

/-- One step `P_{t-1} ↦ P_t` of the Kalman covariance recursion. -/
noncomputable def kalmanStep {n m : ℕ} (F Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let P' := F * P * Fᵀ + Q
  (1 - P' * Hᵀ * (R + H * P' * Hᵀ)⁻¹ * H) * P'

/-- The asker's belief: under the stated assumptions the covariance iterates converge to a
positive definite matrix. -/
theorem main :
    ∀ (n m : ℕ) (F Q : Matrix (Fin n) (Fin n) ℝ) (H : Matrix (Fin m) (Fin n) ℝ)
      (R : Matrix (Fin m) (Fin m) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ),
      Q.PosDef → R.PosDef → P₀.PosDef →
      (∀ (μ : ℂ) (v : Fin n → ℂ), v ≠ 0 → (F.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v → ‖μ‖ ≤ 1) →
      ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosDef ∧
        Filter.Tendsto (fun t : ℕ => (kalmanStep F Q H R)^[t] P₀) Filter.atTop (nhds P) := by
  sorry

end OMA.S_mo_281419
