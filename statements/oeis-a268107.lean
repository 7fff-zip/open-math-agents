import Mathlib

/-!
# OEIS A268107: Somos constant lambda as radius of convergence of the A045761 series

Source: https://oeis.org/A268107
Credit: @max-otc

Conjecture: lambda (Finch's Somos constant) is the radius of convergence of Sum_{n>=0} A045761(n) x^n.
Conventions: lambda is taken as the supremum of the k ≥ 0 for which the sequence h_0 = 0, h_1 = k,
h_n = h_(n-1) (1 + h_(n-1) - h_(n-2)) converges to a limit less than 1.
A045761(k) is the coefficient of x^k in P_(2k+4), where P_0 = 0, P_1 = x, and for n ≥ 2 P_n = P_(n-1) + P_(n-2) (n even) or P_(n-1) * P_(n-2) (n odd).
The index 2k+4 is even and exceeds 2k+2, where the coefficient has stabilized.
Not stated here: the decimal digits of lambda.
-/

namespace OMA.S_oeis_a268107

open Polynomial

/-- The polynomials P_n: alternately add and multiply. -/
noncomputable def P : ℕ → Polynomial ℕ
  | 0 => 0
  | 1 => X
  | (n+2) => if n % 2 = 0 then P (n+1) + P n else P (n+1) * P n

/-- A045761(k): the stabilized coefficient of x^k in P_(2k+4). -/
noncomputable def A045761 (k : ℕ) : ℕ := (P (2 * k + 4)).coeff k

/-- Finch's recurrence h_0 = 0, h_1 = k, h_n = h_(n-1) * (1 + h_(n-1) - h_(n-2)). -/
def h (k : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => k
  | (n+2) => h k (n+1) * (1 + h k (n+1) - h k n)

/-- Finch's constant lambda: supremum of k ≥ 0 such that h converges to a limit below 1. -/
noncomputable def lam : ℝ :=
  sSup {k : ℝ | 0 ≤ k ∧ ∃ L : ℝ, L < 1 ∧ Filter.Tendsto (h k) Filter.atTop (nhds L)}

/-- lambda is the radius of convergence of the generating function of A045761. -/
theorem main :
    (FormalMultilinearSeries.ofScalars ℝ (fun n => (A045761 n : ℝ))).radius
      = ENNReal.ofReal lam := by
  sorry

end OMA.S_oeis_a268107
