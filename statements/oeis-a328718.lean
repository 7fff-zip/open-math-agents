import Mathlib

/-!
# OEIS A328718: constant term of (1 + x_1 + ... + x_r + 1/x_1 + ... + 1/x_r)^n

Source: https://oeis.org/A328718
Credit: @nijv

Claim (Vaclav Kotesovec's conjecture): for every fixed row r ≥ 1,
T(r, n) ~ (2*r + 1)^(n + r/2) / (2^r * (Pi * n)^(r/2)) as n tends to infinity, where T(r, n) is
the constant term in the expansion of (1 + x_1 + ... + x_r + 1/x_1 + ... + 1/x_r)^n.
Conventions: offset 0. The constant term is encoded as the number of n-step closed walks from 0
in ℤ^r using the 2*r + 1 steps {0} ∪ {±e_j : j ∈ Fin r} (each step has coefficient 1).
-/

namespace OMA.S_oeis_a328718

/-- The step vector in `Fin r → ℤ` associated with `0` (stay) or `±e_j` (`j : Fin r`). -/
def stepVec (r : ℕ) (s : Option (Fin r × Bool)) : Fin r → ℤ :=
  match s with
  | none => 0
  | some (j, true) => Pi.single j 1
  | some (j, false) => Pi.single j (-1)

/-- T(r, n): constant term of (1 + ∑_{j=1}^r (x_j + 1/x_j))^n, i.e., number of n-step closed
walks from 0 in ℤ^r using steps {0, ±e_1, ..., ±e_r}. -/
def T (r n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → Option (Fin r × Bool) // ∑ i, stepVec r (w i) = 0}

theorem main : ∀ r : ℕ, 1 ≤ r →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (T r n : ℝ))
      (fun n : ℕ =>
        (2 * (r : ℝ) + 1) ^ ((n : ℝ) + (r : ℝ) / 2) /
          ((2 : ℝ) ^ r * (Real.pi * (n : ℝ)) ^ ((r : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a328718
