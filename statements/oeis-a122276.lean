import Mathlib

/-!
# OEIS A122276 related conjecture: ratio of counts for A096535

Source: https://oeis.org/A122276

Credit: @max-otc

Claim: with b = A096535 (b 0 = b 1 = 1, b n = (b (n-1) + b (n-2)) mod n), let x_n be the number of j ≤ n with b j = b (j-1) + b (j-2), and y_n the number of j ≤ n with b j = b (j-1) + b (j-2) - j. Then x_n / y_n tends to 1.
Conventions: j ranges over 2 ≤ j ≤ n, since b (j-2) needs j ≥ 2. The equations are in ℤ, and the ratio is in ℝ.
Not stated here: the numerical evidence (0.9999917 at n = 10^9).
-/

namespace OMA.S_oeis_a122276

/-- A096535: a(0) = a(1) = 1, a(n) = (a(n-1) + a(n-2)) mod n. -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | (n + 2) => (b (n + 1) + b n) % (n + 2)

/-- x_n: number of j in [2, n] with b j = b (j-1) + b (j-2). -/
def x (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun j => (b j : ℤ) = (b (j - 1) : ℤ) + (b (j - 2) : ℤ))).card

/-- y_n: number of j in [2, n] with b j = b (j-1) + b (j-2) - j. -/
def y (n : ℕ) : ℕ :=
  ((Finset.Icc 2 n).filter (fun j => (b j : ℤ) = (b (j - 1) : ℤ) + (b (j - 2) : ℤ) - (j : ℤ))).card

theorem main : Filter.Tendsto (fun n : ℕ => (x n : ℝ) / (y n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a122276
