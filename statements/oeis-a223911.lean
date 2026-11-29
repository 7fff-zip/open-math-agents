import Mathlib

/-!
# A223911: tiered orders on n nodes, asymptotic conjecture

Source: https://oeis.org/A223911
Credit: @max-otc

Conjecture (Kotesovec): a(n) ~ c * 2^(n^2/4 + 3*n/2) / sqrt(n), where
c = EllipticTheta[3, 0, 2^(-1/4)] / (sqrt(Pi) * 2^(1/4)) = 2.020039...
Conventions: offset 0, a(n) is the sum over compositions C of n of the multinomial coefficient
times the product over adjacent parts of f(C[j], C[j+1]), with f(i,j) = sum_k (-1)^(i-k) C(i,k) (2^k-1)^j.
Theta3(0,q) is written as the sum over k in ℤ of q^(k^2).
-/

namespace OMA.S_oeis_a223911

/-- f(i,j) = sum_{k=0..i} (-1)^(i-k) * binomial(i,k) * (2^k-1)^j. -/
def f (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (i + 1), (-1 : ℤ) ^ (i - k) * (Nat.choose i k : ℤ) * ((2 : ℤ) ^ k - 1) ^ j

/-- A223911 via the composition formula. -/
def a (n : ℕ) : ℤ :=
  ∑ c : Composition n,
    ((n.factorial / (c.blocks.map Nat.factorial).prod : ℕ) : ℤ) *
      ((c.blocks.zip c.blocks.tail).map (fun p => f p.1 p.2)).prod

/-- The constant c = theta_3(0, 2^(-1/4)) / (sqrt Pi * 2^(1/4)). -/
noncomputable def c : ℝ :=
  (∑' k : ℤ, ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (k ^ 2)) / (Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 4 : ℝ))

theorem main : Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
    (fun n : ℕ => c * (2 : ℝ) ^ ((n : ℝ) ^ 2 / 4 + 3 * (n : ℝ) / 2) / Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a223911
