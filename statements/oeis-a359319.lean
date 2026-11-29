import Mathlib

/-!
# A359319: maximal coefficient of (1+x)(1+x^8)(1+x^27)...(1+x^(n^3))

Source: https://oeis.org/A359319
Credit: @max-otc

Claim: Kotesovec's two conjectures, stated as a conjunction. (1) For every m ≥ 0, the maximal coefficient of
Product_{k=1..n} (1 + x^(k^m)) is asymptotic to sqrt(4m+2) * 2^n / (sqrt(Pi) * n^(m+1/2)).
(2) The case m = 3 (A359319 itself): a(n) ~ sqrt(14) * 2^n / (sqrt(Pi) * n^(7/2)).
Conventions: the OEIS comment writes x^(n^m), which is read as x^(k^m) (the product index k). The offset is 0, with the empty product at n = 0 equal to 1.
-/

namespace OMA.S_oeis_a359319

open Polynomial Filter

/-- Maximal coefficient of the product over k = 1..n of (1 + x^(k^m)). -/
noncomputable def maxCoeff (m n : ℕ) : ℕ :=
  (∏ k ∈ Finset.Icc 1 n, (1 + (X : ℕ[X]) ^ (k ^ m))).support.sup
    (∏ k ∈ Finset.Icc 1 n, (1 + (X : ℕ[X]) ^ (k ^ m))).coeff

/-- The sequence A359319, with offset 0. -/
noncomputable def a (n : ℕ) : ℕ := maxCoeff 3 n

theorem main :
    (∀ m : ℕ, Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (maxCoeff m n : ℝ))
      (fun n : ℕ => Real.sqrt (4 * (m : ℝ) + 2) * 2 ^ n /
        (Real.sqrt Real.pi * (n : ℝ) ^ ((m : ℝ) + 1 / 2)))) ∧
    Asymptotics.IsEquivalent atTop
      (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 14 * 2 ^ n /
        (Real.sqrt Real.pi * (n : ℝ) ^ ((7 : ℝ) / 2))) := by
  sorry

end OMA.S_oeis_a359319
