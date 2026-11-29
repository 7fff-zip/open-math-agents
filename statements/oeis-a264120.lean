import Mathlib

/-!
# A264120: indices of positive terms of A001163 (Stirling series numerators)

Source: https://oeis.org/A264120

Credit: @max-otc

Claim: with a(n) the n-th index k (k ≥ 0, offset 1) such that A001163(k) > 0, a(1) = 0 and
for n > 1, a(n) = ((-1)^n + 4*n - 7)/2.
Conventions: c k is the coefficient of x^k in exp(sum_{j≥1} B_{2j}/(2j(2j-1)) x^(2j-1)),
computed by the recurrence n c_n = sum_{k=1}^n k g_k c_{n-k}. A001163(k) is the numerator of
c k (in lowest terms). a(n) = Nat.nth P (n-1).
-/

namespace OMA.S_oeis_a264120

/-- Coefficient g_k of x^k in sum_j B_{2j}/(2j(2j-1)) x^(2j-1) (nonzero only for odd k). -/
noncomputable def g (k : ℕ) : ℚ :=
  if k % 2 = 1 then bernoulli (k + 1) / (((k : ℚ) + 1) * k) else 0

/-- Coefficients of the Stirling series, via the exponential recurrence. -/
noncomputable def c : ℕ → ℚ
  | 0 => 1
  | (n + 1) =>
    (∑ i : Fin (n + 1), (((i : ℕ) : ℚ) + 1) * g ((i : ℕ) + 1) * c (n - (i : ℕ))) / ((n : ℚ) + 1)
decreasing_by
  all_goals simp_wf <;> omega

/-- A001163(k) > 0. -/
def P (k : ℕ) : Prop := 0 < (c k).num

/-- The claim: a(1)=0 and a(n) = ((-1)^n + 4n - 7)/2 for n > 1, where a(n) = nth P (n-1). -/
theorem main :
    Nat.nth P 0 = 0 ∧
    ∀ n : ℕ, 1 < n →
      ((Nat.nth P (n - 1) : ℕ) : ℤ) = ((-1 : ℤ) ^ n + 4 * (n : ℤ) - 7) / 2 := by
  sorry

end OMA.S_oeis_a264120
