import Mathlib

/-!
# OEIS A362070: sums of minimal m over rising-factorial products

Source: https://oeis.org/A362070
Credit: @max-otc

Claim: (1) a(n) ≠ a(n+1) for all n ≥ 1, and (2) the constant Sum_{n≥2} 1/(a(n))! is irrational.
Conventions: offset 1; m_min(n,k) is the least m ≥ 1 with n dividing the product over t = 1..m of t(t+1)...(t+k-1).
K(n) is the least m ≥ 1 with n ∣ m!. The sum is indexed by n = j+2 for j ≥ 0.
Not stated here: the remark about a(n) = n having further solutions (posed as a question, not a conjecture).
-/

namespace OMA.S_oeis_a362070

/-- Kempner number: least positive m with n ∣ m!. -/
noncomputable def kempner (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ n ∣ m.factorial}

/-- m_min(n,k): least positive m with n dividing the product over t=1..m of the rising factorial t^(k). -/
noncomputable def mmin (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ n ∣ ∏ t ∈ Finset.Icc 1 m, ∏ i ∈ Finset.range k, (t + i)}

/-- The sequence A362070. -/
noncomputable def a (n : ℕ) : ℕ := ∑ r ∈ Finset.Icc 1 (kempner n), mmin n r

theorem main : (∀ n : ℕ, 1 ≤ n → a n ≠ a (n + 1)) ∧
    Irrational (∑' j : ℕ, (1 : ℝ) / ((a (j + 2)).factorial : ℝ)) := by
  sorry

end OMA.S_oeis_a362070
