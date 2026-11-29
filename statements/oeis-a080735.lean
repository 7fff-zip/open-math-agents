import Mathlib

/-!
# OEIS A080735 generalized: log(a(n))/sqrt(n) conjectures

Source: https://oeis.org/A080735
Credit: @max-otc

Claim: for all positive integers x, y, with a(1)=1, a(n)=x*a(n-1) if a(n-1) is prime and a(n)=a(n-1)+y otherwise,
(Strong) log(a(n))/sqrt(n) tends to some real limit C(x,y) as n tends to infinity, and
(Weak) log(a(n))/sqrt(n) is bounded (over n ≥ 1). The statement is the conjunction, for all x, y ≥ 1.
Convention: offset 1; the value at index 0 is an unused placeholder.
-/

namespace OMA.S_oeis_a080735

/-- The generalized sequence with parameters x, y, offset 1 (index 0 is an unused placeholder). -/
def a (x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => if (a x y (n + 1)).Prime then x * a x y (n + 1) else a x y (n + 1) + y

theorem main : ∀ x y : ℕ, 0 < x → 0 < y →
    (∃ C : ℝ, Filter.Tendsto (fun n : ℕ => Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ))
      Filter.atTop (nhds C)) ∧
    (∃ B : ℝ, ∀ n : ℕ, 1 ≤ n → |Real.log (a x y n : ℝ) / Real.sqrt (n : ℝ)| ≤ B) := by
  sorry

end OMA.S_oeis_a080735
