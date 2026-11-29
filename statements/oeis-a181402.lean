import Mathlib

/-!
# OEIS A181402: positive integers below 10^n requiring exactly 7 positive cubes

Source: https://oeis.org/A181402
Credit: @max-otc

Claim: the conjectured g.f. x*(1+9x+63x^2+48x^3)/(1-x) (equivalently the conjectured e.g.f.)
says a(1)=1, a(2)=10, a(3)=73 and a(n)=121 for all n ≥ 4.
Conventions: offset 1; a(n) counts m with 0 < m < 10^n whose minimal number of positive cubes is 7.
Not stated here: the g.f. and e.g.f. forms themselves; they are stated via the equivalent coefficient values.
-/

namespace OMA.S_oeis_a181402

/-- The least k such that m is a sum of k positive cubes. -/
noncomputable def minCubes (m : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin k → ℕ, (∀ i, 0 < f i) ∧ ∑ i, (f i) ^ 3 = m}

/-- A181402: number of positive integers below 10^n needing exactly 7 positive cubes. -/
noncomputable def a (n : ℕ) : ℕ :=
  {m : ℕ | 0 < m ∧ m < 10 ^ n ∧ minCubes m = 7}.ncard

theorem main : ∀ n : ℕ, 1 ≤ n →
    a n = if n = 1 then 1 else if n = 2 then 10 else if n = 3 then 73 else 121 := by
  sorry

end OMA.S_oeis_a181402
