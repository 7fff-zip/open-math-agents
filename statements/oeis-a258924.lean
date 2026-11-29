import Mathlib

/-!
# OEIS A258924: asymptotic of a(n), Kotesovec's conjecture

Source: https://oeis.org/A258924
Credit: @max-otc

Claim: a(n) ~ -c * 5^(10*n) * sin(Pi/5)^(5*n) * n!^5 / (Pi^(5*n) * n^(13/4)) with
c = Gamma(1/4) / (2^(29/8) * (5 - sqrt 5)^(1/8) * Pi^(11/4)) (about 0.0111120521...).
Convention: a (offset 0) is characterized, with no explicit recursion, by the formula (1)+(2) of the entry:
S(x) = Sum a(n) x^(5n+1)/(5n+1)! and S'(x)^5 + S(x)^5 = 1 as power series over ℚ.
This determines a uniquely (coefficients of C^5 are determined recursively), and a(0)=1.
The statement quantifies over all such a.
Not stated here: the numerical value 0.0111120521... (only the closed form of c is used).
-/

namespace OMA.S_oeis_a258924

/-- The series S(x) = Sum a(n) x^(5n+1)/(5n+1)! over ℚ. -/
noncomputable def S (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if k % 5 = 1 then a (k / 5) / (k.factorial : ℚ) else 0)

/-- The conjectured constant c. -/
noncomputable def c : ℝ :=
  Real.Gamma (1 / 4) /
    ((2 : ℝ) ^ ((29 : ℝ) / 8) * (5 - Real.sqrt 5) ^ ((1 : ℝ) / 8) * Real.pi ^ ((11 : ℝ) / 4))

theorem main : ∀ a : ℕ → ℚ,
    (PowerSeries.derivative ℚ (S a)) ^ 5 + (S a) ^ 5 = 1 →
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => -c * (5 : ℝ) ^ (10 * n) * Real.sin (Real.pi / 5) ^ (5 * n)
        * ((n.factorial : ℝ)) ^ 5 / (Real.pi ^ (5 * n) * (n : ℝ) ^ ((13 : ℝ) / 4))) := by
  sorry

end OMA.S_oeis_a258924
