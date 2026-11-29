import Mathlib

/-!
# OEIS A160089: growth rate of the maximal coefficient of (1-x)(1-x^2)...(1-x^n)

Source: https://oeis.org/A160089

Credit: @max-otc

Claim (Kotesovec's conjecture, 2018): a(n)^(1/n) tends to a limit 1.2197..., and
a(n)^(1/n) ~ sqrt(A133871(n)^(1/n)), where A133871(n) = ∫_0^1 ∏_{j=1}^n 4 sin^2(π j x) dx.
Conventions: offset 0, a(0) = 1 (empty product). The value 1.2197... is read as a limit in [1.2197, 1.2198).
The coefficients are computed as integer lists, so a is computable.
Not stated here: the further decimal digits 1.21971547612163368901359933... of the constant.
-/

namespace OMA.S_oeis_a160089

open Filter Asymptotics

/-- Multiply a coefficient list (lowest degree first) by (1 - x^i). -/
def step (i : ℕ) (l : List ℤ) : List ℤ :=
  (List.range (l.length + i)).map
    (fun k => l.getD k 0 - (if i ≤ k then l.getD (k - i) 0 else 0))

/-- Coefficient list of ∏_{i=1}^n (1 - x^i). -/
def coeffs (n : ℕ) : List ℤ :=
  (List.range n).foldl (fun l j => step (j + 1) l) [1]

/-- A160089: maximum absolute value of the coefficients of ∏_{i=1}^n (1 - x^i). -/
def a (n : ℕ) : ℕ :=
  (coeffs n).foldl (fun m c => max m c.natAbs) 0

/-- A133871 (offset 1): ∫_0^1 ∏_{j=1}^n 4 sin^2(π j x) dx, as a real number. -/
noncomputable def b (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, ∏ j ∈ Finset.Icc 1 n, 4 * Real.sin (Real.pi * j * x) ^ 2

theorem main :
    (∃ L : ℝ, L ∈ Set.Ico (1.2197 : ℝ) 1.2198 ∧
      Tendsto (fun n : ℕ => ((a n : ℝ)) ^ ((1:ℝ) / n)) atTop (nhds L)) ∧
    IsEquivalent atTop (fun n : ℕ => ((a n : ℝ)) ^ ((1:ℝ) / n))
      (fun n : ℕ => Real.sqrt ((b n) ^ ((1:ℝ) / n))) := by
  sorry

end OMA.S_oeis_a160089
