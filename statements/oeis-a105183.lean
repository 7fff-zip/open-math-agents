import Mathlib

/-!
# The proposed asymptotic expansion of OEIS A105183

Gerald McGarvey's conjecture of December 12, 2007 assigns an expansion in
descending powers of d = c^(2^n) to the sequence beginning 2, 7, 57, 3307.
The interval for c specifies every decimal digit supplied by the author.
The ellipsis is an expansion in odd inverse powers. At each truncation the
remainder divided by the last retained power tends to zero. The coefficients
beyond the seven printed ones are existentially quantified.

Source: https://oeis.org/A105183 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a105183

open Filter
open scoped Topology

def a : ℕ → ℕ
  | 0 => 2
  | n + 1 => 1 + a n * (a n + 1)

/-- Integer obtained by removing the decimal point from the published prefix. -/
def decimalDigits : ℕ :=
  1288203192684485177845610784851700404829443712770079185959554466777577486352420255603915828361833141546

/-- Magnitudes of the displayed coefficients of d⁻¹, d⁻³, …, d⁻¹³. -/
noncomputable def coeff (tail : ℕ → ℝ) : ℕ → ℝ
  | 0 => 5 / 2^3
  | 1 => 65 / 2^7
  | 2 => 650 / 2^11
  | 3 => 19045 / 2^15
  | 4 => 274950 / 2^19
  | 5 => 6979050 / 2^23
  | 6 => 130292500 / 2^27
  | j + 7 => tail j

noncomputable def scale (c : ℝ) (n : ℕ) : ℝ := c ^ (2 ^ n : ℕ)

noncomputable def truncation (tail : ℕ → ℝ) (d : ℝ) (k : ℕ) : ℝ :=
  d - 1/2 - ∑ j ∈ Finset.range k, coeff tail j / d^(2*j+1)

theorem main :
    ∃ c : ℝ, (decimalDigits : ℝ) / 10^102 ≤ c ∧ c < ((decimalDigits : ℝ) + 1) / 10^102 ∧
      ∃ tail : ℕ → ℝ, ∀ k : ℕ,
        Tendsto (fun n : ℕ =>
          ((a n : ℝ) - truncation tail (scale c n) k) * (scale c n)^(2*k-1))
          atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a105183
