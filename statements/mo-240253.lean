import Mathlib

/-!
# Generating function of the numbers divisible by 2 or 3

Question: for the first k primes p_1 = 2, p_2 = 3, ..., p_k let A_k be the set of numbers divisible by
at least one p_i, and G_k(x) = sum_{t in A_k} x^t. The question gives the example
G_2(x) = 1/(1-x^2) + 1/(1-x^3) - 1/(1-x^6) (inclusion-exclusion) and asks whether a much shorter
rational expression exists for general k.

Source: https://mathoverflow.net/questions/240253
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: this formalizes only the explicit example stated in the question (the case k = 2,
A_2 = numbers divisible by 2 or by 3, including t = 0), not the open question about shorter formulas.
The identity is taken in the power series ring over the rationals, where 1/(1-x^m) is the inverse of
the unit 1 - x^m.
-/

namespace OMA.S_mo_240253

theorem main :
    (PowerSeries.mk fun t : ℕ => if 2 ∣ t ∨ 3 ∣ t then (1 : ℚ) else 0) =
      (1 - PowerSeries.X ^ 2 : PowerSeries ℚ)⁻¹ + (1 - PowerSeries.X ^ 3 : PowerSeries ℚ)⁻¹
        - (1 - PowerSeries.X ^ 6 : PowerSeries ℚ)⁻¹ := by sorry

end OMA.S_mo_240253
