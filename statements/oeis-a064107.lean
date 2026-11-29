import Mathlib.Algebra.ContinuedFractions.Computation.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The simple continued fraction of `e^e`

OEIS A064107 records the conjecture that its partial quotients continue forever
and are aperiodic. The integer part is the term of index zero.
See https://oeis.org/A064107.
-/

namespace OMA.S_oeis_a064107

noncomputable def expansion : GenContFract ℝ := GenContFract.of (Real.exp (Real.exp 1))

/-- The integer part followed by the regular continued fraction's partial denominators. -/
noncomputable def quotient : ℕ → Option ℝ
  | 0 => some expansion.h
  | n + 1 => expansion.partDens.get? n

theorem main : ¬ expansion.Terminates ∧
    ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N, quotient (n + d) = quotient n := by
  sorry

end OMA.S_oeis_a064107
