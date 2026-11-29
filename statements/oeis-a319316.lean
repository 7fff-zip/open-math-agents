import Mathlib

/-! # Comparison of the powers of four and three dividing factorials (A319316 and A319317)
-/

namespace OMA.S_oeis_a319316

/-- The exponents of the largest powers of four and of three dividing n!. -/
def fours (n : ℕ) := (n.factorial.factorization 2)/2
def threes (n : ℕ) := n.factorial.factorization 3

noncomputable def proportion (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (((Finset.range N).filter P).card : ℝ)/N

theorem main : (Filter.Tendsto (proportion (fun n => threes n < fours n)) Filter.atTop (nhds 1)) ∧
    Filter.Tendsto (proportion (fun n => fours n < threes n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (proportion (fun n => fours n = threes n)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a319316
