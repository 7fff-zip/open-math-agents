import Mathlib

/-! # An exponential upper bound contradicting OEIS A193418

We use the cycle-index formula for steric rooted ternary trees
(A000625) and the marked-spine formula in A005960.
-/

namespace OMA.S_oeis_a193418

open scoped NNReal
open Polynomial

/-- The cycle index of three cyclically ordered children is
(u₁³+2u₃)/3. The height-h polynomial includes the empty tree.
All trees on n vertices have height at most n. -/
noncomputable def planted : Nat → Polynomial ℝ≥0
  | 0 => 1
  | h+1 => 1+C (1/3)*X*((planted h)^3+C 2*(planted h).comp (X^3))

/-- Two distinct marked ends orient a spine. Each vertex contributes
two ordered steric branches. The infinite generating series is
1/(1-X B²), with B the planted-tree series. At size n this finite
recursion already includes every possible spine and branch height. -/
noncomputable def spine : Nat → Polynomial ℝ≥0
  | 0 => 1
  | h+1 => 1+X*(planted h)^2*spine h

noncomputable def chemical (n : Nat) : ℝ := (spine n).coeff n

/-- The floor-sum formula for A193418, with offset one. -/
def comparison (n : Nat) : Nat :=
  ∑ m ∈ Finset.range (n+2), (3^m/8-3^m/16)

theorem main : Filter.Tendsto (fun n : Nat => Real.log (chemical n-comparison n)/
    (Real.log 2*(2*(n:ℝ)-11))) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a193418
