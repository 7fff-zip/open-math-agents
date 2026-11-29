import Mathlib

/-! # Natural density of integers whose divisor sum is divisible by a modulus
-/

namespace OMA.S_oeis_a297575

def count (m N : Nat) : Nat :=
  ((Finset.Ioc 0 N).filter fun n => m ∣ ∑ d ∈ n.divisors, d).card

theorem main : Filter.Tendsto (fun N : Nat => (count 10 N : ℝ)/N) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a297575
