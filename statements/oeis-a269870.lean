import Mathlib

/-! # The density comparison of A269870 and A046642
-/

namespace OMA.S_oeis_a269870

def oddDivisors (n : Nat) := n.divisors.filter (fun d => d % 2 = 1)
def ordinary (N : Nat) := (Finset.Ioc 0 N).filter (fun n => n.Coprime n.divisors.card)
def oddOnly (N : Nat) := (Finset.Ioc 0 N).filter (fun n => n.Coprime (oddDivisors n).card)

theorem main : Filter.Tendsto (fun N : Nat => ((oddOnly N).card-(ordinary N).card : ℝ)/N) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a269870
