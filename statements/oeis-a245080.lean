import Mathlib

/-! # The proposed positive density of OEIS A245080
-/

namespace OMA.S_oeis_a245080

def qualifies (n : Nat) : Prop :=
  n.primeFactors.card ∣ n.primeFactorsList.length ∧ n.primeFactors.card < n.primeFactorsList.length

instance (n : Nat) : Decidable (qualifies n) := by unfold qualifies; infer_instance

def count (N : Nat) : Nat := ((Finset.Ioc 0 N).filter qualifies).card

theorem main : ∃ c : ℝ, 0<c ∧ c<0.0427 ∧ Filter.Tendsto (fun N : Nat => ((N+1:Nat):ℝ)/(Nat.nth qualifies N)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a245080
