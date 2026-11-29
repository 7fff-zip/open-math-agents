import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Pimentel's digit-subset sequence grows faster than the primes
Source: https://oeis.org/A382237 (Sergio Pimentel, March 2025)
Credit: @NOELOO6

Use positive subset sums of decimal digit positions, as in the OEIS
predicate. Nat.nth enumerates the admissible integers and the primes
with the same zero-based index. We formalize faster growth as divergence
of their ratio, which implies eventual strict domination.
-/
namespace OMA.S_oeis_a382237
open Finset Filter

/-- Subset sums of the digit positions, with repeated digits kept as separate choices. -/
def sums : List ℕ → Finset ℕ
  | [] => {0}
  | d :: ds => sums ds ∪ (sums ds).image (d + ·)

def admissible (n : ℕ) : Prop :=
  0 < n ∧ ∀ s ∈ sums (Nat.digits 10 n), s ≠ 0 → ¬s ∣ n

theorem main : (Set.ofPred admissible).Infinite ∧
    Tendsto (fun n : ℕ => (Nat.nth admissible n : ℝ) / Nat.nth Nat.Prime n) atTop atTop := by
  sorry

end OMA.S_oeis_a382237
