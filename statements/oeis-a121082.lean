import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Counting primitive triples with `a² + b² = c² − 1`

Tito Piezas III conjectured that the count up to `c ≤ 10^n`, divided by `10^n`,
tends to `1/8`. The first two triples are `(2, 2, 3)` and `(4, 8, 9)`.
See https://oeis.org/A121082.
-/

namespace OMA.S_oeis_a121082

/-- Count positive triples up to `B`, with the two legs in increasing or equal order.
Primitivity means that the three coordinates have greatest common divisor one. -/
def tripleCount (B : ℕ) : ℕ :=
  let side := Finset.Icc 1 B
  ((side ×ˢ (side ×ˢ side)).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 + 1 = t.2.2 ^ 2 ∧
      Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1).card

theorem main : Filter.Tendsto (fun n : ℕ => (tripleCount (10 ^ n) : ℝ) / (10 : ℝ) ^ n)
    Filter.atTop (nhds (1 / 8 : ℝ)) := by
  sorry

end OMA.S_oeis_a121082
