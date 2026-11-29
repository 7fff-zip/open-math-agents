import Mathlib

/-!
# Growth of the number of order-convex subsets of the cubic grid poset (OEIS A394682)

Source: https://oeis.org/A394682
Credit: @max-otc

Claim: a(n), the number of order-convex subsets of [n]^3 with the componentwise order, satisfies
log a(n) = Theta(n^2), and lim log(a(n))/n^2 = 16*log(2)/7 (conjectured growth constant c_3).
Conventions: [n] is modelled as Fin n, so the grid is Fin n × Fin n × Fin n (product order is
componentwise). The OEIS offset is 1, and the claim is asymptotic, so the value at n = 0 is irrelevant.
Not stated here: the supermultiplicativity and upper-bound formulas, and the heuristic c_2/c_3 = 7/4.
-/

namespace OMA.S_oeis_a394682

/-- Number of order-convex subsets of the grid `[n]^3` with the componentwise partial order. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {S : Set (Fin n × Fin n × Fin n) // S.OrdConnected}

theorem main :
    Asymptotics.IsTheta Filter.atTop (fun n : ℕ => Real.log (a n)) (fun n : ℕ => ((n : ℝ) ^ 2)) ∧
    Filter.Tendsto (fun n : ℕ => Real.log (a n) / ((n : ℝ) ^ 2)) Filter.atTop
      (nhds (16 * Real.log 2 / 7)) := by
  sorry

end OMA.S_oeis_a394682
