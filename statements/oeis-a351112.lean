import Mathlib

/-!
# OEIS A351112: number of balanced numbers dividing n

Source: https://oeis.org/A351112
Credit: Sudharsan Rajendiran

A balanced number is a positive integer `k` with `phi(k) | sigma(k)` (A020492). A351112(n) is the
number of balanced divisors of `n`. Amiram Eldar conjectured (Dec 27 2024) that the asymptotic mean
`lim_(m -> oo) (1/m) * Sum_(k=1..m) a(k)` exists and equals `Sum_(k >= 1) 1/A020492(k)`, the sum of the
reciprocals of the balanced numbers, assuming (empirically) that this sum converges.

Conventions: the convergence of the sum of reciprocals, which the conjecture assumes, is stated as
part of the claim (`Summable`), and the limit is `Filter.Tendsto` along `m -> infinity` over `ℝ`. The
numerical value `2.4343...` quoted in the entry is an empirical estimate and is not formalized.
-/

namespace OMA.S_oeis_a351112

/-- Balanced numbers (A020492): positive integers `k` with `phi(k) | sigma(k)`. -/
abbrev Balanced (k : ℕ) : Prop :=
  0 < k ∧ k.totient ∣ (ArithmeticFunction.sigma 1) k

/-- A351112(n): the number of balanced numbers dividing `n`. -/
def a (n : ℕ) : ℕ :=
  (n.divisors.filter Balanced).card

/-- The term `1/k` if `k` is balanced and `0` otherwise. -/
noncomputable def recip (k : ℕ) : ℝ :=
  if Balanced k then 1 / (k : ℝ) else 0

theorem main :
    Summable recip ∧
      Filter.Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, (a k : ℝ)) / m) Filter.atTop
        (nhds (∑' k : ℕ, recip k)) := by
  sorry

end OMA.S_oeis_a351112
