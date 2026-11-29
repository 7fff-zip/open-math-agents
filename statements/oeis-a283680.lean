import Mathlib

/-!
# OEIS A283680: odd numbers of the form (p^2 - q^2)/24 with primes p > q > 3

Source: https://oeis.org/A283680
Credit: Sudharsan Rajendiran

A283680 lists, in increasing order (offset 1), the odd numbers `m` with `24 m = p^2 - q^2` for
primes `p > q > 3`. Carl Pomerance conjectured (Mar 15 2017)
`a(n) ~ c n (log log n)^(3/2) / (log n)^(1 + eta)` with `eta = 1 - (1 + log log 2)/log 2 = 0.086...`,
perhaps with `c` about 4/3. We state the precise part: there is a constant `c > 0` with this
asymptotic (the soft guess about the value of `c` is not included).

Formalization conventions: `a(n) = Nat.nth P (n - 1)` where `P` is the defining property, so that
`a(1) = 1` is the least term.
-/

namespace OMA.S_oeis_a283680

/-- `m` is odd and `24 m = p^2 - q^2` for some primes `p > q > 3`. -/
def P (m : ℕ) : Prop :=
  Odd m ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < q ∧ q < p ∧ p ^ 2 - q ^ 2 = 24 * m

/-- A283680(n), `n ≥ 1`: the `n`-th smallest number with property `P`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- `eta = 1 - (1 + log log 2)/log 2`. -/
noncomputable def eta : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

theorem main :
    ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => c * (n : ℝ) * Real.log (Real.log n) ^ ((3 : ℝ) / 2) /
          Real.log n ^ (1 + eta)) := by
  sorry

end OMA.S_oeis_a283680
