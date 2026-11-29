import Mathlib

/-!
# OEIS A275976: Constant for the density of Fibonacci integers

Source: https://oeis.org/A275976
Credit: Sudharsan Rajendiran

A275976 is the decimal expansion of `c = 2 ζ(2) √(ζ(3) / ζ(6) / log φ)`, `φ` the golden ratio. If
`F(x)` counts the Fibonacci integers (A178772) `≤ x`, Luca, Pomerance and Wagner proved
`exp(c √(log x) - (log x)^e) < F(x) < exp(c √(log x) + (log x)^(1/6 + e))` for every `e > 0`
and conjectured that `1/6` can be replaced by `0`. We state that conjecture: for every `e > 0`,
`F(x) < exp(c √(log x) + (log x)^e)` for all sufficiently large real `x`.

Conventions: a Fibonacci integer is a positive integer that is a quotient of two products of
Fibonacci numbers `F_i` with `i ≥ 1` (i.e. a product of Fibonacci numbers and their reciprocals);
products are over lists, so repetitions are allowed. `ζ(s)` for `s = 2, 3, 6` is the real series
`∑_(k ≥ 1) 1 / k^s`, and `φ = (1 + √5) / 2`. `F(x)` is a natural-number count cast to `ℝ`.
-/

namespace OMA.S_oeis_a275976

/-- `n` is a Fibonacci integer: `n ≥ 1` and `n * ∏_(j ∈ t) F_j = ∏_(i ∈ s) F_i` for some lists of
indices `s`, `t` with all indices `≥ 1`. -/
def FibInt (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ s t : List ℕ, (∀ i ∈ s, 1 ≤ i) ∧ (∀ j ∈ t, 1 ≤ j) ∧
    (s.map Nat.fib).prod = n * (t.map Nat.fib).prod

/-- `F(x)`: the number of Fibonacci integers `≤ x`. -/
noncomputable def countF (x : ℝ) : ℝ :=
  (Set.ncard {n : ℕ | FibInt n ∧ (n : ℝ) ≤ x} : ℝ)

/-- The real zeta value `ζ(s) = ∑_(k ≥ 1) 1 / k^s`. -/
noncomputable def zeta (s : ℕ) : ℝ := ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ s

/-- The constant `c = 2 ζ(2) √(ζ(3) / ζ(6) / log φ)` (A275976). -/
noncomputable def c : ℝ :=
  2 * zeta 2 * Real.sqrt (zeta 3 / zeta 6 / Real.log ((1 + Real.sqrt 5) / 2))

theorem main : ∀ e : ℝ, 0 < e → ∀ᶠ x : ℝ in Filter.atTop,
    countF x < Real.exp (c * Real.sqrt (Real.log x) + Real.log x ^ e) := by
  sorry

end OMA.S_oeis_a275976
