import Mathlib

/-!
# OEIS A283152: 2-untouchable numbers

Source: https://oeis.org/A283152
Credit: Sudharsan Rajendiran

Let `s(n) = sigma(n) - n` and, for `n > 1`, `s2(n) = s(s(n))`. The 2-untouchable numbers are the
numbers that lie in the image of `s` but not in the image of `s2`. The entry recalls that Pollack
and Pomerance (2016) conjectured that the untouchable numbers have a natural asymptotic density,
and asks (Anton Mosunov, Mar 2017) whether the 2-untouchable numbers have a natural asymptotic
density. No answer is conjectured in the entry; following the analogy with the Pollack-Pomerance
conjecture that the entry invokes, we state the affirmative answer: the 2-untouchable numbers have
a natural density.

Formalization conventions: `s` is taken on positive integers (`s(m)` with `m ≥ 1`) and `s2` on
`m > 1`, as in the entry; natural density is the limit of `#{n ≤ x : n 2-untouchable} / x` as the
integer `x → ∞`.
-/

namespace OMA.S_oeis_a283152

/-- The aliquot function `s(n) = sigma(n) - n`. -/
def s (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - n

/-- `n` is 2-untouchable: `n = s(m)` for some `m ≥ 1`, but `n ≠ s(s(m))` for every `m > 1`. -/
def IsTwoUntouchable (n : ℕ) : Prop :=
  (∃ m : ℕ, 1 ≤ m ∧ s m = n) ∧ ¬ ∃ m : ℕ, 1 < m ∧ s (s m) = n

open Classical in
theorem main :
    ∃ d : ℝ,
      Filter.Tendsto
        (fun x : ℕ => (((Finset.range (x + 1)).filter IsTwoUntouchable).card : ℝ) / (x : ℝ))
        Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a283152
