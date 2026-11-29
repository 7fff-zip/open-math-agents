import Mathlib

/-!
# OEIS A284156: 4-untouchable numbers

Source: https://oeis.org/A284156
Credit: Sudharsan Rajendiran

Let `s(n) = sigma(n) - n` be the sum of proper divisors (with `s(0) = 0`) and `s_k` its `k`-th
iterate. The 4-untouchable numbers (A284156: `298, 1006, 1016, 1108, ...`) are the numbers in the image of `s_3` but not
in the image of `s_4`. Anton Mosunov (Mar 21 2017) asks whether the set of 4-untouchable numbers has a
natural asymptotic density. No answer is conjectured in the entry; following the context it gives
(Pollack and Pomerance conjectured in 2016 that the untouchable numbers have a natural density), we
state the affirmative answer: the natural density exists.

Conventions: `s n = ∑ d ∈ n.properDivisors, d` (so `s 0 = 0`), `s_k = s^[k]`, images are taken
over all `n : ℕ`; the natural density is the limit of `#{m ≤ x : m is 4-untouchable} / x` as
`x → ∞` (over `x : ℕ`).
-/

namespace OMA.S_oeis_a284156

/-- The sum of proper divisors `s(n) = sigma(n) - n`, with `s(0) = 0`. -/
def s (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- `m` is 4-untouchable: `m` is in the image of `s_3` but not in the image of `s_4`. -/
def IsUntouchable4 (m : ℕ) : Prop :=
  (∃ n : ℕ, s^[3] n = m) ∧ ¬ ∃ n : ℕ, s^[4] n = m

theorem main :
    ∃ d : ℝ, Filter.Tendsto
      (fun x : ℕ => (Set.ncard {m : ℕ | m ≤ x ∧ IsUntouchable4 m} : ℝ) / (x : ℝ))
      Filter.atTop (nhds d) := by
  sorry

end OMA.S_oeis_a284156
