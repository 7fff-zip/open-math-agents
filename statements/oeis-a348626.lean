import Mathlib

/-!
# OEIS A348626: greedy Egyptian fraction representation of 1 with square denominators

Source: https://oeis.org/A348626
Credit: Sudharsan Rajendiran

A348626 (offset 1) is the greedy representation `1 = 1/a(1)^2 + 1/a(2)^2 + ...`: with
`s(n) = Sum_{i=1..n} 1/a(i)^2`, each `a(n)` is the smallest positive integer such that `s(n) < 1`.
David desJardins (Apr 20 2025) gives a heuristic leading to the conjecture that
`L(n) = C (3/2)^n (1 + o(1))` as `n -> oo`, where `L(n) = ln(a(n))` (numerically `C` is about
`0.15113`). We state: there is a constant `C > 0` with `ln(a(n))` asymptotically equivalent to
`C (3/2)^n`.

Conventions: `st n = (s(n), a(n))` over `ℚ` with `st 0 = (0, 0)`; the next term is the least
positive `m` with `s + 1/m^2 < 1` (defined with `sInf`). The numerical value of `C` is not part of
the statement, only its existence and positivity. The equivalence is `Asymptotics.IsEquivalent`
along `Filter.atTop`.
-/

namespace OMA.S_oeis_a348626

/-- `st n = (s(n), a(n))`: the partial sum after `n` greedy steps and the last denominator. -/
noncomputable def st : ℕ → ℚ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let m := sInf {m : ℕ | 0 < m ∧ (st n).1 + 1 / (m : ℚ) ^ 2 < 1}
    ((st n).1 + 1 / (m : ℚ) ^ 2, m)

/-- A348626(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (st n).2

theorem main :
    ∃ C : ℝ, 0 < C ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => Real.log (a n : ℝ))
        (fun n : ℕ => C * (3 / 2 : ℝ) ^ n) := by
  sorry

end OMA.S_oeis_a348626
