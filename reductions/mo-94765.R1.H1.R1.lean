import OMAReductions.R_mo_94765_R1
import Mathlib

/-!
# Equal-length inputs: the doubling test

Target: step `mo-94765.R1.H1` (inputs `a < b` of the same decimal length with equal digit sums).

Doubling a number produces exactly one carry for each decimal digit `≥ 5`, and every carry
lowers the digit sum by `9`: `s(2m) = 2 s(m) - 9 c(m)`, where `c(m)` counts the digits of `m`
that are at least `5`. So when `s(a) = s(b)` but `c(a) ≠ c(b)`, the multiplier `n = 2 < b`
already separates `a` and `b`.

* `H1`: the inputs have different numbers of large digits (separated by `n = 2`);
* `H2`: they have the same number of large digits, so `s(2a) = s(2b)` and a larger multiplier
  is needed.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_94765_R1_H1_R1

open OMA.S_mo_94765

/-- Different numbers of digits `≥ 5`. -/
def H1 : Prop :=
  ∀ k a b : ℕ, 10^k ≤ a → a < b → b < 10^k*10 →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b → ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length ≠ ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

/-- The same number of digits `≥ 5`. -/
def H2 : Prop :=
  ∀ k a b : ℕ, 10^k ≤ a → a < b → b < 10^k*10 →
    a%10 ≠ 0 → b%10 ≠ 0 → digitSum a = digitSum b → ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length = ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length →
    ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n*a) ≠ digitSum (n*b)

theorem main : H1 → H2 → OMA.R_mo_94765_R1.H1 := by
  intro h1 h2 k a b ha hab hb ha0 hb0 hs
  by_cases h : ((Nat.digits 10 a).filter (fun d => 5 ≤ d)).length = ((Nat.digits 10 b).filter (fun d => 5 ≤ d)).length
  · exact h2 k a b ha hab hb ha0 hb0 hs h
  · exact h1 k a b ha hab hb ha0 hb0 hs h

end OMA.R_mo_94765_R1_H1_R1
