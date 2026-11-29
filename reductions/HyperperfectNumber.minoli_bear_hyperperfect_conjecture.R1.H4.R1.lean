import OMAReductions.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1
import Mathlib

/-!
# Hyperperfect numbers: the two classical constructions

Target: step `HyperperfectNumber.minoli_bear_hyperperfect_conjecture.R1.H4`, a `k`-hyperperfect
number exists for every `k ≥ 4` (`n = 1 + k (σ(n) - n - 1)`).

Two constructions produce `k`-hyperperfect numbers from prime values of linear forms:

* (two primes) If `d e = k² + 1` with `d < e` and `k + d`, `k + e` are prime, then
  `n = (k + d)(k + e)` is `k`-hyperperfect: with `p = k + d`, `q = k + e` the condition
  `pq = 1 + k(p + q)` is `(p - k)(q - k) = k² + 1`. (For `d = 1` this is the family
  `(k + 1)(k² + k + 1)`.)
* (Minoli-Bear) If `k` is odd and `p = (3k + 1)/2`, `q = 3k + 4` are prime, then `n = p² q` is
  `k`-hyperperfect.

* `H1`: one of the constructions applies to `k`;
* `H2`: neither applies, and another shape of `n` is needed.
-/

-- Credit: @dogaozden

namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1

open HyperperfectNumber

/-- One of the two classical constructions applies. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ((∃ d e : ℕ, d < e ∧ d * e = k ^ 2 + 1 ∧ (k + d).Prime ∧ (k + e).Prime) ∨
      (Odd k ∧ ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime)) →
    ∃ n : ℕ, IsHyperperfect k n

/-- Neither construction applies. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ¬ ((∃ d e : ℕ, d < e ∧ d * e = k ^ 2 + 1 ∧ (k + d).Prime ∧ (k + e).Prime) ∨
      (Odd k ∧ ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime)) →
    ∃ n : ℕ, IsHyperperfect k n

theorem main : H1 → H2 →
    OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1.H4 := by
  intro h1 h2 k hk
  by_cases h : (∃ d e : ℕ, d < e ∧ d * e = k ^ 2 + 1 ∧ (k + d).Prime ∧ (k + e).Prime) ∨
      (Odd k ∧ ((3 * k + 1) / 2).Prime ∧ (3 * k + 4).Prime)
  · exact h1 k hk h
  · exact h2 k hk h

end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R1_H4_R1
