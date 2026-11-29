import OMAReductions.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1
import Mathlib

/-!
# Numerator two: the first greedy step

Target: step `wp-does-every-rational-number-with-an-odd-denominator-have-an-odd-greedy-expansion.R1.H1`.
For `x = 2 / b` with `b` odd and `b > 6`, the least odd `d` with `1 / d ≤ x` is the least odd
`d ≥ (b + 1) / 2`.

* If `(b + 1) / 2` is odd, then `d = (b + 1) / 2` and `x - 1/d = 1 / (b (b + 1) / 2)` is a unit
  fraction: the numerator drops to one after a single step.
* If `(b + 1) / 2` is even (`b ≡ 3 (mod 4)`), then `d = (b + 3) / 2` and
  `x - 1/d = 3 / (b (b + 3) / 2)` with an odd denominator. When `3 ∣ b` this is again a unit
  fraction. When `3 ∤ b` the denominator `m = b (b + 3) / 2` is `≡ 2 (mod 3)` and the next
  least odd denominator is `(m + 1) / 3 + 1` (since `(m + 1) / 3 = (b + 1)(b + 2) / 6` is even),
  which raises the numerator to four: the genuinely open part.

* `H1`: `b ≡ 1 (mod 4)` or `3 ∣ b` (one step suffices);
* `H2`: `b ≡ 3 (mod 4)` and `3 ∤ b`.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1

/-- Numerator two, with `(den + 1) / 2` odd or `3 ∣ den`. -/
def H1 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    ((x.den + 1) / 2 % 2 = 1 ∨ 3 ∣ x.den) →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < 2

/-- Numerator two, with `(den + 1) / 2` even and `3 ∤ den`. -/
def H2 : Prop :=
  let step := fun x : ℚ => x - 1 / ((sInf {d : ℕ | Odd d ∧ 1 / (d : ℚ) ≤ x} : ℕ) : ℚ)
  ∀ x : ℚ, 0 < x → x < 1/3 → Odd x.den → x.num = 2 →
    ¬ ((x.den + 1) / 2 % 2 = 1 ∨ 3 ∣ x.den) →
    ∃ k : ℕ, ((step^[k]) x).num.natAbs < 2

theorem main : H1 → H2 → OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1.H1 := by
  intro h1 h2 x hx0 hx3 hden hnum
  by_cases h : (x.den + 1) / 2 % 2 = 1 ∨ 3 ∣ x.den
  · exact h1 x hx0 hx3 hden hnum h
  · exact h2 x hx0 hx3 hden hnum h

end OMA.R_wp_does_every_rational_number_with_an_odd_denominator_have_an_odd_greedy_expansion_R1_H1_R1
