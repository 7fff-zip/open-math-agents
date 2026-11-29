import Mathlib

/-!
# Zeros of super complementary Bell numbers

Source: https://mathoverflow.net/questions/261409
Credit: Sudharsan Rajendiran

Let `e(x) = 1 - e^x`, `e^(0)(x) = e(x)` and `e^(k+1)(x) = e(e^(k)(x))`, and define the super
complementary Bell numbers by `∑ B~_n^(k) x^n / n! = 1 - e^(k)(x)`. For `k = 1` these are the
complementary Bell (Uppuluri-Carpenter) numbers, with e.g.f. `e^(1 - e^x)`, and Wilf conjectured they
vanish only at `n = 2`. The question asks: for each odd `k`, is it true that `B~_n^(k) = 0` iff `n = 2`?
(For `k = 3` the values start `1, -1, 0, 2, 2, -14, -53, 129, 1668, 1607`.) We state the affirmative
answer.

Conventions: everything is a formal power series over `ℚ`; `e^(k+1)` is the substitution
`PowerSeries.subst (E k) (1 - exp)`, which is a genuine composition since every `E k` has constant
coefficient `0`; `B k n = n! * [x^n] (1 - E k)`.
-/

namespace OMA.S_mo_261409

/-- The super exponentials `e^(k)` as formal power series: `e^(0) = 1 - exp x` and
`e^(k+1) = 1 - exp (e^(k))`. -/
noncomputable def E : ℕ → PowerSeries ℚ
  | 0 => 1 - PowerSeries.exp ℚ
  | k + 1 => PowerSeries.subst (E k) (1 - PowerSeries.exp ℚ)

/-- The super complementary Bell number `B~_n^(k)`, the `n`-th e.g.f. coefficient of `1 - e^(k)`. -/
noncomputable def B (k n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (1 - E k)

theorem main : ∀ k : ℕ, Odd k → ∀ n : ℕ, B k n = 0 ↔ n = 2 := by
  sorry

end OMA.S_mo_261409
