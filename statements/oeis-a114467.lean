import Mathlib

/-!
# A114467: number of decimal digits in the numerator of the `10^n`-th harmonic number

Source: https://oeis.org/A114467
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A114467(n) (offset 0) is the number of decimal digits in the numerator of the harmonic number
`H(10^n) = 1 + 1/2 + ... + 1/10^n` (in lowest terms): 1, 4, 41, 434, 4346, 43451, ...
For instance `H(10) = 7381/2520`, whose numerator has 4 digits.

Conjecture (from Eric Weisstein's link, as reported by Natalia L. Skirrow, Jun 22 2023):
`a(n) ~ log_10(e) * 10^n`.

Formalization notes:
* `harmonic N` is Mathlib's harmonic number, a rational number; its numerator in lowest terms
  is `(harmonic N).num`, a positive integer.
* `log_10(e)` is `1 / Real.log 10`.
-/

namespace OMA.S_oeis_a114467

/-- A114467(n): the number of decimal digits of the numerator of `H(10^n)`. -/
def a (n : ℕ) : ℕ :=
  (Nat.digits 10 (harmonic (10 ^ n)).num.natAbs).length

/-- `a(n) ~ log_10(e) * 10^n`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (10 : ℝ) ^ n / Real.log 10) := by
  sorry

end OMA.S_oeis_a114467
