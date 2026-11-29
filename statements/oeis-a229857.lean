import Mathlib

/-!
# OEIS A229857: Round(2^(m-n-2)/(m*log(8))), where m = 2^n - n - 2

Source: https://oeis.org/A229857
Credit: Sudharsan Rajendiran

A229857(n) (offset 5) is `round(2^(m-n-2)/(m log 8))` with `m = 2^n - n - 2`. The entry
conjectures `a(n) < f(n)`, where `f(n)` is the number of primes of the form `k 2^(n+2) + 1` with
`k` odd lying between `A = 2^(n+2) + 1` and `B = floor((2^(2^n) + 1)/(3 2^(n+2) + 1))` (for
comparison, `f(5) = 5746`). We state: for every `n ≥ 5`, `a(n) < f(n)`.

Conventions: `round` is Mathlib's `round : ℝ → ℤ` (nearest integer, halves rounded up) and `log` is
the natural logarithm `Real.log`. For `n ≥ 5` the exponent `m - n - 2 = 2^n - 2n - 4` is a natural
number. Between is taken inclusively, `A ≤ q ≤ B`; a prime `q` has the stated form iff
`2^(n+2) ∣ q - 1` and `(q - 1)/2^(n+2)` is odd.
-/

namespace OMA.S_oeis_a229857

/-- `m = 2^n - n - 2`. -/
def m (n : ℕ) : ℕ := 2 ^ n - n - 2

/-- A229857(n) = round(2^(m-n-2)/(m log 8)). -/
noncomputable def a (n : ℕ) : ℤ :=
  round ((2 : ℝ) ^ (m n - n - 2) / ((m n : ℝ) * Real.log 8))

/-- `f(n)`: the number of primes `q = k 2^(n+2) + 1` with `k` odd and
`2^(n+2) + 1 ≤ q ≤ floor((2^(2^n) + 1)/(3 2^(n+2) + 1))`. -/
def f (n : ℕ) : ℕ :=
  ((Finset.Icc (2 ^ (n + 2) + 1) ((2 ^ (2 ^ n) + 1) / (3 * 2 ^ (n + 2) + 1))).filter
    fun q => q.Prime ∧ 2 ^ (n + 2) ∣ q - 1 ∧ Odd ((q - 1) / 2 ^ (n + 2))).card

theorem main : ∀ n : ℕ, 5 ≤ n → a n < (f n : ℤ) := by
  sorry

end OMA.S_oeis_a229857
