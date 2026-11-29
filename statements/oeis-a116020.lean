import Mathlib

/-!
# OEIS A116020: numbers n such that sigma(n) - phi(n) is a repdigit greater than 2

Source: https://oeis.org/A116020
Credit: Sudharsan Rajendiran

A116020 lists the numbers `n` such that `sigma(n) - phi(n)` is a repdigit greater than `2`.
Farideh Firoozbakht (Aug 24 2006) observed that if both `p = 4*10^n + 1` and
`q = (4*10^n - 13)/9` are prime, then `m = p*q` is in the sequence (since
`sigma(m) - phi(m) = 8*(10^(n+1) - 1)/9`), and conjectured that `123`, `17243` and `1772443`
(from `n = 1, 2, 3`) are all such terms.

Conventions: we read the conjecture as saying that these three numbers are the only numbers of
the form `p*q` with `n ≥ 1` and both `p` and `q` prime; equivalently the only exponents
`n ≥ 1` with `p` and `q` both prime are `n = 1, 2, 3`. Division is natural-number division,
which is exact here since `4*10^n ≡ 4 (mod 9)`.
-/

namespace OMA.S_oeis_a116020

/-- `p(n) = 4*10^n + 1`. -/
def p (n : ℕ) : ℕ := 4 * 10 ^ n + 1

/-- `q(n) = (4*10^n - 13)/9` (exact for `n ≥ 1`). -/
def q (n : ℕ) : ℕ := (4 * 10 ^ n - 13) / 9

theorem main :
    {m : ℕ | ∃ n : ℕ, 1 ≤ n ∧ (p n).Prime ∧ (q n).Prime ∧ m = p n * q n} =
      {123, 17243, 1772443} := by
  sorry

end OMA.S_oeis_a116020
