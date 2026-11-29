import Mathlib

/-!
# OEIS A177960: terms of A001317 not coming from m-nomial triangles mod 2 (m ≥ 3)

Source: https://oeis.org/A177960

Credit: @max-otc

Claim (the site's conjecture): the numbers A001317(t), with t not of the form m*(2^k-1) (m ≥ 0, k ≥ 2), are exactly the terms of A001317 that lie in none of the sequences obtained from the m-nomial triangles mod 2 for m ≥ 3 (A038184 for m=3, A177882 for m=4, ...).
Conventions: row n of the m-nomial triangle holds the coefficients of (1+x+...+x^(m-1))^n, n ≥ 0, each reduced mod 2 and read as the binary digits of a number, coefficient of x^j having weight 2^j. The rows are palindromic, so the bit order does not matter. A001317 is the case m = 2, indexed from t = 0. The statement compares sets of values.
-/

namespace OMA.S_oeis_a177960

/-- Row n of the m-nomial triangle mod 2, read as a binary number. -/
noncomputable def rowNum (m n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n * (m - 1) + 1),
    (((∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℕ) ^ i) ^ n).coeff j % 2) * 2 ^ j

theorem main : ∀ x : ℕ,
    (∃ t : ℕ, (¬ ∃ m k : ℕ, 2 ≤ k ∧ t = m * (2 ^ k - 1)) ∧ x = rowNum 2 t) ↔
    ((∃ t : ℕ, x = rowNum 2 t) ∧ ¬ ∃ m : ℕ, 3 ≤ m ∧ ∃ n : ℕ, x = rowNum m n) := by
  sorry

end OMA.S_oeis_a177960
