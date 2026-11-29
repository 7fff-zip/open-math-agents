import Mathlib

/-!
# A392135: Third column of A391957 (exponent of 5 in A391956)

Source: https://oeis.org/A392135

The entry: A392135 is the third column of the triangle A391957, whose row `n` lists the
exponents of the primes `2, 3, 5, ...` in the prime factorization of A391956(n); so `a(n)` is
the exponent of the prime `5` in A391956(n) (offset 0, data 0, 0, 0, 0, 0, 9, 7, 5, 3, 1,
18, 14, 10, 6, 2, 27, ...). A391956(n) is `1 / (w_1 w_2 ... w_n)`, where `w_i` are the weights
of the `n`-point Laguerre-Gauss quadrature.

Conjecture (from the formula section of the entry, A.H.M. Smeets, Jan 2026):
Conjectured: a(j*5^m + 5^(m-1)*k) = a(j*5^m) + k*(a(5^(m-1)) - 2*5^(m-1)*Sum_{i = 1..j}
A055457(i)), 0 < k < 5, where a(j*5^m) = j*a(5^(m-1)) for j < 5.

Formalization notes.
* A391956(n) is defined by the product formula recorded in A391956 (Vaclav Kotesovec,
  Jan 16 2026): `a(n) = Product_{k=1..n} k^(4*k - 2*n - 1)`, computed in `ℚ` with integer
  exponents (some exponents are negative; the product is the positive integer of the entry,
  e.g. 1, 1, 8, 486, 221184, ...). The exponent of 5 is `padicValRat 5` of this number, which
  reproduces the data of A392135 with offset 0.
* A055457(i) is the 5-adic valuation of `5 i`.
* The main formula is stated for all `m ≥ 1`, all `j ≥ 0` and `0 < k < 5`, as in the entry
  (no range for `j` is given there; the data supports every `j ≥ 0`).
* The where-clause, read literally (`a(j*5^m) = j*a(5^(m-1))`), already fails at `j = 1`,
  `m = 1` (`a(5) = 9` but `a(1) = 0`), against the data of the entry. Its evident intended
  meaning, the one consistent with all the data and with `a(5^n) = 5*a(5^(n-1)) + 2*5^n - 1`,
  is `a(j*5^m) = j*a(5^m)` for `j < 5`; that is the second conjunct (for `m ≥ 1`).
-/

namespace OMA.S_oeis_a392135

/-- A391956(n) by the product formula `Product_{k=1..n} k^(4k - 2n - 1)`. -/
noncomputable def A391956 (n : ℕ) : ℚ :=
  ∏ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (4 * (k : ℤ) - 2 * n - 1)

/-- A392135(n): the exponent of the prime 5 in A391956(n) (offset 0). -/
noncomputable def a (n : ℕ) : ℤ := padicValRat 5 (A391956 n)

/-- A055457(i): the 5-adic valuation of `5 i`. -/
def A055457 (i : ℕ) : ℕ := padicValNat 5 (5 * i)

theorem main :
    (∀ m j k : ℕ, 1 ≤ m → 0 < k → k < 5 →
      a (j * 5 ^ m + 5 ^ (m - 1) * k) =
        a (j * 5 ^ m) + k * (a (5 ^ (m - 1)) -
          2 * 5 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 j, (A055457 i : ℤ))) ∧
    (∀ m j : ℕ, 1 ≤ m → j < 5 → a (j * 5 ^ m) = j * a (5 ^ m)) := by
  sorry

end OMA.S_oeis_a392135
