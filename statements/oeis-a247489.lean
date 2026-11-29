import Mathlib

/-!
# OEIS A247489: hypergeometric representation of sums of binomial(n-(k-1)j, j)

Source: https://oeis.org/A247489
Credit: Sudharsan Rajendiran

A247489 is the square array `A(k, n) = hypergeometric(P, Q, -k^k/(k-1)^(k-1))` rounded to the
nearest integer, with `P = [(j-n)/k, j = 0..k-1]` and `Q = [(j-n)/(k-1), j = 0..k-2]`, `k ≥ 1`,
`n ≥ 0`. Peter Luschny conjectured that for `n ≥ (k-1)^2` the hypergeometric value equals exactly
`sum_{j=0..floor(n/k)} binomial(n-(k-1)j, j)`. We state this for all `k ≥ 1` and `n ≥ (k-1)^2`.

Conventions: `(k-1)^(k-1)` is `1` for `k = 1` (`0^0 = 1`), so the argument is `-1` there and `Q`
is empty. The generalized hypergeometric series `sum_m prod (P_i)_m / prod (Q_i)_m * z^m / m!`
(with rising factorials `(x)_m`) terminates: `P` contains the nonpositive integer
`-floor(n/k)`, so all terms with `m > floor(n/k)` vanish, and for `n ≥ (k-1)^2` no lower parameter
`(Q_i)_m` with `m ≤ floor(n/k)` is zero. Hence the value is the finite sum over
`m = 0..floor(n/k)`, computed over `ℚ`.
-/

namespace OMA.S_oeis_a247489

/-- The rising factorial `(x)_m = x (x+1) ... (x+m-1)`. -/
def poch (x : ℚ) (m : ℕ) : ℚ :=
  ∏ i ∈ Finset.range m, (x + i)

/-- The argument `-k^k/(k-1)^(k-1)`. -/
def z (k : ℕ) : ℚ :=
  -((k : ℚ) ^ k) / ((k - 1 : ℕ) : ℚ) ^ (k - 1)

/-- The terminating hypergeometric value `hypergeometric(P, Q, z k)` with
`P = [(j-n)/k, j = 0..k-1]` and `Q = [(j-n)/(k-1), j = 0..k-2]`, summed over
`m = 0..floor(n/k)`. -/
def hyp (k n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (n / k + 1),
    (∏ j ∈ Finset.range k, poch (((j : ℚ) - n) / k) m) /
      (∏ j ∈ Finset.range (k - 1), poch (((j : ℚ) - n) / ((k - 1 : ℕ) : ℚ)) m) *
      z k ^ m / (m.factorial : ℚ)

theorem main :
    ∀ k n : ℕ, 1 ≤ k → (k - 1) ^ 2 ≤ n →
      hyp k n = ((∑ j ∈ Finset.range (n / k + 1), Nat.choose (n - (k - 1) * j) j : ℕ) : ℚ) := by
  sorry

end OMA.S_oeis_a247489
