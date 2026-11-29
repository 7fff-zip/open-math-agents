import Mathlib

/-!
# OEIS A245204: E_{p-3}(1/4) mod p, where E_m(x) is the Euler polynomial

Source: https://oeis.org/A245204
Credit: Sudharsan Rajendiran

A245204(n) is the unique integer `r` with `|r| < prime(n)/2` such that
`E_{prime(n)-3}(1/4) ≡ r (mod prime(n))`, where `E_m(x)` is the Euler polynomial of degree `m`.
Zhi-Wei Sun conjectured that `a(n) = 0` infinitely often, i.e. that there are infinitely many odd
primes `p` with `E_{p-3}(1/4) ≡ 0 (mod p)`.

Conventions: the Euler polynomials are determined by `E_m(x + 1) + E_m(x) = 2 x^m`, which together
with `E_m(x + 1) = ∑_{k ≤ m} C(m, k) E_k(x)` gives the recurrence
`E_m(x) = x^m - (1/2) ∑_{k < m} C(m, k) E_k(x)`; we compute the values at `x = 1/4` in `ℚ` by this
recurrence (as a list table). The coefficients of `E_m` are dyadic rationals, so the value
`E_{p-3}(1/4)` has a power-of-two denominator; for an odd prime `p` the congruence
`E_{p-3}(1/4) ≡ 0 (mod p)` is therefore equivalent to `p` dividing its numerator, which is how we state it.
-/

namespace OMA.S_oeis_a245204

/-- The list `[E_0(1/4), ..., E_{N-1}(1/4)]` of values of the Euler polynomials at `1/4`,
computed by `E_m(x) = x^m - (1/2) ∑_{k < m} C(m, k) E_k(x)`. -/
def eulerTab : ℕ → List ℚ
  | 0 => []
  | N + 1 =>
    let t := eulerTab N
    t ++ [(1 / 4 : ℚ) ^ N - (1 / 2) * ∑ k ∈ Finset.range N, (N.choose k : ℚ) * t.getD k 0]

/-- `E_m(1/4)`, the Euler polynomial of degree `m` evaluated at `1/4`. -/
def eulerQuarter (m : ℕ) : ℚ :=
  (eulerTab (m + 1)).getD m 0

theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ p ≠ 2 ∧ (p : ℤ) ∣ (eulerQuarter (p - 3)).num} := by
  sorry

end OMA.S_oeis_a245204
