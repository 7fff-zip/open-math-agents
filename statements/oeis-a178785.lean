import Mathlib

/-!
# OEIS A178785: smallest n-perfect numbers of the form 2^(n+1) L

Source: https://oeis.org/A178785
Credit: Sudharsan Rajendiran

For `k ≥ 1`, every positive integer has a unique factorization over the basis
`Q^(k) = {p^((k+1)^j) : p prime, j ≥ 0}` with exponents in `{0, ..., k}`; for a prime `p` these
exponents are the base-`(k+1)` digits of the exponent of `p` in `m`. A number `d` is a k-divisor of
`m` if each of its exponents in this basis is at most the corresponding exponent of `m`, and `m` is
k-perfect if it equals the sum of its proper positive k-divisors. A178785(n) is the smallest
n-perfect number of the form `2^(n+1) L` with `L` odd and all exponents of `L` at most `n`, or `0`
if there is none. The entry conjectures that a(11) = 0, i.e. that no 11-perfect number of the form
`2^12 L` exists with `L` odd and all prime exponents of `L` at most 11. We state this nonexistence.

Conventions: `kDiv k d m` compares, for every prime `p`, the base-`(k+1)` digit lists of the exponents
`d.factorization p` and `m.factorization p` digitwise (missing digits count as `0`); proper k-divisors
are the divisors `d < m` of `m` with `kDiv k d m`.
-/

namespace OMA.S_oeis_a178785

/-- `d` is a k-divisor of `m`: for every prime `p`, every base-`(k+1)` digit of the exponent of `p`
in `d` is at most the corresponding digit of the exponent of `p` in `m`. -/
def kDiv (k d m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ i : ℕ,
    (Nat.digits (k + 1) (d.factorization p)).getD i 0 ≤
      (Nat.digits (k + 1) (m.factorization p)).getD i 0

open Classical in
/-- `m` is k-perfect: `m` equals the sum of its proper positive k-divisors. -/
def kPerfect (k m : ℕ) : Prop :=
  0 < m ∧ ∑ d ∈ m.divisors with (d < m ∧ kDiv k d m), d = m

theorem main :
    ¬ ∃ L : ℕ, Odd L ∧ (∀ p : ℕ, L.factorization p ≤ 11) ∧ kPerfect 11 (2 ^ 12 * L) := by
  sorry

end OMA.S_oeis_a178785
