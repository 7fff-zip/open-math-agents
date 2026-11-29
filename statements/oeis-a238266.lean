import Mathlib

/-!
# OEIS A238266: sums of two numbers of the form 2^k * p^j in exactly n ways

Source: https://oeis.org/A238266
Credit: Sudharsan Rajendiran

A238266(n) is the largest number that can be written as `2^k1 * p1^k2 + 2^k3 * p2^k4` in exactly
`n` distinct ways, where `p1, p2` are odd primes and `k1, ..., k4` are nonnegative integers. The entry
conjectures that for every positive integer `n` only finitely many positive integers can be written
in this form in exactly `n` ways (so that A238266(n) is well defined).

Conventions: a positive integer has the form `2^k * p^j` (p an odd prime, k, j ≥ 0) iff it has at
most one odd prime factor. Following the Mathematica program of the entry, a way of writing `m` is an
unordered pair of summands, i.e. an `i` with `1 ≤ i ≤ m / 2` such that both `i` and `m - i` have this
form. We checked that this count reproduces the listed terms.
-/

namespace OMA.S_oeis_a238266

/-- `x` is of the form `2^k * p^j` with `p` an odd prime and `k, j ≥ 0`. -/
def IsForm (x : ℕ) : Prop := 0 < x ∧ (x.primeFactors.erase 2).card ≤ 1

instance : DecidablePred IsForm := fun _ => by unfold IsForm; infer_instance

/-- The number of ways of writing `m` as a sum of two numbers of the form `2^k * p^j`
(unordered pairs of summands). -/
def ways (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (m / 2)).filter fun i => IsForm i ∧ IsForm (m - i)).card

theorem main : ∀ n : ℕ, 1 ≤ n → {m : ℕ | ways m = n}.Finite := by
  sorry

end OMA.S_oeis_a238266
