import Mathlib

/-!
# OEIS A185078: Numbers k for which A064380(k) = k/2

Source: https://oeis.org/A185078
Credit: Sudharsan Rajendiran

A185078 lists the numbers `k` with `A064380(k) = k/2`, where A064380 is the infinitary Euler phi
function: the number of `m < k` (`m ≥ 1`) that are infinitarily relatively prime to `k`. The entry
conjectures that `A064380(k)/k = 1/2` infinitely many times (and thus that the sequence contains
infinitely many infinitary perfect numbers). We state the main conjecture: the set of such `k` is
infinite.

Conventions: writing each `n` uniquely as a product of distinct numbers `p^(2^j)` (A050376), `m`
and `n` are infinitarily relatively prime iff they share no such factor, i.e. for every prime `p`
the binary expansions of the exponents `v_p(m)` and `v_p(n)` have no common `1` bit:
`m.factorization p &&& n.factorization p = 0` (bitwise and). It suffices to check primes `p ∣ n`.
A064380 has offset 2, so `k ≥ 2`; `A064380(k) = k/2` is written `2 * A064380(k) = k`.
-/

namespace OMA.S_oeis_a185078

/-- `m` and `n` are infinitarily relatively prime. -/
abbrev InfCoprime (m n : ℕ) : Prop := ∀ p ∈ n.primeFactors, m.factorization p &&& n.factorization p = 0

/-- A064380(n): the number of `1 ≤ m < n` infinitarily relatively prime to `n`. -/
noncomputable def iphi (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter (fun m => InfCoprime m n)).card

theorem main : {k : ℕ | 2 ≤ k ∧ 2 * iphi k = k}.Infinite := by
  sorry

end OMA.S_oeis_a185078
