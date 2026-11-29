import Mathlib

/-!
# OEIS A185099: Indices k for which A185079(k) > k^2

Source: https://oeis.org/A185099
Credit: Sudharsan Rajendiran

A185079(k) = A064380(k) * A049417(k) (offset 2), the product of the infinitary Euler phi function
and the infinitary sum of divisors. A185099 lists the `k` with `A185079(k) > k^2`. The entry
conjectures that this sequence is infinite; we state this.

Conventions: writing each `n` uniquely as a product of distinct numbers `p^(2^j)` (A050376), `m`
and `n` are infinitarily relatively prime iff for every prime `p ∣ n` the exponents `v_p(m)` and
`v_p(n)` have no common binary `1` bit (`&&&` is bitwise and); A064380(n) counts such `1 ≤ m < n`.
A divisor `d ∣ n` is an infinitary divisor iff the bits of `v_p(d)` are a subset of those of
`v_p(n)` for every prime `p ∣ n` (`v_p(d) &&& v_p(n) = v_p(d)`); A049417(n) is their sum. `k ≥ 2`.
-/

namespace OMA.S_oeis_a185099

/-- A064380(n): the number of `1 ≤ m < n` infinitarily relatively prime to `n`. -/
noncomputable def iphi (n : ℕ) : ℕ :=
  ((Finset.Ico 1 n).filter
    (fun m => ∀ p ∈ n.primeFactors, m.factorization p &&& n.factorization p = 0)).card

/-- A049417(n): the sum of the infinitary divisors of `n`. -/
noncomputable def isigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter
    (fun d => ∀ p ∈ n.primeFactors, d.factorization p &&& n.factorization p = d.factorization p), d

/-- A185079(n) = A064380(n) * A049417(n). -/
noncomputable def A185079 (n : ℕ) : ℕ := iphi n * isigma n

theorem main : {k : ℕ | 2 ≤ k ∧ k ^ 2 < A185079 k}.Infinite := by
  sorry

end OMA.S_oeis_a185099
