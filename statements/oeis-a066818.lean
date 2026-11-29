import Mathlib

/-!
# Primes minus partial sums of Sophie Germain primes (OEIS A066818)

Source: https://oeis.org/A066818
Credit: @jarrettbranch

`a(n)` is the least `k` such that `n + Σ_{i=1..k} A005384(i)` is prime, or `0` if none exists
(A005384: the Sophie Germain primes `2, 3, 5, 11, 23, …`). The comment: *There is some empirical
evidence to suggest a(n) is nonzero for every n. That is, every n can be expressed as the difference
between a prime and a partial sum of the Sophie Germain primes series.*

Conventions:
* `n ≥ 1` (the offset); `k ≥ 1`. `sg i` is the `i`-th Sophie Germain prime from `i = 0`, so
  `Σ_{i=1..k} A005384(i) = Σ_{i<k} sg i`.
-/

namespace OMA.S_oeis_a066818

/-- The `i`-th Sophie Germain prime, from `i = 0`. -/
noncomputable def sg (i : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ (2 * p + 1).Prime) i

/-- The conjecture of A066818: `a(n) ≠ 0` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  sorry

end OMA.S_oeis_a066818
