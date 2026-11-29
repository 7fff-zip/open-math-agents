import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős 396: Erdős's `(2n/3, n]` Central-Binomial Prime-Gap Exclusion (`R10`)

A classical theorem of Erdős (from his elementary proof of Bertrand's postulate) states that no
odd prime `p` in the range `(2n/3, n]` divides the central binomial coefficient `C(2n, n)`,
because `⌊2n/p⌋ = 2`, `⌊n/p⌋ = 1`, and `p² ≥ 3p > 2n` forces `v_p(C(2n, n)) = 0`.
Hence any solution `n > k` to `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n` cannot be
divisible by any odd prime `p` with `2 * n < 3 * p` (forcing `[n - k, n]` to avoid all primes in
`(2n/3, n]` and all their multiples).

We split `Erdos396.erdos_396` into:
1. `H1`: Necessity of the `(2n/3, n]` odd-prime exclusion (`2 * n < 3 * p → ¬ p ∣ descFactorial`),
   together with sufficiency of checking prime valuations for `p = 2 ∨ 3 * p ≤ 2 * n` plus the
   exclusion of odd primes with `2 * n < 3 * p`.
2. `H2` (core): For every `k`, there exists `n > k` satisfying the prime-valuation bounds for
   `p = 2 ∨ 3 * p ≤ 2 * n` and avoiding all odd prime divisors `p` with `2 * n < 3 * p`.
-/

namespace OMA.R_Erdos396_erdos_396_R10

/-- Erdős's `(2n/3, n]` prime-gap exclusion: no odd prime `p` with `2 * n < 3 * p` divides
`Nat.descFactorial n (k + 1)` when it divides `Nat.centralBinom n`, and checking
`p = 2 ∨ 3 * p ≤ 2 * n` together with this exclusion is sufficient. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n →
      ∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) ∧
    ((∀ p : ℕ, p.Prime → p = 2 ∨ 3 * p ≤ 2 * n →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) →
      (∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1)) →
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n)

/-- Core: for every `k`, there exists `n > k` satisfying the valuation bounds for
`p = 2 ∨ 3 * p ≤ 2 * n` and having no odd prime divisor `p` with `2 * n < 3 * p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p = 2 ∨ 3 * p ≤ 2 * n →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → 3 ≤ p → 2 * n < 3 * p → ¬ p ∣ Nat.descFactorial n (k + 1))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hgap⟩ := h2 k
  exact ⟨n, (h1 k n hkn).2 hsmall hgap⟩

end OMA.R_Erdos396_erdos_396_R10
