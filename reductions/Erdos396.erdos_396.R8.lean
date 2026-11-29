import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős 396: Quadratic-Smoothness Large-Prime Obstruction (`R8`)

For any `k < n` and any prime `p` with `2 * k < p` and `2 * n < p ^ 2`, if `p` divides
`n * (n - 1) * ... * (n - k) = Nat.descFactorial n (k + 1)`, then `p ∣ n - i` for some `0 ≤ i ≤ k`,
so `n % p = i < p / 2`, which forces `⌊2n / p⌋ = 2 ⌊n / p⌋` while `⌊2n / p^j⌋ = 0` for `j ≥ 2`.
Hence `p` cannot divide `Nat.centralBinom n`, eliminating all prime factors `p > max(2k, √(2n))`.

We split `Erdos396.erdos_396` into:
1. `H1`: Necessary quadratic-smoothness obstruction for large primes `p > max(2k, √(2n))`,
   together with sufficiency of checking prime-power valuations only for `p ≤ 2k` or `p² ≤ 2n`
   plus non-divisibility by primes `p > max(2k, √(2n))`.
2. `H2` (core): For every `k`, there exists `n > k` whose falling factorial `descFactorial n (k+1)`
   satisfies the valuation bound for all primes `p ≤ 2k` or `p² ≤ 2n` and has no prime factor
   `p > max(2k, √(2n))`.

By the necessity half of `H1`, `H2` is strictly equivalent to `Erdos396.erdos_396`.
-/

namespace OMA.R_Erdos396_erdos_396_R8

/-- Quadratic-smoothness characterization: no prime `p > max(2k, √(2n))` can divide
`descFactorial n (k+1)` when it divides `centralBinom n`, and checking `p ≤ 2k ∨ p² ≤ 2n`
together with excluding large prime divisors is sufficient. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    (Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n →
      ∀ p : ℕ, p.Prime → 2 * k < p → p ∣ Nat.descFactorial n (k + 1) → p ^ 2 ≤ 2 * n) ∧
    ((∀ p : ℕ, p.Prime → p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) →
      (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ¬ p ∣ Nat.descFactorial n (k + 1)) →
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n)

/-- Core: for every `k`, there exists `n > k` meeting the prime-valuation bound for
`p ≤ 2k ∨ p² ≤ 2n` and having no prime factor `p > max(2k, √(2n))` in `descFactorial n (k+1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * k ∨ p ^ 2 ≤ 2 * n →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → 2 * n < p ^ 2 → ¬ p ∣ Nat.descFactorial n (k + 1))

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hbig⟩ := h2 k
  exact ⟨n, (h1 k n hkn).2 hsmall hbig⟩

end OMA.R_Erdos396_erdos_396_R8
