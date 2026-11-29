import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős 396: Binary Popcount (`p = 2`) Separation Reduction (`R9`)

By Kummer's / Legendre's theorem in base `2`, the 2-adic valuation of the central binomial
coefficient `Nat.centralBinom n` equals the binary digit sum (popcount) `(Nat.digits 2 n).sum`.
Hence `Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n` is equivalent (for `k < n`) to:
1. The dyadic popcount condition `∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum`,
2. The odd-prime valuation condition for all odd primes `p ≠ 2`.

We split `Erdos396.erdos_396` into:
1. `H1`: Exact equivalence between divisibility and the binary popcount + odd-prime valuation
   conditions for all `k < n`.
2. `H2` (core): For every `k`, there exists `n > k` satisfying both the binary popcount bound
   and the odd-prime valuation bounds.
-/

namespace OMA.R_Erdos396_erdos_396_R9

/-- Exact binary-popcount + odd-prime separation for `descFactorial n (k+1) ∣ centralBinom n`. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n →
    ((∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 →
        (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p) ↔
      Nat.descFactorial n (k + 1) ∣ Nat.centralBinom n)

/-- Core: for every `k`, there exists `n > k` satisfying the binary popcount bound and all
odd-prime valuation bounds. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) ≤ (Nat.digits 2 n).sum ∧
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (Nat.descFactorial n (k + 1)).factorization p ≤ (Nat.centralBinom n).factorization p

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, htwo, hodd⟩ := h2 k
  exact ⟨n, (h1 k n hkn).mp ⟨htwo, hodd⟩⟩

end OMA.R_Erdos396_erdos_396_R9
