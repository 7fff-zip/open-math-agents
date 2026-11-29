import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4
import Mathlib

/-!
# Erdos 396, step R1.H2.R2.H2.R1.H2.R4.H2: isolate the base-2 valuation via binary popcount

For the prime 2, the Kummer carry count of n equals the number of 1-bits in the binary
representation of n (H1), and Legendre's formula expresses the 2-adic valuation of (k + 1)!
as k + 1 minus the binary popcount of k + 1 (H2). Combining both splits p = 2 from the odd
primes p <= k + 1 in H3 while leaving the remaining clauses unchanged.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2

/-- For p = 2, the Kummer carry count of n equals the binary popcount of n. -/
def H1 : Prop :=
  ∀ n : ℕ, (Nat.digits 2 n).count 1 =
    ((Finset.Icc 1 (Nat.log 2 (2 * n))).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card

/-- Legendre's base-2 identity: the 2-adic valuation of m! plus its binary popcount equals m. -/
def H2 : Prop :=
  ∀ m : ℕ, (Nat.factorial m).factorization 2 + (Nat.digits 2 m).count 1 = m

/-- The step with p = 2 rewritten via binary popcounts and odd primes p <= k + 1 separated. -/
def H3 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k + 1 ≤ n ∧
    (k + 1 + (Nat.choose n (k + 1)).factorization 2 ≤
      (Nat.digits 2 (k + 1)).count 1 + (Nat.digits 2 n).count 1) ∧
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ k + 1 →
      (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      ((n - i) / p).factorization p + 1 ≤
        ((Finset.Icc 1 (Nat.log p (2 * ((n - i) / p)))).filter
          (fun j => p ^ j ≤ 2 * (((n - i) / p) % p ^ j))).card)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4.H2 := by
  intro h1 h2 h3 k hk5
  obtain ⟨n, hnk, htwo, hodd, hmid, hbig⟩ := h3 k hk5
  refine ⟨n, hnk, ?_, hmid, hbig⟩
  intro p hp hpk
  by_cases hp2 : p = 2
  · subst hp2
    rw [← h1 n]
    have hleg := h2 (k + 1)
    omega
  · have h2p : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
    exact hodd p hp h2p hpk

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
