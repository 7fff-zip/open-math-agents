import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
import Mathlib

/-!
# Large-prime single-multiple valuation reduction (`Erdos396.R3.H2.R3.H2.R1.H2.R4`)

The step asks, for every `k`, for some `n > k` such that at every prime `p`,
`∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p`.

When a prime `p` satisfies `k + 1 < p`, any two indices `i, j ≤ k` with `i ≠ j` differ by
`0 < |i - j| ≤ k < p`, so `p` can divide at most one factor `n - i` in the block
`n, n - 1, …, n - k`. Every other factor has `p`-adic valuation `0`, so the total valuation
sum collapses to a single term `padicValNat p (n - i)`. This is `H1`.

`H2` splits the valuation criterion into small primes `p ≤ k + 1` (keeping the block sum)
and large primes `p > k + 1` (requiring only the pointwise bound on each single factor `n - i`).
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

open Finset

/-- For any prime `p > k + 1` and `n > k`, the total `p`-adic valuation across the block
`n, n - 1, …, n - k` equals the `p`-adic valuation of a single term `n - i` with `i ≤ k`. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → k < n → k + 1 < p →
    ∃ i ≤ k, ∑ j ∈ range (k + 1), padicValNat p (n - j) = padicValNat p (n - i)

/-- The split valuation criterion: block sum for primes `p ≤ k + 1`, and pointwise factor
valuation bound for primes `p > k + 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hsmall, hlarge⟩ := h2 k
  refine ⟨n, hkn, fun p hp => ?_⟩
  by_cases hpk : p ≤ k + 1
  · exact hsmall p hp hpk
  · obtain ⟨i, hi, heq⟩ := h1 n k p hp hkn (by omega)
    rw [heq]
    exact hlarge p hp (by omega) i hi

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
