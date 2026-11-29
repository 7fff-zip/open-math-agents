import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1
import Mathlib

/-!
# Exact Legendre floor-difference identity for the Kummer carry count (`Erdos396.R3.H2.R2.H2.R1.H2.R4`)

The step asks, for arbitrarily large `k`, for some `n > k` satisfying the split `p`-adic valuation
criterion bounded by the Kummer carry count
`((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card`.

Writing `n = p ^ j * q + r` with `r = n % p ^ j < p ^ j`, we have
`2 * n = p ^ j * (2 * q) + 2 * r`, so `(2 * n) / p ^ j - 2 * (n / p ^ j)` equals `1` if
`p ^ j ≤ 2 * r` and `0` otherwise. Summing over `1 ≤ j ≤ Nat.log p (2 * n)` equates the carry
count with the Legendre floor-difference sum
`∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))`. This is `H1`.

`H2` restates the cofinal split criterion with the Legendre floor-difference sum on the right.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4

open Finset

/-- The Kummer carry count on `1 ≤ j ≤ Nat.log p (2 * n)` equals the Legendre floor-difference sum. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The cofinal split criterion bounded by the Legendre floor-difference sum. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤
        ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, n, hkn, fun p hp hpk => ?_, fun p hp hkp i hi => ?_⟩
  · rw [h1 n p hp]
    exact hsmall p hp hpk
  · rw [h1 n p hp]
    exact hlarge p hp hkp i hi

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4
