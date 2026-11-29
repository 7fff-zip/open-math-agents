import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1
import Mathlib

/-!
# Exact Legendre floor-difference identity for the smooth-prefix carry criterion (`Erdos396.R3.H2.R1.H2.R1.H2.R4`)

The step asks, for arbitrarily large `k`, for a bound `B`, an `n > k`, and exponents `L p` such
that for every prime `p ≤ B`, `p ^ L p ∣ n + 1` and `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p`,
while for every prime `p > B`, the total `p`-adic valuation is bounded by the Kummer carry count
`((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card`.

Writing `n = p ^ j * q + r` with `r = n % p ^ j < p ^ j`, we have
`(2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0` term-by-term.
Summing over `j ∈ Ico 1 (2 * n + 1)` equates the Kummer carry count with the Legendre
floor-difference sum `∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))`. This is `H1`.

`H2` restates the cofinal smooth-prefix criterion with this Legendre floor-difference sum on the right.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

open Finset

/-- The Kummer carry count on `1 ≤ j ≤ 2 * n` equals the Legendre floor-difference sum. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime →
    ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
      ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- The cofinal smooth-prefix criterion with large primes bounded by the Legendre floor-difference sum. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p →
      ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
        ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, B, n, hkn, L, hsmall, hlarge⟩ := h2 K
  refine ⟨k, hK, B, n, hkn, L, hsmall, fun p hp hBp => ?_⟩
  rw [h1 n p hp]
  exact hlarge p hp hBp

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
