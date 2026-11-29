import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Low-digit carry elimination for the even branch

For any prime `p > k`, any `i ≤ k < n` with `p ∣ n - i`, and any exponent
`1 ≤ j ≤ padicValNat p (n - i)`, we have `p ^ j ∣ n - i` and `i < p ≤ p ^ j`, so
`n % p ^ j = i`. For `j ≥ 2`, `2 * i ≤ 2 * k < 2 * p ≤ p ^ 2 ≤ p ^ j`, so the Legendre
carry term `(2 * n) / p ^ j - 2 * (n / p ^ j)` vanishes identically for `2 ≤ j ≤ v`.
For `j = 1`, the carry term equals `(2 * i) / p`. Since `p ^ v ≤ n - i < 2 * n`, we also
have `v ≤ Nat.log p (2 * n)`.

`H1` isolates this exact prefix identity for the Legendre carry sum.
`H2` is the resulting reduced even branch, where the sum starts above `padicValNat p (n - i)`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2

open Finset

/-- Prefix carry-sum identity when `p > k` divides `n - i`. -/
def H1 : Prop :=
  ∀ p k n i : ℕ, p.Prime → k < p → i ≤ k → k < n → p ∣ n - i →
    ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) =
      (2 * i) / p +
        ∑ j ∈ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
          ((2 * n) / p ^ j - 2 * (n / p ^ j))

/-- Reduced even branch with low-digit carries eliminated. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → Even k → ∃ n : ℕ, k < n ∧ (Nat.factorial (k + 1)) ^ 2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤
        (2 * i) / p +
          ∑ j ∈ Icc (padicValNat p (n - i) + 1) (Nat.log p (2 * n)),
            ((2 * n) / p ^ j - 2 * (n / p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3.H1 := by
  intro h1 h2 k hk hev
  obtain ⟨n, hkn, hdvd, h⟩ := h2 k hk hev
  refine ⟨n, hkn, hdvd, fun p hp hkp i hi hpi => ?_⟩
  rw [h1 p k n i hp hkp hi hkn hpi]
  exact h p hp hkp i hi hpi

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R3_H1_R2
