import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R4 of step Erdos396.erdos_396.R2.H2.R2.H2
-- Credit: @Dolcruz

/-!
# Base-p Digit Characterization of Kummer Carries for Erdős 396 (`R2.H2.R2.H2.R4`)

We reduce `OMA.R_Erdos396_erdos_396_R2_H2_R2.H2` by replacing the multi-digit truncated remainder
condition `∃ j ≥ 1, p ^ j ≤ 2 * (n % p ^ j)` with the equivalent single-digit base-`p` condition
`∃ r, p < 2 * ((n / p ^ r) % p)` (i.e., `n` has a base-`p` digit at least `(p + 1) / 2`):

1. `H1` (Base-`p` digit equivalence): for every odd prime `p > 2` and every `n : ℕ`, there exists
   `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)` if and only if there exists `r : ℕ` such that the
   `r`-th base-`p` digit `(n / p ^ r) % p` exceeds `p / 2`.
2. `H2` (Local base-`p` digit exceptional-set bound): the equivalent form of the parent step
   stating that away from `E ⊆ range T`, every prime `p > B` dividing `(M * (t + 1) - 1).descFactorial (k + 1)`
   admits a base-`p` digit of `M * (t + 1) - 1` strictly greater than `p / 2`.

Because `H1` is an exact equivalence for odd primes `p > 2` and every `p > B ≥ 2` is odd, `H2`
is logically equivalent to the parent step (not stronger) while isolating the local digit test
from multi-digit remainder carries.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4

open Finset

/-- For an odd prime `p`, the Kummer remainder carry condition `p ^ j ≤ 2 * (n % p ^ j)` holds
for some `j ≥ 1` if and only if some base-`p` digit of `n` satisfies `2 * d > p`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 < p →
    ((∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) ↔
      ∃ r : ℕ, p < 2 * ((n / p ^ r) % p))

/-- Complementary exceptional-set upper bound stated via local large base-`p` digits. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
        ∃ r : ℕ, p < 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2.H2 := by
  intro hdigit hbound k
  obtain ⟨B, h2B, hkB, hBM⟩ := hbound k
  refine ⟨B, h2B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hgood⟩ := hBM M hkM hsmooth
  refine ⟨T, E, hET, hEcard, fun t ht hnotE p hp hBp hdvd => ?_⟩
  have h2p : 2 < p := lt_of_le_of_lt h2B hBp
  exact (hdigit (M * (t + 1) - 1) p hp h2p).mpr (hgood t ht hnotE p hp hBp hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R4
