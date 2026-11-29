import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Prime-Range Cap and Positive Cofactor Decomposition (`Erdos396.R2.H2.R1.H2.R1.H2.R1.H2.R1`)

If a prime `p` divides `n - i` with `i < n`, then `n - i` is a positive multiple of `p`,
so `p ≤ n`, `0 < (n - i) / p`, and `n - i = p * ((n - i) / p)`. We restrict the prime
quantifier in `OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1.H2` to `p ≤ M * (t + 1) - 1`
and expose positive cofactor factorization.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- A prime dividing `n - i` with `i < n` satisfies `p ≤ n`, `0 < (n - i) / p`, and
`n - i = p * ((n - i) / p)`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, p.Prime → i < n → p ∣ n - i →
    p ≤ n ∧ 0 < (n - i) / p ∧ n - i = p * ((n - i) / p)

/-- Cofactor-digit sieve restricted to primes `B < p ≤ M * (t + 1) - 1` with positive cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → p ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → 0 < (M * (t + 1) - 1 - i) / p →
        (p ≤ 2 * i ∨ ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hcap hcore k
  obtain ⟨B, hB2, hkB, h⟩ := hcore k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hGT, hcard, hG⟩ := h M hM hsmooth
  refine ⟨T, G, hGT, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  obtain ⟨hpn, hpos, _⟩ := hcap (M * (t + 1) - 1) p i hp (by omega) hdvd
  exact hG t ht p hp hBp hpn i hi hdvd hpos

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1
