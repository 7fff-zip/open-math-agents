import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1
import Mathlib

/-!
# Kummer higher-position carry equivalence for the digit-carry sieve (`Erdos396.R2.H2.R1.H2.R1.H2.R4`)

The step asks for a large set `G ⊆ range T` such that, with `n = M (t + 1) - 1`, for every prime
`p > B` and `i ≤ k` with `p ∣ n - i`, either `p ≤ 2 i` or some higher base-`p` digit
`(n / p ^ r) % p` (`r ≥ 1`) satisfies `p ≤ 2 * ((n / p ^ r) % p)`.

For any odd prime `p > 2` with no carry in the units digit (`2 * (n % p) < p`), having a higher
base-`p` digit `r ≥ 1` with `p ≤ 2 * ((n / p ^ r) % p)` is equivalent to having a Kummer carry
`p ^ j ≤ 2 * (n % p ^ j)` at some position `j ≥ 2`. This exact equivalence is `H1`.

`H2` restates the digit-carry sieve via the Kummer remainder condition `p ^ j ≤ 2 * (n % p ^ j)`
at positions `j ≥ 2`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4

open Finset

/-- For an odd prime `p` and `n` with `2 * (n % p) < p`, a higher base-`p` digit (`r ≥ 1`)
satisfies `p ≤ 2 * ((n / p ^ r) % p)` iff there is a Kummer carry `p ^ j ≤ 2 * (n % p ^ j)`
at some position `j ≥ 2`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 < p → 2 * (n % p) < p →
    ((∃ r : ℕ, 1 ≤ r ∧ p ≤ 2 * ((n / p ^ r) % p)) ↔
      (∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)))

/-- The digit-carry sieve with the higher-digit clause restated via Kummer carries `j ≥ 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, G, hG, hcard, hcarry⟩ := h M hM hsmooth
  refine ⟨T, G, hG, hcard, fun t ht p hp hBp i hi hdvd => ?_⟩
  rcases hcarry t ht p hp hBp i hi hdvd with h0 | hhi
  · exact Or.inl h0
  · by_cases hle : p ≤ 2 * i
    · exact Or.inl hle
    · refine Or.inr ?_
      have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
      obtain ⟨c, hc⟩ := hdvd
      have hn : M * (t + 1) - 1 = i + p * c := by omega
      have hmod : (M * (t + 1) - 1) % p = i := by
        rw [hn, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (by omega)
      exact (h1 (M * (t + 1) - 1) p hp (by omega) (by rw [hmod]; omega)).mpr hhi

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R4
