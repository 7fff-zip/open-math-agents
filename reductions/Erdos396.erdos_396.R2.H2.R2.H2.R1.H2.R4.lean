import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
import Mathlib

/-!
# Higher-position base-`p` digit characterization of carries (`Erdos396.R2.H2.R2.H2.R1.H2.R4`)

The step asks for few exceptional `t` such that, with `n = M (t + 1) - 1`, for every prime
`p > B` and `i ≤ k` with `p ∣ n - i`, either `p ≤ 2 i` or there is a Kummer carry at some
position `j ≥ 2`: `p ^ j ≤ 2 (n % p ^ j)`.

For any odd prime `p > 2` whose last base-`p` digit of `n` does not carry (`2 (n % p) < p`),
having a Kummer carry at some position `j ≥ 2` is equivalent to having a higher base-`p` digit
`(n / p ^ r) % p` (with `r ≥ 1`) strictly exceeding `p / 2`, i.e., `p < 2 * ((n / p ^ r) % p)`.
This exact equivalence is `H1`.

`H2` restates the step directly in terms of higher base-`p` digits: either `p ≤ 2 i` or some
base-`p` digit of `n` at index `r ≥ 1` satisfies `p < 2 * ((n / p ^ r) % p)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4

open Finset

/-- For an odd prime `p` and `n` with no units-digit carry (`2 * (n % p) < p`), a Kummer carry
at some position `j ≥ 2` occurs iff some higher base-`p` digit (`r ≥ 1`) exceeds `p / 2`. -/
def H1 : Prop :=
  ∀ n p : ℕ, p.Prime → 2 < p → 2 * (n % p) < p →
    ((∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) ↔
      (∃ r : ℕ, 1 ≤ r ∧ p < 2 * ((n / p ^ r) % p)))

/-- The exceptional-set bound stated directly via higher base-`p` digits of `n = M (t + 1) - 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        (p ≤ 2 * i ∨ ∃ r : ℕ, 1 ≤ r ∧ p < 2 * (((M * (t + 1) - 1) / p ^ r) % p))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hdigit⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  rcases hdigit t ht htE p hp hBp i hi hdvd with h0 | hhi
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

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R4
