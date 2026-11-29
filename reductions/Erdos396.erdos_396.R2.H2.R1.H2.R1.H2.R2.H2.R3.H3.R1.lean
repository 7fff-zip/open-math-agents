import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Large last digits (`R2.H2.R1.H2.R1.H2.R2.H2.R3.H3.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that every prime `p > B`
with a factor `n - i` (`i ≤ k`) gives a digit or carry condition on `n`.

`H1` handles large last digits: if `n % p = i` and `p ≤ 2 i`, then the digit at position `0`
is large, `p ≤ 2 (n / p ^ 0 % p)`.

`H2` is the step for the remaining last digits, those with `2 i < p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1

open Finset

/-- A last digit `i` with `p ≤ 2 i` is a large digit at position `0`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → p ≤ 2 * i → ∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)

/-- The step restricted to the last digits `i` with `2 i < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i → 2 * i < p →
        ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p ^ r % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  by_cases hpi : p ≤ 2 * i
  · exact h1 _ p i hr hpi
  · exact hg t ht p hp hBp i hi hr (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1
