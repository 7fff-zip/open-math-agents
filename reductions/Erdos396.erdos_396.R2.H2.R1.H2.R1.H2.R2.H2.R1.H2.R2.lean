import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1
import Mathlib

/-!
# Carries at the last digit (`R2.H2.R1.H2.R1.H2.R2.H2.R1.H2.R2`)

The step asks, with `n = M (t + 1) - 1`, for a large set `G` of `t` such that every prime `p > B`
with last base-`p` digit `n % p = i` (`i ≤ k`) gives a carry `p ^ j ≤ 2 (n % p ^ j)` of `n + n`.

`H1` handles the large last digits: if `n % p = i` and `p ≤ 2 i`, then `j = 1` is a carry,
`p ≤ 2 (n % p)`.

`H2` is the step for the remaining last digits, those with `2 i < p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2

open Finset

/-- A last digit `i` with `p ≤ 2 i` is a carry at position `1`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → p ≤ 2 * i → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

/-- The step restricted to the last digits `i` with `2 i < p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i → 2 * i < p →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  by_cases hpi : p ≤ 2 * i
  · exact h1 _ p i hr hpi
  · exact hg t ht p hp hBp i hi hr (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R2
