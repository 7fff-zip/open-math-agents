import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# The carry through the cofactor (`R2.H2.R3.H2.R3.H2.R2.H2.R1.H2.R3`)

The step asks, with `n = M (t + 1) - 1`, for a large set `G` of `t` such that every prime `p > B`
with last base-`p` digit `n % p = i` (`i ≤ k`) gives a carry `p ^ j ≤ 2 (n % p ^ j)` of `n + n`.

`H1` splits off the last base-`p` digit: `n % p ^ (j + 1) = p ((n / p) % p ^ j) + n % p`.

`H2` is the step with the carry condition at position `j + 1` (`j ≥ 1`) written through the
cofactor: `p ^ (j + 1) ≤ 2 (p ((n / p) % p ^ j) + i)`. Since `2 i ≤ 2 k < B < p` there is never a
carry at position `1`, so this is the step with the carry index shifted by one; `H1` and
`n % p = i` turn it back into a carry of `n + n` at position `j + 1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R3

open Finset

/-- The residue of `n` modulo `p ^ (j + 1)` through the last digit and the cofactor `n / p`. -/
def H1 : Prop :=
  ∀ n p j : ℕ, n % p ^ (j + 1) = p * (n / p % p ^ j) + n % p

/-- The step with the carry read off the cofactor `n / p` and the last digit `i`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ (j + 1) ≤ 2 * (p * ((M * (t + 1) - 1) / p % p ^ j) + i)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB, h⟩ := h2 k
  refine ⟨B, hB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  obtain ⟨j, hj, hc'⟩ := hg t ht p hp hBp i hi hr
  refine ⟨j + 1, by omega, ?_⟩
  rw [h1, hr]
  exact hc'

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R3
