import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3
import Mathlib

/-!
# Digits of the cofactor (`R2.H2.R3.H2.R3.H2.R2.H2.R3.H3.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that every prime `p > B`
with a factor `n - i` (`i ≤ k`) gives a digit or carry condition on `n`.

`H1` shifts digits: `n / p ^ (r + 1) = (n / p) / p ^ r`, so the digit of `n` at position `r + 1` is
the digit of `n / p` at position `r`.

`H2` is the step asking for a large digit (`p ≤ 2 d`) of the cofactor `n / p`. Since the last digit
`i` of `n` satisfies `2 i ≤ 2 k < B < p`, a large digit of `n` can only occur at a position `r + 1`,
so this is the step itself; `H1` converts it back.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3_H3_R1

open Finset

/-- The digit of `n` at position `r + 1` is the digit of `n / p` at position `r`. -/
def H1 : Prop :=
  ∀ n p r : ℕ, n / p ^ (r + 1) = n / p / p ^ r

/-- The step with the large digit sought among the digits of the cofactor `n / p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        (M * (t + 1) - 1) % p = i →
        ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p / p ^ r % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3.H3 := by
  intro h1 h2 k
  obtain ⟨B, hB, h⟩ := h2 k
  refine ⟨B, hB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hr => ?_⟩
  obtain ⟨r, hr'⟩ := hg t ht p hp hBp i hi hr
  exact ⟨r + 1, by rw [h1]; exact hr'⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3_H3_R1
