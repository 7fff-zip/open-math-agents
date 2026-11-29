import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R1.H2.R2.H2.R1.H2.R3.H3.R1.H2.R1.H1.R1`)

The step asks, with `n = (B!) ^ (k + 1) (u + 1) - 1`, for a large set of `u` such that every prime
`p > B` dividing a factor `n - i` (`i ≤ k`) gives a carry of the cofactor. Here `i ≤ k < 2 k ≤ B < p`
and `n ≥ B! - 1 ≥ B - 1 ≥ k ≥ i`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1`.

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, n % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨C, hC, h⟩ := h2 k hk
  refine ⟨C, hC, fun B₀ => ?_⟩
  obtain ⟨B, hB, h'⟩ := h B₀
  refine ⟨B, hB, fun T₀ => ?_⟩
  obtain ⟨T, hT, S, hS, hc, hg⟩ := h' T₀
  refine ⟨T, hT, S, hS, hc, fun u hu => ?_⟩
  intro n p hp hBp i hi hd
  have hn : n = B.factorial ^ (k + 1) * (u + 1) - 1 := rfl
  have hBk : 2 * k ≤ B := le_trans (le_max_right _ _) hB
  have hf : B ≤ B.factorial := Nat.self_le_factorial B
  have hf1 : B.factorial ≤ B.factorial ^ (k + 1) := Nat.le_self_pow (by omega) _
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos u)
  exact hg u hu p hp hBp i hi (h1 _ p i (by omega) (by omega) hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1
