import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R1.H2.R3.H2.R3.H3.R2.H1.R2`)

The step asks for `y ≥ k + 1` and, for every `B`, an `X ≥ B` and a large set `s ⊆ [0, X)` such
that for `t ∈ s`, with `n = (y!) ^ 2 (t + 1) - 1`, every prime `p > k` dividing a factor `n - i`
(`i ≤ k`) gives a base-`p` carry of `n + n` at some position `j ∈ [1, log_p (2 n)]`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here `i ≤ k < p`, and `n ≥ y! - 1 ≥ y - 1 ≥ k ≥ i`).

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2

open Finset

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, n % p = i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro h1 h2 k hk
  obtain ⟨y, hy, h⟩ := h2 k hk
  refine ⟨y, hy, fun B => ?_⟩
  obtain ⟨X, hX, s, hs, hc, hg⟩ := h B
  refine ⟨X, hX, s, hs, hc, fun t ht p hp hkp i hi hdvd => ?_⟩
  have hf : y ≤ y.factorial := Nat.self_le_factorial y
  have hf1 : 1 ≤ y.factorial := Nat.factorial_pos y
  have hsq : y.factorial ≤ y.factorial ^ 2 := by nlinarith
  have hmul : y.factorial ^ 2 ≤ y.factorial ^ 2 * (t + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  exact hg t ht p hp hkp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2_H1_R2
