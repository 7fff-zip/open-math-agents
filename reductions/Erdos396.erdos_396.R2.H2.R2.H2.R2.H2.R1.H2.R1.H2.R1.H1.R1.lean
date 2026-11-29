import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R2.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1`)

The step asks, with `n = M (t + 1) - 1`, that every large prime `p` dividing a factor `n - i` (`i ≤ k`)
gives a carry condition on the cofactor. Here `i ≤ k < 4 (k + 1) C < p` and `n ≥ M - 1 > k ≥ i`.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1`.

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped Classical

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 2 ≤ C ∧
    ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ 4 * (k + 1) * C) →
      ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ, S ⊆ range T ∧ T < C * S.card ∧
        ∀ t ∈ S, ∀ p : ℕ, p.Prime → 4 * (k + 1) * C < p → 4 * p ≤ M * T → ∀ i ≤ k,
          (M * (t + 1) - 1) % p = i →
          let q := (M * (t + 1) - 1 - i) / p
          (q < p ∧ p ≤ 2 * q) ∨ ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (q % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k
  obtain ⟨C, hC, h⟩ := h2 k
  refine ⟨C, hC, fun M hM hs T₀ => ?_⟩
  obtain ⟨T, hT, S, hS, hc, hg⟩ := h M hM hs T₀
  refine ⟨T, hT, S, hS, hc, fun t ht p hp hpC hpT i hi hd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hk4 : k + 1 ≤ 4 * (k + 1) * C := by nlinarith
  have hkp : k + 1 < p := hk4.trans_lt hpC
  exact hg t ht p hp hpC hpT i hi (h1 _ p i (by omega) (by omega) hd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1
