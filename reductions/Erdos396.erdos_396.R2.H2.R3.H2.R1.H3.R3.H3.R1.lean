import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R2.H2.R3.H2.R1.H3.R3.H3.R1`)

The step (under its premises) asks, with `n = M (t + 1) - 1`, for a carry condition at every
prime `p > B` dividing a factor `n - i` (`i ≤ k`).

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here `i ≤ k < B < p`, and `n ≥ M - 1 > k ≥ i`).

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1

open Finset
open scoped BigOperators

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
  E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
  ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
  (M * (t + 1) - 1) % p = i →
  ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3.H3 := by
  intro h1 h2 q1 q2 k
  obtain ⟨B, hB, h⟩ := h2 q1 q2 k
  refine ⟨B, hB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hc, hg⟩ := h M hM hs
  refine ⟨T, E, hE, hc, fun t ht htE p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hg t ht htE p hp hBp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R3_H3_R1
