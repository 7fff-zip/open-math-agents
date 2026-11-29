import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3
import Mathlib

/-!
# The divisibility hypothesis read as a last-digit condition (`R2.H2.R1.H2.R2.H3.R3.H3.R1`)

The step (under its premises) asks, with `n = M (t + 1) - 1`, for a carry condition at every
prime `p > B` dividing a factor `n - i` (`i ≤ k`).

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1` (here `i ≤ k < B < p`, and `n ≥ M - 1 > k ≥ i`).

`H2` is the step with the hypothesis `p ∣ n - i` replaced by `n % p = i`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1

open Finset
open scoped BigOperators

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The step with the divisibility hypothesis stated as a residue condition. -/
def H2 : Prop :=
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j → p ∣ n.centralBinom) →
  (∀ m p : ℕ, 9 ≤ m → p.Prime → m < p → (m.descFactorial 9).factorization p = 0) →
  (∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
  L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  (∀ p n : ℕ, p.Prime →
  ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
  ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
  (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
  ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
  (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
  ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
  (M * (t + 1) - 1) % p = i →
  ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro h1 h2 q1 q2 q3 q4 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 q1 q2 q3 q4 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, G, hG, hc, hg⟩ := h M hM hs
  refine ⟨T, G, hG, hc, fun t ht p hp hBp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hg t ht p hp hBp i hi (h1 _ p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R1
