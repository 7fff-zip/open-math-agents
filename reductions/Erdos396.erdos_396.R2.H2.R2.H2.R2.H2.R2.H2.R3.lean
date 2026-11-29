import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
# Erdos 396, step R2.H2.R2.H2.R2.H2.R2.H2: replace descFactorial divisibility by a residue bound

For a prime p > k and n >= k, p divides the falling factorial n.descFactorial (k + 1) only when
n % p <= k (H1). Applying this to n = M * (t + 1) - 1 (where k < B < p and k + 1 < M <= M * (t + 1))
replaces the falling-factorial divisibility hypothesis in the medium-prime clause (B < p <= 2 * k)
with the residue condition (M * (t + 1) - 1) % p <= k in H2, removing descFactorial altogether.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3

/-- A prime p > k dividing n.descFactorial (k + 1) for k <= n forces n % p <= k. -/
def H1 : Prop :=
  ∀ n p k : ℕ, p.Prime → k < p → k ≤ n → p ∣ n.descFactorial (k + 1) → n % p ≤ k

/-- The core with medium-prime divisibility replaced by a residue bound modulo p. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → (M * (t + 1) - 1) % p ≤ k →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hsm, hbg⟩ := hgood t ht htE p hp hBp
  refine ⟨fun hp2k hdvd => ?_, hbg⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hsm hp2k (h1 (M * (t + 1) - 1) p k hp (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R3
