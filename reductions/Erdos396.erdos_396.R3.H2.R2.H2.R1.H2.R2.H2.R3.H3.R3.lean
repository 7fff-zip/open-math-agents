import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Kummer swap of the large-prime bound for `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3.H3`

* `H1`: Kummer: the carry count of `n + n` in base `p` is at most `v_p(C(2n, n))` (both count the same carries, by `padicValNat_choose`).
* `H2`: the remaining core with the large-prime bound stated through the carry count.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3_H3_R3

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card ≤
      (Nat.centralBinom n).factorization p

/-- Remaining core. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hl0, hl1⟩ := h2 K
  refine ⟨k, hK, n, hkn, ?_, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p n hp) | exact le_trans (by apply hl1 p hp <;> assumption) (h1 p n hp) | (apply hl0 p hp <;> assumption) | (apply hl1 p hp <;> assumption)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3_H3_R3
