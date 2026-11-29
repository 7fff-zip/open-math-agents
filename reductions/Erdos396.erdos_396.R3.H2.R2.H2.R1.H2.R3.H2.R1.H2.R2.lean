import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# Large-prime bound through `v_p(C(2n, n))` for `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H2`

* `H1`: Legendre/Kummer: `v_p(C(2X, X))` is at most the digit-sum carry count used in the core bound.
* `H2`: the remaining core with every large-prime bound stated as `(Nat.centralBinom X).factorization p`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ p X : ℕ, p.Prime →
    (Nat.centralBinom X).factorization p ≤
      ((Icc 1 (Nat.log p (2 * X))).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card

/-- Remaining core. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, n, hkn, hl0, hl1⟩ := h2 K
  refine ⟨k, hK, n, hkn, ?_, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p _ hp) | exact le_trans (by apply hl1 p hp <;> assumption) (h1 p _ hp) | (apply hl0 p hp <;> assumption) | (apply hl1 p hp <;> assumption)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R2
