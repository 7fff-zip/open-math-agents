import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# Kummer swap of the large-prime bound for `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2`

* `H1`: Kummer: `v_p(C(2n, n))` is at most the carry count of `n + n` in base `p` (both count the same carries, by `padicValNat_choose`).
* `H2`: the remaining core with the large-prime bound stated through `v_p(C(2n, n))`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime →
    (Nat.centralBinom n).factorization p ≤
      ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

/-- Remaining core. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      padicValNat p (n - i) ≤
        (Nat.centralBinom n).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, t, n, hn, hkn, hl0⟩ := h2 K
  refine ⟨k, hK, t, n, hn, hkn, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p n hp)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
