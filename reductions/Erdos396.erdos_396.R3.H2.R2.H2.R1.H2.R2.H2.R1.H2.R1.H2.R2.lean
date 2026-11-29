import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Legendre form of the large-prime bound for `Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R1.H2.R1.H2`

* `H1`: Legendre: the floor-difference sum `∑ j, (⌊2X/p^j⌋ - 2⌊X/p^j⌋)` is at most `v_p(C(2X, X))`.
* `H2`: the remaining core with every bound `(Nat.centralBinom X).factorization p` stated as that Legendre sum.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ p X : ℕ, p.Prime →
    ∑ j ∈ Icc 1 (Nat.log p (2 * X)), ((2 * X) / p ^ j - 2 * (X / p ^ j)) ≤
      (Nat.centralBinom X).factorization p

/-- Remaining core. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ t n : ℕ, n + 1 = t * Nat.factorial (k + 1) ^ (k + 1) ∧ k < n ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k,
      padicValNat p (n - i) ≤ ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, t, n, hn, hkn, hl0⟩ := h2 K
  refine ⟨k, hK, t, n, hn, hkn, ?_⟩
  all_goals
    intro p hp
    intros
    first | exact le_trans (by apply hl0 p hp <;> assumption) (h1 p _ hp) | (apply hl0 p hp <;> assumption)

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2
