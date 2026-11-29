import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R1.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1`)

The step asks for `n` in a progression such that each factor `n - i` has, at every prime `p > k + 2`
dividing it, valuation at most the number of base-`p` carry positions `j ∈ [1, log_p (2 n)]` of `n + n`.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` instead of
`[1, log_p (2 n)]`. By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so the
counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1

open scoped BigOperators

/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ n : ℕ, k + 2 ≤ n ∧ ((k + 2).factorial *
        ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
      ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → p ∣ n - i →
        (n - i).factorization p ≤
          ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hk hw
  obtain ⟨n, hn, hd, h⟩ := h2 k hk hw
  refine ⟨n, hn, hd, fun i hi p hp hkp hpd => (h i hi p hp hkp hpd).trans (Finset.card_le_card ?_)⟩
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  exact ⟨⟨hj.1.1, Nat.lt_succ_of_le (h1 p n j hp hj.1.1 hj.2)⟩, hj.2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1
