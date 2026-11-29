import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3
import Mathlib

/-!
# Carry positions are at most `log_p (2 n)` (`R1.H2.R1.H2.R2.H2.R2.H1.R3.H2.R1`)

The step asks for a positive proportion of windows whose entries `t` have, at the large primes `p`,
`v_p(t)` at most the number of base-`p` carry positions `j ∈ [1, log_p (2 t)]` of `t + t`.

`H1` bounds carry positions: if `j ≥ 1` and `p ^ j ≤ 2 (n % p ^ j)` then `j ≤ log_p (2 n)`,
since `p ^ j ≤ 2 (n % p ^ j) ≤ 2 n`.

`H2` is the step with the carry positions counted over the range `[1, 2 n]` instead of
`[1, log_p (2 n)]`. By `H1` every carry position in that range lies in `[1, log_p (2 n)]`, so the
counts agree and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3_H2_R1



/-- A base-`p` carry position `j ≥ 1` of `n` satisfies `j ≤ log_p (2 n)`. -/
def H1 : Prop :=
  ∀ p n j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → j ≤ Nat.log p (2 * n)

/-- The step with carry positions counted over `[1, 2 n]`. -/
def H2 : Prop :=
  by
    classical
    exact ∃ C : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
      N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
        ∀ t ∈ Finset.Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
          N < p ^ k → t.factorization p ≤
            ((Finset.Ico 1 (2 * t + 1)).filter fun j => p ^ j ≤ 2 * (t % p ^ j)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3.H2 := by
  classical
  intro h1 h2
  obtain ⟨C, h⟩ := h2
  refine ⟨C, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, fun t ht p hp h17 hN' => (hm.2.2 t ht p hp h17 hN').trans (Finset.card_le_card ?_)⟩
  intro j hj
  rw [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
  exact ⟨⟨hj.1.1, Nat.lt_succ_of_le (h1 p t j hp hj.1.1 hj.2)⟩, hj.2⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R3_H2_R1
