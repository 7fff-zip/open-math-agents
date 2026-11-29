import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1
import Mathlib

/-!
# The block product valuation as a sum (`R1.H2.R1.H3.R3.H1.R3.H3.R1.H2.R2`)

The step asks, for `k ≥ 17` under the existence hypothesis, for a positive lower density of
`a` with `2 v_p((a + (k + 2)).descFactorial (k + 2)) ≤ v_p(C(2a, a))` at every prime
`p > 2 (k + 2)`.

`H1` is the additivity of the valuation over the block: `(a + L).descFactorial L` is the
product `(a + 1) (a + 2) ... (a + L)`, so its `p`-adic valuation is
`∑ i < L, v_p(a + i + 1)`.

`H2` is the step with the block valuation written as that sum. By `H1` the two conditions
agree, so the set counted by `H2` is the set counted by the step and `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2

open Finset
open scoped Classical

/-- The valuation of the product of `L` consecutive integers `a + 1, ..., a + L` is the
sum of their valuations. -/
def H1 : Prop :=
  ∀ a L p : ℕ, ((a + L).descFactorial L).factorization p =
    ∑ i ∈ range L, (a + i + 1).factorization p

/-- The step with the block valuation written as a sum over the block. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d *
      ((range N).filter (fun a => ∀ p : ℕ, p.Prime → 2*(k+2) < p →
        2 * ∑ i ∈ range (k+2), (a + i + 1).factorization p ≤
          a.centralBinom.factorization p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1.H2 := by
  intro h1 h2 k hk hex
  obtain ⟨d, hd, h⟩ := h2 k hk hex
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, hle⟩ := h M
  refine ⟨N, hN, hle.trans (Nat.mul_le_mul_left d (card_le_card ?_))⟩
  intro a ha
  rw [mem_filter] at ha ⊢
  refine ⟨ha.1, fun p hp hlt => ?_⟩
  rw [h1 a (k + 2) p]
  exact ha.2 p hp hlt

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R3_H3_R1_H2_R2
