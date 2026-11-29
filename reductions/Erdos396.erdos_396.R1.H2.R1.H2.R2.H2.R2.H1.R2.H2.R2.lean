import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R1.H2.R1.H2.R2.H2.R2.H1.R2.H2.R2`)

The step asks for a positive upper density of `m` such that every `t ∈ [m - 8, m + 9]` has, at the
primes `p > 17` with `N < p ^ k`, `v_p(t) ≤ v_p(C(2t, t))`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2n, n))` replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2

open Finset
open scoped Classical

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧ ∀ k : ℕ, 3 ≤ k → ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ t ∈ Icc (m - 8) (m + 9), ∀ p : ℕ, p.Prime → 17 < p →
        N < p ^ k → t.factorization p ≤ ((Finset.Ico 1 (2 * t + 1)).filter fun r => p ^ r ≤ 2 * (t % p ^ r)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2
  obtain ⟨C, hC, h⟩ := h2
  refine ⟨C, hC, fun k hk L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h k hk L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.1, fun t ht p hp h17 hN' => (hm.2.2 t ht p hp h17 hN').trans (h1 p t hp)⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H2_R2
