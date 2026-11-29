import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3
import Mathlib

/-!
# Kummer carries for the central binomial coefficient (`R1.H2.R1.H2.R2.H2.R3.H3.R1`)

The step (under its two premises) asks that for many `m`, both `m` and `m + 9` have falling factorials `m (m - 1) ⋯ (m - 8)` of `p`-adic valuation at most that of the central binomial coefficient, at every prime `p > 17`.

`H1` is the Kummer lower bound: the number of base-`p` carry positions `r ∈ [1, 2 m]` of `m + m`
(positions with `p ^ r ≤ 2 (m % p ^ r)`) is at most `v_p(C(2m, m))` (Kummer's theorem gives
equality).

`H2` is the step with `v_p(C(2m, m))` in the conclusion replaced by that number of carry positions.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1

open Finset
open scoped Classical
open scoped BigOperators

/-- Kummer: the carry positions of `m + m` in base `p` are counted by `v_p(C(2m, m))`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      m.centralBinom.factorization p

/-- The step with the central-binomial valuation replaced by the count of carry positions. -/
def H2 : Prop :=
  (∀ k n p m : ℕ, p.Prime → k < n → k + 1 < p →
    (∀ i ≤ k, padicValNat p (n - i) ≤ m) →
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ m) →
  (∀ p n : ℕ, p.Prime →
    ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
      ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) →
  by
  classical
  exact ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
  N < C * ((Finset.range N).filter (fun m => 9 ≤ m ∧
  ∀ p : ℕ, p.Prime → 17 < p →
  (m.descFactorial 9).factorization p ≤ ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ∧
  ((m + 9).descFactorial 9).factorization p ≤
  ((Finset.Ico 1 (2 * (m + 9) + 1)).filter fun r => p ^ r ≤ 2 * ((m + 9) % p ^ r)).card)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3.H3 := by
  intro h1 h2 q1 q2
  obtain ⟨C, hC⟩ := h2 q1 q2
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := hC L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (Finset.card_le_card ?_))⟩
  intro m hm
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.1, fun p hp hp17 =>
    ⟨(hm.2.2 p hp hp17).1.trans (h1 p m hp), (hm.2.2 p hp hp17).2.trans (h1 p (m + 9) hp)⟩⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R3_H3_R1
