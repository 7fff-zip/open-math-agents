import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
# Large primes at most twice their cofactor (`R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R2`)

The step asks for a positive upper density of centres `m` such that every prime `p > 17`
dividing a term `x` of the window `[m - 8, m + 9]` satisfies `p ^ 2 ≤ 2 x`.

`H1` is the cofactor form of that bound: if `p` divides `x` and `p ≤ 2 (x / p)`, then
`p ^ 2 ≤ 2 x`, because `x = p * (x / p)`.

`H2` is the step with the bound written in cofactor form, `p ≤ 2 (x / p)`. By `H1` every centre
counted by `H2` is counted by the step, so `H2` gives the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2

open Finset
open scoped Classical

/-- A prime divisor that is at most twice its cofactor has square at most twice the number. -/
def H1 : Prop :=
  ∀ x p : ℕ, p ∣ x → p ≤ 2 * (x / p) → p ^ 2 ≤ 2 * x

/-- The step with every large prime factor at most twice its cofactor. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ L : ℕ, ∃ N ≥ L,
    N < C * ((range N).filter (fun m => 9 ≤ m ∧
      ∀ x ∈ Icc (m-8) (m+9), ∀ p ∈ x.primeFactors, 17 < p → p ≤ 2 * (x / p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C, h⟩ := h2
  refine ⟨C, fun L => ?_⟩
  obtain ⟨N, hN, hlt⟩ := h L
  refine ⟨N, hN, lt_of_lt_of_le hlt (Nat.mul_le_mul_left C (card_le_card ?_))⟩
  intro m hm
  rw [mem_filter] at hm ⊢
  refine ⟨hm.1, hm.2.1, fun x hx p hp h17 => ?_⟩
  exact h1 x p (Nat.dvd_of_mem_primeFactors hp) (hm.2.2 x hx p hp h17)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R2
